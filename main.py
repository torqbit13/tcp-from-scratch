import argparse, socket, struct, time, threading, zlib, random, queue, os
from collections import deque

MAGIC = 0xC0DE
VER   = 1

F_SYN  = 0x01
F_ACK  = 0x02
F_FIN  = 0x04
F_DATA = 0x08

HDR_FMT = "!HBBII I H I"  # Magic(2) Ver(1)|Flags(1) Seq(4) Ack(4) RecvWnd(4) PayloadLen(2) Crc32(4)
HDR_LEN = struct.calcsize(HDR_FMT)
MSS     = 1200  # conservative for UDP
INIT_RTO= 0.6
MIN_RTO = 0.2
MAX_RTO = 3.0

def crc32(data: bytes) -> int:
    return zlib.crc32(data) & 0xffffffff

def pack(seg):
    # seg: dict with fields: flags, seq, ack, wnd, payload(bytes)
    header_wo_crc = struct.pack(
        HDR_FMT,
        MAGIC,
        (VER << 4) | (seg['flags'] & 0x0F),
        0,  # seq placeholder (we write below to keep format fixed-size)
        seg['seq'],
        seg['ack'],
        seg['wnd'],
        len(seg['payload']),
        0,  # checksum placeholder
    )
    # Fix: our chosen struct layout reserves places; we already passed seq/ack/wnd/payloadLen.
    # Compute checksum over header with zero checksum + payload
    pseudo = header_wo_crc + seg['payload']
    csum = crc32(pseudo)
    # Re-pack with checksum filled; need to rebuild same fields
    header = struct.pack(
        HDR_FMT,
        MAGIC,
        (VER << 4) | (seg['flags'] & 0x0F),
        0,
        seg['seq'],
        seg['ack'],
        seg['wnd'],
        len(seg['payload']),
        csum,
    )
    return header + seg['payload']

def unpack(buf: bytes):
    if len(buf) < HDR_LEN:
        return None
    magic, verflags, _pad, seq, ack, wnd, plen, csum = struct.unpack(HDR_FMT, buf[:HDR_LEN])
    if magic != MAGIC:
        return None
    ver = (verflags >> 4) & 0x0F
    flags = verflags & 0x0F
    if ver != VER:
        return None
    payload = buf[HDR_LEN:HDR_LEN+plen]
    pseudo = buf[:HDR_LEN-4] + b"\x00\x00\x00\x00" + payload
    if crc32(pseudo) != csum:
        return None
    return dict(flags=flags, seq=seq, ack=ack, wnd=wnd, payload=payload)

class RTT:
    # Jacobson/Karels simplified
    def __init__(self):
        self.srtt = None
        self.rttvar = None
        self.rto = INIT_RTO
    def observe(self, rtt):
        if self.srtt is None:
            self.srtt = rtt
            self.rttvar = rtt / 2
        else:
            alpha = 1/8
            beta  = 1/4
            self.rttvar = (1 - beta)*self.rttvar + beta*abs(self.srtt - rtt)
            self.srtt   = (1 - alpha)*self.srtt + alpha*rtt
        self.rto = min(MAX_RTO, max(MIN_RTO, self.srtt + max(0.010, 4*self.rttvar)))

class UDPSocket:
    def __init__(self, host, port, bind=False):
        self.sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, 1<<20)
        self.sock.settimeout(0.1)
        if bind:
            self.sock.bind((host, port))
        self.peer = None
    def sendto(self, data, addr):
        self.sock.sendto(data, addr)
    def recvfrom(self):
        try:
            data, addr = self.sock.recvfrom(2048)
            return data, addr
        except socket.timeout:
            return None, None

class MiniTCPConnection:
    def __init__(self, udp: UDPSocket, peer, is_server=False):
        self.udp = udp
        self.peer = peer
        self.is_server = is_server

        # send state
        self.send_lock = threading.Lock()
        self.send_base = 0
        self.next_seq  = 0
        self.unacked   = {}      # seq -> (bytes, ts_sent)
        self.outbuf    = deque() # chunks waiting to send
        self.cwnd      = MSS
        self.ssthresh  = 16*MSS
        self.rtt       = RTT()

        # recv state
        self.rcv_nxt = 0
        self.rcv_wnd = 256 * MSS
        self.reass   = {}  # seq -> bytes

        self.alive = True
        self.app_recv_q = queue.Queue()
        self.app_send_closed = False

        self.net_thread = threading.Thread(target=self._net_loop, daemon=True)
        self.timer_thread = threading.Thread(target=self._timer_loop, daemon=True)
        self.net_thread.start()
        self.timer_thread.start()

    # -------------- framing --------------
    def _send_seg(self, flags, seq, ack, wnd, payload=b""):
        seg = dict(flags=flags, seq=seq, ack=ack, wnd=wnd, payload=payload)
        self.udp.sendto(pack(seg), self.peer)

    # -------------- connection management --------------
    def handshake_client(self):
        self.send_base = self.next_seq = random.randrange(0, 1<<31)
        self._send_seg(F_SYN, self.next_seq, 0, self.rcv_wnd)
        syn_time = time.time()
        while True:
            data, addr = self.udp.recvfrom()
            if not data: 
                # retransmit on timeout
                if time.time() - syn_time > INIT_RTO:
                    self._send_seg(F_SYN, self.next_seq, 0, self.rcv_wnd)
                    syn_time = time.time()
                continue
            seg = unpack(data)
            if not seg or addr != self.peer: 
                continue
            if seg['flags'] & (F_SYN|F_ACK) == (F_SYN|F_ACK):
                self.rcv_nxt = seg['seq'] + 1
                self._send_seg(F_ACK, self.next_seq+1, self.rcv_nxt, self.rcv_wnd)
                self.send_base = self.next_seq + 1
                self.next_seq  = self.send_base
                self.rtt.observe(max(0.05, time.time() - syn_time))
                return True

    def handshake_server(self, syn_seg):
        self.rcv_nxt = syn_seg['seq'] + 1
        self.send_base = self.next_seq = random.randrange(0, 1<<31)
        self._send_seg(F_SYN|F_ACK, self.next_seq, self.rcv_nxt, self.rcv_wnd)
        synack_sent = time.time()
        # wait for final ACK
        while True:
            data, addr = self.udp.recvfrom()
            if not data: 
                if time.time() - synack_sent > INIT_RTO:
                    self._send_seg(F_SYN|F_ACK, self.next_seq, self.rcv_nxt, self.rcv_wnd)
                    synack_sent = time.time()
                continue
            seg = unpack(data)
            if not seg or addr != self.peer: 
                continue
            if seg['flags'] & F_ACK and seg['ack'] == self.next_seq+1:
                self.send_base = self.next_seq + 1
                self.next_seq  = self.send_base
                self.rtt.observe(max(0.05, time.time() - synack_sent))
                return True

    def close(self):
        # app no longer sending
        self.app_send_closed = True

    # -------------- app API --------------
    def send(self, data: bytes):
        # split into MSS chunks and enqueue
        for i in range(0, len(data), MSS):
            self.outbuf.append(data[i:i+MSS])

    def recv(self, timeout=None) -> bytes:
        try:
            return self.app_recv_q.get(timeout=timeout)
        except queue.Empty:
            return b""

    # -------------- internals --------------
    def _net_loop(self):
        last_ack_sent = 0
        last_send_try = 0.0
        while self.alive:
            now = time.time()
            # try send respecting cwnd
            if now - last_send_try > 0.001:
                with self.send_lock:
                    flight = sum(len(b) for b,_ in self.unacked.values())
                    while self.outbuf and flight + MSS <= min(self.cwnd, self.rcv_wnd):
                        chunk = self.outbuf.popleft()
                        seq = self.next_seq
                        self._send_seg(F_DATA|F_ACK, seq, self.rcv_nxt, self.rcv_wnd, chunk)
                        self.unacked[seq] = (chunk, now)
                        self.next_seq += len(chunk)
                        flight += len(chunk)
                    last_send_try = now

            data, addr = self.udp.recvfrom()
            if not data:
                continue
            if addr != self.peer:
                continue
            seg = unpack(data)
            if not seg:
                continue

            # handle ACKs
            if seg['flags'] & F_ACK:
                with self.send_lock:
                    ack = seg['ack']
                    # new cumulative ACK?
                    newly_acked = 0
                    for s in sorted(list(self.unacked.keys())):
                        if s + len(self.unacked[s][0]) <= ack:
                            payload, ts = self.unacked.pop(s)
                            rtt_sample = max(0.001, time.time() - ts)
                            self.rtt.observe(rtt_sample)
                            newly_acked += len(payload)
                    if newly_acked > 0:
                        # congestion control
                        if self.cwnd < self.ssthresh:
                            # slow start
                            self.cwnd = min(self.cwnd + newly_acked, 512*MSS)
                        else:
                            # AIMD: ~1 MSS per RTT; approximate by MSS^2 / cwnd per byte acked
                            self.cwnd = min(self.cwnd + max(1, MSS*MSS // max(MSS, self.cwnd)), 512*MSS)

            # handle DATA
            if seg['flags'] & F_DATA:
                seq = seg['seq']
                payload = seg['payload']
                if seq == self.rcv_nxt:
                    # in order
                    self.app_recv_q.put(payload)
                    self.rcv_nxt += len(payload)
                    # deliver any buffered in-order next bytes
                    while self.rcv_nxt in self.reass:
                        p = self.reass.pop(self.rcv_nxt)
                        self.app_recv_q.put(p)
                        self.rcv_nxt += len(p)
                elif seq > self.rcv_nxt:
                    # future: buffer
                    self.reass[seq] = payload
                # ack current rcv_nxt
                if time.time() - last_ack_sent > 0.005:
                    self._send_seg(F_ACK, self.next_seq, self.rcv_nxt, self.rcv_wnd)
                    last_ack_sent = time.time()

            # handle FIN
            if seg['flags'] & F_FIN:
                # ack FIN, advance rcv_nxt by 1
                self.rcv_nxt = max(self.rcv_nxt, seg['seq'] + 1)
                self._send_seg(F_ACK, self.next_seq, self.rcv_nxt, self.rcv_wnd)
                # respond with our FIN if app already closed
                if self.app_send_closed and not self.unacked and not self.outbuf:
                    self._send_seg(F_FIN|F_ACK, self.next_seq, self.rcv_nxt, self.rcv_wnd)

        # end while

    def _timer_loop(self):
        while self.alive:
            time.sleep(0.01)
            now = time.time()
            # retransmit oldest timed-out segment
            with self.send_lock:
                if not self.unacked:
                    if self.app_send_closed and not self.outbuf:
                        # send FIN once data drained
                        self._send_seg(F_FIN|F_ACK, self.next_seq, self.rcv_nxt, self.rcv_wnd)
                        # after small wait, terminate
                        time.sleep(0.2)
                        self.alive = False
                    continue
                # find oldest
                oldest_seq = min(self.unacked.keys())
                payload, ts = self.unacked[oldest_seq]
                if now - ts > self.rtt.rto:
                    # loss: cut cwnd
                    self.ssthresh = max(MSS, self.cwnd // 2)
                    self.cwnd = MSS
                    # retransmit
                    self._send_seg(F_DATA|F_ACK, oldest_seq, self.rcv_nxt, self.rcv_wnd, payload)
                    self.unacked[oldest_seq] = (payload, now)

class MiniTCPServer:
    def __init__(self, host, port):
        self.udp = UDPSocket(host, port, bind=True)
        self.connections = {}

    def serve_forever(self, out_path="received.out"):
        print(f"[server] listening on {self.udp.sock.getsockname()}")
        f = open(out_path, "wb")
        try:
            while True:
                data, addr = self.udp.recvfrom()
                if not data:
                    continue
                seg = unpack(data)
                if not seg:
                    continue

                if addr not in self.connections:
                    # expect SYN
                    if seg['flags'] & F_SYN:
                        conn = MiniTCPConnection(self.udp, addr, is_server=True)
                        self.connections[addr] = conn
                        if conn.handshake_server(seg):
                            print(f"[server] connection established {addr}")
                        continue
                    else:
                        continue
                conn = self.connections[addr]
                # pass segment back by re-injecting into socket receive path:
                # simplest path is let conn's net_loop read from the same UDP socket;
                # we already did that; so nothing more to do here.
                # Pull application data:
                chunk = conn.recv(timeout=0.0)
                if chunk:
                    f.write(chunk)
                    f.flush()
                # if connection died, cleanup
                if not conn.alive:
                    print(f"[server] connection closed {addr}")
                    del self.connections[addr]
        finally:
            f.close()

class MiniTCPClient:
    def __init__(self, host, port):
        self.udp = UDPSocket("", 0, bind=True)
        self.peer = (host, port)

    def connect(self):
        self.conn = MiniTCPConnection(self.udp, self.peer, is_server=False)
        ok = self.conn.handshake_client()
        if not ok:
            raise RuntimeError("handshake failed")
        print("[client] connected")

    def send_text(self, text: str):
        self.conn.send(text.encode())

    def send_file(self, path: str):
        with open(path, "rb") as f:
            while True:
                b = f.read(64 * 1024)
                if not b: break
                self.conn.send(b)

    def close(self):
        self.conn.close()
        # drain until connection thread exits
        while self.conn.alive:
            time.sleep(0.05)
        print("[client] closed")

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--server", action="store_true")
    ap.add_argument("--client", action="store_true")
    ap.add_argument("--host", required=True)
    ap.add_argument("--port", type=int, required=True)
    ap.add_argument("--send-text")
    ap.add_argument("--send-file")
    ap.add_argument("--out", default="received.out")
    args = ap.parse_args()

    if args.server:
        MiniTCPServer(args.host, args.port).serve_forever(out_path=args.out)
    elif args.client:
        cli = MiniTCPClient(args.host, args.port)
        cli.connect()
        if args.send_text:
            cli.send_text(args.send_text)
        if args.send_file:
            cli.send_file(args.send_file)
        cli.close()
    else:
        print("Choose --server or --client")

if __name__ == "__main__":
    main()
