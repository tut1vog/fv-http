"""A single transport leg. Connection-local compression and credit live here."""
if __package__:
    from .proxy_pack import Decoder, pack, integer
    from .proxy_message import require
else:
    from proxy_pack import Decoder, pack, integer
    from proxy_message import require

MAGIC = b'PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n'
MAX = 0x7fffffff


def num(raw):
    return int.from_bytes(raw, 'big')


def word(n):
    return n.to_bytes(4, 'big')


def h2(typ, sid, flags, data=b''):
    return len(data).to_bytes(3, 'big') + bytes((typ, flags)) + word(sid) + data


def var(n):
    for i, size in enumerate((1, 2, 4, 8)):
        shift = 8*size - 2
        if n < 1 << shift:
            return (n | i << shift).to_bytes(size, 'big')
    raise ValueError('oversized integer')


def read(raw, pos=0):
    size = 1 << (raw[pos] >> 6)
    if pos + size > len(raw):
        raise IndexError()
    return num(raw[pos:pos+size]) & ((1 << (8*size-2))-1), pos+size


def h3(typ, data):
    return var(typ) + var(len(data)) + data


class StreamFault(ValueError):
    def __init__(self, code):
        self.code = code
        super().__init__(code)


class Leg:
    def __init__(self, owner, v, down):
        self.owner, self.v, self.down = owner, v, down
        self.out = []
        self.buf = {}
        self.active = {}
        self.closed = set()
        self.decoder = Decoder()
        self.preface = down
        self.settings = self.acked = False
        self.cont = None
        self.last = 0
        self.limit = 1 << 62
        self.conn = self.initial = 65535
        # Keep send windows until BOTH halves close, including idle senders.
        self.windows = {}
        self.sent_end = set()
        self.rx_conn = 65535
        self.rx_windows = {}
        self.consumed = {}
        self.pending = {}
        self.resize = None
        self.capacity = 4096
        self.uni = {}
        self.goaway = 1 << 62
        self.eof = False
        self.await_fin = False
        self.serial = 0
        self.reader = 0
        self.close_after = None

    def emit(self, data, sid=None, end='open'):
        self.out.append((sid, bytes(data), end))

    def start(self):
        if self.v == 2:
            self.emit(h2(4, 0, 0) if self.down else MAGIC + h2(4, 0, 0, b'\0\2' + word(0)))
        if self.v == 3:
            self.emit(b'\0' + h3(4, b''), 3 if self.down else 2)

    def open_stream(self, sid):
        self.windows[sid] = self.initial
        self.rx_windows[sid] = 65535

    def end_stream(self, sid, local):
        if local:
            self.sent_end.add(sid)
        else:
            self.closed.add(sid)
            self.rx_windows.pop(sid, None)
        if sid in self.closed and sid in self.sent_end:
            self.windows.pop(sid, None)
            self.sent_end.remove(sid)

    def send(self, sid, msg, src, early=False, rest=False):
        # The second call for a split request carries only the verified body.
        head = None if rest else msg.forward(src, self.v, early)
        body = b'' if early else bytes(msg.body)
        done = not (early or msg.info)
        tail = msg.outgoing_trailers if done else ()
        if self.v == 1:
            if (rest and msg.size is None) or (done and msg.send_chunked):
                body = ((b'%x\r\n' % len(body) + body + b'\r\n') if body else b'') + b'0\r\n'
                body += b''.join(k+b': '+v+b'\r\n' for k, v in tail) + b'\r\n'
            if head or body:
                close = self.down and self.close_after == sid and done
                if close:
                    head = head[:-2] + b'connection: close\r\n\r\n'
                self.emit((head or b'') + body, end='fin' if close else 'open')
            return
        if self.v == 3:
            data = h3(1, pack(3, head)) if head else b''
            if body:
                data += h3(0, body)
            if tail:
                data += h3(1, pack(3, tail))
            self.emit(data, sid, 'fin' if done else 'open')
            return
        if sid not in self.windows:
            self.open_stream(sid)
        if head:
            self.send_headers(sid, head, done and not body and not tail)
        if body or (rest and not tail):
            self.pending[sid] = memoryview(body), tail
            self.flush()
        elif done:
            if tail:
                self.send_headers(sid, tail, True)
            self.end_stream(sid, True)

    def send_headers(self, sid, fields, final):
        raw = pack(2, fields)
        if self.resize is not None:
            raw = integer(self.resize, 5, 32) + raw
            self.resize = None
        for i in range(0, len(raw), 16384):
            flags = (4 if i+16384 >= len(raw) else 0) | int(not i and final)
            self.emit(h2(9 if i else 1, sid, flags, raw[i:i+16384]))

    def flush(self):
        for sid in list(self.pending):
            while sid in self.pending:
                body, tail = self.pending[sid]
                n = min(16384, self.conn, self.windows[sid], len(body))
                if n <= 0 and body:
                    break
                n = max(n, 0)
                self.conn -= n
                self.windows[sid] -= n
                self.emit(h2(0, sid, int(n == len(body) and not tail), bytes(body[:n])))
                if n == len(body):
                    del self.pending[sid]
                    if tail:
                        self.send_headers(sid, tail, True)
                    self.end_stream(sid, True)
                else:
                    self.pending[sid] = body[n:], tail

    def configure(self, data):
        for pos in range(0, len(data), 6):
            k, n = num(data[pos:pos+2]), num(data[pos+2:pos+6])
            if k == 1 and n < self.capacity:
                self.capacity = self.resize = n
            if k == 2:
                require(n <= int(self.down), 'connection PROTOCOL_ERROR')
            if k == 3:
                self.limit = n
            if k == 4:
                require(n <= MAX, 'connection FLOW_CONTROL_ERROR')
                shifted = {sid: w + n - self.initial for sid, w in self.windows.items()}
                require(all(w <= MAX for w in shifted.values()), 'connection FLOW_CONTROL_ERROR')
                self.windows = shifted
                self.initial = n
            if k == 5:
                require(16384 <= n <= 16777215, 'connection PROTOCOL_ERROR')
        self.settings = True
        self.emit(h2(4, 0, 1))
        self.flush()
        self.owner.pump()

    def tcp(self, data, end):
        b = self.buf.setdefault(None, bytearray())
        b.extend(data)
        if self.preface:
            require(b.startswith(MAGIC) or MAGIC.startswith(b), 'connection PROTOCOL_ERROR')
            if len(b) < len(MAGIC):
                require(end == 'open', 'connection PROTOCOL_ERROR')
                return
            del b[:len(MAGIC)]
            self.preface = False
        while len(b) >= 9:
            n, typ, flags, sid = num(b[:3]), b[3], b[4], num(b[5:9]) & MAX
            require(n <= 16384, 'connection FRAME_SIZE_ERROR')
            if len(b) < n+9:
                break
            pl = bytes(b[9:9+n])
            del b[:9+n]
            try:
                self.frame2(typ, flags, sid, pl)
            except StreamFault as fault:
                self.emit(h2(3, sid, 0, word(fault.code)))
                self.owner.reset(self, sid)
        self.release_credit()
        if end == 'fin':
            require(not b and self.cont is None and self.settings, 'connection PROTOCOL_ERROR')
            self.owner.lost(self)

    def receive_data(self, sid, payload, charge, final):
        require(charge <= self.rx_conn, 'connection FLOW_CONTROL_ERROR')
        self.rx_conn -= charge
        if charge:
            self.consumed[sid] = self.consumed.get(sid, 0) + charge
        if sid in self.closed:
            if sid in self.windows:  # HalfRemote
                raise StreamFault(5)
            return  # Discard late DATA, keeping the connection debit.
        require(sid in self.rx_windows, 'connection PROTOCOL_ERROR')
        if charge > self.rx_windows[sid]:
            raise StreamFault(3)
        self.rx_windows[sid] -= charge
        self.owner.data(self, sid, payload)
        if final:
            self.owner.finish(self, sid)

    def release_credit(self):
        # The peer can use these grants only after receive() returns.
        total = sum(self.consumed.values())
        if total:
            self.emit(h2(8, 0, 0, word(total)))
            self.rx_conn += total
        for sid, n in self.consumed.items():
            if sid in self.rx_windows:
                self.emit(h2(8, sid, 0, word(n)))
                self.rx_windows[sid] += n
        self.consumed.clear()

    def frame2(self, t, f, s, p):
        protocol = 'connection PROTOCOL_ERROR'
        size = 'connection FRAME_SIZE_ERROR'
        require(self.settings or (t == 4 and not f & 1), protocol)
        require((self.cont is None and t != 9) or
                (self.cont is not None and t == 9 and s == self.cont[0]), protocol)
        if t in (4, 6, 7):
            require(s == 0, protocol)
        if t in (0, 1, 2, 3, 5, 9):
            require(s > 0, protocol)
        if t == 4:
            require(len(p) % 6 == 0 and (not f & 1 or not p), size)
            if f & 1:
                require(not self.acked, protocol)
                self.acked = True
            else:
                self.configure(p)
        elif t == 6:
            require(len(p) == 8, size)
            if not f & 1:
                self.emit(h2(6, 0, 1, p))
        elif t == 7:
            require(len(p) >= 8, size)
            last = num(p[:4]) & MAX
            require(last <= self.goaway, protocol)
            self.goaway = last
            self.owner.shutdown(self, last+1)
        elif t == 8:
            require(len(p) == 4, size)
            inc = num(p) & MAX
            if not s:
                require(inc, protocol)
                require(self.conn + inc <= MAX, 'connection FLOW_CONTROL_ERROR')
                self.conn += inc
            elif s in self.windows:
                if not inc:
                    raise StreamFault(1)
                if self.windows[s] + inc > MAX:
                    raise StreamFault(3)
                self.windows[s] += inc
            else:
                require(s in self.closed, protocol)
                return
            self.flush()
            self.owner.pump()
        elif t == 3:
            require(len(p) == 4, size)
            require(s in self.windows or s in self.closed, protocol)
            if s in self.windows:
                self.owner.reset(self, s)
        elif t == 2:
            require(len(p) == 5, f'stream {s} FRAME_SIZE_ERROR')
            require(num(p[:4]) & MAX != s, f'stream {s} PROTOCOL_ERROR')
        elif t == 5:
            raise ValueError(protocol)
        elif t in (0, 1, 9):
            require(s % 2 == 1, protocol)
            charge = len(p)
            if t != 9 and f & 8:
                require(p, size)
                require(p[0] < len(p), protocol)
                p = p[1:len(p)-p[0]]
            if t == 0:
                self.receive_data(s, p, charge, bool(f & 1))
                return
            if t == 1:
                if f & 32:
                    require(len(p) >= 5, size)
                    require(num(p[:4]) & MAX != s, f'stream {s} PROTOCOL_ERROR')
                    p = p[5:]
                self.cont = s, bool(f & 1), bytearray()
            self.cont[2].extend(p)
            if f & 4:
                _, final, raw = self.cont
                self.cont = None
                fields = self.decoder.decode(2, bytes(raw))
                if s in self.closed:
                    if s in self.windows:
                        raise StreamFault(5)
                    return
                self.owner.headers(self, s, fields, final)
                if final:
                    self.owner.finish(self, s)

    def quic(self, sid, data, end):
        create = 'connection H3_STREAM_CREATION_ERROR'
        frame = 'connection H3_FRAME_ERROR'
        require(sid >= 0 and (sid % 4 == 0 or sid % 4 == (2 if self.down else 3)), create)
        if end == 'reset' and self.down and sid in self.closed and sid % 4 == 0:
            self.owner.reset(self, sid)
            return
        require(sid not in self.closed, f'stream {sid} H3_FRAME_UNEXPECTED')
        b = self.buf.setdefault(sid, bytearray())
        b.extend(data)
        uni = sid % 4 != 0
        if uni:
            if sid not in self.uni:
                try:
                    kind, pos = read(b)
                except IndexError:
                    if end != 'open':
                        self.closed.add(sid)
                    return
                del b[:pos]
                require(kind != 1, create if self.down else 'connection H3_ID_ERROR')
                require(kind not in (0, 2, 3) or kind not in self.uni.values(), create)
                self.uni[sid] = kind
            kind = self.uni[sid]
            if kind not in (0, 2, 3):
                b.clear()
                if end != 'open':
                    self.closed.add(sid)
                return
            require(end == 'open', 'connection H3_CLOSED_CRITICAL_STREAM')
            if kind == 2:
                require(all(c == 32 for c in b), 'connection QPACK_ENCODER_STREAM_ERROR')
                b.clear()
                return
            if kind == 3:
                # A stream cancellation need not reference a dynamic entry.
                while b:
                    require(64 <= b[0] < 128, 'connection QPACK_DECODER_STREAM_ERROR')
                    pos = 1
                    if b[0] == 127:
                        while pos < len(b) and b[pos] >= 128:
                            pos += 1
                        require(pos <= 9, 'connection QPACK_DECODER_STREAM_ERROR')
                        if pos == len(b):
                            return
                        pos += 1
                    del b[:pos]
                return
        elif end == 'reset':
            self.owner.reset(self, sid)
            return
        while b:
            try:
                t, i = read(b)
                size, pos = read(b, i)
            except IndexError:
                break
            if len(b) - pos < size:
                break
            p = bytes(b[pos:pos+size])
            del b[:pos+size]
            if uni:
                self.control(t, p)
            elif t == 0:
                self.owner.data(self, sid, p)
            elif t == 1:
                self.owner.headers(self, sid, self.decoder.decode(3, p), not b and end == 'fin')
            elif t == 5 and not self.down:
                raise ValueError('connection H3_ID_ERROR')
            elif t in (2, 3, 4, 5, 6, 7, 8, 9, 13):
                raise ValueError('connection H3_FRAME_UNEXPECTED')
        if end == 'fin':
            require(not b, frame)
            self.owner.finish(self, sid)
            del self.buf[sid]

    def control(self, t, p):
        unexpected = 'connection H3_FRAME_UNEXPECTED'
        require(self.settings or t == 4, 'connection H3_MISSING_SETTINGS')
        try:
            if t == 4:
                require(not self.settings, unexpected)
                self.settings = True
                pos = 0
                seen = set()
                while pos < len(p):
                    k, pos = read(p, pos)
                    _, pos = read(p, pos)
                    require(k not in (2, 3, 4, 5) and k not in seen,
                            'connection H3_SETTINGS_ERROR')
                    seen.add(k)
            elif t in (3, 7, 13):
                n, pos = read(p)
                require(pos == len(p), 'connection H3_FRAME_ERROR')
                if t == 7:
                    require(n <= self.goaway and (self.down or n % 4 == 0),
                            'connection H3_ID_ERROR')
                    self.goaway = n
                    self.owner.shutdown(self, n)
                elif t == 3:
                    raise ValueError('connection H3_ID_ERROR')
                else:
                    require(self.down, unexpected)
                    require(n >= getattr(self, 'max_push', -1), 'connection H3_ID_ERROR')
                    self.max_push = n
            elif t in (0, 1, 2, 5, 6, 8, 9):
                raise ValueError(unexpected)
        except IndexError:
            raise ValueError('connection H3_FRAME_ERROR') from None
