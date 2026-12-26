"""Serial Trace-Step client. Shared wire primitives belong to the client role."""
from client import (Client, Reply, DEFAULT_WIN, CRLF, TE, CL, check, chunk_size, frame, h3,
                    items, length, lines, qencode, tcp, token, values)


TRACE = b'trace-step'


def received(head, trailers):
    if TRACE in items(head, b'connection'):
        return ()
    parts = (item.strip(b' \t') for line in values(trailers, TRACE)
             for item in line.split(b','))
    return tuple(item for item in parts if token(item))


class TrailReply(Reply):
    section = ()

    def headers(self, fields, replies, fin=False):
        super().headers(fields, replies, fin)
        if self.trailers:
            self.require(self.status not in (204, 304))
            self.section = fields

    def finish(self, replies):
        super().finish(replies)
        self.record(self.fields, self.section)


def chunked(buf, p):
    """Use the ordinary chunk parser and keep the separate final section."""
    body = bytearray()
    while True:
        e = buf.find(CRLF, p)
        if e < 0:
            return
        n = chunk_size(buf[p:e])
        p = e + 2
        if not n:
            trailers = []
            while True:
                e = buf.find(CRLF, p)
                if e < 0:
                    return
                if e == p:
                    return bytes(body), p+2, trailers
                trailers.extend(lines([bytes(buf[p:e])]))
                p = e + 2
        if p + n + 2 > len(buf):
            return
        check(buf[p+n:p+n+2] == CRLF, 'bad chunk ending')
        body.extend(buf[p:p+n])
        p += n + 2


class TrailClient(Client):
    def __init__(self, version):
        super().__init__(version)
        self.observed = []
        self.sections = []
        self.pending = {}

    def record(self, fields, section):
        self.sections.append(list(section))
        self.observed.append(received(fields, section))

    def request(self, method, target, fields, body, steps=()):
        fields = list(fields)
        trace = method == b'POST' and target == b'/trace'
        trailers = []
        if trace:
            check(all(isinstance(x, bytes) and token(x) for x in steps), 'invalid Trace-Step')
            if b'trailers' not in items(fields, b'te'):
                fields.append((b'te', b'trailers'))
            if TRACE not in items(fields, b'connection'):
                trailers = [(TRACE, x) for x in steps]
            if trailers and TRACE not in items(fields, b'trailer'):
                fields.append((b'trailer', TRACE))
        i = self.count
        if self.v == 2 and trailers:
            self.pending[i] = trailers
        try:
            out = super().request(method, target, fields, body)
        except ValueError:
            self.pending.pop(i, None)
            raise
        if self.v == 1 and trailers:
            head = out[-1][1].split(CRLF + CRLF, 1)[0].split(CRLF)
            head = [line for line in head if line.partition(b':')[0].lower() != CL]
            head.append(TE + b': chunked')
            data = (b'%x\r\n' % len(body) + body + CRLF) if body else b''
            tail = b''.join(k + b': ' + v + CRLF for k, v in trailers)
            return tcp(CRLF.join(head) + CRLF*2 + data + b'0\r\n' + tail + CRLF)
        if self.v == 3:
            sid, data, end = out[-1]
            self.active[sid] = self.reply(i, method, sid)
            if trailers:
                out[-1] = (sid, data + h3(1, qencode(trailers)), end)
        return out

    def reply(self, i, method, sid):
        r = TrailReply(i, method, self.v, sid)
        r.record = self.record
        return r

    def section(self, sid, fields, fin):
        block = self.pack.encode(fields)
        for p in range(0, len(block), 16384):
            flags = (4 if p+16384 >= len(block) else 0) | int(not p and fin)
            yield frame(9 if p else 1, flags, sid, block[p:p+16384])

    def flush(self):
        out = bytearray()
        while self.waiting and len(self.active) < self.concurrent and self.cut is None:
            i, method, fields, body = self.waiting.pop(0)
            s = 2*i+1
            r = self.active[s] = self.reply(i, method, s)
            r.window = self.initial
            r.receive_window = DEFAULT_WIN
            r.remaining = memoryview(body)
            r.tail = self.pending.pop(i, [])
            out.extend(b''.join(self.section(s, fields, not body and not r.tail)))
        for s, r in self.active.items():
            while r.remaining and min(r.window, self.window) > 0:
                n = min(r.window, self.window, 16384, len(r.remaining))
                fin = n == len(r.remaining) and not r.tail
                out.extend(frame(0, int(fin), s, bytes(r.remaining[:n])))
                r.remaining = r.remaining[n:]
                r.window -= n
                self.window -= n
            if not r.remaining and r.tail:
                out.extend(b''.join(self.section(s, r.tail, True)))
                r.tail = []
        return out

    def read1(self, end, replies):
        b = self.buf
        while b and self.active:
            i = next(iter(self.active))
            e = b.find(b'\r\n\r\n')
            if e == -1:
                return
            raw = bytes(b[:e]).split(CRLF)
            line = raw[0].split(b' ', 2)
            check(len(line) == 3 and line[0].startswith(b'HTTP/1.') and len(line[0]) == 8
                  and line[0][-1:].isdigit() and len(line[1]) == 3 and line[1].isdigit()
                  and all(x == 9 or x >= 32 and x != 127 for x in line[2]), 'bad status line')
            status = int(line[1])
            check(100 <= status < 600 and status != 101, 'bad status')
            fields = lines(raw[1:])
            p = e+4
            body = b''
            trailers = []
            if status >= 200 and status not in (204, 304) and self.active[i] != b'HEAD':
                te = items(fields, TE)
                n = length(fields, 'bad content length', None)
                if te:
                    check(line[0] != b'HTTP/1.0' and n is None and [x for x in te if x] == [b'chunked'], 'bad transfer coding')
                    result = chunked(b, p)
                    if result is None:
                        return
                    body, p, trailers = result
                elif n is None:
                    if end != 'fin':
                        return
                    body, p = bytes(b[p:]), len(b)
                else:
                    if len(b) < p+n:
                        return
                    body, p = bytes(b[p:p+n]), p+n
            del b[:p]
            replies.append((i, status, fields, body))
            if status >= 200:
                del self.active[i]
                self.record(fields, trailers)
                conn = items(fields, b'connection')
                if b'close' in conn or line[0] == b'HTTP/1.0' and b'keep-alive' not in conn:
                    self.closed = True
                    b.clear()
                    return
        if b:
            self.closed = True
            b.clear()
