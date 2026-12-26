"""Persistent range service with one protocol-specific lifecycle per connection."""
from client_ranges import RangeClient
from client_drain import DrainClient
from client_cancel import CancelClient
from client_trail import TrailReply
from client import CRLF, TE, Cursor, check, chunk_size, items, length, lines, valid, values


def _unfold(raw):
    logical = []
    for line in raw:
        if line.startswith((b' ', b'\t')):
            check(logical)
            logical[-1] = logical[-1].rstrip(b' \t') + b' ' + line.lstrip(b' \t')
        else:
            logical.append(line)
    return lines(logical)


def _chunks(buf, p):
    body = bytearray()
    while True:
        e = buf.find(CRLF, p)
        if e < 0:
            return
        size = chunk_size(buf[p:e])
        p = e + 2
        if not size:
            e = buf.find(CRLF * 2, p-2)
            if e < 0:
                return
            raw = bytes(buf[p:e]).split(CRLF) if e > p else []
            return bytes(body), e + 4, _unfold(raw)
        if p + size + 2 > len(buf):
            return
        check(buf[p+size:p+size+2] == CRLF)
        body.extend(buf[p:p+size])
        p += size + 2


def _cookies(fields):
    cookies = values(fields, b'cookie')
    if len(cookies) < 2 or any(n.lower() == b'cookie' and
                               (n != b'cookie' or not valid(n, v)) for n, v in fields):
        return fields
    result = []
    for name, value in fields:
        if name == b'cookie':
            if not cookies:
                continue
            value = b'; '.join(cookies)
            cookies = []
        result.append((name, value))
    return result


class _ServiceReply(TrailReply):
    def headers(self, fields, replies, fin=False):
        initial = self.status is None
        super().headers(_cookies(fields), replies, fin)
        if initial and self.status is not None:
            self.on_status(self.number, self.status)


class ServiceClient(RangeClient):
    def __new__(cls, version):
        if cls is ServiceClient:
            cls = {2: _HTTP2, 3: _HTTP3}.get(version, cls)
        return super().__new__(cls)

    def _forget(self, index):
        # Abandoning a body never undoes a status-triggered invalidation.
        self._pending.pop(index, None)
        self._file_gets.discard(index)

    def _status(self, index, status):
        if index in self._pending and 200 <= status < 400:
            method, _ = self._pending[index]
            if method not in (b'GET', b'HEAD', b'OPTIONS', b'TRACE'):
                self._discard()

    def reply(self, i, method, sid):
        r = _ServiceReply(i, method, self.v, sid)
        r.record = self.record
        r.on_status = self._status
        return r

    _close_index = None
    _fin_sent = False

    def request(self, method, target, fields, body, steps=()):
        out = super().request(method, target, fields, body, steps)
        if self.v == 1 and self.closed:
            self._close_index = self.count - 1
        return out

    def receive(self, event):
        if self.v == 1 and self._fin_sent:
            return [], []
        events, replies = super().receive(event)
        if self.v == 1 and self._fin_sent and event[2] != 'reset':
            events.append((None, b'', 'fin'))
        return events, replies

    def read1(self, end, replies):
        try:
            self._messages(end, replies)
        except ValueError:
            # Invalid response framing makes further association impossible.
            self._fin_sent = True
        if end != 'open' or self._fin_sent:
            self.closed = self._fin_sent = True
            self.buf.clear()
            for i in self.active:
                self._forget(i)
            self.active.clear()

    def _messages(self, end, replies):
        b = self.buf
        while b and self.active:
            i = next(iter(self.active))
            e = b.find(CRLF * 2)
            if e < 0:
                return
            first, *raw = bytes(b[:e]).split(CRLF)
            version, code, reason = first.split(b' ', 2)
            check(version.startswith(b'HTTP/1.') and len(version) == 8 and version[-1:].isdigit()
                  and len(code) == 3 and code.isdigit()
                  and all(x == 9 or x >= 32 and x != 127 for x in reason))
            status = int(code)
            check(100 <= status < 600 and status != 101)
            fields = _unfold(raw)
            self._status(i, status)
            conn = items(fields, b'connection')
            if b'close' in conn or version == b'HTTP/1.0' and b'keep-alive' not in conn:
                self.closed = True
                self._close_index = i
            p = e + 4
            body, trailers = b'', []
            size = length(fields, 'invalid length', None)
            if status >= 200 and status not in (204, 304) and self.active[i] != b'HEAD':
                te = items(fields, TE)
                if te:
                    check(version != b'HTTP/1.0' and size is None and
                          [x for x in te if x] == [b'chunked'])
                    result = _chunks(b, p)
                    if result is None:
                        return
                    body, p, trailers = result
                elif size is None:
                    self.closed = True
                    if end != 'fin':
                        return
                    body, p = bytes(b[p:]), len(b)
                else:
                    if len(b) < p + size:
                        return
                    body, p = bytes(b[p:p+size]), p + size
            del b[:p]
            replies.append((i, status, fields, body))
            if status >= 200:
                del self.active[i]
                self.record(fields, trailers)
            # K_interim closes on a peer close, even before a final. Our
            # own request's close instead waits for that request's final.
            if b'close' in conn or (status >= 200 and i == self._close_index):
                self._fin_sent = True
                return
        if b:
            self._fin_sent = True


# Cooperative super() inserts the lifecycle immediately before the wire Client.
# Thus only delivered finals reach the application observers in RangeClient.
class _HTTP2(ServiceClient, DrainClient):
    def read2(self, t, f, s, data, out, replies):
        super().read2(t, f, s, data, out, replies)
        if t == 3:
            self._forget((s - 1) // 2)
        elif t == 7:
            for index in self._file_gets.union(self._pending):
                if 2 * index + 1 > self.cut:
                    self._forget(index)


class _HTTP3(ServiceClient, CancelClient):
    def _abandon(self, sid):
        super()._abandon(sid)
        self._forget(sid // 4)

    def control3(self, typ, data):
        super().control3(typ, data)
        if typ == 7:
            for sid in list(self.active):
                if sid >= self.cut:
                    self._abandon(sid)

    def read3(self, s, data, end, replies):
        # The base parser consumes the failing frame. Retain its prefix so
        # we can distinguish integer resource limits from damaged encoding.
        saved = bytes(self.streams.get(s, b'')) if s % 4 == 0 else b''
        try:
            super().read3(s, data, end, replies)
        except ValueError as error:
            if error.args[0] == 'QPACK_DECODER_STREAM_ERROR' and self.types.get(s) == 2:
                raise ValueError('QPACK_ENCODER_STREAM_ERROR', 'connection', None) from None
            if error.args[0] == 'QPACK_DECOMPRESSION_FAILED' and _oversized(saved + data):
                self._abandon(s)
                raise ValueError('QPACK_DECOMPRESSION_FAILED', 'stream', s) from None
            raise


class _Limit(Exception):
    pass


class _Probe(Cursor):
    def num(self, bits):
        try:
            return super().num(bits)
        except ValueError:
            raise _Limit from None


def _oversized(data):
    """Replay the static-only grammar solely on a decompression failure."""
    from client import QP
    frames = Cursor(data)
    try:
        while frames.more():
            typ = frames.var()
            payload = frames.take(frames.var())
            if typ != 1:
                continue
            c = _Probe(payload)
            if c.num(8) or c.peek() & 128:
                return False
            c.num(7)
            while c.more():
                b = c.peek()
                if b >= 192:
                    QP[c.num(6)]
                elif 64 <= b < 128 and b & 16:
                    QP[c.num(4)]
                    c.string()
                elif 32 <= b < 64:
                    c.string(3)
                    c.string()
                else:
                    return False
    except _Limit:
        return True
    except (ValueError, IndexError):
        pass
    return False
