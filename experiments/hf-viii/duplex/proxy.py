"""One HTTP/1.1 client and one origin. No sockets, timers or implicit retries."""

CRLF = b'\r\n'
WS = b' \t'
HEX = b'0123456789abcdefABCDEF'
ALNUM = b'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789'
TOKEN = ALNUM + b"!#$%&'*+-.^_`|~"
PATH = ALNUM + b"-._~!$&'()*+,;=:@/?"
HOP = set(b'connection keep-alive proxy-connection te transfer-encoding upgrade '
          b'content-length trailer proxy-authorization proxy-authenticate '
          b'proxy-authentication-info'.split())
CL = b'content-length'
TE = b'transfer-encoding'
LIMIT = 65536
REASONS = {400: b'Bad Request', 417: b'Expectation Failed', 501: b'Not Implemented',
           502: b'Bad Gateway', 505: b'HTTP Version Not Supported'}


class Bad(Exception):
    def __init__(self, why, code=400):
        super().__init__(why)
        self.code = code


def check(ok, why, code=400):
    if not ok:
        raise Bad(why, code)


def token(s):
    return s and not s.strip(TOKEN)


def printable(s):
    return all(c == 9 or c >= 32 and c != 127 for c in s)


def field(line, response=False):
    key, sep, val = line.partition(b':')
    if response:
        key = key.rstrip(WS)
    check(sep and token(key) and printable(val), 'invalid field line')
    return key, val.strip(WS)


def values(fs, name):
    return [v for k, v in fs if k.lower() == name]


def elements(fs, name):
    return [v.strip(WS).lower() for x in values(fs, name)
            for v in x.split(b',') if v.strip(WS)]


def line(buf):
    i = buf.find(b'\n')
    if i < 0:
        check(len(buf) <= LIMIT and b'\r' not in buf[:-1], 'invalid or oversized line')
        return None
    check(0 < i <= LIMIT and buf[i-1] == 13 and b'\r' not in buf[:i-1], 'invalid line ending')
    s = bytes(buf[:i-1])
    del buf[:i+1]
    return s


class Header:
    def __init__(self):
        self.start = None
        self.fields = []
        self.size = 0

    def read(self, buf, request):
        while True:
            s = line(buf)
            if s is None:
                return False
            self.size += len(s) + 2
            check(self.size <= LIMIT, 'oversized header')
            if self.start is None:
                if request and not s and self.size == 2:
                    continue
                check(s and printable(s), 'invalid start line')
                self.start = s
                self.version = s.split(b' ')[-1 if request else 0]
                v = self.version
                check(len(v) == 8 and v.startswith(b'HTTP/') and v[5:6].isdigit()
                      and v[6] == 46 and v[7:].isdigit(), 'bad HTTP version')
                check(v[5] == 49, 'unsupported HTTP major', 505)
                self.old = v[-1] == 48
            elif not s:
                # HFH1Receive.old_transfer applies even to bodiless responses.
                check(not self.old or not values(self.fields, TE), 'HTTP/1.0 transfer coding')
                self.opts = set(elements(self.fields, b'connection'))
                check(all(map(token, self.opts)), 'invalid connection option')
                return True
            else:
                key, val = field(s, not request)
                if request and key.lower() == b'host':
                    check(not values(self.fields, b'host'), 'multiple Host fields')
                    if val:
                        authority(val)
                self.fields.append((key, val))

    def forward(self, start, extra, close=False):
        removed = HOP | self.opts
        fields = [(k, v) for k, v in self.fields if k.lower() not in removed]
        fields.append((b'Via', self.version[5:] + b' p'))
        fields.extend(extra)
        if close:
            fields.append((b'Connection', b'close'))
        return start + CRLF + b''.join(k + b': ' + v + CRLF for k, v in fields) + CRLF


def authority(host):
    name, _, port = host.partition(b':')
    check(name and not name.strip(ALNUM + b'.-') and (not port or port.isdigit()), 'bad authority')
    return name.lower(), (port or b'80').lstrip(b'0')


def route(target, h):
    hosts = values(h.fields, b'host')
    check(len(hosts) == 1 or (h.old and not hosts), 'need one Host')
    host = hosts[0] if hosts else b''
    if target[:7].lower() == b'http://':
        rest = target[7:]
        split = next((i for i, c in enumerate(rest) if c in b'/?'), len(rest))
        host, target = rest[:split], rest[split:]
        if not target.startswith(b'/'):
            target = b'/' + target
    else:
        check(target.startswith(b'/') and b'host' not in h.opts, 'no origin route')
    for i, c in enumerate(target):
        if c == 37:
            check(i+2 < len(target) and not target[i+1:i+3].strip(HEX), 'bad percent escape')
        else:
            check(c in PATH, 'bad path or query')
    h.opts.add(b'host')
    return target, host, authority(host)


def length(fs):
    pieces = elements(fs, CL)
    check(pieces and all(x.isdigit() for x in pieces), 'bad Content-Length')
    canon = {x.lstrip(b'0') or b'0' for x in pieces}
    check(len(canon) == 1, 'conflicting Content-Length')
    digits = canon.pop()
    check(len(digits) <= 20, 'oversized Content-Length')
    return int(digits)


def framing(fs, request):
    if values(fs, TE):
        entries = elements(fs, TE)
        check(not values(fs, CL), 'mixed framing')
        check(entries and entries[-1] == b'chunked', 'missing final chunked')
        check(entries.count(b'chunked') == 1, 'repeated chunked')
        check(len(entries) == 1, 'unsupported transfer coding', 501)
        return 'size', 0
    if values(fs, CL):
        return 'fixed', length(fs)
    return ('fixed' if request else 'eof'), 0


def digits(n):
    return str(n).encode('ascii')


def chunk_size(s):
    tail = s.lstrip(HEX)
    number = s[:len(s)-len(tail)]
    check(number and len(number.lstrip(b'0')) <= 16 and printable(tail), 'bad chunk size')
    while tail:
        tail = tail.lstrip(WS)
        check(tail.startswith(b';'), 'bad chunk extension')
        tail = tail[1:].lstrip(WS)
        check(tail and tail[0] in TOKEN, 'missing extension name')
        tail = tail.lstrip(TOKEN)
        if not tail.lstrip(WS).startswith(b'='):
            continue
        tail = tail.lstrip(WS)[1:].lstrip(WS)
        if tail.startswith(b'"'):
            i = 1
            while i < len(tail) and tail[i] != 34:
                i += 2 if tail[i] == 92 else 1
            check(i < len(tail), 'unterminated quoted extension')
            tail = tail[i+1:]
        else:
            check(tail and tail[0] in TOKEN, 'bad extension value')
            tail = tail.lstrip(TOKEN)
    return int(number, 16)


class Body:
    """Relay request framing, decode response framing, leave any suffix intact."""
    def __init__(self, kind, n, response=False):
        self.response = response
        self.kind, self.left = kind, n
        self.trailer_size = 0

    def read(self, buf, fin, emit):
        while True:
            if self.kind == 'eof':
                if buf:
                    emit(bytes(buf))
                    buf.clear()
                return fin
            if self.kind in ('fixed', 'chunk'):
                if self.left:
                    if not buf:
                        return False
                    n = min(len(buf), self.left)
                    emit(bytes(buf[:n]))
                    del buf[:n]
                    self.left -= n
                    if self.left:
                        return False
                if self.kind == 'fixed':
                    return True
                self.kind = 'delimiter'
            if self.kind == 'delimiter':
                check(buf[:2] == CRLF[:len(buf[:2])], 'bad chunk delimiter')
                if len(buf) < 2:
                    return False
                del buf[:2]
                if not self.response:
                    emit(CRLF)
                self.kind = 'size'
                continue
            s = line(buf)
            if s is None:
                return False
            if self.kind == 'size':
                self.left = chunk_size(s)
                self.kind = 'chunk' if self.left else 'trailers'
                if self.left and not self.response:
                    emit(b'%x\r\n' % self.left)
            elif not s:
                return True
            else:
                self.trailer_size += len(s)+2
                check(self.trailer_size <= LIMIT, 'oversized trailers')
                field(s, self.response)


class Proxy:
    def __init__(self):
        self.client, self.server = bytearray(), bytearray()
        self.req, self.res = Header(), Header()
        self.wait = []  # (method, close, old), one entry per head actually sent
        self.origin = None
        self.upload = self.download = self.failed = None
        self.fin = self.stop_reading = self.closed = False
        self.replies = []

    def _close(self):
        if not self.closed:
            self.replies.extend([('close_up',), ('close_down',)])
            self.closed = True

    def _error(self, code, head=False):
        reason = REASONS[code]
        data = (b'HTTP/1.1 ' + digits(code) + b' ' + reason + CRLF +
                b'Connection: close\r\nContent-Length: ' + digits(len(reason)) + CRLF*2)
        self.replies.append(('down', data if head else data+reason))
        self._close()

    def _request(self):
        h = self.req
        parts = h.start.split(b' ')
        check(len(parts) == 3 and token(parts[0]), 'bad request line')
        method, target, _ = parts
        target, host, key = route(target, h)
        check(self.origin in (None, key), 'origin changed')
        kind, n = framing(h.fields, True)
        check(method in (b'GET', b'HEAD', b'POST'), 'unsupported method', 501)
        expect = elements(h.fields, b'expect')
        check(all(x == b'100-continue' for x in expect), 'unsupported expectation', 417)
        check(not expect or b'expect' not in h.opts, 'connection-specific expectation')
        self.origin = key
        self.upload = Body(kind, n)
        self.chunked = kind == 'size'
        extra = [(b'Host', host)]
        if self.chunked:
            extra.extend([(b'Transfer-Encoding', b'chunked'), (b'Connection', b'Transfer-Encoding')])
        elif values(h.fields, CL) or method == b'POST':
            extra.append((b'Content-Length', digits(n)))
        wire = h.forward(method+b' '+target+b' HTTP/1.1', extra)
        self.replies.append(('up', wire))
        self.wait.append((method, h.old or b'close' in h.opts, h.old))

    def _send_body(self, part):
        self.replies.append(('up', part))

    def _pump(self):
        if self.closed:
            return
        try:
            while not self.stop_reading and not self.failed:
                if not self.upload:
                    if self.wait and (self.wait[-1][1] or self.wait[-1][0] == b'POST'):
                        break
                    if not self.req.read(self.client, True):
                        check(not self.fin or not self.client and self.req.start is None,
                              'unfinished request head')
                        break
                    self._request()
                if not self.upload.read(self.client, self.fin, self._send_body):
                    check(not self.fin, 'unfinished request body')
                    break
                if self.chunked:
                    self.replies.append(('up', b'0\r\n\r\n'))
                self.upload = None
                self.req = Header()
        except Bad as e:
            self.replies.append(('error', str(e)))
            if self.upload:
                self.wait.pop()
                self.upload = None
            self.failed = (e.code, (self.req.start or b'').startswith(b'HEAD '))
        if not self.wait:
            if self.failed:
                self._error(*self.failed)
            elif self.fin:
                self._close()

    def down(self, data: bytes, end='open') -> list[tuple]:
        self.replies = []
        if self.closed or self.fin:
            return []
        if end == 'lost':
            self.replies.append(('error', 'client lost'))
            self._close()
        else:
            self.fin = end == 'fin'
            if not self.stop_reading and not self.failed and not (
                    self.wait and self.wait[-1][1] and not self.upload):
                self.client.extend(data)
            self._pump()
        return self.replies

    def _response(self):
        h = self.res
        parts = h.start.split(b' ', 2)
        check(len(parts) == 3 and len(parts[1]) == 3
              and parts[1].isdigit(), 'bad status line')
        st = int(parts[1])
        check(100 <= st < 600 and st != 101, 'unsupported status')
        # Do not send status codes whose mandatory fields we cannot supply.
        check(st not in (407, 426), 'unsupported hop-specific response')
        required = {303: b'location', 401: b'www-authenticate', 405: b'allow'}.get(st)
        if required:
            check(required not in h.opts and values(h.fields, required),
                  'required response field missing or stripped')
            if st == 401:
                check(elements(h.fields, required), 'empty challenge')
        self.status = st
        self.start = b'HTTP/1.1 ' + parts[1] + b' ' + parts[2].strip(WS)
        method, last, _ = self.wait[0]
        self.bare = method == b'HEAD' or st < 200 or st in (204, 304)
        self.extra = []
        if self.bare:
            kind, n = 'fixed', 0
            if st >= 200 and st != 204 and not values(h.fields, TE):
                cls = values(h.fields, CL)
                if len(cls) == 1 and cls[0].isdigit() and CL not in h.opts:
                    self.extra.append((b'Content-Length', cls[0]))
        else:
            kind, n = framing(h.fields, False)
        self.download = Body(kind, n, True)
        self.payload = bytearray()
        self.stop_reading = h.old or b'close' in h.opts or kind == 'eof' or (
            st >= 200 and (last or len(self.wait) == 1 and self.upload is not None))

    def _finish(self, ended):
        if not self.bare:
            check(self.status != 205 or not self.payload, 'content on 205')
            self.extra.append((b'Content-Length', digits(len(self.payload))))
        if self.status >= 200:
            self.wait.pop(0)
            if self.fin and not self.wait and not self.client and not self.failed and self.req.start is None:
                self.stop_reading = True
        if ended:
            self.stop_reading = True
        wire = self.res.forward(self.start, self.extra, self.stop_reading)
        if self.status >= 200 or not self.wait[0][2]:
            self.replies.append(('down', wire + self.payload))
        self.res, self.download = Header(), None
        self.payload = None
        if self.stop_reading:
            if self.wait:
                self.replies.append(('error', 'pending exchange on shutdown'))
            self._close()

    def up(self, data: bytes, end='open') -> list[tuple]:
        self.replies = []
        if self.closed:
            return []
        self.server.extend(data)
        try:
            # Consume only against the owners present before this call.
            while self.server and not self.closed:
                check(self.wait, 'unsolicited server data')
                if not self.download:
                    if not self.res.read(self.server, False):
                        break
                    self._response()
                if not self.download.read(self.server, end == 'fin', self.payload.extend):
                    break
                self._finish(end != 'open' and not self.server)
            if not self.closed and end != 'open':
                if self.download and self.download.kind == 'eof' and end == 'fin':
                    self._finish(True)
                elif self.wait:
                    raise Bad('server lost' if end == 'lost' else 'unfinished response')
                else:
                    self._close()
            if not self.closed:
                self._pump()
        except Bad as e:
            self.replies.append(('error', str(e)))
            if self.wait:
                self._error(502, self.wait[0][0] == b'HEAD')
            else:
                self._close()
        return self.replies
