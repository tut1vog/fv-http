"""Single-connection in-memory HTTP origin. No transport or HTTP dependencies."""

TOKEN = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ!#$%&'*+-.^_`|~"
HEX = b'0123456789abcdefABCDEF'
REG = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ-._~!$&'()*+,;="
OWS = b' \t'
REASONS = {
    200: b'OK', 304: b'Not Modified', 400: b'Bad Request', 403: b'Forbidden',
    412: b'Precondition Failed',
    417: b'Expectation Failed', 501: b'Not Implemented',
    505: b'HTTP Version Not Supported',
}


class Refusal(Exception):
    def __init__(self, reason, status=400):
        self.reason = reason
        self.status = status


def check(ok, reason, status=400):
    if not ok:
        raise Refusal(reason, status)


def uri_chars(value, allowed):
    i = 0
    while i < len(value):
        if value[i] == 37:
            check(i + 2 < len(value) and value[i + 1] in HEX and value[i + 2] in HEX,
                  'bad percent encoding')
            i += 3
        else:
            check(value[i] in allowed, 'bad URI character')
            i += 1


def domain(authority):
    host, _, port = authority.partition(b':')
    uri_chars(host, REG)
    check(not port or port.isdigit(), 'bad port')
    return host


def route(method, target):
    if method == b'CONNECT':
        host = domain(target)
        port = target.partition(b':')[2].lstrip(b'0')
        check(host and port and len(port) <= 5 and int(port) <= 65535, 'bad CONNECT')
        return target, b''
    if method == b'OPTIONS' and target == b'*':
        return None, target
    authority = None
    if target[:7].lower() == b'http://':
        text = target[7:]
        stop = next((i for i, ch in enumerate(text) if ch in b'/?'), len(text))
        authority, target = text[:stop], text[stop:]
        check(domain(authority), 'empty authority')
        if not target.startswith(b'/'):
            target = b'/' + target
    check(target.startswith(b'/'), 'expected path or absolute http URI')
    uri_chars(target, REG + b':@/?')
    return authority, target


def elements(lines):
    return [p.strip(OWS).lower() for line in lines for p in line.split(b',') if p.strip(OWS)]


def framing(fields, minor):
    if b'transfer-encoding' in fields:
        check(minor and b'content-length' not in fields, 'conflicting framing')
        codings = elements(fields[b'transfer-encoding'])
        check(codings and codings[-1] == b'chunked', 'invalid final coding')
        check(b'chunked' not in codings[:-1], 'repeated chunked')
        check(len(codings) == 1, 'unsupported coding', 501)
        return None
    values = fields.get(b'content-length', [b'0'])
    check(len(values) == 1 and values[0].isdigit(), 'invalid or repeated length')
    n = 0
    for b in values[0]:
        n = 10 * n + b - 48
    return n


def wildcard(lines):
    # Conditional.etag_list accepts trailing empty members after '*'.
    value = b','.join(lines).lstrip(OWS)
    return value.startswith(b'*') and not value[1:].strip(OWS + b',')


def precondition(method, fields):
    # HFConditional.Prec specialized to an existing untagged representation
    # with no modification time. Neither date predicate can apply.
    if b'if-match' in fields and not wildcard(fields[b'if-match']):
        return 412
    if wildcard(fields.get(b'if-none-match', [])):
        return 304 if method in (b'GET', b'HEAD') else 412
    return 200


def response(status, close, representation=b'', head=False):
    wire = b'HTTP/1.1 %d %s\r\n' % (status, REASONS[status])
    if status != 304:
        wire += b'Content-Length: %d\r\n' % len(representation)
    if close:
        wire += b'Connection: close\r\n'
    return ('send', wire + b'\r\n' + (b'' if head else representation))


# Each yield consumes exactly one octet, including at chunk and line boundaries.
def lf():
    check((yield) == 10, 'expected LF')


def field_section(trailer=False):
    fields = {}
    while True:
        c = yield
        if c == 13:
            yield from lf()
            return fields
        key = bytearray()
        while c in TOKEN:
            key.append(c)
            c = yield
        check(key and c == 58, 'invalid field name or colon')
        value = bytearray()
        c = yield
        while c != 13:
            check(c == 9 or c >= 32 and c != 127, 'invalid field value')
            value.append(c)
            c = yield
        yield from lf()
        if not trailer:
            name = bytes(key).lower()
            v = bytes(value).strip(OWS)
            if name == b'host':
                check(name not in fields, 'multiple Host fields')
                domain(v)
            fields.setdefault(name, []).append(v)


def chunk_size():
    c = yield
    check(c in HEX, 'expected chunk size')
    size = 0
    while c in HEX:
        size = size * 16 + int(bytes([c]), 16)
        c = yield
    while c != 13:
        while c in OWS:
            c = yield
        check(c == 59, 'expected chunk extension')
        c = yield
        while c in OWS:
            c = yield
        check(c in TOKEN, 'empty extension name')
        while c in TOKEN:
            c = yield
        if c == 13:
            break
        while c in OWS:
            c = yield
        if c == 59:
            continue
        check(c == 61, 'bad extension separator')
        c = yield
        while c in OWS:
            c = yield
        if c == 34:
            c = yield
            while c != 34:
                if c == 92:
                    c = yield
                check(c == 9 or c >= 32 and c != 127, 'bad quoted extension')
                c = yield
            c = yield
        else:
            check(c in TOKEN, 'bad extension value')
            while c in TOKEN:
                c = yield
    yield from lf()
    return size


def read_body(length):
    body = bytearray()
    while True:
        n = length if length is not None else (yield from chunk_size())
        if n == 0:
            if length is None:
                yield from field_section(trailer=True)
            return bytes(body)
        for _ in range(n):
            body.append((yield))
        if length is not None:
            return bytes(body)
        check((yield) == 13, 'missing chunk CR')
        yield from lf()


def start_line(first):
    method = bytearray()
    c = first
    while c in TOKEN:
        method.append(c)
        c = yield
    check(method and c == 32, 'invalid method or separator')
    target = bytearray()
    c = yield
    while c != 32:
        check(c in REG + b'%:@/?', 'invalid target character')
        target.append(c)
        c = yield
    method = bytes(method)
    authority, path = route(method, bytes(target))
    for c in b'HTTP/':
        check((yield) == c, 'invalid protocol')
    major = yield
    check(48 <= major <= 57 and (yield) == 46, 'invalid major version')
    minor = yield
    check(48 <= minor <= 57 and (yield) == 13, 'invalid minor version')
    yield from lf()
    check(major == 49, 'unsupported major version', 505)
    return method, authority, path, minor - 48


class Server:
    def __init__(self):
        self.closed = False
        self.busy = False
        self._reader = self._connection()
        next(self._reader)

    def _connection(self):
        while True:
            self.busy = False
            first = yield
            self.busy = True
            if first == 13:
                yield from lf()
                continue
            method, authority, path, minor = yield from start_line(first)
            fields = yield from field_section()
            check(not minor or b'host' in fields, 'missing Host')
            if authority is None:
                authority = fields.get(b'host', [b''])[0]
                check(domain(authority), 'no effective host')
            length = framing(fields, minor)
            options = elements(fields.get(b'connection', []))
            check(all(all(c in TOKEN for c in token) for token in options),
                  'invalid connection option')
            close = not minor or b'close' in options
            check(method in (b'HEAD', b'GET', b'POST'), 'unsupported method', 501)
            expectations = elements(fields.get(b'expect', []))
            check(all(e == b'100-continue' for e in expectations), 'unknown expectation', 417)
            if path.partition(b'?')[0] == b'/reject':
                self.events.append(response(403, True))
                return
            if minor and expectations and length != 0:
                self.events.append(('send', b'HTTP/1.1 100 Continue\r\n\r\n'))
            body = yield from read_body(length)
            status = precondition(method, fields)
            content = b''
            if status == 200:
                self.events.append(('request', method, authority, path, body))
                content = body if method == b'POST' else authority + b' ' + path
            self.events.append(response(status, close, content, method == b'HEAD'))
            if close:
                return

    def feed(self, data: bytes, end='open') -> list[tuple]:
        if self.closed:
            return []
        if end not in ('open', 'fin', 'lost'):
            raise ValueError('invalid ending')
        self.events = []
        try:
            for c in data:
                self._reader.send(c)
            if end == 'open':
                return self.events
            if end == 'lost':
                self.events.append(('error', 'connection lost'))
            elif self.busy:
                raise Refusal('incomplete request')
        except Refusal as failure:
            self.events.append(('error', failure.reason))
            if end != 'lost':
                self.events.append(response(failure.status, True))
        except StopIteration:
            pass
        self.closed = True
        self._reader.close()
        self.events.append(('close',))
        return self.events
