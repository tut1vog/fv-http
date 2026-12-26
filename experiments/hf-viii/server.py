"""HF-VIII origin slice. Complete input, one exchange per call."""

CRLF = b"\r\n"
OWS = b" \t"
DIGITS = b"0123456789"
HEX = DIGITS + b"ABCDEFabcdef"
ALNUM = DIGITS + b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
TOKEN = ALNUM + b"!#$%&'*+-.^_`|~"
REG = ALNUM + b"-._~!$&'()*+,;="
CONTINUE = b"HTTP/1.1 100 Continue\r\n\r\n"


class _Bad(Exception):
    pass


def _check(ok):
    if not ok:
        raise _Bad


def _uri(value, alphabet):
    parts = value.split(b"%")
    _check(all(c in alphabet for c in parts[0]))
    for part in parts[1:]:
        _check(len(part) >= 2 and part[0] in HEX and part[1] in HEX)
        _check(all(c in alphabet for c in part[2:]))


def _clean(value):
    _check(all(c == 9 or (c >= 32 and c != 127) for c in value))


class _Reader:
    def __init__(self, wire):
        self.wire = wire
        self.pos = 0

    def line(self):
        end = self.wire.find(b"\n", self.pos)
        _check(end > self.pos and self.wire[end - 1] == 13)
        value = self.wire[self.pos:end - 1]
        self.pos = end + 1
        return value

    def fields(self):
        fields = {}
        while (line := self.line()):
            name, colon, value = line.partition(b":")
            _check(colon and name and all(c in TOKEN for c in name))
            _clean(value)
            fields.setdefault(name.lower(), []).append(value.strip(OWS))
        return fields

    def take(self, size):
        start = self.pos
        _check(size <= len(self.wire) - start)
        self.pos += size
        return self.wire[start:self.pos]

    def chunks(self):
        body = bytearray()
        while True:
            line = self.line()
            digits, semi, ext = line.partition(b";")
            if semi:
                digits = digits.rstrip(OWS)
                _extensions(ext)
            _check(digits and all(c in HEX for c in digits))
            size = int(digits, 16)
            if size == 0:
                self.fields()
                return bytes(body)
            body.extend(self.take(size))
            _check(self.take(2) == CRLF)


def _extensions(ext):
    _clean(ext)
    i = 0

    def skip(chars):
        nonlocal i
        while i < len(ext) and ext[i] in chars:
            i += 1

    def token():
        start = i
        skip(TOKEN)
        _check(i > start)

    while True:
        skip(OWS)
        token()
        end = i
        skip(OWS)
        if ext[i:i+1] == b"=":
            i += 1
            skip(OWS)
            if ext[i:i+1] == b'"':
                i += 1
                while i < len(ext) and ext[i] != 34:
                    i += 2 if ext[i] == 92 else 1
                _check(i < len(ext))
                i += 1
            else:
                token()
            end = i
            skip(OWS)
        if end == len(ext):
            return
        _check(ext[i:i+1] == b";")
        i += 1


def _items(values):
    result = []
    for value in values:
        if b'"' in value:
            raise ValueError("quoted list")
        for part in value.lower().split(b","):
            if part.strip(OWS):
                result.append(part.strip(OWS))
    return result


def _error(status):
    return (b"HTTP/1.1 " + status + CRLF +
            b"Connection:close\r\nContent-Length:0\r\n\r\n", b"")


def _authority(value, require_host=True):
    host, colon, port = value.partition(b":")
    if host.startswith(b"["):
        raise ValueError("IP literal")
    _check(host or not require_host)
    _check(not colon or not port or port.isdigit())
    _uri(host, REG)


def _exchange(reader):
    parts = reader.line().split(b" ")
    _check(len(parts) == 3)
    method, target, version = parts
    if version != b"HTTP/1.1" or method not in (b"GET", b"HEAD", b"POST"):
        raise ValueError("unsupported version or method")
    absolute = target[:7].lower() == b"http://"
    if absolute:
        rest = target[7:]
        end = next((i for i, c in enumerate(rest) if c in b"/?"), len(rest))
        _authority(rest[:end])
        _uri(rest[end:], REG + b":@/?")
    elif target.startswith(b"/"):
        _uri(target, REG + b":@/?")
    else:
        raise ValueError("unsupported request target")
    fields = reader.fields()
    hosts = fields.get(b"host", [])
    _check(len(hosts) == 1)
    _authority(hosts[0], require_host=not absolute)
    te = fields.get(b"transfer-encoding", [])
    cl = fields.get(b"content-length", [])
    size = 0
    if te:
        _check(not cl)
        codings = _items(te)
        _check(codings and codings[-1] == b"chunked")
        _check(len(codings) == 1)
    elif cl:
        _check(len(cl) == 1 and cl[0].isdigit())
        for digit in cl[0]:
            size = size * 10 + digit - 48
            _check(size <= len(reader.wire))
    expect = _items(fields.get(b"expect", []))
    if any(e != b"100-continue" for e in expect):
        return _error(b"417 Expectation Failed")
    interim = CONTINUE if expect and (te or size) else b""
    try:
        body = reader.chunks() if te else reader.take(size)
    except _Bad:
        response, rest = _error(b"400 Bad Request")
        return interim + response, rest
    representation = body if method == b"POST" else b"ok"
    close = b"close" in _items(fields.get(b"connection", []))
    response = interim + b"HTTP/1.1 200 OK\r\n"
    if close:
        response += b"Connection:close\r\n"
    response += b"Content-Length:" + str(len(representation)).encode() + CRLF * 2
    if method != b"HEAD":
        response += representation
    return response, reader.wire[reader.pos:]


def serve(wire: bytes) -> tuple[bytes, bytes]:
    """Return serialized responses and the unconsumed suffix. Refusals close."""
    if not wire or wire == CRLF:
        raise ValueError("no request")
    try:
        return _exchange(_Reader(wire))
    except _Bad:
        return _error(b"400 Bad Request")
