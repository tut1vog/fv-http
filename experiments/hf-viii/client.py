"""In-memory client slice. Run this file directly for local assertions."""

_METHODS = (b"GET", b"HEAD", b"POST")
_ALNUM = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"
_HEX = b"0123456789abcdefABCDEF"
_TOKEN = _ALNUM + b"!#$%&'*+-.^_`|~"
_PATH = _ALNUM + b"-._~!$&'()*+,;=:@/?"
_WS = b" \t"


def _check(ok):
    if not ok:
        raise ValueError("invalid, incomplete or unsupported message")


def request(method: bytes, authority: bytes, path: bytes, body: bytes) -> bytes:
    _check(method in _METHODS and (method == b"POST" or not body))
    host, colon, port = authority.partition(b":")
    _check(host and not host.strip(_ALNUM + b".-"))
    if colon:
        _check(port.isdigit() and 1 <= int(port.lstrip(b"0") or b"0") <= 65535)
    if not path.startswith(b"/"):
        _check(not path or path.startswith(b"?"))
        path = b"/" + path
    i = 0
    while i < len(path):
        if path[i] == 37:
            _check(i + 2 < len(path) and not path[i+1:i+3].strip(_HEX))
            i += 3
        else:
            _check(path[i] in _PATH)
            i += 1
    head = method + b" http://" + authority + path + b" HTTP/1.1\r\nHost:" + authority + b"\r\n"
    if method == b"POST":
        head += b"Content-Length:%d\r\n" % len(body)
    return head + b"\r\n" + body


def _size(line):
    # Grammar.chunk_ext, with field-value controls already excluded by read_line.
    i = 0

    def span(chars):
        nonlocal i
        start = i
        while i < len(line) and line[i] in chars:
            i += 1
        return line[start:i]

    def take(c):
        nonlocal i
        if line.startswith(c, i):
            i += 1
            return True
        return False

    digits = span(_HEX)
    _check(digits)
    while i < len(line):
        span(_WS)
        _check(take(b";"))
        span(_WS)
        _check(span(_TOKEN))
        end = i
        span(_WS)
        if not take(b"="):
            i = end
            continue
        span(_WS)
        if take(b'"'):
            while not take(b'"'):
                take(b"\\")
                _check(i < len(line))
                i += 1
        else:
            _check(span(_TOKEN))
    return int(digits, 16)


def response(method: bytes, wire: bytes) -> tuple[int, bytes, bytes]:
    """Treat end of input as clean EOF for a close-delimited body."""
    _check(method in _METHODS)
    pos = 0

    def read_line():
        nonlocal pos
        end = wire.find(b"\r\n", pos)
        _check(end >= 0)
        line = wire[pos:end]
        _check(all(b == 9 or (b >= 32 and b != 127) for b in line))
        pos = end + 2
        return line

    def fields():
        result = {}
        while (line := read_line()):
            if line[0] in _WS:
                _check(result)
                result[key][-1].extend(b" " + line.lstrip(_WS))
            else:
                name, sep, value = line.partition(b":")
                _check(sep and name and not name.strip(_TOKEN))
                key = name.lower()
                result.setdefault(key, []).append(bytearray(value))
        return {k: [bytes(v).strip(_WS) for v in vs] for k, vs in result.items()}

    while True:
        version, code, reason = read_line().split(b" ", 2)
        _check(version == b"HTTP/1.1" and len(code) == 3 and code.isdigit())
        status = int(code)
        _check(100 <= status < 600)
        headers = fields()
        if status >= 200:  # Response.interim_up false, including unsolicited 101
            break

    if method == b"HEAD" or status in (204, 304):
        return status, b"", wire[pos:]
    te = headers.get(b"transfer-encoding")
    cl = headers.get(b"content-length")
    if te:
        codings = [v.strip(_WS).lower() for v in b",".join(te).split(b",") if v.strip(_WS)]
        _check(not cl and codings == [b"chunked"])
        body = bytearray()
        while (n := _size(read_line())):
            _check(n <= len(wire) - pos and wire.startswith(b"\r\n", pos + n))
            body.extend(wire[pos:pos+n])
            pos += n + 2
        fields()
        return status, bytes(body), wire[pos:]
    if cl:
        _check(len(cl) == 1 and cl[0].isdigit())
        n = int(cl[0].lstrip(b"0") or b"0")
        _check(n <= len(wire) - pos)
        return status, wire[pos:pos+n], wire[pos+n:]
    return status, wire[pos:], b""


if __name__ == "__main__":
    assert request(b"POST", b"h:80", b"?k", b"") == (
        b"POST http://h:80/?k HTTP/1.1\r\nHost:h:80\r\nContent-Length:0\r\n\r\n")
    assert request(b"GET", b"h", b"/%20", b"") == b"GET http://h/%20 HTTP/1.1\r\nHost:h\r\n\r\n"
    assert request(b"POST", b"h", b"/", b"\xff").endswith(b"Content-Length:1\r\n\r\n\xff")
    ok = b"HTTP/1.1 200 OK\r\n"
    fixed = ok + b"content-LENGTH: 003\r\n\r\nabc!"
    assert response(b"HEAD", fixed) == (200, b"", b"abc!")
    assert response(b"POST", b"HTTP/1.1 100 \r\n\r\n" + fixed) == (200, b"abc", b"!")
    assert response(b"GET", ok + b"\r\nx") == (200, b"x", b"")
    for code in (204, 304):
        assert response(b"GET", b"HTTP/1.1 %d \r\n\r\nx" % code) == (code, b"", b"x")
    chunks = ok + b"Transfer-Encoding: Chunked\r\n\r\n"
    assert response(b"GET", chunks + b'1;a="x"\r\nA\r\n2\r\n\x00B\r\n00\r\nX:y\r\n\r\nz') == (200, b"A\x00B", b"z")
    for bad in (fixed[:-2], chunks + b"0\r\n", chunks + b"1\r\na!", ok + b"Content-Length:1,1\r\n\r\na",
                ok + b"Content-Length:0\r\nTransfer-Encoding:chunked\r\n\r\n0\r\n\r\n"):
        try:
            response(b"GET", bad)
        except ValueError:
            continue
        raise AssertionError(bad)
