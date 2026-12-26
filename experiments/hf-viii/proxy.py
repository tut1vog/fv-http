"""Buffered HTTP/1.1 proxy slice. See proxy-gaps.md for the chosen profile."""

_CRLF = b"\r\n"
_WS = b" \t"
_METHODS = (b"GET", b"HEAD", b"POST")
_HEX = b"0123456789abcdefABCDEF"
_HOST = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-."
_TOKEN = _HOST + b"!#$%&'*+^_`|~"
_TARGET = _HOST + b"_~!$&'()*+,;=:@/?"
_HOP = {b"connection", b"keep-alive", b"proxy-connection", b"te",
        b"transfer-encoding", b"upgrade", b"content-length"}


def _check(ok):
    if not ok:
        raise ValueError("invalid, incomplete or unsupported proxy message")


def _line(data, pos):
    end = data.find(_CRLF, pos)
    _check(end >= 0)
    return data[pos:end], end + 2


def _text(value):
    _check(all(c == 9 or (c >= 32 and c != 127) for c in value))


def _token(name):
    _check(name and all(c in _TOKEN for c in name))


def _fields(data, pos):
    fields = []
    while True:
        line, pos = _line(data, pos)
        if not line:
            return fields, pos
        name, sep, value = line.partition(b":")
        _check(sep)
        _token(name)
        _text(value)
        fields.append((name, value.strip(_WS)))


def _values(fields, key):
    return [value for name, value in fields if name.lower() == key]


def _authority(host):
    name, sep, port = host.partition(b":")
    _check(name and all(c in _HOST for c in name))
    if sep:
        _check(port.isdigit() and 1 <= int(port) <= 65535)


def _route(target, fields, options):
    hosts = _values(fields, b"host")
    _check(len(hosts) == 1)
    _authority(hosts[0])
    if target[:7].lower() == b"http://":
        rest = target[7:]
        end = next((i for i, c in enumerate(rest) if c in b"/?"), len(rest))
        authority, target = rest[:end], rest[end:]
        _authority(authority)
        if not target.startswith(b"/"):
            target = b"/" + target
        fields = [(b"Host", authority)] + [
            f for f in fields if f[0].lower() != b"host"]
        options.discard(b"host")
    else:
        _check(target.startswith(b"/") and b"host" not in options)
    i = 0
    while i < len(target):
        if target[i] == 37:
            _check(i + 2 < len(target) and target[i+1] in _HEX and target[i+2] in _HEX)
            i += 3
        else:
            _check(target[i] in _TARGET)
            i += 1
    return target, fields


def _span(line, i, chars):
    while i < len(line) and line[i] in chars:
        i += 1
    return i


def _ext_value(line, i):
    if not line.startswith(b'"', i):
        end = _span(line, i, _TOKEN)
        _check(end > i)
        return end
    # _text already excludes CTLs other than HTAB and excludes DEL.
    # Within a quoted string only unescaped DQUOTE and BSL are special.
    i += 1
    while i < len(line):
        if line[i] == 34:
            return i + 1
        i += 2 if line[i] == 92 else 1
    raise ValueError("unterminated chunk extension string")


def _size(line):
    _text(line)
    i = _span(line, 0, _HEX)
    _check(i)
    size = int(line[:i], 16)
    while i < len(line):
        i = _span(line, i, _WS)
        _check(line.startswith(b";", i))
        key = _span(line, i + 1, _WS)
        i = _span(line, key, _TOKEN)
        _check(i > key)
        eq = _span(line, i, _WS)
        if line.startswith(b"=", eq):
            i = _ext_value(line, _span(line, eq + 1, _WS))
    return size


def _chunks(data, pos):
    parts = []
    while True:
        line, pos = _line(data, pos)
        n = _size(line)
        if not n:
            _, pos = _fields(data, pos)
            return b"".join(parts), pos
        end = pos + n
        _check(data[end:end+2] == _CRLF)
        parts.append(data[pos:end])
        pos = end + 2


def _body(data, pos, fields, method, status):
    lengths = _values(fields, b"content-length")
    coding = _values(fields, b"transfer-encoding")
    _check(not (lengths and coding))
    _check(not lengths or (len(lengths) == 1 and lengths[0].isdigit()))
    if coding:
        # Spec.list_elems ignores empty members across all field lines.
        # This profile accepts only a bare token, so quotes always fail.
        members = [item.strip(_WS).lower() for value in coding
                   for item in value.split(b",") if item.strip(_WS)]
        _check(members == [b"chunked"])
    if status is not None:
        if status < 200 or status == 204:
            return b"", pos, []
        if method == b"HEAD" or status == 304:
            return b"", pos, [f for f in fields if f[0].lower() == b"content-length"]
    if coding:
        body, pos = _chunks(data, pos)
    else:
        # Complete buffer implies EOF for an unframed response only.
        n = int(lengths[0]) if lengths else (0 if status is None else len(data) - pos)
        _check(pos + n <= len(data))
        body, pos = data[pos:pos+n], pos + n
    cl = [(b"Content-Length", str(len(body)).encode())] if body or status else []
    return body, pos, cl


def _message(data, pos, method):
    start, pos = _line(data, pos)
    fields, pos = _fields(data, pos)
    options = set()
    for value in _values(fields, b"connection"):
        for item in value.lower().split(b","):
            item = item.strip(_WS)
            if item:
                _token(item)
                options.add(item)
    if method is None:
        method, target, version = start.split(b" ")
        _check(method in _METHODS and version == b"HTTP/1.1")
        target, fields = _route(target, fields, options)
        start = b" ".join((method, target, version))
        options.add(b"proxy-authorization")
        status = None
    else:
        version, code, reason = start.split(b" ", 2)
        _check(version == b"HTTP/1.1" and len(code) == 3 and code.isdigit())
        status = int(code)
        _check(100 <= status < 600 and status != 101)
        _text(reason)
        start = b" ".join((version, code, reason.strip(_WS)))
        options.update((b"proxy-authenticate", b"proxy-authentication-info"))
    body, pos, length = _body(data, pos, fields, method, status)
    drop = options | _HOP
    kept = [f for f in fields if f[0].lower() not in drop]
    kept.append((b"Via", b"1.1 hf-proxy"))
    head = [start] + [name + b":" + value for name, value in kept + length]
    return _CRLF.join(head) + b"\r\n\r\n" + body, pos, status


def forward(wire: bytes) -> tuple[bytes, bytes]:
    """Forward one request to a direct origin."""
    message, end, _ = _message(wire, 0, None)
    return message, wire[end:]


def relay(method: bytes, wire: bytes) -> tuple[bytes, bytes]:
    """Forward all interim responses and the first final response."""
    _check(method in _METHODS)
    messages = []
    pos = 0
    while True:
        message, pos, status = _message(wire, pos, method)
        messages.append(message)
        if status >= 200:
            return b"".join(messages), wire[pos:]
