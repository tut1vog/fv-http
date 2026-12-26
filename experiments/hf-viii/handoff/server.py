"""Single-exchange, in-memory CONNECT server."""

_ALNUM = b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
_TOKEN = _ALNUM + b"!#$%&'*+-.^_`|~"
_REG = _ALNUM + b"-._~!$&'()*+,;="
_HEX = b"0123456789abcdefABCDEF"
_HOP = {b"connection", b"proxy-connection", b"keep-alive",
        b"transfer-encoding", b"upgrade"}
_FIN = ("fin", None)
_RESET = ("reset", None)


def _literal(text):
    if text[:1].lower() == b"v":
        version, _, suffix = text[1:].partition(b".")
        return bool(version and suffix and not version.strip(_HEX)
                    and not suffix.strip(_REG + b":"))
    if b"." in text:
        prefix, sep, last = text.rpartition(b":")
        octets = last.split(b".")
        if not sep or len(octets) != 4 or not all(
                1 <= len(x) <= 3 and x.isdigit() and int(x) <= 255
                and (x == b"0" or x[0] != 48) for x in octets):
            return False
        text = prefix + b":0:0"
    left, gap, right = text.partition(b"::")
    groups = [g for part in (left, right) if part for g in part.split(b":")]
    return (len(groups) < 8 if gap else len(groups) == 8) and all(
        1 <= len(g) <= 4 and not g.strip(_HEX) for g in groups)


def _address(value, destination):
    """Return normalized host and decimal port bytes, or None on bad syntax."""
    if value.startswith(b"["):
        host, close, rest = value[1:].partition(b"]")
        if not close or not _literal(host) or (rest and rest[:1] != b":"):
            return None
        host = b"[" + host + close
        port = rest[1:]
    else:
        host, _, port = value.partition(b":")
        if host.strip(_REG):
            i = 0
            while i < len(host):
                if host[i] in _REG:
                    i += 1
                elif (host[i] == 37 and i + 3 <= len(host)
                      and not host[i+1:i+3].strip(_HEX)):
                    i += 3
                else:
                    return None
    if port and not port.isdigit():
        return None
    port = port.lstrip(b"0")
    if destination and (not host or not port or len(port) > 5 or int(port) > 65535):
        return None
    return host.lower(), port


def _elements(values):
    return [part.strip(b" \t") for v in values for part in v.split(b",")
            if part.strip(b" \t")]


def _request(version, fields, target=None):
    pseudo = {}
    regular = {}
    for name, value in fields:
        if (value != value.strip(b" \t")
                or not all(map(_visible, value))):
            return None
        if version != 1 and name.startswith(b":"):
            if regular or name in pseudo or name not in (b":method", b":authority"):
                return None
            pseudo[name] = value
            continue
        if not name or name.strip(_TOKEN):
            return None
        if version != 1 and (name.lower() != name or name in _HOP):
            return None
        regular.setdefault(name.lower(), []).append(value)

    hosts = regular.get(b"host", [])
    if len(hosts) > 1 or (hosts and _address(hosts[0], False) is None):
        return None
    lengths = regular.get(b"content-length", [])
    if version == 1:
        if not hosts or (lengths and (len(lengths) != 1 or not lengths[0].isdigit())):
            return None
        if b"transfer-encoding" in regular:
            codings = _elements(regular[b"transfer-encoding"])
            if lengths or [c.lower() for c in codings] != [b"chunked"]:
                return None
    else:
        if pseudo.get(b":method") != b"CONNECT":
            return None
        target = pseudo.get(b":authority", b"")
        if b"te" in regular:
            te = _elements(regular[b"te"])
            if (version == 2 and not te) or any(v.lower() != b"trailers" for v in te):
                return None
        if lengths:
            numbers = _elements(lengths)
            # A declaration must be coherent, but never delimits tunnel DATA.
            if (not numbers or not all(n.isdigit() for n in numbers)
                    or len({n.lstrip(b"0") for n in numbers}) != 1):
                return None
    return _address(target, True)


def _chunk_size(line):
    """Parse chunk-size and chunk-ext, including quoted extension values."""
    i = 0

    def take(chars):
        nonlocal i
        start = i
        while i < len(line) and line[i] in chars:
            i += 1
        return line[start:i]

    digits = take(_HEX)
    if not digits:
        return None
    while i < len(line):
        take(b" \t")
        if line[i:i+1] != b";":
            return None
        i += 1
        take(b" \t")
        if not take(_TOKEN):
            return None
        end = i
        take(b" \t")
        if line[i:i+1] != b"=":
            i = end
            continue
        i += 1
        take(b" \t")
        if line[i:i+1] != b'"':
            if not take(_TOKEN):
                return None
            continue
        i += 1
        while i < len(line) and line[i] != 34:
            if line[i] == 92:
                i += 1
            if i == len(line) or not _visible(line[i]):
                return None
            i += 1
        if i == len(line):
            return None
        i += 1
    return int(digits, 16)


def _visible(c):
    return c == 9 or (32 <= c != 127)


def _head(block):
    first, *lines = block.split(b"\r\n")
    parts = first.split(b" ")
    if len(parts) != 3 or parts[0] != b"CONNECT" or parts[2] != b"HTTP/1.1":
        return None
    fields = []
    for line in lines:
        name, colon, value = line.partition(b":")
        if not colon:
            return None
        fields.append((name, value.strip(b" \t")))
    addr = _request(1, fields, parts[1])
    if addr is None:
        return None
    headers = {n.lower(): v for n, v in fields}
    length = headers.get(b"content-length", b"0").lstrip(b"0")
    if len(length) > 19:
        return None
    return (addr, int(length or b"0"), b"transfer-encoding" in headers,
            headers.get(b"expect", b"").lower() == b"100-continue")


class Server:
    def __init__(self, version, allow=True):
        self.version = version
        self.allow = allow
        self.pending = bytearray()
        self.phase = "request"
        self.ended = set()

    def _error(self, scope, code):
        self.phase = "closed"
        raise ValueError(scope, code)

    def _refuse(self, status):
        self.phase = "closed"
        if self.version == 1:
            reply = ("wire", b"HTTP/1.1 " + status +
                     b" \r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
        else:
            reply = ("headers", [(b":status", status)])
        return [reply, _FIN], []

    def receive(self, side, event):
        kind, payload = event
        if self.phase == "closed":
            return [], []
        if self.version == 3 and side == "wire" and kind == "unknown":
            return [], []
        if self.phase == "tunnel":
            return self._relay(side, event)
        if kind == "reset":
            self.phase = "closed"
            return [], []
        tail = b""
        if self.version == 1:
            if kind == "fin":
                return self._refuse(b"400")
            start = max(0, len(self.pending) - 3)
            self.pending.extend(payload)
            if self.phase == "request":
                end = self.pending.find(b"\r\n\r\n", start)
                if end < 0:
                    return [], []
                parsed = _head(bytes(self.pending[:end]))
                if parsed is None:
                    return self._refuse(b"400")
                self.addr, self.remaining, chunked, expect = parsed
                del self.pending[:end+4]
                self.phase = "size" if chunked else "count"
                self.nonempty = bool(self.remaining)
                self.scan = 0
                if expect and not self.pending and (chunked or self.remaining):
                    return [("wire", b"HTTP/1.1 100 Continue\r\n\r\n")], []
            complete = self._body()
            if complete is None:
                return [], []
            if not complete or self.nonempty:
                return self._refuse(b"400")
            addr = self.addr
            tail = bytes(self.pending)
            self.pending.clear()
            success = ("wire", b"HTTP/1.1 200 OK\r\n\r\n")
        else:
            if kind != "headers":
                if self.version == 2:
                    self._error("connection", "PROTOCOL_ERROR")
                if kind == "fin":
                    self._error("stream", "H3_REQUEST_INCOMPLETE")
                self._error("connection", "H3_FRAME_UNEXPECTED")
            addr = _request(self.version, payload)
            if addr is None:
                self._error("stream", "PROTOCOL_ERROR" if self.version == 2
                            else "H3_MESSAGE_ERROR")
            success = ("headers", [(b":status", b"200")])
        if not self.allow or addr != (b"example.org", b"443"):
            return self._refuse(b"403")
        self.phase = "tunnel"
        app = [("open", None)]
        if tail:
            app.append(("data", tail))
        return [success], app

    def _body(self):
        """Consume request framing. None means more bytes are needed."""
        buf = self.pending
        while True:
            if self.phase in ("count", "chunk"):
                n = min(len(buf), self.remaining)
                del buf[:n]
                self.remaining -= n
                if self.remaining:
                    return None
                if self.phase == "count":
                    return True
                self.phase = "delimiter"
            if self.phase == "delimiter":
                if not b"\r\n".startswith(buf[:2]):
                    return False
                if len(buf) < 2:
                    return None
                del buf[:2]
                self.phase = "size"
            end = buf.find(b"\n", self.scan)
            if end < 0:
                self.scan = len(buf)
                return None
            if end == 0 or buf[end-1] != 13:
                return False
            line = bytes(buf[:end-1])
            del buf[:end+1]
            self.scan = 0
            if self.phase == "trailers":
                if not line:
                    return True
                name, sep, value = line.partition(b":")
                if not sep or not name or name.strip(_TOKEN) or not all(map(_visible, value)):
                    return False
                continue
            self.remaining = _chunk_size(line)
            if self.remaining is None:
                return False
            if self.remaining:
                self.nonempty = True
                self.phase = "chunk"
            else:
                self.phase = "trailers"

    def _relay(self, side, event):
        kind, data = event
        wire = side == "wire"
        if kind == "reset":
            self.phase = "closed"
            if wire:
                return [], [_RESET]
            if self.version == 1:
                return [_RESET], []
            self._error("stream", "CONNECT_ERROR" if self.version == 2
                        else "H3_CONNECT_ERROR")
        if side in self.ended:
            if wire and self.version == 2:
                self._error("stream", "STREAM_CLOSED")
            return [], []
        if kind == "fin":
            self.ended.add(side)
            if self.version == 1:
                self.phase = "closed"
                return [_FIN], [_FIN]
            if len(self.ended) == 2:
                self.phase = "closed"
            return ([], [_FIN]) if wire else ([_FIN], [])
        transport = "wire" if self.version == 1 else "data"
        if wire:
            if kind != transport:
                if self.version == 2:
                    self._error("stream", "PROTOCOL_ERROR")
                self._error("connection", "H3_FRAME_UNEXPECTED")
            return [], [("data", data)]
        return [(transport, data)], []
