"""One classic CONNECT exchange between two in-memory gateways."""

FIN = ("fin", None)
RESET = ("reset", None)
HOPS = {b"connection", b"proxy-connection", b"keep-alive", b"transfer-encoding", b"upgrade"}
LOCAL = HOPS | {b"te", b"content-length", b"proxy-authorization", b"proxy-authenticate",
                b"proxy-authentication-info", b"trailer"}
VIA = {1: b"1.1 edge", 2: b"2 edge", 3: b"3 edge"}
ALNUM = b"abcdefghijklmnopqrstuvwxyz0123456789"
TOKEN = ALNUM + b"!#$%&'*+-.^_`|~"
OWS = b" \t"


class Invalid(Exception):
    pass


def check(ok):
    if not ok:
        raise Invalid()


def values(fields, name):
    return [v for n, v in fields if n == name]


def elements(fields, name):
    return [x.strip(OWS).lower() for v in values(fields, name)
            for x in v.split(b",") if x.strip(OWS)]


def safe(v):
    return all(c == 9 or (c >= 32 and c != 127) for c in v)


def token(n):
    return n and all(c in TOKEN for c in n)


def decimal(v):
    check(v.isdigit())
    v = v.lstrip(b"0")
    check(len(v) <= 19)
    return int(v or b"0")


def length(fields):
    vs = values(fields, b"content-length")
    if vs:
        check(len(vs) == 1)
        return decimal(vs[0])


def endpoint(a, required=True):
    host, sep, port = a.rpartition(b":")
    if required:
        check(sep and 1 <= decimal(port) <= 65535)
    elif not sep:
        host = a
    else:
        check(not port or port.isdigit())
    check(host and all(c in ALNUM + b".-_" for c in host.lower()))


def parse_wire(block):
    start, *lines = block.split(b"\r\n")
    check(safe(start))
    fields = []
    for line in lines:
        n, colon, v = line.partition(b":")
        check(colon)
        fields.append((n.lower(), v.strip(OWS)))
    return start, fields


def parse_head(version, request, start, fields):
    control = {}
    regular = []
    for n, v in fields:
        check(safe(v) and v == v.strip(OWS))
        if version != 1 and n.startswith(b":"):
            check(not regular and n not in control)
            control[n] = v
        else:
            check(token(n) and (version == 1 or n not in HOPS))
            regular.append((n, v))
    if version != 1 and values(regular, b"te"):
        te = elements(regular, b"te")
        check(request and te and all(t == b"trailers" for t in te))
    if request:
        hosts = values(regular, b"host")
        if version == 1:
            parts = start.split(b" ")
            check(len(parts) == 3 and parts[0] == b"CONNECT" and parts[2] == b"HTTP/1.1")
            check(len(hosts) == 1)
            endpoint(hosts[0], False)
            a = parts[1]
        else:
            check(set(control) == {b":method", b":authority"} and control[b":method"] == b"CONNECT")
            a = control[b":authority"]
            check(not hosts or hosts == [a])
        endpoint(a)
        if version == 1:
            check(length(regular) in (None, 0))
        elif values(regular, b"content-length"):
            # HFTranslateTunnel.incoming requires agreement, not a body count.
            sizes = elements(regular, b"content-length")
            check(sizes and all(v.isdigit() for v in sizes))
            check(len({v.lstrip(b"0") for v in sizes}) == 1)
        return a, regular
    if version == 1:
        parts = start.split(b" ", 2)
        check(len(parts) == 3 and parts[0] == b"HTTP/1.1")
        code = parts[1]
    else:
        check(set(control) == {b":status"})
        code = control[b":status"]
    check(len(code) == 3 and code.isdigit() and b"100" <= code < b"600" and code != b"101")
    return code, regular


def forward(source, dest, request, fields):
    options = elements(fields, b"connection")
    check(all(token(n) for n in options))
    drop = LOCAL.union(options)
    if request:
        drop.add(b"host")
    out = [(n, v) for n, v in fields if n not in drop]
    cookies = values(out, b"cookie")
    if dest != source and len(cookies) > 1:
        out = [(n, v) for n, v in out if n != b"cookie"]
        out.append((b"cookie", b"; ".join(cookies)))
    return out + [(b"via", VIA[source])]


def encode(version, request, value, fields):
    if version != 1:
        prefix = ([(b":method", b"CONNECT"), (b":authority", value)] if request
                  else [(b":status", value)])
        return "headers", prefix + fields
    if request:
        start = b"CONNECT " + value + b" HTTP/1.1"
        fields = [(b"Host", value)] + fields
    else:
        start = b"HTTP/1.1 " + value + b" "
    return "wire", start + b"\r\n" + b"".join(n + b": " + v + b"\r\n" for n, v in fields) + b"\r\n"


def payload(version, data):
    return ("wire" if version == 1 else "data", data)


def chunk_size(line):
    check(safe(line))
    pos = 0

    def skip(chars):
        nonlocal pos
        while pos < len(line) and line[pos] in chars:
            pos += 1

    def word():
        start = pos
        skip(TOKEN + b"ABCDEFGHIJKLMNOPQRSTUVWXYZ")
        check(pos > start)

    skip(b"0123456789abcdefABCDEF")
    check(pos)
    digits = line[:pos].lstrip(b"0")
    check(len(digits) <= 16)
    while pos < len(line):
        skip(OWS)
        check(line.startswith(b";", pos))
        pos += 1
        skip(OWS)
        word()
        end = pos
        skip(OWS)
        if not line.startswith(b"=", pos):
            pos = end
            continue
        pos += 1
        skip(OWS)
        if line.startswith(b'"', pos):
            pos += 1
            while pos < len(line) and line[pos] != 34:
                pos += 2 if line[pos] == 92 else 1
            check(pos < len(line))
            pos += 1
        else:
            word()
    return int(digits or b"0", 16)


class Chunks:
    """Consume through the final empty trailer line, leaving the suffix unread."""

    def __init__(self, start, fields, request):
        self.start = start
        self.fields = fields
        self.request = request
        self.content = bytearray()
        self.size = None
        self.offset = 0

    def read(self, buf):
        while True:
            if self.size:
                size = self.size
                if len(buf) < size + 2:
                    return False
                check(buf[size:size+2] == b"\r\n")
                self.content.extend(buf[:size])
                del buf[:size+2]
                self.size = None
            end = buf.find(b"\r\n", self.offset)
            if end < 0:
                self.offset = max(0, len(buf) - 1)
                return False
            line = bytes(buf[:end])
            del buf[:end+2]
            self.offset = 0
            if self.size is None:
                self.size = chunk_size(line)
                check(not self.request or self.size == 0)
            elif not line:
                return True
            else:
                name, colon, val = line.partition(b":")
                check(colon and token(name.lower()) and safe(val))


class Proxy:
    def __init__(self, down_version, up_version):
        self.versions = down_version, up_version
        self.phase = "request"
        self.buffer = bytearray()
        self.chunks = None
        self.early = []
        self.ended = set()
        self.remaining = None

    def receive(self, side, event):
        i = 0 if side == "down" else 1
        src, dst = self.versions[i], self.versions[1-i]
        down, up = [], []
        out = up if i == 0 else down
        kind, data = event
        if self.phase == "done":
            return down, up
        if kind == "reset":
            if self.phase != "request":
                out.append(RESET)
            self.phase = "done"
            return down, up
        if src == 3 and (kind == "unknown" or
                         (kind == "promise" and i == 1 and self.phase != "tunnel")):
            return down, up
        try:
            if i in self.ended:
                raise Invalid()
            if self.phase == "tunnel":
                if kind == "fin":
                    self.ended.add(i)
                    out.append(FIN)
                    if len(self.ended) == 2:
                        self.phase = "done"
                elif kind == ("wire" if src == 1 else "data"):
                    out.append(payload(dst, data))
                else:
                    self._unexpected(src)
            elif i == 0 and self.phase == "reply":
                if kind == "fin":
                    self.ended.add(i)
                    self.early.append(FIN)
                elif kind == ("wire" if src == 1 else "data"):
                    self.early.append(payload(dst, data))
                elif kind == "promise":
                    self._unexpected(src)
                else:
                    raise Invalid()
            elif self.phase == "refused":
                if i == 1:
                    self._body(event, down)
            else:
                check(i == (self.phase == "reply"))
                if src == 1:
                    check(kind == "wire")
                    self._wire(i, data, down, up)
                elif kind == "headers":
                    self._head(i, None, data, down, up)
                elif kind == "fin":
                    if src == 3 and i == 0:
                        self.phase = "done"
                        raise ValueError("stream", "H3_REQUEST_INCOMPLETE")
                    raise Invalid()
                else:
                    self._unexpected(src)
        except Invalid:
            phase = self.phase
            self.phase = "done"
            if src == 1:
                if phase in ("request", "reply"):
                    down.append(encode(self.versions[0], False, b"400" if i == 0 else b"502",
                                       [(b"content-length", b"0")]))
                    down.append(FIN)
                    if phase == "reply":
                        up.append(RESET)
                else:
                    out.append(RESET)
            else:
                raise ValueError("stream", "PROTOCOL_ERROR" if src == 2 else "H3_MESSAGE_ERROR") from None
        return down, up

    def _unexpected(self, src):
        if src == 3:
            self.phase = "done"
            raise ValueError("connection", "H3_FRAME_UNEXPECTED")
        raise Invalid()

    def _wire(self, i, data, down, up):
        offset = max(0, len(self.buffer) - 3)
        self.buffer.extend(data)
        while True:
            if self.chunks is None:
                end = self.buffer.find(b"\r\n\r\n", offset)
                if end < 0:
                    return
                start, fields = parse_wire(bytes(self.buffer[:end]))
                del self.buffer[:end+4]
                value, _ = parse_head(1, i == 0, start, fields)
                framed = i == 0 or (value >= b"300" and value != b"304")
                if framed and values(fields, b"transfer-encoding"):
                    check(elements(fields, b"transfer-encoding") == [b"chunked"])
                    check(not values(fields, b"content-length"))
                    self.chunks = Chunks(start, fields, i == 0)
            if self.chunks is not None:
                chunks = self.chunks
                if not chunks.read(self.buffer):
                    return
                self.chunks = None
                start = chunks.start
                fields = [(k, v) for k, v in chunks.fields if k != b"transfer-encoding"]
                if i == 1:
                    fields.append((b"content-length", str(len(chunks.content)).encode()))
                    self.buffer = chunks.content
            self._head(i, start, fields, down, up)
            if i == 1 and self.phase == "reply":
                offset = 0
                continue
            if self.buffer:
                tail = bytes(self.buffer)
                self.buffer.clear()
                if i == 0:
                    self.early.append(payload(self.versions[1], tail))
                elif self.phase == "tunnel":
                    down.append(payload(self.versions[0], tail))
                elif self.phase == "refused":
                    self._body(("wire", tail), down)
            return

    def _head(self, i, start, fields, down, up):
        src, dst = self.versions[i], self.versions[1-i]
        value, regular = parse_head(src, i == 0, start, fields)
        projected = forward(src, dst, i == 0, regular)
        if i == 0:
            up.append(encode(dst, True, value, projected))
            self.phase = "reply"
            return
        if value >= b"300":
            self.remaining = 0 if value == b"304" else length(regular)
            if self.remaining is not None and value != b"304":
                projected.append((b"content-length", str(self.remaining).encode()))
            if dst == 1:
                projected.append((b"connection", b"close"))
            self.phase = "refused"
            self.early.clear()
            if src != 1:
                up.append(FIN)
        elif value >= b"200":
            self.phase = "tunnel"
            up.extend(self.early)
            self.early.clear()
        down.append(encode(dst, False, value, projected))
        if src == 1 and self.remaining == 0:
            down.append(FIN)
            self.phase = "done"

    def _body(self, event, down):
        kind, data = event
        if kind == "fin":
            check(self.remaining in (0, None))
        else:
            check(kind in ("wire", "data"))
            if self.remaining is not None:
                check(len(data) <= self.remaining)
                self.remaining -= len(data)
            if data:
                down.append(payload(self.versions[0], data))
            if kind != "wire" or self.remaining != 0:
                return
        down.append(FIN)
        self.phase = "done"
