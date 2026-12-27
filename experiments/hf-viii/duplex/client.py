"""One in-memory HTTP/1.1 connection. A close event is terminal."""

from collections import deque

_ALNUM = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ"
_TOKEN = _ALNUM + b"!#$%&'*+-.^_`|~"
_PATH = _ALNUM + b"-._~!$&'()*+,;=:@/?"
_HEX = b"0123456789abcdefABCDEF"
_WS = b" \t"


def _target(authority, path, proxy):
    host, colon, port = authority.partition(b":")
    if host.endswith(b"."):
        host = host[:-1]
    for label in host.split(b"."):
        if (not label or label.startswith(b"-") or label.endswith(b"-")
                or any(c not in _ALNUM + b"-" for c in label)):
            raise ValueError("invalid host")
    if colon and (not port.isdigit() or _number(port, 10) > 65535):
        raise ValueError("invalid port")
    if not path or path.startswith(b"?"):
        path = b"/" + path
    if not path.startswith(b"/"):
        raise ValueError("expected absolute path")
    i = 0
    while i < len(path):
        if path[i] in _PATH:
            i += 1
        elif (path[i] == 37 and i + 2 < len(path)
              and path[i + 1] in _HEX and path[i + 2] in _HEX):
            i += 3
        else:
            raise ValueError("invalid path or query")
    return b"http://" + authority + path if proxy else path


def _number(digits, base):
    # Lexical validation is done by the caller. Bound conversion, not padding.
    digits = digits.lstrip(b"0") or b"0"
    if len(digits) > 20:
        raise ValueError("number too large")
    value = int(digits, base)
    if value >= 1 << 63:
        raise ValueError("number too large")
    return value


def _text(line):
    if any(c == 127 or (c < 32 and c != 9) for c in line):
        raise ValueError("invalid control character")


def _field(fields, line):
    _text(line)
    if line[0] in _WS and fields:
        # Response.strict_ua permits unfolding in both field sections.
        fields[-1][1].append(line.strip(_WS))
        return
    name, sep, value = line.partition(b":")
    if not sep or not name or any(c not in _TOKEN for c in name):
        raise ValueError("invalid field")
    fields.append((name.lower(), [value.strip(_WS)]))


def _elements(values):
    return [part.strip(_WS).lower() for v in values for part in v.split(b",")
            if part.strip(_WS)]


def _chunk_size(line):
    _text(line)
    n = len(line)

    def skip(i, alphabet):
        while i < n and line[i] in alphabet:
            i += 1
        return i

    def token(i):
        j = skip(i, _TOKEN)
        if j == i:
            raise ValueError("missing chunk extension token")
        return j

    i = skip(0, _HEX)
    if not i:
        raise ValueError("missing chunk size")
    size = _number(line[:i], 16)
    while i < n:
        i = skip(i, _WS)
        if line[i:i+1] != b";":
            raise ValueError("invalid chunk extension")
        i = token(skip(i + 1, _WS))
        equal = skip(i, _WS)
        if line[equal:equal+1] != b"=":
            continue
        i = skip(equal + 1, _WS)
        if line[i:i+1] != b'"':
            i = token(i)
            continue
        i += 1
        while i < n and line[i] != 34:
            i += 2 if line[i] == 92 else 1
        if i >= n:
            raise ValueError("unfinished quoted extension")
        i += 1
    return size


class Client:
    def __init__(self):
        self._queue = deque()
        self._route = None
        self._closed = self._quiet = False
        self._held = b""
        self._line = bytearray()
        self._body = bytearray()
        self._fields = []
        self._phase = "status"
        self._last = False

    def request(self, method: bytes, authority: bytes, path: bytes, body=b"",
                expect=False, close=False, chunked=False, proxy=False) -> bytes:
        """Start a request. Set chunked only for a known HTTP/1.1 next hop.

        The body length is known, so explicit chunking selects Must framing.
        Leave chunked off for Should framing. Expect holds the whole payload,
        including the terminating zero chunk, until 100 or tick().
        """
        if self._closed or self._quiet:
            raise ValueError("connection unavailable")
        if self._queue and self._queue[-1][0] == b"POST":
            raise ValueError("wait for outstanding POST")
        if not all(isinstance(x, bytes) for x in (method, authority, path, body)):
            raise TypeError("expected bytes")
        if method not in (b"GET", b"HEAD", b"POST"):
            raise ValueError("unsupported method")
        if method != b"POST" and (body or chunked):
            raise ValueError("content framing requires POST")
        if expect and not body:
            raise ValueError("100-continue needs content")
        target = _target(authority, path, proxy)
        route = (proxy, None if proxy else authority.lower().removesuffix(b":80"))
        if self._route is not None and self._route != route:
            raise ValueError("different connection route")
        lines = [method + b" " + target + b" HTTP/1.1", b"Host: " + authority]
        payload = body
        if chunked:
            lines.append(b"Transfer-Encoding: chunked")
            payload = (b"%x\r\n%s\r\n" % (len(body), body) if body else b"") + b"0\r\n\r\n"
        elif method == b"POST":
            lines.append(b"Content-Length: %d" % len(body))
        if expect:
            lines.append(b"Expect: 100-continue")
        if close:
            lines.append(b"Connection: close")
        head = b"\r\n".join(lines) + b"\r\n\r\n"
        self._route = route
        self._queue.append((method, close))
        self._quiet = close
        if expect:
            self._held = payload
            return head
        return head + payload

    def tick(self) -> list[tuple]:
        if not self._held:
            return []
        payload, self._held = self._held, b""
        return [("send", payload)]

    def _close(self, events, reason=None):
        if reason:
            events.append(("error", reason))
        self._closed = True
        self._queue.clear()
        self._held = b""
        self._line.clear()
        self._body.clear()
        self._fields.clear()
        events.append(("close",))

    def _complete(self, events):
        self._queue.popleft()
        events.append(("reply", self._status, bytes(self._body)))
        self._body.clear()
        self._phase = "status"
        if self._last:
            self._close(events, "unanswered requests" if self._queue else None)

    def _head(self, events, end):
        fields = {}
        for name, parts in self._fields:
            fields.setdefault(name, []).append(b" ".join(parts))
        self._fields.clear()
        # HFH1Receive.old_transfer applies even when RBody selects no body.
        te = fields.get(b"transfer-encoding")
        if self._minor == 0 and te is not None:
            raise ValueError("transfer-encoding on HTTP/1.0 response")
        options = _elements(fields.get(b"connection", []))
        peer_close = b"close" in options
        if peer_close or (not self._minor and b"keep-alive" not in options):
            self._quiet = self._last = True
        method, own_close = self._queue[0]
        if 100 <= self._status < 200:
            events.append(("info", self._status))
            self._phase = "status"
            if peer_close:
                self._close(events, "closed during informational response")
            elif self._status == 100 and method == b"POST" and end == "open":
                events.extend(self.tick())
            return

        # Only the last request can be a POST. Never release its content
        # because of an informational or final response for an earlier owner.
        if method == b"POST" and self._held:
            self._held = b""
            self._last = True
        if own_close or self._last:
            self._quiet = self._last = True
            self._held = b""
        if method == b"HEAD" or self._status in (204, 304):
            self._complete(events)
            return
        cl = fields.get(b"content-length")
        if te:
            if cl or _elements(te) != [b"chunked"]:
                raise ValueError("ambiguous or unsupported transfer coding")
            self._phase = "size"
        elif cl:
            values = _elements(cl)
            if not values or any(not v.isdigit() for v in values):
                raise ValueError("invalid content length")
            lengths = {_number(v, 10) for v in values}
            if len(lengths) != 1:
                raise ValueError("conflicting content lengths")
            self._remaining = lengths.pop()
            self._phase = "fixed"
            if not self._remaining:
                self._complete(events)
        else:
            self._quiet = self._last = True
            self._held = b""
            self._phase = "eof"

    def _read_line(self, line, events, end):
        if self._phase == "status":
            _text(line)
            version, _, rest = line.partition(b" ")
            code, sep, _ = rest.partition(b" ")
            if (len(version) != 8 or not version.startswith(b"HTTP/1.")
                    or not version[-1:].isdigit() or len(code) != 3
                    or not code.isdigit() or not sep):
                raise ValueError("invalid status line")
            self._minor = int(version[-1:])
            self._status = int(code)
            self._phase = "headers"
        elif self._phase == "size":
            self._remaining = _chunk_size(line)
            self._phase = "chunk" if self._remaining else "trailers"
        elif self._phase == "delimiter":
            if line:
                raise ValueError("missing chunk delimiter")
            self._phase = "size"
        elif line:
            _field(self._fields, line)
        elif self._phase == "headers":
            self._head(events, end)
        else:
            self._fields.clear()
            self._complete(events)

    def _partial_line(self, fragment):
        if self._line.endswith(b"\r") or b"\r" in fragment[:-1]:
            raise ValueError("bare CR")
        _text(fragment.rstrip(b"\r"))
        self._line.extend(fragment)
        if self._phase == "status":
            for i, c in enumerate(self._line[:13]):
                if i in (7, 9, 10, 11):
                    if c not in b"0123456789":
                        raise ValueError("invalid status digit")
                elif c != b"HTTP/1.0 000 "[i]:
                    raise ValueError("invalid status line")
        elif self._phase == "size" and self._line[0] not in _HEX:
            raise ValueError("missing chunk size")

    def feed(self, data: bytes, end="open") -> list[tuple]:
        if end not in ("open", "fin", "lost"):
            raise ValueError("unknown ending")
        if not isinstance(data, bytes):
            raise TypeError("expected bytes")
        events = []
        i = 0
        try:
            while i < len(data) and not self._closed:
                if not self._queue:
                    raise ValueError("unowned response bytes")
                if self._phase == "eof":
                    self._body.extend(data[i:])
                    break
                if self._phase in ("fixed", "chunk"):
                    count = min(len(data) - i, self._remaining)
                    self._body.extend(data[i:i + count])
                    i += count
                    self._remaining -= count
                    if not self._remaining:
                        if self._phase == "fixed":
                            self._complete(events)
                        else:
                            self._phase = "delimiter"
                    continue
                if self._phase == "delimiter" and data[i] != (10 if self._line else 13):
                    raise ValueError("missing chunk delimiter")
                j = data.find(b"\n", i)
                if j < 0:
                    self._partial_line(data[i:])
                    break
                self._line.extend(data[i:j])
                if not self._line.endswith(b"\r"):
                    raise ValueError("expected CRLF")
                line = bytes(self._line[:-1])
                self._line.clear()
                self._read_line(line, events, end)
                i = j + 1
            if end != "open" and not self._closed:
                if self._phase == "eof" and end == "fin":
                    self._complete(events)
                else:
                    self._close(events, "incomplete response" if self._queue else None)
        except ValueError as exc:
            self._close(events, str(exc))
        return events
