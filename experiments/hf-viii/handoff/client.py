"""One in-memory classic CONNECT exchange."""


_TARGET = b"example.org:443"
_TOKEN = frozenset(b"abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789!#$%&'*+-.^_`|~")
_FORBIDDEN = {b"connection", b"proxy-connection", b"keep-alive",
              b"transfer-encoding", b"upgrade", b"te"}
_FIN = ("fin", None)


def _text(value):
    return all(c == 9 or (c >= 32 and c != 127) for c in value)


def _field(name, value):
    return bool(name) and _TOKEN.issuperset(name) and _text(value)


class Client:
    def __init__(self, version):
        self.version = version
        self.phase = "await"
        self.buffer = bytearray()
        self.sent_fin = self.got_fin = False
        self.payload_kind = "wire" if version == 1 else "data"

    def start(self):
        if self.version == 1:
            request = b"CONNECT " + _TARGET + b" HTTP/1.1\r\nHost:" + _TARGET + b"\r\n\r\n"
            return [("wire", request)], []
        return [("headers", [(b":method", b"CONNECT"), (b":authority", _TARGET)])], []

    def _error(self, sequence=False):
        self.phase = "done"
        if self.version == 3:
            if sequence:
                raise ValueError("connection", "H3_FRAME_UNEXPECTED")
            raise ValueError("stream", "H3_MESSAGE_ERROR")
        raise ValueError("connection" if self.version == 1 else "stream", "PROTOCOL_ERROR")

    def _status(self, code):
        if len(code) != 3 or not code.isdigit():
            self._error()
        status = int(code)
        if self.version != 1 and status == 101:
            self._error()
        if self.version == 3 and not 100 <= status < 600:
            self._error()
        return status

    def _finish_head(self, status, suffix=b""):
        if 200 <= status < 300:
            self.phase = "open"
            app = [("open", None)]
            if suffix:
                app.append(("data", suffix))
            return [], app
        self.phase = "done" if self.version == 1 else "refused"
        self.sent_fin = True
        return [_FIN], [("refused", status)]

    def _wire(self, payload):
        # Resume the terminator search with at most three bytes of overlap.
        offset = max(0, len(self.buffer) - 3)
        self.buffer.extend(payload)
        start = 0
        while True:
            end = self.buffer.find(b"\r\n\r\n", offset)
            if end < 0:
                del self.buffer[:start]
                return [], []
            first, *fields = bytes(self.buffer[start:end]).split(b"\r\n")
            if (not first.startswith(b"HTTP/1.") or not first[7:8].isdigit()
                    or first[8:9] != b" " or first[12:13] != b" " or not _text(first[13:])):
                self._error()
            status = self._status(first[9:12])
            for index, field in enumerate(fields):
                # A folded continuation contributes no field name of its own.
                if index and field.startswith((b" ", b"\t")) and _text(field):
                    continue
                name, colon, value = field.partition(b":")
                if not colon or not _field(name, value):
                    self._error()
            start = offset = end + 4
            if not 100 <= status < 200:
                suffix = bytes(self.buffer[start:]) if 200 <= status < 300 else b""
                self.buffer.clear()
                return self._finish_head(status, suffix)

    def _fields(self, fields):
        for name, value in fields:
            if (not _field(name, value) or name.lower() != name
                    or name in _FORBIDDEN or value.strip(b" \t") != value):
                self._error()

    def _length(self, fields):
        # Keep untrusted decimal values as canonical digits.
        expected = None
        for name, value in fields:
            if name != b"content-length":
                continue
            for part in value.split(b","):
                part = part.strip(b" \t")
                if not part:
                    continue
                if not part.isdigit():
                    self._error()
                digits = part.lstrip(b"0") or b"0"
                if expected is not None and expected != digits:
                    self._error()
                expected = digits
        if expected is None and any(n == b"content-length" for n, _ in fields):
            self._error()
        return expected

    def _refusal_body(self, kind, payload):
        if kind == "fin":
            if self.expected is not None and str(self.count).encode() != self.expected:
                self._error()
            self.phase = "done"
        elif self.phase == "trailers":
            self._error(sequence=True)
        elif kind == "headers":
            if self.no_body:
                self._error()
            self._fields(payload)
            self.phase = "trailers"
        elif kind == "data":
            self.count += len(payload)
            if self.expected is not None:
                size = str(self.count).encode()
                if (len(size), size) > (len(self.expected), self.expected):
                    self._error()
        else:
            self._error(sequence=True)
        return [], []

    def receive(self, side, event):
        kind, payload = event
        if self.phase == "done":
            return [], []
        if kind == "reset":
            declined = self.phase in ("refused", "trailers")
            self.phase = "done"
            if side == "app":
                return [event], []
            return [], ([] if declined else [event])
        if side == "app":
            if self.sent_fin or self.phase != "open":
                return [], []
            if kind == "fin":
                self.sent_fin = True
                return [_FIN], []
            return ([(self.payload_kind, payload)] if payload else []), []

        if self.got_fin:
            self._error(sequence=True)
        if self.version == 3:
            if kind == "unknown" or (kind == "promise" and self.phase != "open"):
                return [], []
        if self.phase == "open":
            if kind == "fin":
                self.got_fin = True
                return [], [_FIN]
            if kind != self.payload_kind:
                self._error(sequence=True)
            return [], [("data", payload)] if payload else []
        if self.phase != "await":
            return self._refusal_body(kind, payload)
        if kind == "fin":
            self._error()
        if self.version == 1 and kind == "wire":
            return self._wire(payload)
        if kind != "headers":
            self._error(sequence=True)
        if not payload or payload[0][0] != b":status":
            self._error()
        status = self._status(payload[0][1])
        fields = payload[1:]
        self._fields(fields)
        if 100 <= status < 200:
            return [], []
        if not 200 <= status < 300:
            self.no_body = status == 304
            self.expected = b"0" if self.no_body else self._length(fields)
            self.count = 0
        return self._finish_head(status)
