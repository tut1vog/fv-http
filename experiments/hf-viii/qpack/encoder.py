"""Independent encoder derived from the supplied Rocq theories."""

from collections import deque


# QpackStatic.qpack_static, in index order
_STATIC = (
    (b':authority', b''),
    (b':path', b'/'),
    (b'age', b'0'),
    (b'content-disposition', b''),
    (b'content-length', b'0'),
    (b'cookie', b''),
    (b'date', b''),
    (b'etag', b''),
    (b'if-modified-since', b''),
    (b'if-none-match', b''),
    (b'last-modified', b''),
    (b'link', b''),
    (b'location', b''),
    (b'referer', b''),
    (b'set-cookie', b''),
    (b':method', b'CONNECT'),
    (b':method', b'DELETE'),
    (b':method', b'GET'),
    (b':method', b'HEAD'),
    (b':method', b'OPTIONS'),
    (b':method', b'POST'),
    (b':method', b'PUT'),
    (b':scheme', b'http'),
    (b':scheme', b'https'),
    (b':status', b'103'),
    (b':status', b'200'),
    (b':status', b'304'),
    (b':status', b'404'),
    (b':status', b'503'),
    (b'accept', b'*/*'),
    (b'accept', b'application/dns-message'),
    (b'accept-encoding', b'gzip, deflate, br'),
    (b'accept-ranges', b'bytes'),
    (b'access-control-allow-headers', b'cache-control'),
    (b'access-control-allow-headers', b'content-type'),
    (b'access-control-allow-origin', b'*'),
    (b'cache-control', b'max-age=0'),
    (b'cache-control', b'max-age=2592000'),
    (b'cache-control', b'max-age=604800'),
    (b'cache-control', b'no-cache'),
    (b'cache-control', b'no-store'),
    (b'cache-control', b'public, max-age=31536000'),
    (b'content-encoding', b'br'),
    (b'content-encoding', b'gzip'),
    (b'content-type', b'application/dns-message'),
    (b'content-type', b'application/javascript'),
    (b'content-type', b'application/json'),
    (b'content-type', b'application/x-www-form-urlencoded'),
    (b'content-type', b'image/gif'),
    (b'content-type', b'image/jpeg'),
    (b'content-type', b'image/png'),
    (b'content-type', b'text/css'),
    (b'content-type', b'text/html; charset=utf-8'),
    (b'content-type', b'text/plain'),
    (b'content-type', b'text/plain;charset=utf-8'),
    (b'range', b'bytes=0-'),
    (b'strict-transport-security', b'max-age=31536000'),
    (b'strict-transport-security', b'max-age=31536000; includesubdomains'),
    (b'strict-transport-security', b'max-age=31536000; includesubdomains; preload'),
    (b'vary', b'accept-encoding'),
    (b'vary', b'origin'),
    (b'x-content-type-options', b'nosniff'),
    (b'x-xss-protection', b'1; mode=block'),
    (b':status', b'100'),
    (b':status', b'204'),
    (b':status', b'206'),
    (b':status', b'302'),
    (b':status', b'400'),
    (b':status', b'403'),
    (b':status', b'421'),
    (b':status', b'425'),
    (b':status', b'500'),
    (b'accept-language', b''),
    (b'access-control-allow-credentials', b'FALSE'),
    (b'access-control-allow-credentials', b'TRUE'),
    (b'access-control-allow-headers', b'*'),
    (b'access-control-allow-methods', b'get'),
    (b'access-control-allow-methods', b'get, post, options'),
    (b'access-control-allow-methods', b'options'),
    (b'access-control-expose-headers', b'content-length'),
    (b'access-control-request-headers', b'content-type'),
    (b'access-control-request-method', b'get'),
    (b'access-control-request-method', b'post'),
    (b'alt-svc', b'clear'),
    (b'authorization', b''),
    (b'content-security-policy', b"script-src 'none'; object-src 'none'; base-uri 'none'"),
    (b'early-data', b'1'),
    (b'expect-ct', b''),
    (b'forwarded', b''),
    (b'if-range', b''),
    (b'origin', b''),
    (b'purpose', b'prefetch'),
    (b'server', b''),
    (b'timing-allow-origin', b'*'),
    (b'upgrade-insecure-requests', b'1'),
    (b'user-agent', b''),
    (b'x-forwarded-for', b''),
    (b'x-frame-options', b'deny'),
    (b'x-frame-options', b'sameorigin'),
)
_INDEX = {field: i for i, field in enumerate(_STATIC)}
_NAME = {}
for _i, (_name, _) in enumerate(_STATIC):
    _NAME.setdefault(_name, _i)

_ERROR = "QPACK_DECODER_STREAM_ERROR"


def _number(tag, width, value):
    mask = (1 << width) - 1
    if value < mask:
        return bytes([tag | value])
    result = bytearray([tag | mask])
    value -= mask
    while value >= 128:
        result.append(128 | (value & 127))
        value >>= 7
    result.append(value)
    return bytes(result)


def _string(value, tag=0, width=7):
    return _number(tag, width, len(value)) + value


def _cost(field):
    return 32 + len(field[0]) + len(field[1])


class Encoder:
    def __init__(self, max_capacity, blocked_streams):
        self.maximum = max_capacity
        self.budget = blocked_streams
        self.capacity = 0
        self._automatic = True
        self._rows = {}  # unique field -> absolute index, oldest first
        self._used = self._inserted = self._known = 0
        self._pending = {}  # stream -> FIFO of (required count, references)
        self._partial = None

    def _protected(self):
        return {i for queue in self._pending.values() for _, refs in queue for i in refs}

    def _shrink(self, available, protected):
        # Plan the entire eviction before changing the table.
        remaining = self._used
        victims = []
        for field, index in self._rows.items():
            if remaining <= available:
                break
            if index >= self._known or index in protected:
                return False
            victims.append(field)
            remaining -= _cost(field)
        for field in victims:
            del self._rows[field]
        self._used = remaining
        return True

    def resize(self, new_capacity):
        if not 0 <= new_capacity <= self.maximum:
            return None
        if not self._shrink(new_capacity, self._protected()):
            return None
        self._automatic = False
        if self.capacity == new_capacity:
            return b""
        self.capacity = new_capacity
        return _number(0x20, 5, new_capacity)

    def encode(self, stream_id, fields):
        blocked = {sid for sid, queue in self._pending.items()
                   if any(count > self._known for count, _ in queue)}
        can_block = stream_id in blocked or len(blocked) < self.budget
        protected = self._protected()
        instructions = bytearray()
        lines = []
        refs = set()
        for name, value, never in fields:
            field = (name, value)
            if not never and field in _INDEX:
                lines.append(_number(0xC0, 6, _INDEX[field]))
                continue

            if not never:
                index = self._rows.get(field)
                if index is None:
                    size = _cost(field)
                    if self._automatic and size <= self.maximum:
                        instructions.extend(self.resize(self.maximum))
                    if size <= self.capacity and self._shrink(self.capacity - size, protected):
                        if name in _NAME:
                            instructions.extend(_number(0xC0, 6, _NAME[name]))
                        else:
                            instructions.extend(_string(name, 0x40, 5))
                        instructions.extend(_string(value))
                        index = self._inserted
                        self._rows[field] = index
                        self._inserted += 1
                        self._used += size
                if index is not None and (can_block or index < self._known):
                    refs.add(index)
                    protected.add(index)
                    lines.append(index)
                    continue

            if name in _NAME:
                prefix = _number(0x70 if never else 0x50, 4, _NAME[name])
            else:
                prefix = _string(name, 0x30 if never else 0x20, 3)
            lines.append(prefix + _string(value))

        # Resolve Before indices only once Base (= required count) is known.
        required = max(refs, default=-1) + 1
        encoded = 0
        if required:
            encoded = 1 + required % (2 * (self.maximum // 32))
            self._pending.setdefault(stream_id, deque()).append((required, refs))
        body = b"".join(_number(0x80, 6, required - 1 - line)
                        if isinstance(line, int) else line for line in lines)
        return bytes(instructions), _number(0, 8, encoded) + b"\x00" + body

    def _respond(self, tag, value):
        if tag == 0x80:
            queue = self._pending.get(value)
            if not queue:
                raise ValueError(_ERROR)
            count, _ = queue.popleft()
            self._known = max(count, self._known)
            if not queue:
                del self._pending[value]
        elif tag == 0x40:
            self._pending.pop(value, None)
        elif not 0 < value <= self._inserted - self._known:
            raise ValueError(_ERROR)
        else:
            self._known += value

    def feedback(self, decoder_stream_bytes):
        for b in decoder_stream_bytes:
            if self._partial is None:
                mask = 127 if b & 128 else 63
                tag, value = b & ~mask, b & mask
                if value == mask:
                    self._partial = tag, value, 0
                    continue
            else:
                tag, value, shift = self._partial
                value += (b & 127) << shift
                if value >= 1 << 62 or (shift == 56 and b & 128):
                    raise ValueError(_ERROR)
                if b & 128:
                    self._partial = tag, value, shift + 7
                    continue
                self._partial = None
            self._respond(tag, value)

        # HFQpackInput.decoder_slice checks completability against respond,
        # not just integer syntax. A suffix can add any multiple of 2**shift
        # within the value bound. Cancellation can always finish with zero.
        if self._partial is not None:
            tag, value, shift = self._partial
            if tag == 0x80 and not any(
                value <= sid < (1 << 62) and (sid - value) % (1 << shift) == 0
                for sid in self._pending
            ):
                raise ValueError(_ERROR)
            if tag == 0 and value > self._inserted - self._known:
                raise ValueError(_ERROR)
