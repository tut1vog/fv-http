"""Independent decoder B. Data from qpack_static and huff_table."""

from collections import deque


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

# Bit strings stored as integers with a leading 1 to retain code length.
_CODES = (
    0x3ff8, 0xffffd8, 0x1fffffe2, 0x1fffffe3, 0x1fffffe4, 0x1fffffe5, 0x1fffffe6,
    0x1fffffe7, 0x1fffffe8, 0x1ffffea, 0x7ffffffc, 0x1fffffe9, 0x1fffffea, 0x7ffffffd,
    0x1fffffeb, 0x1fffffec, 0x1fffffed, 0x1fffffee, 0x1fffffef, 0x1ffffff0, 0x1ffffff1,
    0x1ffffff2, 0x7ffffffe, 0x1ffffff3, 0x1ffffff4, 0x1ffffff5, 0x1ffffff6, 0x1ffffff7,
    0x1ffffff8, 0x1ffffff9, 0x1ffffffa, 0x1ffffffb, 0x54, 0x7f8, 0x7f9,
    0x1ffa, 0x3ff9, 0x55, 0x1f8, 0xffa, 0x7fa, 0x7fb,
    0x1f9, 0xffb, 0x1fa, 0x56, 0x57, 0x58, 0x20,
    0x21, 0x22, 0x59, 0x5a, 0x5b, 0x5c, 0x5d,
    0x5e, 0x5f, 0xdc, 0x1fb, 0xfffc, 0x60, 0x1ffb,
    0x7fc, 0x3ffa, 0x61, 0xdd, 0xde, 0xdf, 0xe0,
    0xe1, 0xe2, 0xe3, 0xe4, 0xe5, 0xe6, 0xe7,
    0xe8, 0xe9, 0xea, 0xeb, 0xec, 0xed, 0xee,
    0xef, 0xf0, 0xf1, 0xf2, 0x1fc, 0xf3, 0x1fd,
    0x3ffb, 0xffff0, 0x3ffc, 0x7ffc, 0x62, 0xfffd, 0x23,
    0x63, 0x24, 0x64, 0x25, 0x65, 0x66, 0x67,
    0x26, 0xf4, 0xf5, 0x68, 0x69, 0x6a, 0x27,
    0x6b, 0xf6, 0x6c, 0x28, 0x29, 0x6d, 0xf7,
    0xf8, 0xf9, 0xfa, 0xfb, 0xfffe, 0xffc, 0x7ffd,
    0x3ffd, 0x1ffffffc, 0x1fffe6, 0x7fffd2, 0x1fffe7, 0x1fffe8, 0x7fffd3,
    0x7fffd4, 0x7fffd5, 0xffffd9, 0x7fffd6, 0xffffda, 0xffffdb, 0xffffdc,
    0xffffdd, 0xffffde, 0x1ffffeb, 0xffffdf, 0x1ffffec, 0x1ffffed, 0x7fffd7,
    0xffffe0, 0x1ffffee, 0xffffe1, 0xffffe2, 0xffffe3, 0xffffe4, 0x3fffdc,
    0x7fffd8, 0xffffe5, 0x7fffd9, 0xffffe6, 0xffffe7, 0x1ffffef, 0x7fffda,
    0x3fffdd, 0x1fffe9, 0x7fffdb, 0x7fffdc, 0xffffe8, 0xffffe9, 0x3fffde,
    0xffffea, 0x7fffdd, 0x7fffde, 0x1fffff0, 0x3fffdf, 0x7fffdf, 0xffffeb,
    0xffffec, 0x3fffe0, 0x3fffe1, 0x7fffe0, 0x3fffe2, 0xffffed, 0x7fffe1,
    0xffffee, 0xffffef, 0x1fffea, 0x7fffe2, 0x7fffe3, 0x7fffe4, 0xfffff0,
    0x7fffe5, 0x7fffe6, 0xfffff1, 0x7ffffe0, 0x7ffffe1, 0x1fffeb, 0xffff1,
    0x7fffe7, 0xfffff2, 0x7fffe8, 0x3ffffec, 0x7ffffe2, 0x7ffffe3, 0x7ffffe4,
    0xfffffde, 0xfffffdf, 0x7ffffe5, 0x1fffff1, 0x3ffffed, 0xffff2, 0x3fffe3,
    0x7ffffe6, 0xfffffe0, 0xfffffe1, 0x7ffffe7, 0xfffffe2, 0x1fffff2, 0x3fffe4,
    0x3fffe5, 0x7ffffe8, 0x7ffffe9, 0x1ffffffd, 0xfffffe3, 0xfffffe4, 0xfffffe5,
    0x1fffec, 0x1fffff3, 0x1fffed, 0x3fffe6, 0x7fffe9, 0x3fffe7, 0x3fffe8,
    0xfffff3, 0x7fffea, 0x7fffeb, 0x3ffffee, 0x3ffffef, 0x1fffff4, 0x1fffff5,
    0x7ffffea, 0xfffff4, 0x7ffffeb, 0xfffffe6, 0x7ffffec, 0x7ffffed, 0xfffffe7,
    0xfffffe8, 0xfffffe9, 0xfffffea, 0xfffffeb, 0x1ffffffe, 0xfffffec, 0xfffffed,
    0xfffffee, 0xfffffef, 0xffffff0, 0x7ffffee, 0x7fffffff,
)
_SYMBOLS = {code: symbol for symbol, code in enumerate(_CODES)}
_FAILED = "QPACK_DECOMPRESSION_FAILED"
_ENCODER = "QPACK_ENCODER_STREAM_ERROR"


class _Incomplete(Exception):
    """The input prefix ends inside an integer or literal."""


def _can_finish(code, bits, room):
    # From the root, 0..7 padding bits and the available symbol lengths
    # cover every length through 30*room + 7 (including zero symbols).
    if room < 0:
        return False
    if code == 1:
        return bits <= 30 * room + 7
    if code & (code + 1) == 0 and code.bit_length() - 1 + bits <= 7:
        return True
    for leaf in _CODES[:-1]:
        extra = leaf.bit_length() - code.bit_length()
        if 0 < extra <= bits and leaf >> extra == code:
            if room and bits - extra <= 30 * (room - 1) + 7:
                return True
    return False


def _huffman(data, error, missing=0, room=None):
    result = bytearray()
    code = 1
    for octet in data:
        for shift in range(7, -1, -1):
            code = (code << 1) | ((octet >> shift) & 1)
            symbol = _SYMBOLS.get(code)
            if symbol is not None:
                if symbol == 256:
                    raise ValueError(error)
                result.append(symbol)
                code = 1
            elif code >= 1 << 30:
                raise ValueError(error)
    if missing:
        if room is not None and not _can_finish(code, 8 * missing, room - len(result)):
            raise ValueError(error)
        raise _Incomplete
    if code > 255 or code & (code + 1):
        raise ValueError(error)
    return bytes(result)


class _Reader:
    def __init__(self, data, error):
        self.data = data
        self.pos = 0
        self.error = error

    def peek(self):
        if self.pos == len(self.data):
            raise _Incomplete
        return self.data[self.pos]

    def number(self, width, possible=None):
        mask = (1 << width) - 1
        value = self.peek() & mask
        self.pos += 1
        if value < mask:
            return value
        for shift in range(0, 63, 7):
            if self.pos == len(self.data) and possible is not None:
                if not possible(value, 1 << shift):
                    raise ValueError(self.error)
            part = self.peek()
            self.pos += 1
            value += (part & 127) << shift
            if value >= 1 << 62:
                raise ValueError(self.error)
            if part < 128:
                return value
        raise ValueError(self.error)

    def literal(self, width=7, room=None):
        if room is not None and room < 0:
            raise ValueError(self.error)
        packed = self.peek() & (1 << width)

        def fits(length, step):
            if room is None:
                return True
            return 8 * length <= 30 * room + 7 if packed else length <= room

        length = self.number(width, fits)
        if not fits(length, 1):
            raise ValueError(self.error)
        end = self.pos + length
        if end > len(self.data):
            if packed and room is not None:
                _huffman(self.data[self.pos:], self.error, end - len(self.data), room)
            raise _Incomplete
        data = self.data[self.pos:end]
        self.pos = end
        return _huffman(data, self.error) if packed else bytes(data)


def _emit(tag, width, value):
    mask = (1 << width) - 1
    if value < mask:
        return bytes([tag | value])
    data = bytearray([tag | mask])
    value -= mask
    while value >= 128:
        data.append(128 | (value & 127))
        value >>= 7
    data.append(value)
    return bytes(data)


def _before(base, index, static):
    if static:
        return _STATIC[index] if index < len(_STATIC) else None
    return base - index - 1


def _line(reader, base):
    # Source is a literal name, a static pair, or an absolute dynamic index.
    # Defer table lookups until delivery, including invalid references.
    h = reader.peek()
    if h & 128:
        return _before(base, reader.number(6), h & 64), None, False
    if h & 64:
        source = _before(base, reader.number(4), h & 16)
        return source, reader.literal(), bool(h & 32)
    if h & 32:
        return reader.literal(3), reader.literal(), bool(h & 16)
    if h & 16:
        return base + reader.number(4), None, False
    return base + reader.number(3), reader.literal(), bool(h & 8)


def _cost(pair):
    return 32 + len(pair[0]) + len(pair[1])


class Decoder:
    def __init__(self, max_capacity, blocked_streams):
        self.maximum = max_capacity
        self.limit = blocked_streams
        self.capacity = self.used = self.total = self.reported = 0
        self.table = {}
        self.pending = {}
        self.buffer = bytearray()

    def _trim(self, limit):
        while self.used > limit:
            oldest = self.total - len(self.table)
            self.used -= _cost(self.table.pop(oldest))

    def _reference(self, index, static=False):
        if static:
            if index >= len(_STATIC):
                raise ValueError(_ENCODER)
            return _STATIC[index]
        pair = self.table.get(self.total - index - 1)
        if pair is None:
            raise ValueError(_ENCODER)
        return pair

    def _instruction(self, reader):
        h = reader.peek()
        if h & 128:
            static = h & 64

            def possible_name(low, step):
                # A continued index can select any fitting congruent row.
                count = len(_STATIC) if static else len(self.table)
                return any(32 + len(self._reference(i, static)[0]) <= self.capacity
                           for i in range(low, min(count, 1 << 62), step))

            name, _ = self._reference(reader.number(6, possible_name), static)
            pair = name, reader.literal(room=self.capacity - 32 - len(name))
        elif h & 64:
            name = reader.literal(5, self.capacity - 32)
            pair = name, reader.literal(room=self.capacity - 32 - len(name))
        elif h & 32:
            capacity = reader.number(5, lambda low, step: low <= self.maximum)
            if capacity > self.maximum:
                raise ValueError(_ENCODER)
            self.capacity = capacity
            self._trim(capacity)
            return
        else:
            pair = self._reference(reader.number(5, lambda low, step: low < len(self.table)))

        size = _cost(pair)
        if size > self.capacity:
            raise ValueError(_ENCODER)
        self._trim(self.capacity - size)
        self.table[self.total] = pair
        self.total += 1
        self.used += size

    def _required(self, encoded):
        if encoded == 0:
            return 0
        slots = self.maximum // 32
        period = 2 * slots
        if encoded > period:
            raise ValueError(_FAILED)
        bound = self.total + slots
        result = bound - (bound - (encoded - 1)) % period
        if result <= 0:
            raise ValueError(_FAILED)
        return result

    def _expand(self, required, lines):
        fields = []
        needed = 0
        for source, value, never in lines:
            if isinstance(source, int):
                needed = max(needed, source + 1)
                source = self.table.get(source)
            if source is None:
                raise ValueError(_FAILED)
            if isinstance(source, bytes):
                name = source
            else:
                name, original = source
                if value is None:
                    value = original
            fields.append((name, value, never))
        if needed != required:  # decode_section with reject_high = true
            raise ValueError(_FAILED)
        return fields

    def _drain(self, feedback, deliveries):
        for stream, queue in list(self.pending.items()):
            while queue and queue[0][0] <= self.total:
                required, lines = queue.popleft()
                deliveries.append((stream, self._expand(required, lines)))
                if required:
                    feedback.extend(_emit(128, 7, stream))
                    self.reported = max(self.reported, required)
            if not queue:
                del self.pending[stream]

    def section(self, stream_id, section_bytes):
        reader = _Reader(section_bytes, _FAILED)
        try:
            required = self._required(reader.number(8))
            negative = reader.peek() & 128
            delta = reader.number(7)
            base = required - delta - 1 if negative else required + delta
            if base < 0:
                raise ValueError(_FAILED)
            lines = []
            while reader.pos < len(reader.data):
                lines.append(_line(reader, base))
        except _Incomplete:
            raise ValueError(_FAILED) from None

        # Previous calls drained every ready head, so each remaining
        # stream already occupies exactly one blocked-stream slot.
        if (required > self.total and stream_id not in self.pending
                and len(self.pending) >= self.limit):
            raise ValueError(_FAILED)
        self.pending.setdefault(stream_id, deque()).append((required, lines))
        feedback, deliveries = bytearray(), []
        self._drain(feedback, deliveries)
        return bytes(feedback), deliveries

    def receive(self, encoder_stream_bytes):
        self.buffer.extend(encoder_stream_bytes)
        reader = _Reader(self.buffer, _ENCODER)
        feedback, deliveries = bytearray(), []
        complete = 0
        while reader.pos < len(self.buffer):
            try:
                self._instruction(reader)
            except _Incomplete:
                break
            complete = reader.pos
            if self.pending:
                self._drain(feedback, deliveries)
        del self.buffer[:complete]
        if self.total > self.reported:
            feedback.extend(_emit(0, 6, self.total - self.reported))
            self.reported = self.total
        return bytes(feedback), deliveries

    def cancel(self, stream_id):
        self.pending.pop(stream_id, None)
        return (_emit(64, 6, stream_id) if self.maximum else b""), []
