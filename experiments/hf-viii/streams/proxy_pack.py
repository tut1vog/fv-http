"""Codecs for a never-indexing sender and a zero-capacity QPACK receiver."""
if __package__:
    from .proxy_tables import CODES, HP, QP
else:
    from proxy_tables import CODES, HP, QP

HUFF = {(len(c), int(c, 2)): i for i, c in enumerate(CODES)}


def huffman(raw):
    out = bytearray()
    code = bits = 0
    for c in raw:
        for k in range(7, -1, -1):
            bits += 1
            code = code * 2 + ((c >> k) & 1)
            symbol = HUFF.get((bits, code))
            if symbol is not None:
                out.append(symbol)  # EOS (256) fails
                code = bits = 0
            elif bits >= 30:
                raise ValueError()
    if bits > 7 or code != (1 << bits) - 1:
        raise ValueError()
    return bytes(out)


def integer(n, width, flags=0):
    mask = (1 << width) - 1
    out = bytearray([flags | min(n, mask)])
    if n >= mask:
        n -= mask
        while n >= 128:
            out.append(128 | (n & 127))
            n >>= 7
        out.append(n)
    return bytes(out)


def pack(version, fields):
    out = bytearray(b'\0\0' if version == 3 else b'')
    for name, value in fields:
        if version == 3:
            out.extend(integer(len(name), 3, 48))
        else:
            out.extend(b'\x10' + integer(len(name), 7))
        out.extend(name)
        out.extend(integer(len(value), 7))
        out.extend(value)
    return bytes(out)


class Reader:
    def __init__(self, raw):
        self.raw = raw
        self.pos = 0

    def number(self, width):
        mask = (1 << width) - 1
        n = self.raw[self.pos] & mask
        self.pos += 1
        if n == mask:
            for shift in range(0, 63, 7):
                b = self.raw[self.pos]
                self.pos += 1
                n += (b & 127) << shift
                if b < 128:
                    return n
            raise ValueError()
        return n

    def literal(self, width=7):
        compressed = self.raw[self.pos] & (1 << width)
        size = self.number(width)
        value = self.raw[self.pos:self.pos + size]
        self.pos += size
        if len(value) != size:
            raise ValueError()
        return huffman(value) if compressed else value

    def qpack(self):
        if self.number(8) != 0 or self.raw[self.pos] & 128:
            raise ValueError()
        self.number(7)  # unsigned base delta has no effect on static references
        while self.pos < len(self.raw):
            first = self.raw[self.pos]
            if first >= 192:
                yield QP[self.number(6)]
            elif 64 <= first < 128 and first & 16:
                yield QP[self.number(4)][0], self.literal()
            elif 32 <= first < 64:
                yield self.literal(3), self.literal()
            else:
                raise ValueError()


class Decoder:
    def __init__(self):
        self.rows = []
        self.capacity = 4096

    def fit(self):
        free = self.capacity
        for i, (name, value) in enumerate(self.rows):
            free -= 32 + len(name) + len(value)
            if free < 0:
                del self.rows[i:]
                break

    def lookup(self, n):
        if n == 0:
            raise ValueError()
        return HP[n-1] if n <= len(HP) else self.rows[n-len(HP)-1]

    def decode(self, version, raw):
        r = Reader(raw)
        try:
            if version == 3:
                return list(r.qpack())
            fields = []
            while r.pos < len(raw):
                first = raw[r.pos]
                if first >= 128:
                    fields.append(self.lookup(r.number(7)))
                elif 32 <= first < 64:
                    self.capacity = r.number(5)
                    if fields or self.capacity > 4096:
                        raise ValueError()
                    self.fit()
                else:
                    inc = first >= 64
                    idx = r.number(6 if inc else 4)
                    name = self.lookup(idx)[0] if idx else r.literal()
                    field = name, r.literal()
                    if inc:
                        self.rows.insert(0, field)
                        self.fit()
                    fields.append(field)
            return fields
        except (ValueError, IndexError, OverflowError):
            error = 'COMPRESSION_ERROR' if version == 2 else 'QPACK_DECOMPRESSION_FAILED'
            raise ValueError('connection ' + error) from None
