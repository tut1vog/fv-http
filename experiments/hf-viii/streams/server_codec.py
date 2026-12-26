"""Field block codecs. QPACK capacity and blocked-stream count both default to zero."""
from server_tables import HP, QP, CODES

SYMBOL = {code: i for i, code in enumerate(CODES)}


def unhuff(raw):
    value = bytearray()
    code = 1
    for b in raw:
        for bit in range(7, -1, -1):
            code = code * 2 + ((b >> bit) & 1)
            if code in SYMBOL:
                value.append(SYMBOL[code])  # 256 (EOS) raises ValueError
                code = 1
    if code > 255 or code & (code + 1):
        raise ValueError()
    return bytes(value)


class Cursor:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, count):
        start = self.pos
        if start + count > len(self.data):
            raise IndexError()
        self.pos += count
        return self.data[start:self.pos]

    def peek(self):
        return self.data[self.pos]

    def number(self, width):
        mask = (1 << width) - 1
        n = self.peek() & mask
        self.pos += 1
        if n == mask:
            for shift in range(0, 63, 7):
                b = self.peek()
                self.pos += 1
                n += (b & 127) << shift
                if b < 128:
                    return n
            raise ValueError()
        return n

    def literal(self, width=7):
        encoded = self.peek() & (1 << width)
        x = self.take(self.number(width))
        return unhuff(x) if encoded else bytes(x)

    def quic(self):
        width = 1 << (self.peek() >> 6)
        return int.from_bytes(self.take(width), 'big') & ((1 << (8 * width - 2)) - 1)


def number(n, width=7, flags=0):
    mask = (1 << width) - 1
    if n < mask:
        return bytes([flags | n])
    data = bytearray([flags | mask])
    n -= mask
    while n >= 128:
        data.append(128 | (n & 127))
        n >>= 7
    data.append(n)
    return bytes(data)


def encode(fields, q):
    data = bytearray(b'\0\0' if q else b'')
    for name, value in fields:
        data += number(len(name), 3, 32) if q else b'\0' + number(len(name))
        data += name + number(len(value)) + value
    return bytes(data)


class Decoder:
    def __init__(self):
        self.dynamic = []
        self.capacity = 4096

    def trim(self):
        while sum(32 + len(n) + len(v) for n, v in self.dynamic) > self.capacity:
            self.dynamic.pop()

    def lookup(self, index):
        if not index:
            raise ValueError()
        if index <= len(HP):
            return HP[index - 1]
        return self.dynamic[index - len(HP) - 1]

    def hpack(self, data):
        c = Cursor(data)
        fields = []
        while c.pos < len(data):
            b = c.peek()
            if b >= 128:
                fields.append(self.lookup(c.number(7)))
            elif 32 <= b < 64:
                self.capacity = c.number(5)
                if fields or self.capacity > 4096:
                    raise ValueError()
                self.trim()
            else:
                i = c.number(6 if b >= 64 else 4)
                name = self.lookup(i)[0] if i else c.literal()
                fields.append((name, c.literal()))
                if b >= 64:
                    self.dynamic.insert(0, fields[-1])
                    self.trim()
        return fields

    def qpack(self, data):
        c = Cursor(data)
        if c.number(8) != 0 or c.peek() >= 128:
            raise ValueError()
        c.number(7)
        fields = []
        while c.pos < len(data):
            b = c.peek()
            if b >= 192:
                fields.append(QP[c.number(6)])
            elif b & 0xd0 == 0x50:
                fields.append((QP[c.number(4)][0], c.literal()))
            elif 32 <= b < 64:
                fields.append((c.literal(3), c.literal()))
            else:
                raise ValueError()
        return fields
