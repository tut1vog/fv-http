"""One HPACK receive context per direction."""

from collections import deque

_ERROR = 9

# HpackTables.static_table and huff_table in source order.
_STATIC = (
    (b':authority', b''),
    (b':method', b'GET'),
    (b':method', b'POST'),
    (b':path', b'/'),
    (b':path', b'/index.html'),
    (b':scheme', b'http'),
    (b':scheme', b'https'),
    (b':status', b'200'),
    (b':status', b'204'),
    (b':status', b'206'),
    (b':status', b'304'),
    (b':status', b'400'),
    (b':status', b'404'),
    (b':status', b'500'),
    (b'accept-charset', b''),
    (b'accept-encoding', b'gzip, deflate'),
    (b'accept-language', b''),
    (b'accept-ranges', b''),
    (b'accept', b''),
    (b'access-control-allow-origin', b''),
    (b'age', b''),
    (b'allow', b''),
    (b'authorization', b''),
    (b'cache-control', b''),
    (b'content-disposition', b''),
    (b'content-encoding', b''),
    (b'content-language', b''),
    (b'content-length', b''),
    (b'content-location', b''),
    (b'content-range', b''),
    (b'content-type', b''),
    (b'cookie', b''),
    (b'date', b''),
    (b'etag', b''),
    (b'expect', b''),
    (b'expires', b''),
    (b'from', b''),
    (b'host', b''),
    (b'if-match', b''),
    (b'if-modified-since', b''),
    (b'if-none-match', b''),
    (b'if-range', b''),
    (b'if-unmodified-since', b''),
    (b'last-modified', b''),
    (b'link', b''),
    (b'location', b''),
    (b'max-forwards', b''),
    (b'proxy-authenticate', b''),
    (b'proxy-authorization', b''),
    (b'range', b''),
    (b'referer', b''),
    (b'refresh', b''),
    (b'retry-after', b''),
    (b'server', b''),
    (b'set-cookie', b''),
    (b'strict-transport-security', b''),
    (b'transfer-encoding', b''),
    (b'user-agent', b''),
    (b'vary', b''),
    (b'via', b''),
    (b'www-authenticate', b''),
)

_CODES = (
    '1111111111000', '11111111111111111011000', '1111111111111111111111100010', '1111111111111111111111100011',
    '1111111111111111111111100100', '1111111111111111111111100101', '1111111111111111111111100110', '1111111111111111111111100111',
    '1111111111111111111111101000', '111111111111111111101010', '111111111111111111111111111100', '1111111111111111111111101001',
    '1111111111111111111111101010', '111111111111111111111111111101', '1111111111111111111111101011', '1111111111111111111111101100',
    '1111111111111111111111101101', '1111111111111111111111101110', '1111111111111111111111101111', '1111111111111111111111110000',
    '1111111111111111111111110001', '1111111111111111111111110010', '111111111111111111111111111110', '1111111111111111111111110011',
    '1111111111111111111111110100', '1111111111111111111111110101', '1111111111111111111111110110', '1111111111111111111111110111',
    '1111111111111111111111111000', '1111111111111111111111111001', '1111111111111111111111111010', '1111111111111111111111111011',
    '010100', '1111111000', '1111111001', '111111111010',
    '1111111111001', '010101', '11111000', '11111111010',
    '1111111010', '1111111011', '11111001', '11111111011',
    '11111010', '010110', '010111', '011000',
    '00000', '00001', '00010', '011001',
    '011010', '011011', '011100', '011101',
    '011110', '011111', '1011100', '11111011',
    '111111111111100', '100000', '111111111011', '1111111100',
    '1111111111010', '100001', '1011101', '1011110',
    '1011111', '1100000', '1100001', '1100010',
    '1100011', '1100100', '1100101', '1100110',
    '1100111', '1101000', '1101001', '1101010',
    '1101011', '1101100', '1101101', '1101110',
    '1101111', '1110000', '1110001', '1110010',
    '11111100', '1110011', '11111101', '1111111111011',
    '1111111111111110000', '1111111111100', '11111111111100', '100010',
    '111111111111101', '00011', '100011', '00100',
    '100100', '00101', '100101', '100110',
    '100111', '00110', '1110100', '1110101',
    '101000', '101001', '101010', '00111',
    '101011', '1110110', '101100', '01000',
    '01001', '101101', '1110111', '1111000',
    '1111001', '1111010', '1111011', '111111111111110',
    '11111111100', '11111111111101', '1111111111101', '1111111111111111111111111100',
    '11111111111111100110', '1111111111111111010010', '11111111111111100111', '11111111111111101000',
    '1111111111111111010011', '1111111111111111010100', '1111111111111111010101', '11111111111111111011001',
    '1111111111111111010110', '11111111111111111011010', '11111111111111111011011', '11111111111111111011100',
    '11111111111111111011101', '11111111111111111011110', '111111111111111111101011', '11111111111111111011111',
    '111111111111111111101100', '111111111111111111101101', '1111111111111111010111', '11111111111111111100000',
    '111111111111111111101110', '11111111111111111100001', '11111111111111111100010', '11111111111111111100011',
    '11111111111111111100100', '111111111111111011100', '1111111111111111011000', '11111111111111111100101',
    '1111111111111111011001', '11111111111111111100110', '11111111111111111100111', '111111111111111111101111',
    '1111111111111111011010', '111111111111111011101', '11111111111111101001', '1111111111111111011011',
    '1111111111111111011100', '11111111111111111101000', '11111111111111111101001', '111111111111111011110',
    '11111111111111111101010', '1111111111111111011101', '1111111111111111011110', '111111111111111111110000',
    '111111111111111011111', '1111111111111111011111', '11111111111111111101011', '11111111111111111101100',
    '111111111111111100000', '111111111111111100001', '1111111111111111100000', '111111111111111100010',
    '11111111111111111101101', '1111111111111111100001', '11111111111111111101110', '11111111111111111101111',
    '11111111111111101010', '1111111111111111100010', '1111111111111111100011', '1111111111111111100100',
    '11111111111111111110000', '1111111111111111100101', '1111111111111111100110', '11111111111111111110001',
    '11111111111111111111100000', '11111111111111111111100001', '11111111111111101011', '1111111111111110001',
    '1111111111111111100111', '11111111111111111110010', '1111111111111111101000', '1111111111111111111101100',
    '11111111111111111111100010', '11111111111111111111100011', '11111111111111111111100100', '111111111111111111111011110',
    '111111111111111111111011111', '11111111111111111111100101', '111111111111111111110001', '1111111111111111111101101',
    '1111111111111110010', '111111111111111100011', '11111111111111111111100110', '111111111111111111111100000',
    '111111111111111111111100001', '11111111111111111111100111', '111111111111111111111100010', '111111111111111111110010',
    '111111111111111100100', '111111111111111100101', '11111111111111111111101000', '11111111111111111111101001',
    '1111111111111111111111111101', '111111111111111111111100011', '111111111111111111111100100', '111111111111111111111100101',
    '11111111111111101100', '111111111111111111110011', '11111111111111101101', '111111111111111100110',
    '1111111111111111101001', '111111111111111100111', '111111111111111101000', '11111111111111111110011',
    '1111111111111111101010', '1111111111111111101011', '1111111111111111111101110', '1111111111111111111101111',
    '111111111111111111110100', '111111111111111111110101', '11111111111111111111101010', '11111111111111111110100',
    '11111111111111111111101011', '111111111111111111111100110', '11111111111111111111101100', '11111111111111111111101101',
    '111111111111111111111100111', '111111111111111111111101000', '111111111111111111111101001', '111111111111111111111101010',
    '111111111111111111111101011', '1111111111111111111111111110', '111111111111111111111101100', '111111111111111111111101101',
    '111111111111111111111101110', '111111111111111111111101111', '111111111111111111111110000', '11111111111111111111101110',
    '111111111111111111111111111111',
)


def _build_tree():
    root = {}
    for symbol, code in enumerate(_CODES):
        node = root
        for bit in code[:-1]:
            node = node.setdefault(int(bit), {})
        node[int(code[-1])] = symbol
    return root


_TREE = _build_tree()


def _huffman(data):
    output = bytearray()
    node = _TREE
    depth = 0
    ones = True
    for octet in data:
        for shift in range(7, -1, -1):
            bit = (octet >> shift) & 1
            node = node.get(bit)
            if node is None or node == 256:
                raise ValueError(_ERROR)
            if isinstance(node, int):
                output.append(node)
                node = _TREE
                depth = 0
                ones = True
            else:
                depth += 1
                ones = ones and bit == 1
    if depth > 7 or not ones:
        raise ValueError(_ERROR)
    return bytes(output)


class _Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def octet(self):
        if self.pos == len(self.data):
            raise ValueError(_ERROR)
        self.pos += 1
        return self.data[self.pos - 1]

    def integer(self, first, width):
        mask = (1 << width) - 1
        value = first & mask
        if value < mask:
            return value
        # HFH2Compression.limits16 counts the initial byte too.
        for shift in range(0, 15 * 7, 7):
            b = self.octet()
            value += (b & 127) << shift
            if value > 0xffffffff:
                raise ValueError(_ERROR)
            if b < 128:
                return value
        raise ValueError(_ERROR)

    def literal(self):
        first = self.octet()
        size = self.integer(first, 7)
        end = self.pos + size
        if end > len(self.data):
            raise ValueError(_ERROR)
        raw = self.data[self.pos:end]
        self.pos = end
        return _huffman(raw) if first & 128 else bytes(raw)


class Decoder:
    def __init__(self):
        self._capacity = self._maximum = self._low = 4096
        self._entries = deque()
        self._used = 0
        self._buffer = bytearray()

    def settings(self, maximum):
        self._maximum = maximum
        self._low = min(self._low, maximum)

    def _lookup(self, index):
        if not 1 <= index <= len(_STATIC) + len(self._entries):
            raise ValueError(_ERROR)
        if index <= len(_STATIC):
            return _STATIC[index - 1]
        return self._entries[index - len(_STATIC) - 1]

    def _fit(self):
        while self._used > self._capacity:
            name, value = self._entries.pop()
            self._used -= 32 + len(name) + len(value)

    def feed(self, fragment, final):
        self._buffer.extend(fragment)
        if not final:
            return None
        reader = _Reader(self._buffer)
        self._buffer = bytearray()
        fields = []
        shrink = self._low < self._capacity
        while reader.pos < len(reader.data):
            first = reader.octet()
            if 0x20 <= first < 0x40:
                size = reader.integer(first, 5)
                if fields or size > self._maximum or (shrink and size > self._low):
                    raise ValueError(_ERROR)
                self._capacity = size
                self._fit()
                shrink = False
                continue
            if shrink:
                raise ValueError(_ERROR)
            if first & 0x80:
                name, value = self._lookup(reader.integer(first, 7))
                fields.append((name, value, False))
                continue
            incremental = bool(first & 0x40)
            index = reader.integer(first, 6 if incremental else 4)
            name = self._lookup(index)[0] if index else reader.literal()
            value = reader.literal()
            fields.append((name, value, not incremental and bool(first & 0x10)))
            if incremental:
                self._entries.appendleft((name, value))
                self._used += 32 + len(name) + len(value)
                self._fit()
        if shrink:
            raise ValueError(_ERROR)
        self._low = self._maximum
        return fields
