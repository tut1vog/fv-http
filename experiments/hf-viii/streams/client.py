"""Byte-stream client for the independent experiment."""

# Constants from HpackTables.static_table, QpackStatic.qpack_static and
# HpackTables.huff_table (a leading sentinel one preserves bit lengths).
HP = (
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
QP = (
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
CODES = (
    16376, 16777176, 536870882, 536870883, 536870884, 536870885, 536870886,
    536870887, 536870888, 33554410, 2147483644, 536870889, 536870890, 2147483645,
    536870891, 536870892, 536870893, 536870894, 536870895, 536870896, 536870897,
    536870898, 2147483646, 536870899, 536870900, 536870901, 536870902, 536870903,
    536870904, 536870905, 536870906, 536870907, 84, 2040, 2041,
    8186, 16377, 85, 504, 4090, 2042, 2043,
    505, 4091, 506, 86, 87, 88, 32,
    33, 34, 89, 90, 91, 92, 93,
    94, 95, 220, 507, 65532, 96, 8187,
    2044, 16378, 97, 221, 222, 223, 224,
    225, 226, 227, 228, 229, 230, 231,
    232, 233, 234, 235, 236, 237, 238,
    239, 240, 241, 242, 508, 243, 509,
    16379, 1048560, 16380, 32764, 98, 65533, 35,
    99, 36, 100, 37, 101, 102, 103,
    38, 244, 245, 104, 105, 106, 39,
    107, 246, 108, 40, 41, 109, 247,
    248, 249, 250, 251, 65534, 4092, 32765,
    16381, 536870908, 2097126, 8388562, 2097127, 2097128, 8388563,
    8388564, 8388565, 16777177, 8388566, 16777178, 16777179, 16777180,
    16777181, 16777182, 33554411, 16777183, 33554412, 33554413, 8388567,
    16777184, 33554414, 16777185, 16777186, 16777187, 16777188, 4194268,
    8388568, 16777189, 8388569, 16777190, 16777191, 33554415, 8388570,
    4194269, 2097129, 8388571, 8388572, 16777192, 16777193, 4194270,
    16777194, 8388573, 8388574, 33554416, 4194271, 8388575, 16777195,
    16777196, 4194272, 4194273, 8388576, 4194274, 16777197, 8388577,
    16777198, 16777199, 2097130, 8388578, 8388579, 8388580, 16777200,
    8388581, 8388582, 16777201, 134217696, 134217697, 2097131, 1048561,
    8388583, 16777202, 8388584, 67108844, 134217698, 134217699, 134217700,
    268435422, 268435423, 134217701, 33554417, 67108845, 1048562, 4194275,
    134217702, 268435424, 268435425, 134217703, 268435426, 33554418, 4194276,
    4194277, 134217704, 134217705, 536870909, 268435427, 268435428, 268435429,
    2097132, 33554419, 2097133, 4194278, 8388585, 4194279, 4194280,
    16777203, 8388586, 8388587, 67108846, 67108847, 33554420, 33554421,
    134217706, 16777204, 134217707, 268435430, 134217708, 134217709, 268435431,
    268435432, 268435433, 268435434, 268435435, 536870910, 268435436, 268435437,
    268435438, 268435439, 268435440, 134217710, 2147483647,
)

HUFF = {code: i for i, code in enumerate(CODES)}
AUTHORITY = b'example.org'
CL = b'content-length'
TE = b'transfer-encoding'
HOP = {TE, b'connection', b'proxy-connection', b'keep-alive', b'upgrade'}
CRLF = b'\r\n'
MAX_WIN = (1 << 31) - 1
DEFAULT_WIN = 65535
RESET_CODES = {"PROTOCOL_ERROR": 1, "FLOW_CONTROL_ERROR": 3, "FRAME_SIZE_ERROR": 6}


def check(ok, code='PROTOCOL_ERROR', sid=None):
    if not ok:
        raise ValueError(code, 'connection' if sid is None else 'stream', sid)


def uint(data):
    return int.from_bytes(data, 'big')


def vi(n):
    for k, width in enumerate((1, 2, 4, 8)):
        shift = 8 * width - 2
        if n < 1 << shift:
            return (n | k << shift).to_bytes(width, 'big')
    raise ValueError('integer too large')


def prefix(n, width, flags=0):
    mask = (1 << width) - 1
    if n < mask:
        return bytes([flags | n])
    out = bytearray([flags | mask])
    n -= mask
    while n >= 128:
        out.append(128 | (n & 127))
        n >>= 7
    out.append(n)
    return bytes(out)


def literal(data, width=7, flags=0):
    return prefix(len(data), width, flags) + data


def unhuff(data):
    out = bytearray()
    key = 1
    for b in data:
        for shift in range(7, -1, -1):
            key = (key << 1) | ((b >> shift) & 1)
            if key in HUFF:
                out.append(HUFF[key])
                key = 1
            elif key.bit_length() > 31:
                raise ValueError()
    if key > 255 or key & (key + 1):
        raise ValueError()
    return bytes(out)


class Cursor:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def more(self):
        return self.pos < len(self.data)

    def peek(self):
        return self.data[self.pos]

    def take(self, n):
        p = self.pos
        if p + n > len(self.data):
            raise IndexError()
        self.pos += n
        return bytes(self.data[p:self.pos])

    def var(self):
        n = 1 << (self.peek() >> 6)
        return uint(self.take(n)) & ((1 << (8*n-2)) - 1)

    def num(self, bits):
        mask = (1 << bits) - 1
        value = self.peek() & mask
        self.pos += 1
        if value == mask:
            for shift in range(0, 63, 7):
                b = self.peek()
                self.pos += 1
                value += (b & 127) << shift
                if b < 128:
                    break
            else:
                raise ValueError()
        return value

    def string(self, bits=7):
        h = self.peek() & (1 << bits)
        raw = self.take(self.num(bits))
        return unhuff(raw) if h else raw


class Hpack:
    def __init__(self):
        self.dynamic = []
        self.limit = 4096
        self.used = 0
        self.peer_limit = 4096
        self.low = None

    def resize(self, n):
        if n != self.peer_limit:
            self.low = n if self.low is None else min(self.low, n)
        self.peer_limit = n

    def encode(self, fields):
        # Never store anything at the encoder. Honor capacity reductions.
        out = bytearray()
        if self.low is not None:
            out.extend(prefix(self.low, 5, 32))
            if self.low != self.peer_limit:
                out.extend(prefix(self.peer_limit, 5, 32))
            self.low = None
        for name, value in fields:
            out.extend(b'\x10' + literal(name) + literal(value))
        return bytes(out)

    def lookup(self, i):
        if not i:
            raise ValueError()
        if i <= len(HP):
            return HP[i-1]
        return self.dynamic[i-len(HP)-1]

    def decode(self, block):
        c = Cursor(block)
        fields = []
        while c.more():
            b = c.peek()
            if b & 128:
                fields.append(self.lookup(c.num(7)))
            elif 32 <= b < 64:
                self.limit = c.num(5)
                if fields or self.limit > 4096:
                    raise ValueError()
            else:
                i = c.num(6 if b & 64 else 4)
                name = self.lookup(i)[0] if i else c.string()
                value = c.string()
                fields.append((name, value))
                if b & 64:
                    self.dynamic.insert(0, fields[-1])
                    self.used += 32 + len(name) + len(value)
            while self.used > self.limit:
                name, value = self.dynamic.pop()
                self.used -= 32 + len(name) + len(value)
        return fields


def qdecode(block):
    c = Cursor(block)
    if c.num(8) or c.peek() & 128:
        raise ValueError()
    c.num(7)
    fields = []
    while c.more():
        b = c.peek()
        if b >= 192:
            fields.append(QP[c.num(6)])
        elif 64 <= b < 128 and b & 16:
            fields.append((QP[c.num(4)][0], c.string()))
        elif 32 <= b < 64:
            fields.append((c.string(3), c.string()))
        else:
            raise ValueError()
    return fields


def qencode(fields):
    return b'\0\0' + b''.join(literal(n, 3, 48) + literal(v) for n, v in fields)


def frame(typ, flags=0, sid=0, data=b''):
    return len(data).to_bytes(3, 'big') + bytes([typ, flags]) + sid.to_bytes(4, 'big') + data


def h3(typ, data):
    return vi(typ) + vi(len(data)) + data


def tcp(data):
    return [(None, bytes(data), 'open')] if data else []


def token(name):
    return bool(name) and all(48 <= b <= 57 or 65 <= b <= 90 or 97 <= b <= 122
                              or b in b"!#$%&'*+-.^_`|~" for b in name)


def origin(target):
    if not target.startswith(b'/'):
        return False
    i = 0
    while i < len(target):
        if target[i] == 37:
            pair = target[i+1:i+3]
            if len(pair) != 2 or any(b not in b'0123456789abcdefABCDEF' for b in pair):
                return False
            i += 3
        elif target[i:i+1].isalnum() or target[i] in b"-._~!$&'()*+,;=:@/?":
            i += 1
        else:
            return False
    return True


def valid(n, v):
    return token(n) and v.strip(b' \t') == v and all(b == 9 or b >= 32 and b != 127 for b in v)


def values(fields, key):
    return [v for n, v in fields if n.lower() == key]


def items(fields, key):
    return [x.strip(b' \t').lower() for v in values(fields, key) for x in v.split(b',')]


def length(fields, error, sid):
    parts = items(fields, CL)
    if not parts:
        return None
    check(all(p.isdigit() and len(p) <= 64 for p in parts), error, sid)
    lengths = set(map(int, parts))
    check(len(lengths) == 1, error, sid)
    return lengths.pop()


class Reply:
    def __init__(self, number, method, version, sid):
        self.number = number
        self.method = method
        self.sid = sid
        self.v = version
        self.code = 'H3_MESSAGE_ERROR' if version == 3 else 'PROTOCOL_ERROR'
        self.status = None
        self.trailers = False
        self.data = bytearray()

    def require(self, test):
        check(test, self.code, self.sid)

    def headers(self, fields, replies, fin=False):
        trailer = self.status is not None
        self.require(not self.trailers)
        if not trailer:
            self.require(fields and fields[0][0] == b':status')
            status = fields[0][1]
            self.require(len(status) == 3 and status.isdigit() and 100 <= int(status) < 600 and status != b'101')
            fields = fields[1:]
        self.require(all(valid(n, v) and n == n.lower() and n not in HOP and n != b'te'
                         for n, v in fields))
        if trailer:
            self.require((self.v == 3 or fin) and not values(fields, CL))
            self.trailers = True
            return
        self.expected = length(fields, self.code, self.sid)
        if int(status) < 200:
            self.require(not fin)
            replies.append((self.number, int(status), fields, b''))
            return
        self.status = int(status)
        self.fields = fields
        if self.method == b'HEAD' or self.status in (204, 304):
            self.expected = 0

    def add(self, data):
        self.require(self.status and not self.trailers)
        self.data.extend(data)
        self.require(self.expected is None or len(self.data) <= self.expected)

    def finish(self, replies):
        self.require(self.status and (self.expected is None or self.expected == len(self.data)))
        replies.append((self.number, self.status, self.fields, bytes(self.data)))


def lines(raw):
    fields = []
    for line in raw:
        n, sep, v = line.partition(b':')
        v = v.strip(b' \t')
        check(sep and valid(n, v), 'invalid HTTP/1 field')
        fields.append((n, v))
    return fields


def chunk_size(line):
    i = 0

    def whitespace():
        nonlocal i
        while i < len(line) and line[i] in b' \t':
            i += 1

    def word():
        nonlocal i
        start = i
        while i < len(line) and token(line[i:i+1]):
            i += 1
        check(i > start, 'invalid chunk extension')

    while i < len(line) and line[i] in b'0123456789abcdefABCDEF':
        i += 1
    check(i, 'invalid chunk size')
    size = int(line[:i], 16)
    while i < len(line):
        whitespace()
        check(line[i:i+1] == b';', 'invalid chunk extension')
        i += 1
        whitespace()
        word()
        saved = i
        whitespace()
        if line[i:i+1] != b'=':
            i = saved
            continue
        i += 1
        whitespace()
        if line[i:i+1] != b'"':
            word()
            continue
        i += 1
        while i < len(line) and line[i] != 34:
            if line[i] == 92:
                i += 1
            check(i < len(line) and (line[i] == 9 or line[i] >= 32 and line[i] != 127),
                  'invalid quoted string')
            i += 1
        check(i < len(line), 'unclosed quoted string')
        i += 1
    return size


def chunked(buf, p):
    body = bytearray()
    while True:
        e = buf.find(CRLF, p)
        if e < 0:
            return
        n = chunk_size(buf[p:e])
        p = e + 2
        if not n:
            while True:
                e = buf.find(CRLF, p)
                if e < 0:
                    return
                if e == p:
                    return bytes(body), p+2
                lines([bytes(buf[p:e])])
                p = e + 2
        if p + n + 2 > len(buf):
            return
        check(buf[p+n:p+n+2] == CRLF, 'bad chunk ending')
        body.extend(buf[p:p+n])
        p += n + 2


class Client:
    def __init__(self, version):
        check(version in (1, 2, 3), 'invalid version')
        self.v = version
        self.started = self.closed = False
        self.count = 0
        self.active = {}
        self.buf = bytearray()
        self.settings = self.acked = False
        self.cut = None
        self.pack = Hpack()
        self.cont = None
        self.window = self.initial = DEFAULT_WIN
        self.receive_window = DEFAULT_WIN
        self.concurrent = MAX_WIN
        self.waiting = []
        self.streams = {}
        self.types = {}
        self.done = set()

    def start(self):
        if self.started:
            return []
        self.started = True
        if self.v == 2:
            return tcp(b'PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n' + frame(4, data=b'\0\2\0\0\0\0'))
        if self.v == 3:
            return [(2, b'\0' + h3(4, vi(33) + vi(0)), 'open'),
                    (6, b'\2', 'open'), (10, b'\3', 'open')]
        return []

    def request(self, method, target, fields, body):
        check(not self.closed and self.cut is None, 'connection closing')
        # HFH3RequestPath.path_for distinguishes no query from an empty query.
        if target == b'':
            target = b'*' if method == b'OPTIONS' else b'/'
        elif target.startswith(b'?'):
            target = b'/' + target
        check(token(method) and method != b'CONNECT' and
              (origin(target) or method == b'OPTIONS' and target == b'*'), 'invalid request')
        fs = []
        supplied = [(k.lower(), v) for k, v in fields]
        check(values(supplied, b'host') in ([], [AUTHORITY]), 'authority mismatch')
        check(b'host' not in items(supplied, b'connection'), 'Host named by Connection')
        check(length(supplied, 'length mismatch', None) in (None, len(body)), 'length mismatch')
        for n, v in supplied:
            check(valid(n, v) and n != TE, 'invalid field')
            if self.v > 1:
                check(n not in HOP and (n != b'te' or v.lower() == b'trailers'), 'invalid field')
            if n not in (b'host', CL):
                fs.append((n, v))
        if self.v == 1 and values(fs, b'te'):
            check(all(x.partition(b';')[0].rstrip(b' \t') != b'chunked' for x in items(fs, b'te')),
                  'chunked in TE')
            if b'te' not in items(fs, b'connection'):
                fs.append((b'connection', b'TE'))
        if body or method in (b'POST', b'PUT') or values(supplied, CL):
            fs.append((CL, str(len(body)).encode()))
        if self.v == 3:
            check(4 * self.count < 1 << 62, 'QUIC stream IDs exhausted')
        out = self.start()
        i = self.count
        self.count += 1
        if self.v == 1:
            self.active[i] = method
            head = method + b' ' + target + b' HTTP/1.1\r\nHost: ' + AUTHORITY + CRLF
            if b'close' in items(fs, b'connection'):
                self.closed = True
            return out + tcp(head + b''.join(n + b': ' + v + CRLF for n, v in fs) + CRLF + body)
        fs = [(b':method', method), (b':scheme', b'https'), (b':authority', AUTHORITY),
              (b':path', target)] + fs
        if self.v == 2:
            self.waiting.append((i, method, fs, body))
            return out + tcp(self.flush())
        sid = 4*i
        self.active[sid] = Reply(i, method, 3, sid)
        wire = h3(1, qencode(fs)) + (h3(0, body) if body else b'')
        return out + [(sid, wire, 'fin')]

    def receive(self, event):
        sid, data, end = event
        replies = []
        if self.v == 3:
            self.read3(sid, data, end, replies)
            return [], replies
        check(sid is None)
        self.buf.extend(data)
        if end != 'open':
            self.closed = True
        if self.v == 1:
            self.read1(end, replies)
            return [], replies
        out = bytearray()
        while len(self.buf) >= 9:
            n = uint(self.buf[:3])
            t, f = self.buf[3:5]
            s = uint(self.buf[5:9]) & MAX_WIN
            if not self.settings:
                check(t == 4 and not (f & 1))
            check(not (t in (0, 1, 2, 3, 5, 9) and not s or t in (4, 6, 7) and s))
            # DATA size faults are stream-local. Consume and charge before reset.
            minimum = {1: bool(f & 8) + 5*bool(f & 32),
                       5: 4 + bool(f & 8), 7: 8}.get(t, 0)
            check(t == 0 or minimum <= n <= 16384 and n == {2: 5, 3: 4, 6: 8, 8: 4}.get(t, n)
                  and (t != 4 or (n == 0 if f & 1 else n % 6 == 0)),
                  'FRAME_SIZE_ERROR', s if s and t not in (1, 3, 4, 5, 6, 7, 8, 9) else None)
            if len(self.buf) < 9+n:
                break
            data = bytes(self.buf[9:9+n])
            del self.buf[:9+n]
            try:
                self.read2(t, f, s, data, out, replies)
            except ValueError as error:
                if not s or error.args[1:] != ('stream', s) or error.args[0] not in RESET_CODES:
                    raise
                self.active.pop(s, None)
                out.extend(frame(3, 0, s, RESET_CODES[error.args[0]].to_bytes(4, 'big')))
        if not self.closed:
            # A grant in this return value cannot authorize earlier input.
            if self.receive_window < DEFAULT_WIN:
                out.extend(frame(8, 0, 0, (DEFAULT_WIN - self.receive_window).to_bytes(4, 'big')))
                self.receive_window = DEFAULT_WIN
            for s, r in self.active.items():
                if r.receive_window <= DEFAULT_WIN // 2:
                    out.extend(frame(8, 0, s, (DEFAULT_WIN - r.receive_window).to_bytes(4, 'big')))
                    r.receive_window = DEFAULT_WIN
            out.extend(self.flush())
        return tcp(out), replies

    def read1(self, end, replies):
        b = self.buf
        while b and self.active:
            i = next(iter(self.active))
            e = b.find(b'\r\n\r\n')
            if e == -1:
                return
            raw = bytes(b[:e]).split(CRLF)
            line = raw[0].split(b' ', 2)
            check(len(line) == 3 and line[0].startswith(b'HTTP/1.') and len(line[0]) == 8
                  and line[0][-1:].isdigit() and len(line[1]) == 3 and line[1].isdigit()
                  and all(x == 9 or x >= 32 and x != 127 for x in line[2]), 'bad status line')
            status = int(line[1])
            check(100 <= status < 600 and status != 101, 'bad status')
            fields = lines(raw[1:])
            p = e+4
            body = b''
            if status >= 200 and status not in (204, 304) and self.active[i] != b'HEAD':
                te = items(fields, TE)
                n = length(fields, 'bad content length', None)
                if te:
                    check(line[0] != b'HTTP/1.0' and n is None and [x for x in te if x] == [b'chunked'], 'bad transfer coding')
                    result = chunked(b, p)
                    if result is None:
                        return
                    body, p = result
                elif n is None:
                    if end != 'fin':
                        return
                    body, p = bytes(b[p:]), len(b)
                else:
                    if len(b) < p+n:
                        return
                    body, p = bytes(b[p:p+n]), p+n
            del b[:p]
            replies.append((i, status, fields, body))
            if status >= 200:
                del self.active[i]
                conn = items(fields, b'connection')
                if b'close' in conn or line[0] == b'HTTP/1.0' and b'keep-alive' not in conn:
                    self.closed = True
                    b.clear()
                    return
        if b:
            self.closed = True
            b.clear()

    def flush(self):
        out = bytearray()
        while self.waiting and len(self.active) < self.concurrent and self.cut is None:
            i, method, fields, body = self.waiting.pop(0)
            s = 2*i+1
            r = self.active[s] = Reply(i, method, 2, s)
            r.window = self.initial
            r.receive_window = DEFAULT_WIN
            r.remaining = memoryview(body)
            block = self.pack.encode(fields)
            for p in range(0, len(block), 16384):
                flags = (4 if p+16384 >= len(block) else 0) | (1 if not p and not body else 0)
                out.extend(frame(9 if p else 1, flags, s, block[p:p+16384]))
        for s, r in self.active.items():
            while r.remaining and min(r.window, self.window) > 0:
                n = min(r.window, self.window, 16384, len(r.remaining))
                out.extend(frame(0, int(n == len(r.remaining)), s, bytes(r.remaining[:n])))
                r.remaining = r.remaining[n:]
                r.window -= n
                self.window -= n
        return out

    def setting(self, k, v):
        if k == 1:
            self.pack.resize(v)
        elif k == 2:
            check(v == 0)
        elif k == 3:
            self.concurrent = v
        elif k == 4:
            check(v <= MAX_WIN, 'FLOW_CONTROL_ERROR')
            shift = v - self.initial
            check(all(r.window + shift <= MAX_WIN for r in self.active.values()), 'FLOW_CONTROL_ERROR')
            for r in self.active.values():
                r.window += shift
            self.initial = v
        elif k == 5:
            check(16384 <= v <= 16777215)

    def read2(self, t, f, s, data, out, replies):
        if self.cont:
            check(t == 9 and s == self.cont[0])
        else:
            check(t != 9)
        if t == 4:
            if f & 1:
                check(not self.acked)
                self.acked = True
            else:
                self.settings = True
                for p in range(0, len(data), 6):
                    self.setting(uint(data[p:p+2]), uint(data[p+2:p+6]))
                out.extend(frame(4, 1))
            return
        if t == 6:
            if not f & 1:
                out.extend(frame(6, 1, 0, data))
            return
        if t == 7:
            last = uint(data[:4]) & MAX_WIN
            check(self.cut is None or last <= self.cut)
            self.cut = last
            for sid in list(self.active):
                if sid > last:
                    del self.active[sid]
            return
        if t == 2 or t > 9:
            return
        check(t != 5)
        if s:
            check(s % 2 and s < 2*(self.count-len(self.waiting)))
        r = self.active.get(s)
        if t == 8:
            if s and not r:
                return  # Late update on a closed stream.
            delta = uint(data) & MAX_WIN
            check(delta, 'PROTOCOL_ERROR', s or None)
            if not s:
                check(self.window + delta <= MAX_WIN, 'FLOW_CONTROL_ERROR')
                self.window += delta
            else:
                check(r.window + delta <= MAX_WIN, 'FLOW_CONTROL_ERROR', s)
                r.window += delta
            return
        if t == 3:
            self.active.pop(s, None)
            return
        # Discard late frames while preserving shared credit and HPACK state.
        fin = bool(f & 1)
        if t == 0:
            charge = len(data)
            check(charge <= self.receive_window, 'FLOW_CONTROL_ERROR')
            self.receive_window -= charge
            check(int(bool(f & 8)) <= charge <= 16384, 'FRAME_SIZE_ERROR', s)
            if r:
                check(charge <= r.receive_window, 'FLOW_CONTROL_ERROR', s)
                r.receive_window -= charge
        if t in (0, 1) and f & 8:
            check(data[0] < len(data))
            data = data[1:len(data)-data[0]]
        if t == 0:
            if r:
                r.add(data)
        else:
            if t == 1:
                if f & 32:
                    check(len(data) >= 5)
                    data = data[5:]
                self.cont = (s, fin, bytearray())
            _, fin, block = self.cont
            block.extend(data)
            if not f & 4:
                return
            self.cont = None
            try:
                fields = self.pack.decode(block)
            except (IndexError, ValueError):
                raise ValueError('COMPRESSION_ERROR', 'connection', None) from None
            if r:
                r.headers(fields, replies, fin)
        if r and fin:
            r.finish(replies)
            if r.remaining:
                out.extend(frame(3, 0, s, b'\0'*4))
            del self.active[s]

    def control3(self, typ, data):
        c = Cursor(data)
        if not self.settings:
            check(typ == 4, 'H3_MISSING_SETTINGS')
            seen = set()
            while c.more():
                k, v = c.var(), c.var()
                check(k not in seen and k not in (2, 3, 4, 5), 'H3_SETTINGS_ERROR')
                seen.add(k)
            self.settings = True
        elif typ in (3, 7):
            n = c.var()
            check(not c.more(), 'H3_FRAME_ERROR')
            check(typ == 7 and n % 4 == 0 and (self.cut is None or n <= self.cut), 'H3_ID_ERROR')
            self.cut = n
        else:
            check(typ not in (0, 1, 2, 4, 5, 6, 8, 9, 13), 'H3_FRAME_UNEXPECTED')

    def read3(self, s, data, end, replies):
        check(isinstance(s, int) and 0 <= s < 1 << 62 and s not in self.done
              and (s in self.active or s % 4 == 3), 'H3_STREAM_CREATION_ERROR')
        b = self.streams.setdefault(s, bytearray())
        b.extend(data)
        if s % 4 and s not in self.types:
            c = Cursor(b)
            try:
                kind = c.var()
            except IndexError:
                if end != 'open':
                    self.done.add(s)
                return
            del b[:c.pos]
            check(kind not in (0, 2, 3) or kind not in self.types.values(), 'H3_STREAM_CREATION_ERROR')
            self.types[s] = kind
        kind = self.types.get(s)
        check(end == 'open' or kind not in (0, 2, 3), 'H3_CLOSED_CRITICAL_STREAM')
        if kind == 1:
            check(False, 'H3_ID_ERROR')
        if kind in (2, 3):
            # A zero-capacity table permits only capacity zero and cancellations.
            while b:
                c = Cursor(b)
                try:
                    if kind == 2:
                        check(32 <= b[0] < 64 and c.num(5) == 0, 'QPACK_ENCODER_STREAM_ERROR')
                    else:
                        check(64 <= b[0] < 128, 'QPACK_DECODER_STREAM_ERROR')
                        c.num(6)
                except IndexError:
                    return
                except ValueError as exc:
                    if exc.args:
                        raise
                    raise ValueError('QPACK_DECODER_STREAM_ERROR', 'connection', None) from None
                del b[:c.pos]
            return
        if kind not in (None, 0):
            b.clear()
        while b:
            c = Cursor(b)
            try:
                typ = c.var()
                payload = c.take(c.var())
            except IndexError:
                check(end != 'fin', 'H3_FRAME_ERROR')
                break
            del b[:c.pos]
            if kind == 0:
                try:
                    self.control3(typ, payload)
                except IndexError:
                    raise ValueError('H3_FRAME_ERROR', 'connection', None) from None
                continue
            r = self.active[s]
            check(typ not in (2, 3, 4, 6, 7, 8, 9, 13) and
                  not (typ in (0, 1) and r.trailers) and
                  not (typ == 0 and r.status is None), 'H3_FRAME_UNEXPECTED')
            check(typ != 5, 'H3_ID_ERROR')
            if typ == 0:
                r.add(payload)
            elif typ == 1:
                try:
                    fields = qdecode(payload)
                except (IndexError, ValueError):
                    raise ValueError('QPACK_DECOMPRESSION_FAILED', 'connection', None) from None
                r.headers(fields, replies)
        if end != 'open':
            self.done.add(s)
            del self.streams[s]
            if kind is None:
                r = self.active.pop(s)
                if end == 'fin' and (self.cut is None or s < self.cut):
                    check(r.status, 'H3_REQUEST_INCOMPLETE', s)
                    r.finish(replies)
