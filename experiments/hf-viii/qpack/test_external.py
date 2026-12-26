"""Independent public-API probes. Run with python3 -m unittest -v test_external."""
import unittest

from decoder import Decoder
from encoder import Encoder

# RFC 9204 Appendix A, published octets including indices 73 and 74.
STATIC = [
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
]

# RFC 7541 Appendix B, bit strings in symbol order (including EOS).
CODES = """
1111111111000 11111111111111111011000 1111111111111111111111100010
1111111111111111111111100011 1111111111111111111111100100 1111111111111111111111100101
1111111111111111111111100110 1111111111111111111111100111 1111111111111111111111101000
111111111111111111101010 111111111111111111111111111100 1111111111111111111111101001
1111111111111111111111101010 111111111111111111111111111101 1111111111111111111111101011
1111111111111111111111101100 1111111111111111111111101101 1111111111111111111111101110
1111111111111111111111101111 1111111111111111111111110000 1111111111111111111111110001
1111111111111111111111110010 111111111111111111111111111110 1111111111111111111111110011
1111111111111111111111110100 1111111111111111111111110101 1111111111111111111111110110
1111111111111111111111110111 1111111111111111111111111000 1111111111111111111111111001
1111111111111111111111111010 1111111111111111111111111011 010100 1111111000 1111111001
111111111010 1111111111001 010101 11111000 11111111010 1111111010 1111111011 11111001
11111111011 11111010 010110 010111 011000 00000 00001 00010 011001 011010 011011 011100 011101
011110 011111 1011100 11111011 111111111111100 100000 111111111011 1111111100 1111111111010
100001 1011101 1011110 1011111 1100000 1100001 1100010 1100011 1100100 1100101 1100110 1100111
1101000 1101001 1101010 1101011 1101100 1101101 1101110 1101111 1110000 1110001 1110010
11111100 1110011 11111101 1111111111011 1111111111111110000 1111111111100 11111111111100
100010 111111111111101 00011 100011 00100 100100 00101 100101 100110 100111 00110 1110100
1110101 101000 101001 101010 00111 101011 1110110 101100 01000 01001 101101 1110111 1111000
1111001 1111010 1111011 111111111111110 11111111100 11111111111101 1111111111101
1111111111111111111111111100 11111111111111100110 1111111111111111010010 11111111111111100111
11111111111111101000 1111111111111111010011 1111111111111111010100 1111111111111111010101
11111111111111111011001 1111111111111111010110 11111111111111111011010 11111111111111111011011
11111111111111111011100 11111111111111111011101 11111111111111111011110
111111111111111111101011 11111111111111111011111 111111111111111111101100
111111111111111111101101 1111111111111111010111 11111111111111111100000
111111111111111111101110 11111111111111111100001 11111111111111111100010
11111111111111111100011 11111111111111111100100 111111111111111011100 1111111111111111011000
11111111111111111100101 1111111111111111011001 11111111111111111100110 11111111111111111100111
111111111111111111101111 1111111111111111011010 111111111111111011101 11111111111111101001
1111111111111111011011 1111111111111111011100 11111111111111111101000 11111111111111111101001
111111111111111011110 11111111111111111101010 1111111111111111011101 1111111111111111011110
111111111111111111110000 111111111111111011111 1111111111111111011111 11111111111111111101011
11111111111111111101100 111111111111111100000 111111111111111100001 1111111111111111100000
111111111111111100010 11111111111111111101101 1111111111111111100001 11111111111111111101110
11111111111111111101111 11111111111111101010 1111111111111111100010 1111111111111111100011
1111111111111111100100 11111111111111111110000 1111111111111111100101 1111111111111111100110
11111111111111111110001 11111111111111111111100000 11111111111111111111100001
11111111111111101011 1111111111111110001 1111111111111111100111 11111111111111111110010
1111111111111111101000 1111111111111111111101100 11111111111111111111100010
11111111111111111111100011 11111111111111111111100100 111111111111111111111011110
111111111111111111111011111 11111111111111111111100101 111111111111111111110001
1111111111111111111101101 1111111111111110010 111111111111111100011 11111111111111111111100110
111111111111111111111100000 111111111111111111111100001 11111111111111111111100111
111111111111111111111100010 111111111111111111110010 111111111111111100100
111111111111111100101 11111111111111111111101000 11111111111111111111101001
1111111111111111111111111101 111111111111111111111100011 111111111111111111111100100
111111111111111111111100101 11111111111111101100 111111111111111111110011 11111111111111101101
111111111111111100110 1111111111111111101001 111111111111111100111 111111111111111101000
11111111111111111110011 1111111111111111101010 1111111111111111101011
1111111111111111111101110 1111111111111111111101111 111111111111111111110100
111111111111111111110101 11111111111111111111101010 11111111111111111110100
11111111111111111111101011 111111111111111111111100110 11111111111111111111101100
11111111111111111111101101 111111111111111111111100111 111111111111111111111101000
111111111111111111111101001 111111111111111111111101010 111111111111111111111101011
1111111111111111111111111110 111111111111111111111101100 111111111111111111111101101
111111111111111111111101110 111111111111111111111101111 111111111111111111111110000
11111111111111111111101110 111111111111111111111111111111
""".split()
SYMBOL = {c: i for i, c in enumerate(CODES)}
D = 'QPACK_DECOMPRESSION_FAILED'
E = 'QPACK_ENCODER_STREAM_ERROR'
F = 'QPACK_DECODER_STREAM_ERROR'
hx = bytes.fromhex
X = (b'x', b'y', False)
Y = (b'p', b'q', False)
MAX_ID = (1 << 62) - 4


def integer(tag, n, value):
    limit = (1 << n) - 1
    if value < limit:
        return bytes([tag | value])
    buf = bytearray([tag | limit])
    value -= limit
    while value >= 128:
        buf.append(128 | value % 128)
        value //= 128
    buf.append(value)
    return bytes(buf)


def huff(tag, n, raw):
    bits = ''.join(CODES[i] for i in raw)
    bits += '1' * (-len(bits) % 8)
    body = bytes(int(bits[i:i+8], 2) for i in range(0, len(bits), 8))
    return integer(tag | (1 << n), n, len(body)) + body


class Wire(bytearray):
    """Small reader for complete output only, independent of either endpoint."""

    def num(self, n):
        mask = (1 << n) - 1
        k = self.pop(0) & mask
        if k == mask:
            shift = 0
            while True:
                b = self.pop(0)
                k += (b & 127) << shift
                if b < 128:
                    break
                shift += 7
        return k

    def string(self, n=7):
        coded = self[0] & (1 << n)
        length = self.num(n)
        if length > len(self):
            raise AssertionError('truncated string')
        raw = bytes(self[:length])
        del self[:length]
        if not coded:
            return raw
        pending, out = '', bytearray()
        for bit in ''.join(format(x, '08b') for x in raw):
            pending += bit
            if pending in SYMBOL:
                out.append(SYMBOL[pending])
                pending = ''
        if len(pending) > 7 or pending.strip('1'):
            raise AssertionError('invalid padding')
        return bytes(out)


def feedback(data):
    w = Wire(data)
    while w:
        if w[0] >= 128:
            yield 'ack', w.num(7)
        elif w[0] >= 64:
            yield 'cancel', w.num(6)
        else:
            yield 'inc', w.num(6)


class Receive(unittest.TestCase):
    def test_appendix_b(self):
        d = Decoder(220, 1)
        self.assertEqual(d.section(0, hx('0000510b') + b'/index.html'),
                         (b'', [(0, [(b':path', b'/index.html', False)])]))
        self.assertEqual(d.section(4, hx('03811011')), (b'', []))
        raw = hx('3fbd01c00f') + b'www.example.com' + hx('c10c') + b'/sample/path'
        known, acks = 0, []
        for i, byte in enumerate(raw):
            fb, deliveries = d.receive(bytes([byte]))
            for op, num in feedback(fb):
                if op == 'inc':
                    self.assertGreater(num, 0)
                    known += num
                else:
                    acks.append((op, num))
                    known = 2
                self.assertLessEqual(known, int(i >= 19) + int(i == len(raw)-1))
            self.assertEqual(deliveries, [] if i < len(raw)-1 else [
                (4, [(b':authority', b'www.example.com', False),
                     (b':path', b'/sample/path', False)])])
        self.assertEqual(acks, [('ack', 4)])
        d.receive(b'\x4acustom-key\x0ccustom-value')
        self.assertEqual(d.section(8, hx('050080c181'))[1], [])
        self.assertIn(('cancel', 8), feedback(d.cancel(8)[0]))
        self.assertEqual(d.receive(hx('02810d') + b'custom-value2')[1], [])
        self.assertEqual(d.section(12, hx('06008081'))[1], [(12, [
            (b'custom-key', b'custom-value2', False),
            (b':authority', b'www.example.com', False)])])

    def test_static(self):
        data = hx('0000') + b''.join(integer(192, 6, i) for i in range(99))
        self.assertEqual(Decoder(0, 0).section(0, data),
                         (b'', [(0, [(n, v, False) for n, v in STATIC])]))

    def test_huffman(self):
        raw = bytes(range(256))
        self.assertEqual(huff(0, 7, b'www.example.com'), hx('8cf1e3c2e5f23a6ba0ab90f4ff'))
        d = Decoder(512, 1)
        self.assertEqual(d.section(0, hx('0000') + huff(48, 3, b'test') + huff(0, 7, raw)),
                         (b'', [(0, [(b'test', raw, True)])]))
        d.receive(hx('3fe103') + huff(64, 5, b'test') + huff(0, 7, raw))
        self.assertEqual(d.section(4, hx('020080'))[1], [(4, [(b'test', raw, False)])])

    def test_names_and_never_index(self):
        d = Decoder(128, 1)
        d.receive(hx('3f61 41780179 80017a'))
        fb, deliveries = d.section(128, hx('0380 80 600161 10 080162 710163 31780164'))
        self.assertIn(('ack', 128), feedback(fb))
        self.assertEqual(deliveries, [(128, [X, (b'x', b'a', True), (b'x', b'z', False),
            (b'x', b'b', True), (b':path', b'c', True), (b'x', b'd', True)])])

    def test_blocked_fifo(self):
        d = Decoder(128, 1)
        for block in ('030080', '0000c1', '020080'):
            self.assertEqual(d.section(4, hx(block)), (b'', []))
        self.assertEqual(d.receive(hx('3f61 41780179'))[1], [])
        fb, out = d.receive(hx('41700171'))
        self.assertEqual(out, [(4, [Y]), (4, [(*STATIC[1], False)]), (4, [X])])
        self.assertEqual([n for op, n in feedback(fb) if op == 'ack'], [4, 4])

    def test_cancel(self):
        d = Decoder(64, 1)
        self.assertEqual(list(feedback(d.cancel(MAX_ID)[0])), [('cancel', MAX_ID)])
        d.section(0, hx('020080'))
        self.assertIn(('cancel', 0), feedback(d.cancel(0)[0]))
        d.section(4, hx('020080'))
        self.assertEqual(d.receive(hx('3f2141780179'))[1], [(4, [X])])

    def test_block_limit(self):
        d = Decoder(64, 1)
        d.section(0, hx('020080'))
        with self.assertRaisesRegex(ValueError, '^'+D+'$'):
            d.section(4, hx('020080'))

    def test_wrap(self):
        d = Decoder(96, 1)
        d.receive(hx('3f03'))  # current capacity 34, max 96
        for count in range(1, 20):
            value = bytes([64 + count])
            self.assertEqual(d.section(4, bytes([1 + count % 6, 0, 128]))[1], [])
            fb, out = d.receive(hx('417801') + value)
            self.assertIn(('ack', 4), feedback(fb))
            self.assertEqual(out, [(4, [(b'x', value, False)])])

    def test_large_integer(self):
        d = Decoder((1 << 62)-1, 1)
        d.receive(integer(32, 5, (1 << 62)-1))
        self.assertEqual(d.section(0, b'\x00' + integer(0, 7, (1 << 62)-1) + b'\xc1'),
                         (b'', [(0, [(*STATIC[1], False)])]))

    def test_multibyte_ric(self):
        d = Decoder(10240, 1)
        data = integer(32, 5, 10240) + hx('41780179') + bytes(259)
        block = integer(0, 8, 261) + integer(128, 7, 259) + integer(16, 4, 259)
        self.assertEqual(d.section(MAX_ID, block), (b'', []))
        fb, out = d.receive(data)
        self.assertEqual(out, [(MAX_ID, [X])])
        self.assertIn(('ack', MAX_ID), feedback(fb))

    def test_uncompressed_size(self):
        # The Huffman wire value fits but the 20 decoded octets don't.
        d = Decoder(52, 0)
        with self.assertRaisesRegex(ValueError, '^'+E+'$'):
            d.receive(integer(32, 5, 52) + hx('4178') + huff(0, 7, b'a'*20))

    def test_zero_capacity_ric(self):
        for cap in (0, 31):
            with self.subTest(cap=cap), self.assertRaisesRegex(ValueError, '^'+D+'$'):
                Decoder(cap, 1).section(4, hx('020080'))

    def test_overstated_ric(self):
        d = Decoder(68, 1)
        d.receive(hx('3f25 41780179 41700171'))
        try:
            fb, out = d.section(4, hx('030081'))
        except ValueError as ex:
            self.assertEqual(str(ex), D)
        else:
            self.assertIn(('ack', 4), feedback(fb))
            self.assertEqual(out, [(4, [X])])

    def test_bad_section(self):
        for raw in ('', '00', '0000ff24', '00005f5400', '0000ff', '000021780261',
                    '000080', '000010', '00004000', '00000000', '0080', '0100',
                    '0500', '0400', '00005181ff', '000051811e', '00005184ffffffff',
                    '000029ff00'):
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, '^'+D+'$'):
                Decoder(64, 1).section(0, hx(raw))

    def test_reference_errors(self):
        for raw in ('020180', '02014000', '028011', '02800100', '028180', '020081'):
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, '^'+D+'$'):
                d = Decoder(128, 1)
                d.receive(hx('3f61 41780179 00'))
                d.section(0, hx(raw))
        for raw in ('03008180', '0300410080'):
            with self.subTest(evicted=raw), self.assertRaisesRegex(ValueError, '^'+D+'$'):
                d = Decoder(64, 1)
                d.receive(hx('3f21 41780179 00'))
                d.section(0, hx(raw))

    def test_bad_control(self):
        for raw in ('3f22', '41780179', '3f02 41780179', '3f21 ff2400', '3f21 00',
                    '3f21 8000', '3f21 61ff00', '3f21 c081ff', '3f21 41780179 20 00',
                    '3f21 41780179 20 3f21 8000'):
            with self.subTest(raw=raw), self.assertRaisesRegex(ValueError, '^'+E+'$'):
                Decoder(64, 1).receive(hx(raw))


class Send(unittest.TestCase):
    def setUp(self):
        self.history = []
        self.oldest = self.cap = self.known = 0
        self.pending = {}

    def start(self, maximum=68, limit=1):
        self.maximum, self.limit = maximum, limit
        self.e = Encoder(maximum, limit)

    def control(self, data):
        if not self.maximum:
            self.assertEqual(data, b'')
        w = Wire(data)
        while w:
            if w[0] >= 128:
                table = STATIC if w[0] & 64 else self.history[self.oldest:][::-1]
                entry = table[w.num(6)][0], w.string()
            elif w[0] >= 64:
                entry = w.string(5), w.string()
            elif w[0] >= 32:
                self.cap = w.num(5)
                self.assertLessEqual(self.cap, self.maximum)
                entry = None
            else:
                entry = self.history[self.oldest:][::-1][w.num(5)]
            if entry is not None:
                self.history.append(entry)
            while sum(32+len(n)+len(v) for n, v in self.history[self.oldest:]) > self.cap:
                self.assertLess(self.oldest, self.known, 'eviction before receipt')
                for queue in self.pending.values():
                    for refs in queue:
                        self.assertNotIn(self.oldest, refs, 'eviction before release')
                self.oldest += 1

    def check(self, sid, fields):
        control, block = self.e.encode(sid, list(fields))
        self.control(control)
        w = Wire(block)
        count = w.num(8)
        minus = w[0] & 128
        delta = w.num(7)
        # Enumerate plausible counts instead of using the decoder algorithm.
        span = self.maximum // 32
        candidates = [0] if count == 0 else [
            n for n in range(self.oldest+1, len(self.history)+1)
            if 1 + n % (2*span) == count]
        self.assertEqual(len(candidates), 1)
        ric = candidates[0]
        base = ric - 1 - delta if minus else ric + delta
        self.assertGreaterEqual(base, 0)
        refs, actual = set(), []

        def fetch(index, static=False, post=False):
            if static:
                return STATIC[index]
            abs_index = base + index if post else base - 1 - index
            self.assertTrue(self.oldest <= abs_index < ric)
            refs.add(abs_index)
            return self.history[abs_index]

        while w:
            tag = w[0]
            if tag >= 128:
                actual.append((*fetch(w.num(6), tag & 64), False))
            elif tag >= 64:
                actual.append((fetch(w.num(4), tag & 16)[0], w.string(), bool(tag & 32)))
            elif tag >= 32:
                actual.append((w.string(3), w.string(), bool(tag & 16)))
            elif tag >= 16:
                actual.append((*fetch(w.num(4), post=True), False))
            else:
                actual.append((fetch(w.num(3), post=True)[0], w.string(), bool(tag & 8)))
        self.assertEqual(actual, fields)
        self.assertEqual(ric, max(refs, default=-1)+1)
        if refs:
            self.pending.setdefault(sid, []).append(refs)
        blocked = {s for s, q in self.pending.items() for group in q if max(group) >= self.known}
        self.assertLessEqual(len(blocked), self.limit)
        return ric

    def respond(self, op, arg):
        if op == 'ack':
            data = integer(128, 7, arg)
            self.known = max(self.known, max(self.pending[arg].pop(0))+1)
        elif op == 'cancel':
            data = integer(64, 6, arg)
            self.pending.pop(arg, None)
        else:
            data = integer(0, 6, arg)
            self.known += arg
        for b in data:
            self.e.feedback(bytes([b]))

    def test_zero(self):
        self.start(0, 0)
        self.check(0, [(*entry, False) for entry in STATIC] + [X, Y])
        self.assertIn(self.e.resize(0), (None, b''))

    def test_no_blocking(self):
        self.start(68, 0)
        self.check(0, [X, Y, (b'x', b'y', True)])
        if self.history:
            self.respond('inc', len(self.history))
        self.check(4, [Y, X])

    def test_sensitive(self):
        self.start()
        self.check(0, [X])
        self.check(4, [(b'x', b'y', True), (b':method', b'GET', True),
                       (b'private', b'confidential', True)])
        self.assertNotIn((b'private', b'confidential'), self.history)

    def test_bad_feedback(self):
        for bad in ('00', '01', '80', 'ff8100'):
            with self.subTest(bad=bad), self.assertRaisesRegex(ValueError, '^'+F+'$'):
                Encoder(128, 1).feedback(hx(bad))

    def test_stream_budget(self):
        self.start()
        self.check(0, [X])
        self.check(4, [Y])
        self.check(0, [Y, X])
        self.check(8, [(b'z', b'1234', False)])

    def test_capability_fifo(self):
        self.start()
        self.assertEqual(self.check(MAX_ID, [X]), 1)
        self.check(MAX_ID, [(*STATIC[1], False)])
        self.assertEqual(self.check(MAX_ID, [Y]), 2)
        self.respond('ack', MAX_ID)
        self.assertIsNone(self.e.resize(0))
        self.respond('ack', MAX_ID)
        self.control(self.e.resize(0))
        self.assertEqual(self.cap, 0)
        with self.assertRaisesRegex(ValueError, '^'+F+'$'):
            self.e.feedback(integer(128, 7, MAX_ID))

    def test_capability_cancel(self):
        self.start(34)
        self.assertEqual(self.check(256, [X]), 1)
        self.respond('cancel', 256)
        self.assertIsNone(self.e.resize(0))
        self.check(260, [Y])
        self.respond('inc', 1)
        self.control(self.e.resize(0))
        self.assertEqual(self.cap, 0)

    def test_capability_references(self):
        self.start(34, 2)
        self.assertEqual(self.check(0, [X]), 1)
        self.respond('inc', 1)
        self.assertIsNone(self.e.resize(0))
        self.check(4, [Y])
        self.respond('ack', 0)
        self.control(self.e.resize(0))
        self.assertEqual(self.cap, 0)

    def test_capability_feedback_overrun(self):
        self.start(34)
        self.assertEqual(self.check(0, [X]), 1)
        self.respond('ack', 0)
        with self.assertRaisesRegex(ValueError, '^'+F+'$'):
            self.e.feedback(b'\x01')

    def test_capability_reordered_acks(self):
        self.start(68, 2)
        self.assertEqual(self.check(0, [X]), 1)
        self.assertEqual(self.check(4, [Y]), 2)
        self.respond('ack', 4)
        self.assertIsNone(self.e.resize(34))
        self.check(8, [(b'z', b'1', False)])
        self.respond('ack', 0)
        self.control(self.e.resize(0))
        self.assertEqual(self.cap, 0)

    def test_capability_shared_entry(self):
        self.start(34, 2)
        self.assertEqual(self.check(0, [X, X]), 1)
        if self.check(4, [X]):
            self.respond('ack', 0)
            self.assertIsNone(self.e.resize(0))
            self.respond('cancel', 4)
            self.control(self.e.resize(0))
            self.assertEqual(self.cap, 0)
        else:
            self.skipTest('second section did not reuse X')

    def test_capability_long_increment(self):
        self.start(4096, 80)
        for i in range(80):
            self.assertEqual(self.check(4*i, [(b'x', bytes([i]), False)]), i+1)
        self.respond('inc', 80)
        self.assertIsNone(self.e.resize(0))
        for i in range(80):
            self.respond('cancel', 4*i)
        self.control(self.e.resize(0))
        self.assertEqual(self.cap, 0)

    def test_capability_wrap(self):
        self.start(34)
        for i in range(1, 140):
            self.assertEqual(self.check(4*i, [(b'x', bytes([i]), False)]), i)
            self.respond('ack', 4*i)


class Interop(unittest.TestCase):
    def test_reorder(self):
        for cap, limit in [(0, 0), (34, 0), (68, 1), (2048, 3)]:
            with self.subTest(cap=cap, limit=limit):
                e, d = Encoder(cap, limit), Decoder(cap, limit)
                for i in range(40):
                    a, b = i*8, i*8+4
                    first = [(b'x', bytes([65+i]), False), (*STATIC[i], True)]
                    second = [Y, X, (*STATIC[98-i], False)]
                    c, s = e.encode(a, first[:])
                    c2, s2 = e.encode(b, second[:])
                    out = []

                    def transfer(pair):
                        fb, got = pair
                        out.extend(got)
                        for byte in fb:
                            e.feedback(bytes([byte]))

                    transfer(d.section(b, s2))
                    if i % 3:
                        transfer(d.section(a, s))
                    else:
                        transfer(d.cancel(a))
                    for byte in c+c2:
                        transfer(d.receive(bytes([byte])))
                    expected = [(b, second)] + ([(a, first)] if i % 3 else [])
                    self.assertCountEqual(out, expected)


if __name__ == '__main__':
    unittest.main()
