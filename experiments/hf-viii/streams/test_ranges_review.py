"""Independent binary service checks against RFC 9110 §§13.2, 14, 15.3.7, 15.5.17."""
from email.parser import BytesParser
from email.policy import default
import unittest

from test_store_review import Channel, values, TAG, INM
from test_session_review import date, IMS, IUS, IR, LM
from client_ranges import RangeClient
from server_ranges import RangeServer
from proxy_ranges import RangeProxy


class BinaryChannel(Channel):
    client_type = RangeClient
    server_type = RangeServer
    proxy_type = RangeProxy


CT = b'content-type'
CR = b'content-range'
IM = b'if-match'
OCTETS = b'application/octet-stream'
OLD = b'"f0"'
NEW = b'"f1"'
FIRST = b'0123456789abcdef'
STAMP = b'Sat, 31 Dec 2016 23:59:59 GMT'


class RangeReview(unittest.TestCase):
    def multipart(self, headers, data, wanted):
        self.assertFalse(values(headers, CR))
        media, = values(headers, CT)
        msg = BytesParser(policy=default).parsebytes(b'Content-Type: ' + media + b'\r\n\r\n' + data)
        self.assertEqual(msg.get_content_type(), 'multipart/byteranges')
        self.assertFalse(msg.defects)
        self.assertTrue(1 <= len(msg.get_boundary()) <= 70)
        parts = list(msg.iter_parts())
        self.assertEqual(len(parts), len(wanted))
        for part, (a, z, size, payload) in zip(parts, wanted):
            self.assertEqual(part.get_all('Content-Range'), [f'bytes {a}-{z}/{size}'])
            self.assertEqual(part.get_content_type(), OCTETS.decode())
            self.assertEqual(part.get_payload(decode=True), payload)

    def exercise(self, t):
        rep, tag = FIRST, OLD

        def exchange(status, ranges=None, intervals=(), fields=(), method=b'GET', body=b''):
            i = len(t.replies)
            t.tick(i)
            args = list(fields)
            if ranges:
                args.append((b'range', ranges))
            before = t.counts.get('origin', 0)
            t.send('down', t.client.request(method, b'/file', args, body))
            t.flush()
            self.assertGreater(t.counts['origin'], before)
            self.assertEqual(len(t.replies), i + 1)
            n, code, headers, data = t.replies[i]
            self.assertEqual(n, i)
            self.assertIn(code, status if isinstance(status, tuple) else (status,), (i, args))
            self.assertEqual(values(headers, b'date'), [date(i)])
            self.assertIn(b'no-store', b','.join(values(headers, b'cache-control')))
            if method != b'PUT' and code in (200, 206, 304):
                self.assertEqual(values(headers, TAG), [tag])
            if code == 206:
                wanted = [(a, z, len(rep), rep[a:z+1]) for a, z in intervals]
                self.assertEqual(t.client.parts[i], wanted)
                if len(wanted) > 1 or any(x.startswith(b'multipart/') for x in values(headers, CT)):
                    self.assertIn(b',', ranges)
                    self.multipart(headers, data, wanted)
                else:
                    a, z, size, payload = wanted[0]
                    self.assertEqual(values(headers, CR), [b'bytes %d-%d/%d' % (a, z, size)])
                    self.assertEqual(data, payload)
                    if IR not in dict(fields):
                        self.assertEqual(values(headers, CT), [OCTETS])
            else:
                self.assertNotIn(i, t.client.parts)
                if code == 416:
                    self.assertEqual(values(headers, CR), [b'bytes */%d' % len(rep)])
                if code in (204, 304) or method == b'HEAD':
                    self.assertEqual(data, b'')
                if code == 200 and method == b'GET':
                    self.assertEqual(data, rep)
                    self.assertEqual(values(headers, CT), [OCTETS])
            return headers

        self.assertEqual(values(exchange(200), LM), [STAMP])
        exchange(206, b'bytes=-4', [(12, 15)])
        exchange(206, b'ByTeS=8-', [(8, 15)])
        exchange(206, b'bytes=1-999999999999999999999999', [(1, 15)])
        exchange(206, b'bytes=0-1, 12-13, 99-', [(0, 1), (12, 13)])
        exchange(206, b'bytes=0-0, 100-', [(0, 0)])
        exchange(416, b'bytes=16-')
        exchange(206, b'bytes=0-2', [(0, 2)], [(IR, OLD)])
        exchange(206, b'bytes=1-2', [(1, 2)], [(IM, OLD)])
        exchange(200, b'bytes=17-', fields=[(IR, NEW)])
        exchange(304, b'bytes=17-', fields=[(INM, b'W/' + OLD)])
        exchange(412, b'bytes=17-', fields=[(IM, b'W/' + OLD), (INM, OLD)])
        exchange(206, b'bytes=3-4', [(3, 4)], [(INM, NEW), (IMS, date(0))])
        exchange(200, method=b'HEAD')
        exchange(412, method=b'PUT', fields=[(INM, b'*')], body=b'wrong')
        binary = b'\x00\xff\r\n--FilePart\r\n' + bytes(range(256)) + b'\r\n'
        changed = len(t.replies)
        exchange((200, 204), method=b'PUT', fields=[(IM, OLD)], body=binary)
        rep, tag = binary, NEW
        exchange(412, method=b'PUT', fields=[(IUS, STAMP)], body=b'wrong')
        self.assertEqual(values(exchange(200, b'bytes=0-0', fields=[(IR, OLD)]), LM), [date(changed)])
        exchange(206, b'bytes=0-19, -18', [(0, 19), (len(rep)-18, len(rep)-1)])
        exchange(206, b'bytes=1-', [(1, len(rep)-1)], [(IR, NEW)])
        exchange(304, fields=[(INM, NEW)], method=b'HEAD')
        exchange(200)

    def test_binary_service(self):
        for down in (1, 2, 3):
            for up in (None, 1, 2, 3):
                for stride in (0, 1):
                    with self.subTest(down=down, up=up, stride=stride):
                        self.exercise(BinaryChannel(down, up, stride))

    def test_date_on_forward(self):
        for down in (1, 2, 3):
            for stamp in (None, STAMP):
                with self.subTest(down=down, stamp=stamp):
                    t = BinaryChannel(down, 1, 1)
                    t.ask(b'GET', b'/file')
                    t.flush(lambda side, event: side == 'origin')
                    self.assertTrue(t.held)
                    t.tick(83)
                    wire = (b'HTTP/1.1 200 OK\r\nContent-Length: 1\r\n' +
                            (b'Date: ' + stamp + b'\r\n' if stamp else b'') +
                            b'Cache-Control: no-store\r\n\r\nx')
                    t.send('up', [(None, wire, 'open')])
                    t.flush()
                    (n, code, headers, body), = t.replies
                    self.assertEqual((n, code, body), (0, 200, b'x'))
                    self.assertEqual(values(headers, b'date'), [stamp or date(83)])

    def test_conflicting_condition_not_forwarded(self):
        for up in (1, 2, 3):
            for name in (b'If-Match', b'If-None-Match', b'If-Unmodified-Since',
                         b'If-Modified-Since', b'If-Range'):
                with self.subTest(up=up, name=name):
                    t = BinaryChannel(1, up, 1)
                    condition = STAMP if name.endswith(b'Since') else OLD
                    raw = (b'GET /file HTTP/1.1\r\nHost: example.org\r\n'
                           b'Connection: x-hop, ' + name.swapcase() + b'\r\n'
                           b'Range: bytes=0-3\r\n' + name + b': ' + condition + b'\r\n\r\n')
                    t.send('down', [(None, raw, 'open')])
                    t.flush(lambda side, event: side in ('origin', 'client'))
                    self.assertFalse(any(side == 'origin' for side, _ in t.held))
                    answer = b''.join(event[1] for side, event in t.held if side == 'client')
                    self.assertTrue(answer.startswith(b'HTTP/1.1 400 '), answer)

    def test_response_metadata_conflict_and_reuse(self):
        for down in (1, 2, 3):
            for multi in (False, True):
                with self.subTest(down=down, multi=multi):
                    t = BinaryChannel(down, 1, 1)
                    if multi:
                        name = b'content-type'
                        meta = b'Content-Type: multipart/byteranges; boundary=xyz\r\n'
                        data = (b'--xyz\r\nContent-Range: bytes 0-0/16\r\n\r\n0\r\n'
                                b'--xyz\r\nContent-Range: bytes 15-15/16\r\n\r\nf\r\n--xyz--\r\n')
                        request = b'bytes=0-0, 15-15'
                    else:
                        name = b'content-range'
                        meta = b'Content-Range: bytes 0-0/16\r\n'
                        data = b'0'
                        request = b'bytes=0-0'
                    for i, nomination in enumerate((name, b'x-local')):
                        t.ask(b'GET', b'/file', fields=[(b'range', request)])
                        t.flush(lambda side, event: side == 'origin')
                        self.assertTrue(t.held)
                        t.held.clear()
                        wire = (b'HTTP/1.1 206 Partial Content\r\nConnection: ' + nomination +
                                b'\r\nX-Local: ignore\r\n' + meta +
                                b'Content-Length: %d\r\n\r\n' % len(data) + data)
                        t.send('up', [(None, wire, 'open')])
                        t.flush()
                        n, code, headers, payload = t.replies[i]
                        self.assertEqual((n, code), (i, 206 if i else 502))
                        self.assertFalse(values(headers, b'x-local'))
                        if i:
                            self.assertEqual(payload, data)
                            self.assertEqual(len(t.client.parts[i]), 2 if multi else 1)
                        else:
                            self.assertNotIn(i, t.client.parts)
