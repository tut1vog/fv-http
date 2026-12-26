"""RFC 9111 wire probes for the integrated /item service."""
import unittest

from test_service_review import Service, persistent, values

CC = b'cache-control'
INM = b'if-none-match'
AUTH = (b'authorization', b'Basic Zm9vOmJhcg==')
GET = b'GET'


def upstream(t, offset, fields=()):
    """Capture one H1 origin request. Caller resumes or supplies a wire reply."""
    t.tick(offset)
    t.ask(GET, b'/item', fields=fields)
    t.flush(lambda side, ev: side == 'origin')
    raw = b''.join(event[1] for _, event in t.held)
    if not raw.startswith(b'GET /item HTTP/1.1\r\n') or not raw.endswith(b'\r\n\r\n'):
        raise AssertionError(raw)
    return [(k.lower(), v.strip()) for k, v in
            (line.split(b':', 1) for line in raw.split(b'\r\n')[1:-2])]


def inject(t, code, extra, data):
    t.held.clear()
    raw = (b'HTTP/1.1 %d Example\r\nDate: ' % code + persistent.date(0)
           + b'\r\n' + extra + b'Content-Length: %d\r\n\r\n' % len(data) + data)
    t.deliver('up', [(None, raw, 'open')])


class CacheReview(unittest.TestCase):
    def test_cold_authorized(self):
        # §§3, 3.5 concern the request that populated the cache.
        for down in (1, 2, 3):
            for up in (1, 2, 3):
                with self.subTest(down=down, up=up):
                    t = Service(down, up, 1)
                    for offset, fields in enumerate(([AUTH], [AUTH], [])):
                        code, h, data, contact = t.exchange(offset, GET, fields)
                        self.assertEqual((code, data, contact), (200, b'alpha', True))
                        self.assertEqual(values(h, CC), [b'max-age=10'])

    def test_request_policy_and_forwarding(self):
        # §5.2 pass-through. Honoring request no-store is a §5.2.1 choice.
        for down in (1, 2, 3):
            t = Service(down, 1, 1)
            directives = b'ext="a,b", No-StOrE'
            sent = upstream(t, 0, [(CC, directives)])
            self.assertEqual(values(sent, CC), [directives])
            t.resume()
            self.assertEqual(t.finals(), [(0, 200, b'alpha')])
            self.assertIsNone(t.client.current)
            sent = upstream(t, 1, [AUTH])
            self.assertIn(AUTH, sent)
            self.assertFalse(values(sent, INM))
            t.resume()
            self.assertEqual(t.exchange(2, GET)[3], True)

    def test_response_storage_limits(self):
        # Alternate H1 origin replies, including statuses outside the application.
        for code, extra in (
                (200, b'Cache-Control: max-age=10, No-Store\r\n'),
                (200, b'Cache-Control: max-age=10, private\r\n'),
                (206, b'Cache-Control: max-age=10\r\nContent-Range: bytes 0-1/5\r\n'),
                (302, b''), (412, b''), (500, b'')):
            for down in (1, 2, 3):
                with self.subTest(code=code, extra=extra, down=down):
                    t = Service(down, 1, 1)
                    request = [(b'range', b'bytes=0-1')] if code == 206 else []
                    upstream(t, 0, request)
                    inject(t, code, extra + b'ETag: "other"\r\n', b'ab')
                    self.assertEqual(t.finals(), [(0, code, b'ab')])
                    if b'No-Store' in extra:
                        self.assertIsNone(t.client.current)
                    # max-stale exposes illicit storage even with zero lifetime.
                    sent = upstream(t, 1, [(CC, b'max-stale')])
                    self.assertFalse(values(sent, INM))
                    t.resume()
                    self.assertEqual(t.finals()[-1], (1, 200, b'alpha'))

    def test_conditions_and_age(self):
        for down in (1, 2, 3):
            with self.subTest(down=down):
                t = Service(down, 1, 1)
                bad = (b'if-match', b'"missing"')
                self.assertIn(bad, upstream(t, 0, [bad]))
                t.resume()
                self.assertEqual(t.finals(), [(0, 412, b'')])
                self.assertEqual(t.exchange(1, GET)[2], b'alpha')
                # Chosen local reuse cannot evaluate If-Match as the origin.
                code, h, data, contact = t.exchange(10, GET, [bad])
                self.assertEqual((code, data, contact), (200, b'alpha', False))
                self.assertEqual(values(h, b'age'), [b'9'])
                sent = upstream(t, 11, [(INM, b'"other"')])
                tags = [tag.strip() for tag in b','.join(values(sent, INM)).split(b',')]
                self.assertCountEqual(tags, [b'"other"', b'"1"'])
                t.resume()
                _, code, h, data = t.replies[-1]
                self.assertEqual((code, data), (200, b'alpha'))
                self.assertEqual(values(h, b'date'), [persistent.date(11)])
                code, h, data, contact = t.exchange(12, GET, [(INM, b'W/"1"')])
                self.assertEqual((code, data, contact), (304, b'', False))
                self.assertEqual(values(h, b'age'), [b'1'])
                self.assertIn(bad, upstream(t, 21, [bad]))
                t.resume()
                self.assertEqual(t.finals()[-1][1:], (412, b''))

    def test_write_through(self):
        for down in (1, 2, 3):
            for up in (1, 2, 3):
                with self.subTest(down=down, up=up):
                    t = Service(down, up, 1)
                    self.assertEqual(t.exchange(0)[2], b'alpha')
                    code, h, data, contact = t.exchange(1, b'POST', [(INM, b'"2"')], b'beta')
                    self.assertEqual((code, data, contact), (200, b'beta', True))
                    self.assertEqual(values(h, CC), [b'no-store'])
                    self.assertIsNone(t.client.current)
                    code, h, data, contact = t.exchange(2, GET)
                    self.assertEqual((code, data, contact), (200, b'beta', True))
                    self.assertEqual(values(h, b'etag'), [b'"2"'])

    def test_range_after_cache_only_match(self):
        # Extra /item range probe. A proxy may decline the union altogether.
        t = Service(1, 1, 1)
        self.assertEqual(t.exchange(0, GET)[2], b'alpha')
        sent = upstream(t, 10, [(INM, b'"x"'), (b'range', b'bytes=1-2')])
        self.assertIn(b'"x"', b','.join(values(sent, INM)))
        t.resume()
        _, code, h, data = t.replies[-1]
        self.assertEqual((code, data), (200, b'alpha'))
        self.assertFalse(values(h, b'content-range'))
        self.assertEqual(values(h, b'date'), [persistent.date(10)])
