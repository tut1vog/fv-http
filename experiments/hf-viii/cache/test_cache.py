"""Black-box checks. Run python3 -m unittest -v test_cache from this directory."""
from email.utils import formatdate
import unittest

from cache_proxy import Cache

BASE = 1700000000
CC = b'cache-control'
TAG = (b'etag', b'"a"')
AUTH = (b'authorization', b'Bearer abc')
LANG = (b'accept-language', b'en')
VARY = (b'vary', b'Accept-Language')


def date(t):
    return formatdate(BASE + t, usegmt=True).encode()


def values(headers, key):
    return [v for k, v in headers if k.lower() == key]


def reply(t, cc=b'max-age=60', extra=(), status=200, data=b'old', delay=0):
    fields = [(b'date', date(t))]
    if cc is not None:
        fields.append((CC, cc))
    return status, fields + list(extra), data, delay


class Fixture(unittest.TestCase):
    def setUp(self):
        self.cache = Cache()

    def ask(self, t, source, headers=(), path=b'/x', method=b'GET', body=b''):
        self.calls = []

        def fetch(m, p, h, b):
            self.calls.append((m, p, list(h), b))
            return source(h) if callable(source) else source

        return self.cache.exchange(BASE+t, method, path, list(headers), body, fetch)

    def seed(self, response, **kwargs):
        result = self.ask(0, response, **kwargs)
        self.assertTrue(self.calls)
        self.assertEqual((result[0], result[2]), (response[0], response[2]))

    def require_new(self, t=1, **kwargs):
        result = self.ask(t, reply(t, data=b'new'), **kwargs)
        self.assertTrue(self.calls, 'reused without contacting upstream')
        self.assertEqual((result[0], result[2]), (200, b'new'))


class Obligations(Fixture):
    def test_forbidden_reuse(self):
        for cc, fields, request in [
            (b'MAX-AGE=30, No-StOrE', [], []),
            (b'max-age=30', [(CC, b'private')], []),
            (b'max-age=30', [], [AUTH]),
            (b'max-age=30, no-cache', [TAG], []),
            (b'max-age=30', [(b'vary', b'*')], []),
        ]:
            with self.subTest(cc=cc, fields=fields, request=request):
                self.cache = Cache()
                self.seed(reply(0, cc, fields), headers=request)
                self.require_new()

    def test_quoted_extension(self):
        self.seed(reply(0, b'example="x, public, y", max-age=60'), headers=[AUTH])
        self.require_new()

    def test_qualified_fields(self):
        for directive in [b'private', b'no-cache']:
            with self.subTest(directive=directive):
                self.cache = Cache()
                self.seed(reply(0, b'max-age=20, '+directive+b'="X-A, X-B"',
                                [(b'x-a', b'1'), (b'x-b', b'2')]))
                out = self.ask(1, reply(1, data=b'new'))
                for key in [b'x-a', b'x-b']:
                    self.assertFalse(values(out[1], key))

    def test_query(self):
        self.seed(reply(0), path=b'/x?a')
        self.require_new(path=b'/x?b')

    def test_vary(self):
        for original, later in [
            ([], [LANG]), ([], [(b'accept-encoding', b'')]),
            ([LANG], [(b'accept-language', b'fr')]),
            ([LANG], [LANG, (b'accept-encoding', b'gzip')]),
        ]:
            with self.subTest(original=original, later=later):
                self.cache = Cache()
                self.seed(reply(0, extra=[VARY, (b'vary', b'Accept-Encoding')]),
                          headers=original)
                self.require_new(headers=later)

    def test_missing_date_on_forward(self):
        out = self.ask(0, (503, [], b'busy', 4))
        self.assertEqual(values(out[1], b'date'), [date(4)])

    def test_mismatched_strong_tag(self):
        self.seed(reply(0, b'max-age=0', [TAG]))
        other = (b'etag', b'"b"')
        out = self.ask(1, reply(1, extra=[other], status=304, data=b''),
                       [(b'if-none-match', other[1])])
        self.assertEqual((out[0], out[2]), (304, b''))
        self.require_new(2)

    def test_precedence(self):
        self.seed(reply(0, extra=[TAG, (b'last-modified', date(-5))]))
        out = self.ask(1, reply(1, extra=[TAG]),
                       [(b'if-none-match', b'"b"'), (b'if-modified-since', date(0))])
        self.assertEqual((out[0], out[2]), (200, b'old'))

    def test_rfc850_expires_over_fifty_years(self):
        # Received at 2023-11-14 22:13:20 UTC. 2073 + one second rolls to 1973.
        for t in (0, 1):
            with self.subTest(t=t):
                self.cache = Cache()
                self.seed(reply(0, None, [(b'expires', b'Wednesday, 14-Nov-73 22:13:21 GMT')]))
                self.require_new(t)

    def test_large_age(self):
        self.seed(reply(0, extra=[(b'age', b'9' * 5000)]))
        self.require_new()

    def test_revalidation_failure(self):
        self.seed(reply(0, b'max-age=1, must-revalidate', [TAG]))
        out = self.ask(2, reply(2, b'no-store', status=503, data=b'error'))
        self.assertTrue(self.calls)
        if out is not None:
            self.assertTrue(400 <= out[0] < 600)

    def test_age_on_hit(self):
        for stamp, ages in [(0, [13]), (-20, [13, 29])]:
            with self.subTest(stamp=stamp):
                self.cache = Cache()
                self.seed(reply(stamp, extra=[(b'age', b'4')], delay=2))
                out = self.ask(9, reply(9, data=b'new'))
                if not self.calls:
                    self.assertEqual(out[2], b'old')
                    self.assertIn(values(out[1], b'age'), [[str(a).encode()] for a in ages])

    def test_expiry_equality(self):
        for cc in (None, b'max-age=13', b'max-age=90, S-MaxAge=13'):
            with self.subTest(cc=cc):
                self.cache = Cache()
                self.seed(reply(0, cc, [(b'age', b'4'),
                                       (b'expires', date(90 if cc else 13))], delay=2))
                self.require_new(9)

    def test_disconnected_restrictions(self):
        for cc in (b'max-age=1, must-revalidate', b'max-age=1, proxy-revalidate',
                   b's-maxage=1', b'max-age=60, no-cache'):
            with self.subTest(cc=cc):
                self.cache = Cache()
                self.seed(reply(0, cc))
                out = self.ask(2, None, [(CC, b'max-stale')])
                if out is not None:
                    self.assertTrue(400 <= out[0] < 600)

    def test_write_through_and_invalidation(self):
        for method in (b'POST', b'PUT', b'DELETE'):
            for code in (204, 303):
                with self.subTest(method=method, code=code):
                    self.cache = Cache()
                    self.seed(reply(0, extra=[VARY]), headers=[LANG])
                    body = b'' if method == b'DELETE' else b'change'
                    out = self.ask(1, reply(1, None, [(b'location', b'/y')], code, b''),
                                   method=method, body=body)
                    self.assertEqual(out[0], code)
                    self.assertEqual([(m, p, b) for m, p, _, b in self.calls],
                                     [(method, b'/x', body)])
                    self.require_new(2, headers=[LANG])

    def test_head_no_body(self):
        self.seed(reply(0))
        self.assertEqual(self.ask(1, reply(1, data=b''), method=b'HEAD')[2], b'')

    def test_head_cannot_fill_get(self):
        self.seed(reply(0, data=b''), method=b'HEAD')
        self.require_new()

    def test_partial_cannot_fill_get(self):
        self.seed(reply(0, extra=[(b'content-range', b'bytes 0-2/6')],
                        status=206), headers=[(b'range', b'bytes=0-2')])
        self.require_new()

    def test_origin_only_condition(self):
        self.seed(reply(0, extra=[TAG]))
        out = self.ask(1, reply(1, None, status=412, data=b''), [(b'if-match', b'"b"')])
        self.assertEqual(out[0], 412 if self.calls else 200)

    def test_validation_update(self):
        self.seed(reply(0, b'max-age=1', [TAG, (b'last-modified', date(-90)),
                                         (b'x-info', b'old'), (b'x-keep', b'ok')]))

        def validate(h):
            if values(h, b'if-modified-since') or values(h, b'if-none-match'):
                self.assertIn(TAG[1], b','.join(values(h, b'if-none-match')))
                return reply(2, extra=[TAG, (b'x-info', b'new')], status=304, data=b'')
            return reply(2, data=b'full')

        out = self.ask(2, validate)
        self.assertTrue(self.calls)
        if values(self.calls[0][2], b'if-none-match'):
            self.assertEqual((out[0], out[2]), (200, b'old'))
            self.assertEqual(values(out[1], b'x-info'), [b'new'])
            self.assertEqual(values(out[1], b'x-keep'), [b'ok'])
            again = self.ask(3, reply(3))
            if not self.calls:
                self.assertEqual(values(again[1], b'x-info'), [b'new'])
        else:
            self.assertEqual(out[2], b'full')

    def test_client_union(self):
        self.seed(reply(0, b'max-age=1', [TAG]))

        def upstream(h):
            if TAG[1] in b','.join(values(h, b'if-none-match')):
                return reply(2, extra=[TAG], status=304, data=b'')
            return reply(2, extra=[TAG])

        out = self.ask(2, upstream, [(b'if-none-match', b'"b"')])
        self.assertTrue(self.calls)
        self.assertEqual((out[0], out[2]), (200, b'old'))


class Capabilities(Fixture):
    """A skip records an unobserved option, not a failed obligation."""
    def observe_hit(self, t=1, headers=()):
        result = self.ask(t, reply(t, data=b'new'), headers)
        if self.calls:
            self.skipTest('forwarded')
        self.assertEqual(result[2], b'old')
        return result

    def test_fresh(self):
        self.seed(reply(0))
        self.observe_hit()

    def test_rfc850_expires_under_fifty_years(self):
        self.seed(reply(0, None, [(b'expires', b'Tuesday, 14-Nov-73 22:13:19 GMT')]))
        self.observe_hit(0)

    def test_rfc850_expires_exactly_fifty_years(self):
        self.seed(reply(0, None, [(b'expires', b'Tuesday, 14-Nov-73 22:13:20 GMT')]))
        self.observe_hit(0)

    def test_expires(self):
        self.seed(reply(0, None, [(b'expires', date(10))]))
        self.observe_hit(9)

    def test_authorized_public(self):
        self.seed(reply(0, b'public, max-age=60'), headers=[AUTH])
        self.observe_hit(headers=[AUTH])

    def test_variants_coexist(self):
        self.seed(reply(0, extra=[VARY]), headers=[LANG])
        self.ask(1, reply(1, extra=[VARY], data=b'fr'), [(LANG[0], b'fr')])
        self.observe_hit(2, [LANG])

    def test_etag_validation(self):
        self.seed(reply(0, b'max-age=0', [TAG]))
        self.require_new()
        if not values(self.calls[0][2], b'if-none-match'):
            self.skipTest('no If-None-Match')

    def test_weak_client_condition(self):
        self.seed(reply(0, extra=[TAG]))
        out = self.ask(1, reply(1, extra=[TAG], status=304, data=b''),
                       [(b'if-none-match', b'W/"a"')])
        if self.calls or out[0] != 304:
            self.skipTest('no local 304')
        self.assertEqual(out[2], b'')
        self.assertEqual(values(out[1], b'etag'), [TAG[1]])
        self.assertEqual(values(out[1], CC), [b'max-age=60'])
        self.assertTrue(values(out[1], b'date'))

    def test_repeated_condition_with_comma(self):
        tag = (b'etag', b'"x,y"')
        self.seed(reply(0, extra=[tag]))
        out = self.ask(1, reply(1, extra=[tag], status=304, data=b''),
                       [(b'if-none-match', b'"b"'), (b'if-none-match', b'W/"x,y"')])
        if self.calls or out[0] != 304:
            self.skipTest('no local 304')
        self.assertEqual(out[2], b'')
        self.assertEqual(values(out[1], b'etag'), [tag[1]])

    def test_request_no_store(self):
        self.seed(reply(0), headers=[(CC, b'no-store')])
        self.ask(1, reply(1, data=b'new'))
        if not self.calls:
            self.skipTest('reused response after request no-store')

    def test_min_fresh(self):
        self.seed(reply(0))
        self.ask(59, reply(59), [(CC, b'min-fresh=2')])
        if not self.calls:
            self.skipTest('reused with only 1 second left')

    def test_only_if_cached(self):
        out = self.ask(0, reply(0), [(CC, b'only-if-cached')])
        if self.calls or not out or out[0] != 504:
            self.skipTest('no local 504')

    def test_stale_disconnected(self):
        self.seed(reply(0, b'max-age=1'))
        out = self.ask(2, None)
        if not out or out[0] != 200:
            self.skipTest('declined stale response')
        self.assertEqual(out[2], b'old')
        self.assertEqual(values(out[1], b'age'), [b'2'])
