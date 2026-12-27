"""Standalone checks for the shared proxy using a deterministic upstream."""
from cache_proxy import Cache, one, render, values

T = 1767225600
SHORT = b'Thursday, 01-Jan-76 00:00:01 GMT'
OLD = b'Thu, 01 Jan 1976 00:00:01 GMT'
NOW = b'Thu, 01 Jan 2026 00:00:00 GMT'
TAG = (b'etag', b'"a"')
LM = (b'last-modified', SHORT)
EXP = (b'expires', SHORT)
FRESH = (b'cache-control', b'max-age=60')
CHECK = (b'cache-control', b'no-cache')
IMS = (b'if-modified-since', SHORT)
STAR = (b'if-none-match', b'*')


class Session:
    def __init__(self):
        self.cache = Cache()
        self.calls = []

    def ask(self, offset, headers=(), response=None, method=b'GET'):
        def fetch(m, path, q, body):
            assert response is not None, 'unexpected upstream request'
            self.calls.append(q)
            return response

        before = len(self.calls)
        reply = self.cache.exchange(T + offset, method, b'/', list(headers), b'', fetch)
        assert len(self.calls) == before + int(response is not None)
        return reply


def age_after_update():
    for method, code in ((b'GET', 304), (b'HEAD', 304), (b'HEAD', 200)):
        for incoming, expected in (([], 2), ([(b'age', b'7')], 9)):
            s = Session()
            s.ask(0, response=(200, [TAG, FRESH, (b'age', b'50')], b'a', 0))
            assert values(s.ask(1)[1], b'age') == [b'51']
            # At expiry the validating message has one second of delay.
            reply = s.ask(10, response=(code, [TAG] + incoming, b'', 1), method=method)
            assert reply[0] == 200 and reply[2] == (b'a' if method == b'GET' else b'')
            _, h, data = s.ask(12)
            assert data == b'a' and values(h, b'age') == [b'%d' % expected]
            # Last fresh second and exact expiry depend on the new Age source.
            expiry = 12 + 60 - expected
            assert values(s.ask(expiry - 1)[1], b'age') == [b'59']
            s.ask(expiry, response=(304, [TAG], b'', 0))
            assert values(s.ask(expiry + 1)[1], b'age') == [b'1']

    # Combining adjacent partial responses also merges older fields.
    s = Session()
    for t, i, body, extra in ((0, b'0-1', b'ab', [(b'age', b'50')]),
                              (1, b'2-3', b'cd', [])):
        fields = [TAG, FRESH, (b'content-range', b'bytes ' + i + b'/4')] + extra
        s.ask(t, [(b'range', b'bytes=' + i)], (206, fields, body, 0))
    status, h, data = s.ask(2)
    assert (status, data, values(h, b'age')) == (200, b'abcd', [b'1'])

    # An earlier Date can still dominate zero incoming Age plus delay.
    s = Session()
    s.ask(0, response=(200, [TAG, FRESH, (b'age', b'90')], b'a', 0))
    s.ask(10, response=(304, [TAG, (b'date', NOW)], b'', 1))
    assert values(s.ask(12)[1], b'age') == [b'12']


def fields():
    s = Session()
    s.ask(0, response=(200, [TAG, LM, EXP], b'a', 0))
    s.ask(1, response=(304, [TAG], b'', 1))
    assert one(s.calls[-1], b'if-modified-since') == OLD
    # Expires remains 1976. Even an identical value supplied again moves to 2076.
    s.ask(3, response=(304, [TAG, EXP], b'', 0))
    assert one(s.calls[-1], b'if-modified-since') == OLD
    status, h, data = s.ask(4, [(b'if-modified-since', NOW)])
    assert (status, data) == (304, b'')
    assert one(h, b'date') == render(T + 3) and one(h, b'age') == b'1'
    s.ask(5, [CHECK], (304, [TAG, LM, (b'date', render(T + 6))], b'', 1))
    assert s.ask(7, [(b'if-modified-since', NOW)])[0] == 200
    assert s.ask(8, [IMS])[0] == 304

    s = Session()
    s.ask(0, response=(200, [TAG, (b'date', SHORT), FRESH], b'a', 0))
    reply = s.ask(2, response=(304, [TAG], b'', 2))
    assert one(reply[1], b'date') == render(T + 4)
    _, h, data = s.ask(5)
    assert data == b'a' and one(h, b'age') == b'3'
    assert one(h, b'date') == render(T + 4)
    s.ask(6, [CHECK], (304, [TAG, (b'date', SHORT)], b'', 0))
    assert one(s.ask(7)[1], b'date') == SHORT


def conditions():
    for code in (200, 201, 202, 203, 204, 205, 301, 404, 410, 412, 501):
        s = Session()
        s.ask(0, response=(code, [FRESH], b'', 0))
        expected = 304 if code < 300 or code == 412 else code
        assert s.ask(1, [STAR])[0] == expected
        assert s.ask(2, [IMS], method=b'HEAD')[0] == expected
    s = Session()
    s.ask(0, response=(200, [FRESH, TAG], b'a', 0))
    assert s.ask(0, [IMS])[0] == 200
    assert s.ask(1, [IMS])[0] == 304
    assert s.ask(1, [IMS, (b'if-none-match', b'')])[0] == 200
    assert s.ask(1, [IMS, (b'if-none-match', b'"b"')])[0] == 200
    assert s.ask(1, [IMS, IMS])[0] == 200
    assert s.ask(1, [(b'if-match', b'"b"'), (b'if-unmodified-since', OLD)])[0] == 200
    assert s.ask(1, [CHECK, IMS], (304, [TAG], b'', 0))[0] == 304

    s = Session()
    s.ask(0, response=(200, [FRESH, TAG], b'a', 0))
    assert s.ask(0, [CHECK, IMS], (304, [TAG], b'', 2))[0] == 200
    assert s.ask(3, [CHECK, (b'if-none-match', b'W/"a"')], (304, [TAG], b'', 0))[0] == 304
    assert values(s.calls[-1], b'if-none-match') == [b'W/"a"', b'"a"']


def leap_boundary():
    # HFCacheInstant.modified_at_midnight and exact_range, with trusted=false.
    midnight = 1483228800 - T
    second = b'Sat, 31 Dec 2016 23:59:60 GMT'
    s = Session()
    s.ask(midnight, response=(200, [FRESH, (b'last-modified', render(T + midnight))], b'ab', 0))
    assert s.ask(midnight + 1, [(b'if-modified-since', second)])[0] == 200
    s = Session()
    s.ask(midnight, response=(200, [FRESH, (b'last-modified', second)], b'ab', 0))
    assert s.ask(midnight + 1, [(b'range', b'bytes=0-0'), (b'if-range', second)])[2] == b'ab'

    leap = b'Wed, 31 Dec 2025 23:59:60 GMT'
    for earlier, later in ((leap, NOW), (b'Thu, 01 Jan 2026 00:00:60 GMT', render(T + 60))):
        for name in (b'last-modified', b'date'):
            for stored, condition, expected in ((later, earlier, 200), (earlier, later, 304),
                                                (earlier, earlier, 304)):
                s = Session()
                s.ask(0, response=(200, [FRESH, (name, stored)], b'a', 0))
                for method in (b'GET', b'HEAD'):
                    status, h, data = s.ask(1, [(b'if-modified-since', condition)], method=method)
                    assert status == expected
                    assert data == (b'a' if method == b'GET' and status == 200 else b'')
                    assert one(h, b'age') == b'1'

    s = Session()
    s.ask(0, response=(200, [FRESH], b'a', 0))
    assert s.ask(1, [(b'if-modified-since', leap)])[0] == 200

    for code, method in ((200, b'HEAD'), (304, b'GET')):
        for updated, matches in ((leap, True), (NOW, False)):
            s = Session()
            s.ask(0, response=(200, [(b'last-modified', leap)], b'a', 0))
            s.ask(1, response=(code, [FRESH, (b'last-modified', updated)], b'', 0), method=method)
            assert one(s.calls[-1], b'if-modified-since') == leap
            assert s.ask(2, [(b'cache-control', b'only-if-cached')])[0] == (200 if matches else 504)

    # Both variants fit. The earlier Date was inserted last.
    s = Session()
    for vary, stamp, data in ((b'x', NOW, b'new'), (b'y', leap, b'old')):
        s.ask(0, [CHECK], (200, [FRESH, (b'vary', vary), (b'date', stamp)], data, 0))
    assert s.ask(1)[2] == b'new'


def validators():
    s = Session()
    s.ask(0, response=(200, [LM, (b'cache-control', b'max-age=0')], b'a', 0))
    assert s.ask(2, response=(304, [(b'last-modified', OLD), FRESH], b'', 0))[2] == b'a'
    assert s.ask(3)[2] == b'a'
    s = Session()
    s.ask(0, response=(200, [LM, (b'cache-control', b'max-age=0')], b'a', 0))
    assert s.ask(2, response=(304, [LM, FRESH], b'', 0)) is None
    s.ask(3, response=(200, [FRESH], b'b', 0))

    for value, match in ((OLD, True), (SHORT, False)):
        s = Session()
        s.ask(0, response=(200, [LM, (b'cache-control', b'max-age=0')], b'a', 0))
        s.ask(2, response=(200, [(b'last-modified', value), FRESH], b'', 0), method=b'HEAD')
        assert s.ask(3, [(b'cache-control', b'only-if-cached')])[0] == (200 if match else 504)


def generation():
    client = (b'if-modified-since', NOW)
    for tags in ([], [TAG]):
        s = Session()
        s.ask(0, response=(200, [LM, FRESH] + tags, b'a', 0))
        reply = s.ask(2, [CHECK, client], (304, tags + [(b'last-modified', OLD)], b'', 1))
        assert reply[0] == 304
        assert values(s.calls[-1], b'if-modified-since') == [NOW]
        assert values(s.calls[-1], b'if-none-match') == [v for _, v in tags]
        assert one(reply[1], b'date') == render(T + 3)

    span = (b'range', b'bytes=0-1')
    fragment = (206, [TAG, FRESH, (b'content-range', b'bytes 0-1/4')], b'ab', 0)
    # Without an If-None-Match field the cache can generate its own validator.
    s = Session()
    s.ask(0, [span], fragment)
    result = s.ask(1, [span, CHECK], (304, [TAG], b'', 1))
    assert values(s.calls[-1], b'if-none-match') == [b'"a"']
    assert result[0] == 206 and result[2] == b'ab'
    assert one(result[1], b'content-range') == b'bytes 0-1/4'
    assert s.ask(3, [(b'cache-control', b'only-if-cached')])[0] == 504

    # A present empty value counts as a client list. Do not add a partial tag.
    for client_tags in ([(b'if-none-match', b'')], [(b'if-none-match', b'"b"')]):
        s = Session()
        s.ask(0, [span], fragment)
        assert s.ask(1, [span])[2] == b'ab'
        assert s.ask(2, [span, CHECK] + client_tags, fragment)[2] == b'ab'
        assert values(s.calls[-1], b'if-none-match') == [v for _, v in client_tags]
    s = Session()
    s.ask(0, response=(200, [FRESH, TAG], b'abcd', 0))
    result = s.ask(1, [CHECK, (b'if-none-match', b'"b"')], (304, [TAG], b'', 1))
    assert values(s.calls[-1], b'if-none-match') == [b'"b"', b'"a"']
    assert result[0] == 200 and result[2] == b'abcd'


if __name__ == '__main__':
    age_after_update()
    fields()
    conditions()
    leap_boundary()
    validators()
    generation()
    print('proxy clock checks passed')
