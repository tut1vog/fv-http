"""Exercise StoreProxy using only proxy-side framing helpers."""
from proxy_store import StoreProxy
from proxy_check import Message, setup, feed, wire

TAG = (b'etag', b'"1"')
FRESH = (b'cache-control', b'max-age=10, s-maxage=10')
CHECK = (b'if-none-match', b'W/"1"')
START = 1735689600


def check(d, u):
    p = StoreProxy(d, u)
    p.now = START
    p.start()
    setup(p, 'down', d)
    setup(p, 'up', u)
    down = up = 0

    def request(t, method=b'GET', fields=(), body=b'', fetch=False):
        nonlocal down
        p.now = START + t
        msg = Message(method, list(fields), path=b'/item')
        msg.body.extend(body)
        client, origin = feed(p, 'down', d, down, msg)
        down += 1
        if fetch:
            assert b'/item' in wire(origin) and wire(origin).count(b'edge') == 1
            assert not p.down.pending and p.pending_exchange
            return wire(origin)
        assert not origin and not p.routes and not p.pending_exchange
        return wire(client)

    def answer(status, fields, body=b'', method=b'GET'):
        nonlocal up
        msg = Message(method, list(fields), status)
        msg.body.extend(body)
        client, _ = feed(p, 'up', u, up, msg)
        up += 1
        assert not p.pending_exchange and not p.routes
        assert wire(client).count(b'edge') == 1
        return wire(client)

    request(0, fetch=True)
    assert b'alpha' in answer(200, [TAG, FRESH], b'alpha')
    hit = request(1)
    assert b'alpha' in hit and b'age' in hit
    head = request(2, b'HEAD')
    assert b'200' in head and b'alpha' not in head and b'content-length' in head
    conditional = request(9, fields=[CHECK])
    assert b'304' in conditional and b'alpha' not in conditional
    assert b'if-none-match' in request(10, fetch=True)
    assert b'alpha' in answer(304, [TAG, FRESH])
    assert b'alpha' in request(19)
    sent = request(20, fields=[(b'if-none-match', b'"9"')], fetch=True)
    assert b'"9"' in sent and b'"1"' in sent
    assert b'alpha' in answer(304, [TAG, FRESH])
    request(30, fields=[CHECK], fetch=True)
    assert b'304' in answer(304, [TAG, FRESH])
    request(31, b'POST', [(b'if-match', b'"0"')], b'beta', True)
    assert b'412' in answer(412, [], method=b'POST')
    assert b'alpha' in request(32)
    assert b'beta' in request(33, b'POST', body=b'beta', fetch=True)
    answer(200, [(b'cache-control', b'no-store')], b'beta', b'POST')
    assert b'504' in request(34, fields=[(b'cache-control', b'only-if-cached')])
    assert b'if-none-match' not in request(35, fetch=True)
    answer(200, [(b'etag', b'"2"'), FRESH], b'beta')
    assert b'beta' in request(36)
    assert up == 7 and down == 14


if __name__ == '__main__':
    for down_version in (1, 2, 3):
        for up_version in (1, 2, 3):
            check(down_version, up_version)
    print('StoreProxy passed all nine protocol pairs')
