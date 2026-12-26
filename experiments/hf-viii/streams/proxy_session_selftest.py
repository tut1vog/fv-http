"""Mixed serial transactions over a single pair of proxy legs."""
from proxy_session import SessionProxy
from proxy_check import setup, feed, wire, Message
from proxy_store_selftest import START, TAG, FRESH, CHECK
from proxy_trail_selftest import Sender, TRACE, unpack

DATE = b'Sat, 31 Dec 2016 23:59:60 GMT'
NO_STORE = (b'cache-control', b'no-store')


def check(d, u):
    p = SessionProxy(d, u)
    p.start()
    setup(p, 'down', d)
    setup(p, 'up', u)
    down = up = 0

    def exchange(t, method, path, request=(), body=b'', status=200, fields=(),
                 content=b'', hit=False, revalidated=False):
        nonlocal down, up
        p.now = START + t
        trace = path == b'/trace'
        steps = [(TRACE, b'M'), (TRACE, b'M')] if trace else []
        req = Sender(method, list(request), path=path)
        req.trace = trace
        req.body.extend(body)
        req.outgoing_trailers = steps
        client, origin = feed(p, 'down', d, down, req)
        down += 1
        if hit:
            assert not origin and not p.routes
            assert str(status).encode() in wire(client)
            unpack(d, client, content, [])
            return
        forwarded = unpack(u, origin, body, steps)
        assert path in wire(origin)
        if trace:
            assert (TRACE, b'header') in forwarded
        if path == b'/clock':
            assert all(pair in forwarded for pair in request)
        res = Message(method, list(fields), status)
        if trace:
            res = Sender(method, list(fields), status)
            res.trace = True
            res.outgoing_trailers = steps + [(TRACE, b'origin')]
        res.body.extend(content)
        client, _ = feed(p, 'up', u, up, res)
        up += 1
        assert str(200 if revalidated else status).encode() in wire(client)
        unpack(d, client, b'alpha' if revalidated else content, res.outgoing_trailers)
        assert not p.routes and not p.pending_exchange
        assert set(p.cache.db) <= {b'/item'}
        return forwarded

    exchange(0, b'GET', b'/item', fields=[TAG, FRESH], content=b'alpha')
    exchange(1, b'GET', b'/item', hit=True, content=b'alpha')
    exchange(2, b'POST', b'/trace', [(TRACE, b'header')], b'abc', content=b'abc')
    exchange(3, b'GET', b'/clock', [(b'if-range', DATE), (b'range', b'bytes=0-0')],
             status=206, fields=[NO_STORE, (b'content-range', b'bytes 0-0/3')], content=b'a')
    exchange(4, b'GET', b'/item', [CHECK], status=304, hit=True)
    exchange(5, b'PUT', b'/clock', [(b'if-unmodified-since', DATE)], b'new',
             fields=[NO_STORE], content=b'ok')
    exchange(6, b'HEAD', b'/clock', [(b'if-modified-since', DATE)],
             fields=[NO_STORE, (b'content-length', b'3')])
    exchange(7, b'POST', b'/trace', [(TRACE, b'header')])
    exchange(9, b'GET', b'/item', hit=True, content=b'alpha')
    sent = exchange(10, b'GET', b'/item', status=304, fields=[TAG, FRESH], revalidated=True)
    assert (b'if-none-match', b'"1"') in sent
    exchange(11, b'POST', b'/item', body=b'xyz', fields=[NO_STORE], content=b'xyz')
    exchange(12, b'GET', b'/item', [(b'cache-control', b'only-if-cached')], status=504, hit=True)
    exchange(13, b'GET', b'/next', content=b'/next')
    assert down == 13 and up == 9


if __name__ == '__main__':
    for d in (1, 2, 3):
        for u in (1, 2, 3):
            check(d, u)
    print('SessionProxy passed 13 serial exchanges on each of 9 pairs')
