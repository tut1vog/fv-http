"""Synthetic peer events on one persistent client per version."""
from client import Hpack, frame, h3, qencode, values
from client_session import SessionClient
from client_store_selftest import deliver, sent


def trace(c):
    events = c.request(b'POST', b'/trace', [], b'x', (b'X', b'X'))
    assert values(sent(events, c.v), b'trailer') == [b'trace-step']
    i = c.count - 1
    trailers = [(b'trace-step', b'X'), (b'other', b'kept'), (b'trace-step', b'X, origin')]
    head = [(b':status', b'200')]
    sid = None
    if c.v == 1:
        wire = (b'HTTP/1.1 200 OK\r\ntransfer-encoding: chunked\r\n\r\n1\r\nx\r\n0\r\n'
                b'trace-step: X\r\nother: kept\r\ntrace-step: X, origin\r\n\r\n')
    elif c.v == 2:
        pack = Hpack()
        s = 2*i+1
        wire = frame(1, 4, s, pack.encode(head)) + frame(0, 0, s, b'x') + frame(1, 5, s, pack.encode(trailers))
    else:
        sid = 4*i
        wire = h3(1, qencode(head)) + h3(0, b'x') + h3(1, qencode(trailers))
    assert not c.receive((sid, wire[:-1], 'open'))[1]
    assert len(c.sections) == len(c.observed) == i
    _, replies = c.receive((sid, wire[-1:], 'fin' if c.v == 3 else 'open'))
    assert replies[0][:2] == (i, 200) and replies[0][3] == b'x'
    assert c.sections[-1] == trailers and c.observed[-1] == (b'X', b'X', b'origin')


def run(v):
    c = SessionClient(v)
    c.now = 1704067200
    c.start()
    if v == 2:
        c.receive((None, frame(4), 'open'))
    elif v == 3:
        c.receive((3, b'\0'+h3(4, b''), 'open'))
    first = [(b'etag', b'"1"')]
    c.read()
    deliver(c, 200, first, b'alpha')
    trace(c)
    leap = b'Sat, 31 Dec 2016 23:59:60 GMT'
    policy = [(b'cache-control', b'no-store')]
    request = [(b'if-range', leap), (b'range', b'bytes=0-0')]
    fs = sent(c.request(b'GET', b'/clock', request, b''), v)
    assert all(field in fs for field in request)
    deliver(c, 206, policy + [(b'content-range', b'bytes 0-0/3')], b'a')
    c.request(b'HEAD', b'/clock', [(b'if-modified-since', leap)], b'')
    deliver(c, 304, policy, size=3)
    c.now += 12
    c.request(b'PUT', b'/clock', [(b'if-unmodified-since', leap)], b'new')
    deliver(c, 200, policy, b'ok')
    assert c.current == b'alpha'
    assert values(sent(c.read(), v), b'if-none-match') == [b'"1"']
    deliver(c, 304, first, size=5)
    c.request(b'POST', b'/item', [], b'beta')
    deliver(c, 200, policy, b'beta')
    assert c.current is None
    trace(c)
    assert not values(sent(c.read(), v), b'if-none-match')
    deliver(c, 200, [(b'etag', b'"2"')], b'beta')
    assert c.current == b'beta'
    assert c.count == len(c.sections) == len(c.observed) == 9
    assert [i for i, x in enumerate(c.sections) if x] == [1, 7]
    assert [i for i, x in enumerate(c.observed) if x] == [1, 7]


if __name__ == '__main__':
    for version in (1, 2, 3):
        run(version)
    print('SessionClient passed 3 persistent sessions, 27 final responses')
