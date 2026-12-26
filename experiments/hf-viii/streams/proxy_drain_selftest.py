"""Proxy-side drain tests, including distinct upstream/downstream numbering."""
from proxy_check import setup, feed, wire, Message
from proxy_drain import DrainProxy
from proxy_wire import h2, h3, var, word, MAX


def begin(d, u):
    p = DrainProxy(d, u)
    p.start()
    setup(p, 'down', d)
    setup(p, 'up', u)
    return p


def notice(p, n):
    event = ((None, h2(7, 0, 0, word(n) + word(0)), 'open') if p.up.v == 2
             else (3, h3(7, var(n)), 'open'))
    client, origin = p.receive('up', event)
    assert not origin
    return client


def request(p, i):
    msg = Message(b'GET', [], path=b'/r%d' % i)
    return feed(p, 'down', p.down.v, i, msg)


def success(p, i):
    msg = Message(b'GET', [], 200)
    msg.body.extend(b'/r%d' % i)
    return feed(p, 'up', p.up.v, i, msg)[0]


def check(d, u):
    p = begin(d, u)
    high = MAX if u == 2 else (1 << 62)-4
    for i in range(3):
        client, origin = request(p, i)
        assert not client and b'/r%d' % i in wire(origin)
    assert not notice(p, high)
    later, origin = request(p, 3)
    assert not origin
    second = success(p, 1)
    limit = 3 if u == 2 else 8
    rejected = notice(p, limit)
    assert not notice(p, limit)
    if u == 3:
        assert p.receive('up', (8, b'', 'reset')) == ([], [])
    else:
        assert p.receive('up', (None, h2(3, 5, 0, word(7)), 'open')) == ([], [])
    first = success(p, 0)
    if d == 1:
        assert not later and not second and not rejected
        raw = wire(first)
        assert raw.index(b'/r0') < raw.index(b'/r1') < raw.index(b'502')
        assert raw.count(b'502') == 2
    else:
        for seq, events, expected in [(3, later, b'502'), (1, second, b'/r1'),
                                      (2, rejected, b'502'), (0, first, b'/r0')]:
            assert expected in wire(events)
            for sid, data, _ in events:
                if d == 3:
                    assert sid == seq*4
                else:
                    assert data[5:9] == word(seq*2+1)
    client, origin = request(p, 4)
    assert b'502' in wire(client) and not origin and not p.routes and not p.ready
    assert p.up.serial == 3
    try:
        notice(p, high)
    except ValueError as ex:
        assert ('PROTOCOL_ERROR' if u == 2 else 'H3_ID_ERROR') in str(ex)
    else:
        raise AssertionError('increasing notice accepted')

    p = begin(d, u)
    request(p, 0)
    assert not notice(p, high)
    assert b'502' in wire(notice(p, 0))
    assert not p.routes


def credit():
    p = begin(1, 2)
    settings = b'\0\3' + word(1) + b'\0\4' + word(0)
    p.receive('up', (None, h2(4, 0, 0, settings), 'open'))
    msg = Message(b'POST', [], path=b'/r0')
    msg.body.extend(b'pending')
    assert b'pending' not in wire(feed(p, 'down', 1, 0, msg)[1])
    assert request(p, 1) == ([], [])
    assert not notice(p, MAX)
    assert not p.queue and not notice(p, 1)
    _, origin = p.receive('up', (None, h2(8, 1, 0, word(7)), 'open'))
    assert b'pending' in wire(origin)
    raw = wire(success(p, 0))
    assert raw.index(b'/r0') < raw.index(b'502')
    assert not p.routes and not p.up.pending


if __name__ == '__main__':
    for down in (1, 2, 3):
        for up in (2, 3):
            check(down, up)
    credit()
    print('6 pairs, ordering, zero cut, late reset, monotonicity and H2 credit passed')
