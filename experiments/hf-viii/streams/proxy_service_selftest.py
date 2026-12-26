"""Synthetic gateway peers only. Run with PYTHONPATH=../cache python3 -B."""
from proxy_service import ServiceProxy
from proxy_check import setup, feed, wire, Message
from proxy_cancel_selftest import signal, response, empty
from proxy_drain_selftest import request, success, notice
from proxy_store_selftest import START, TAG, FRESH
from proxy_wire import h2, word, MAX, Leg
from proxy_trail_selftest import unpack


def begin(d, u):
    p = ServiceProxy(d, u)
    p.now = START
    p.start()
    setup(p, 'down', d)
    setup(p, 'up', u)
    return p


def item(p, seq, fields=()):
    return feed(p, 'down', p.down.v, seq, Message(b'GET', list(fields), path=b'/item'))


def fill(p, seq):
    msg = Message(b'GET', [TAG, FRESH], 200)
    msg.body.extend(b'alpha')
    events = feed(p, 'up', p.up.v, seq, msg)[0]
    assert b'date' in dict(unpack(p.down.v, events, b'alpha', []))


def mixed(d, u):
    p = begin(d, u)
    assert item(p, 0)[1]
    assert request(p, 1)[1]
    if u != 1:
        second = success(p, 1)
        assert p.pending_exchange and (d == 1 or b'/r1' in wire(second))
    first = Message(b'GET', [TAG, FRESH], 200)
    first.body.extend(b'alpha')
    data = wire(feed(p, 'up', u, 0, first)[0])
    assert b'alpha' in data and b'date' in data
    if u == 1:
        assert b'date' in wire(success(p, 1))
    elif d == 1:
        assert data.index(b'alpha') < data.index(b'/r1')
    assert not p.pending_exchange
    if u == 1:
        p.receive('up', (None, b'', 'fin'))
    else:
        assert not notice(p, MAX if u == 2 else (1 << 62)-4)
    err, sent = request(p, 2)
    assert not sent and b'502' in wire(err) and b'date' in wire(err)
    hit, sent = item(p, 3)
    assert not sent and b'alpha' in wire(hit)
    if d == 3:
        assert p.receive('down', signal(12, 'stop')) == empty
    p.now += 11
    miss, sent = item(p, 4)
    assert not sent and b'alpha' not in wire(miss) and not p.pending_exchange


def downstream(u):
    p = begin(3, u)
    request(p, 0)
    item(p, 1)
    request(p, 2)
    down, up = p.receive('down', signal(4, 'stop'))
    assert down == [signal(4, 'reset')] and not p.pending_exchange
    expected = {1: [], 2: [(None, h2(3, 3, 0, word(8)), 'open')],
                3: [signal(4, 'stop')]}
    assert up == expected[u]
    assert success(p, 0)[0][0] == 0
    assert not success(p, 1)
    assert success(p, 2)[0][0] == 8
    assert not p.routes and not p.cache.db
    assert item(p, 3)[1]
    fill(p, 3)


def race(d, signal_first):
    p = begin(d, 3)
    item(p, 0)
    fill(p, 0)
    item(p, 1)  # no allocation
    request(p, 2)
    assert p.receive('up', (4, response[:-1], 'open')) == empty
    assert not notice(p, (1 << 62)-4)
    if signal_first:
        result, up = p.receive('up', signal(4, 'stop', 267))
        assert up == [signal(4, 'stop')] and not notice(p, 4)
    else:
        result = notice(p, 4)
        assert p.receive('up', signal(4, 'stop', 267)) == empty
    assert b'502' in wire(result) and b'abc' not in wire(result)
    if d == 3:
        assert result[0][0] == 8
    assert p.receive('up', signal(4, 'reset', 267)) == empty
    assert p.receive('up', (4, response[-1:], 'fin')) == empty
    assert p.origin_rejections == {4} and not p.routes
    assert b'alpha' in wire(item(p, 3)[0])


def conflicts(u):
    p = begin(1, u)
    item(p, 0)
    fill(p, 0)
    for path in (b'/file', b'/trace', b'/clock', b'/other', b'/item'):
        raw = (b'GET ' + path + b' HTTP/1.1\r\nHost: example.org\r\n'
               b'Connection: If-Match\r\nIf-Match: *\r\n\r\n')
        error, sent = p.receive('down', (None, raw, 'open'))
        assert not sent and b'400' in wire(error) and b'date' in wire(error)
    assert b'alpha' in wire(item(p, 6)[0])


def cancel_fetch(u, partial, write, status=200):
    p = begin(3, u)
    item(p, 0)
    fill(p, 0)
    method = b'POST' if write else b'GET'
    req = Message(method, [] if write else [(b'cache-control', b'no-cache')], path=b'/item')
    if write:
        req.body.extend(b'beta')
    assert feed(p, 'down', 3, 1, req)[1]
    reply = Message(method, [(b'cache-control', b'no-store')], status)
    reply.body.extend(b'beta')
    peer = Leg(None, u, True)
    peer.send((1, 3, 4)[u-1], reply, 0)
    if partial:
        sid, data, end = peer.out.pop(0)
        if u == 2:
            head = data
        else:
            head = data[:-4]
            peer.out.insert(0, (sid, data[-4:], end))
        assert p.receive('up', (sid, head, 'open')) == empty
        assert p.up.active
    assert p.receive('down', signal(4, 'stop'))[0] == [signal(4, 'reset')]
    for event in peer.out:
        assert not p.receive('up', event)[0]
    p.now += 2
    down, up = item(p, 2, [(b'if-none-match', b'"1"')])
    if write and status == 200:
        assert not down and b'/item' in wire(up)
    else:
        assert not up and b'304' in wire(down)


def queued():
    p = begin(3, 2)
    item(p, 0)
    fill(p, 0)
    p.receive('up', (None, h2(4, 0, 0, b'\0\3' + word(0)), 'open'))
    assert request(p, 1) == empty
    assert b'alpha' in wire(item(p, 2)[0])
    assert p.receive('down', signal(4, 'stop')) == ([signal(4, 'reset', 267)], [])
    assert not p.queue


if __name__ == '__main__':
    for version in (1, 2, 3):
        for other in (1, 2, 3):
            mixed(version, other)
        downstream(version)
        conflicts(version)
        cancel_fetch(version, True, True, 412)
        for first in (False, True):
            race(version, first)
            for write in (False, True):
                cancel_fetch(version, first, write)
    queued()
    print('ServiceProxy passed nine pairs, cache, drain, conflict and cancellation checks')
