"""Service acceptance probes using synthetic proxy-side peers."""
from proxy_service_selftest import begin, request, success, item, fill, wire, empty
from proxy_check import Message, feed
from proxy_wire import Leg, word, h2, h3, pack, var
from proxy_cancel_selftest import signal


def expect(d, u, path):
    p = begin(d, u)
    if path == b'/item':
        item(p, 0)
        fill(p, 0)
    i = p.up.serial
    m = Message(b'POST', [(b'expect', b'100-continue'), (b'content-length', b'3')], path=path)
    m.body.extend(b'xyz')
    peer = Leg(None, d, False)
    sid = (i, 2*i+1, 4*i)[d-1]
    peer.send(sid, m, 0, early=True)
    client, sent = p.receive('down', peer.out.pop())
    assert not client and path in wire(sent) and b'xyz' not in wire(sent)
    interim = feed(p, 'up', u, i, Message(b'POST', [], 100))[0]
    assert b'100' in wire(interim)
    peer.send(sid, m, 0, rest=True)
    assert b'xyz' in wire(p.receive('down', peer.out.pop())[1])
    res = Message(b'POST', [], 200)
    res.body.extend(b'xyz')
    assert b'xyz' in wire(feed(p, 'up', u, i, res)[0])
    assert not p.cache.db and not p.routes


def closure(d):
    p = begin(d, 1)
    request(p, 0)
    head = b'HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 3\r\n\r\n'
    assert p.receive('up', (None, head, 'open')) == empty
    later, sent = request(p, 1)
    assert not sent
    prior, sent = p.receive('up', (None, b'xyz', 'open'))
    assert sent == [(None, b'', 'fin')]
    assert b'xyz' in wire(prior) and b'502' in wire(prior + later)
    assert p.receive('up', (None, b'', 'fin')) == empty
    p = begin(d, 1)
    request(p, 0)
    bad = b'HTTP/1.1 200 OK\r\nContent-Length: x\r\n\r\n'
    client, sent = p.receive('up', (None, bad, 'open'))
    assert b'502' in wire(client) and sent == [(None, b'', 'fin')]


def invalid(u):
    p = begin(1, u)
    request(p, 0)
    bad = b'GET / HTTP/1.1\r\nHost: example.org\r\nContent-Length: x\r\n\r\n'
    assert p.receive('down', (None, bad, 'open')) == empty
    events = success(p, 0)
    assert wire(events).index(b'/r0') < wire(events).index(b'400')
    assert events[-1][2] == 'fin' and b'connection: close' in wire(events)


def cookies(d):
    p = begin(d, 3)
    assert item(p, 0, [(b'cookie', b'a=1'), (b'cookie', b'b=2')])[1]
    fields = p.pending_exchange[1][3]
    assert [v for k, v in fields if k == b'cookie'] == [b'a=1; b=2']


def multiplex():
    p = begin(2, 3)
    request(p, 1)
    assert p.receive('down', (None, h2(8, 1, 0, word(10)), 'open')) == empty
    for side in ('up', 'down'):
        p = begin(3, 3)
        if side == 'up':
            request(p, 0)
        raw = h3(1, b'\0\x7f' + b'\x80'*9 + b'\x01')
        try:
            p.receive(side, (0, raw, 'fin'))
        except ValueError as exc:
            assert str(exc) == 'stream 0 QPACK_DECOMPRESSION_FAILED'
        else:
            raise AssertionError(side)
    p = begin(3, 3)
    req = Message(b'POST', [(b'expect', b'100-continue'), (b'content-length', b'3')], path=b'/')
    assert p.receive('down', (0, h3(1, pack(3, req.forward(0, 3, early=True))), 'open'))[1]
    assert p.receive('up', signal(0, 'stop', 256))[1] == [signal(0, 'reset', 256)]
    assert p.receive('up', signal(0, 'stop', 256)) == empty
    assert p.receive('down', (0, h3(0, b'xyz'), 'fin')) == empty
    p = begin(3, 3)
    head = h3(1, pack(3, req.forward(0, 3, early=True)))
    assert p.receive('down', (0, head, 'open'))[1]
    down, up = p.receive('up', (3, h3(7, var(0)), 'open'))
    assert b'502' in wire(down) and up == [signal(0, 'reset')]
    assert p.receive('down', (0, h3(0, b'xyz'), 'fin')) == empty
    assert p.receive('up', signal(0, 'stop', 267)) == empty


if __name__ == '__main__':
    for v in (1, 2, 3):
        for u in (1, 2, 3):
            for path in (b'/echo', b'/item'):
                expect(v, u, path)
        closure(v)
        invalid(v)
        if v != 1:
            cookies(v)
    multiplex()
    print('Proxy acceptance checks passed')
