"""Service acceptance probes using synthetic proxy-side peers."""
from proxy_service_selftest import begin, request, success, item, fill, wire, empty
from proxy_check import Message, feed
from proxy_drain_selftest import notice
from proxy_store_selftest import TAG, FRESH
from proxy_trail_selftest import unpack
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


def union_validation(d, u):
    for client, expected, body in ((b'"x"', 200, b'alpha'), (None, 206, b'lp'),
                                   (b'W/"1"', 304, b'')):
        p = begin(d, u)
        item(p, 0)
        fill(p, 0)
        p.now += 10
        fields = [(b'range', b'bytes=1-2')]
        if client is not None:
            fields.append((b'if-none-match', client))
        down, sent = item(p, 1, fields)
        assert not down and b'"1"' in wire(sent)
        if client is not None:
            assert client in wire(sent)
        refreshed = (b'x-refresh', b'yes')
        res = Message(b'GET', [TAG, FRESH, refreshed], 304)
        events = feed(p, 'up', u, 1, res)[0]
        head = dict(unpack(d, events, body, []))
        status = wire(events).split(b' ', 2)[1] if d == 1 else head[b':status']
        assert int(status) == expected and head[b'x-refresh'] == b'yes'
        assert (b'content-range' in head) == (expected == 206)
        # The refreshed copy still supports normal fresh range selection.
        events, sent = item(p, 2, fields[:1])
        assert not sent and b'206' in wire(events)
        assert dict(unpack(d, events, b'lp', []))[b'content-range'] == b'bytes 1-2/5'


def hints(d):
    final = b'HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nyes'
    for close in (False, True):
        for split in (False, True):
            p = begin(d, 1)
            request(p, 0)
            item(p, 1)
            info = b'HTTP/1.1 103 Early Hints\r\nX-Test: hint\r\n'
            if close:
                info += b'Connection: close\r\n'
            info += b'\r\n'
            if split:
                assert p.receive('up', (None, info[:-1], 'open')) == empty
                down, up = p.receive('up', (None, info[-1:], 'open'))
                assert bool(up) == close
                later, sent = p.receive('up', (None, final * 2, 'open'))
                assert not sent
                if close:
                    assert not later
                down.extend(later)
            else:
                down, up = p.receive('up', (None, info + final * 2, 'open'))
            raw = wire(down)
            assert raw.count(b'103') == 1 and b'hint' in raw
            assert not p.routes and not p.pending_exchange
            if close:
                assert up == [(None, b'', 'fin')]
                assert raw.count(b'502') == 2 and raw.index(b'103') < raw.index(b'502')
                assert b'yes' not in raw and b'connection: close' not in raw
                assert p.receive('up', (None, b'', 'fin')) == empty
                error, sent = request(p, 2)
                assert not sent and b'502' in wire(error)
            else:
                assert not up and raw.count(b'yes') == 2 and b'502' not in raw
                assert request(p, 2)[1]


def closing_upload():
    p = begin(1, 1)
    head = (b'POST /echo HTTP/1.1\r\nHost: example.org\r\n'
            b'Expect: 100-continue\r\nContent-Length: 3\r\n\r\n')
    assert p.receive('down', (None, head, 'open'))[1]
    reply = b'HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 3\r\n\r\n'
    assert p.receive('up', (None, reply, 'open')) == empty
    assert p.receive('down', (None, b'abc', 'open')) == empty
    down, up = p.receive('up', (None, b'yes', 'open'))
    assert b'yes' in wire(down) and up == [(None, b'', 'fin')]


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


def response_trailers(d, u):
    p = begin(d, u)
    for i, status in enumerate((204, 304, 304, 200)):
        path = b'/trace' if status == 200 else b'/file'
        method = b'POST' if status == 200 else b'GET'
        assert feed(p, 'down', d, i, Message(method, [], path=path))[1]
        fields = [(b':status', str(status).encode())]
        if status == 304:
            fields.append((b'content-length', b'19'))
        tail = [(b'trace-step', b'origin')] if i else []
        first, last = pack(u, fields), pack(u, tail)
        if u == 2:
            sid = 2*i+1
            head = None, h2(1, sid, 5 if i == 2 else 4, first), 'open'
            trailer = None, h2(1, sid, 5, last), 'open'
            error = [(None, h2(3, sid, 0, word(1)), 'open')]
        else:
            sid = 4*i
            head = sid, h3(1, first), 'fin' if i == 2 else 'open'
            trailer = sid, h3(1, last), 'open' if i == 0 else 'fin'
            error = [signal(sid, 'stop', 270)]
        result = p.receive('up', head)
        if i != 2:
            assert result == empty
            result = p.receive('up', trailer)
        down, up = result
        assert up == (error if i < 2 else [])
        got = dict(unpack(d, down, b'', tail if i == 3 else []))
        actual = wire(down).split(b' ', 2)[1] if d == 1 else got[b':status']
        assert int(actual) == (502 if i < 2 else status)
        if i == 2:
            assert got[b'content-length'] == b'19'
        if i == 0 and u == 3:
            assert p.receive('up', (sid, b'', 'fin')) == empty
        assert not p.routes


def options(u):
    p = begin(1, u)
    raw = (b'GET /file HTTP/1.1\r\nHost: example.org\r\n'
           b'Connection: X, If-None-Match\r\nX: hidden\r\n'
           b'If-Match: "a"\r\nIf-Match: "b"\r\n\r\n')
    client, sent = p.receive('down', (None, raw, 'open'))
    assert not client
    out = unpack(u, sent, b'', [])
    assert not {b'connection', b'x'} & dict(out).keys()
    assert [v for k, v in out if k == b'if-match'] == [b'"a"', b'"b"']


def histories(u):
    high, final = ((1 << 31)-1, 1) if u == 2 else ((1 << 62)-4, 4)
    p = begin(1, u)
    request(p, 0)
    request(p, 1)
    assert not notice(p, high)
    assert request(p, 2) == empty
    assert not notice(p, final) and not notice(p, final)
    result = wire(success(p, 0))
    assert result.index(b'/r0') < result.index(b'502') and result.count(b'502') == 2
    assert p.up.serial == 2
    try:
        notice(p, high)
    except ValueError as exc:
        assert ('PROTOCOL_ERROR' if u == 2 else 'H3_ID_ERROR') in str(exc)
    else:
        raise AssertionError('accepted increasing limit')


def mixed_signals():
    for reset, stop in ((267, 268), (268, 267), (267, 900), (900, 256)):
        for order in ('rsn', 'rns', 'nsr', 'nrs', 'srn', 'snr'):
            p = begin(3, 3)
            request(p, 0)
            request(p, 1)
            assert not notice(p, (1 << 62)-4)
            events = []
            for op in order:
                if op == 'n':
                    events.extend(notice(p, 4))
                else:
                    event = signal(4, 'reset', reset) if op == 'r' else signal(4, 'stop', stop)
                    down, up = p.receive('up', event)
                    assert not up or up == [signal(4, 'stop')]
                    events.extend(down)
                    assert p.receive('up', event) == empty
            assert len(events) == 1 and events[0][0] == 4 and b'502' in wire(events)
            assert p.origin_rejections == ({4} if 267 in (reset, stop) else set())
            assert success(p, 0)[0][0] == 0
            assert p.receive('down', signal(0, 'stop', 267)) == empty
            assert 0 not in p.origin_rejections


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
            if u != 1:
                response_trailers(v, u)
            union_validation(v, u)
            for path in (b'/echo', b'/item'):
                expect(v, u, path)
        options(v)
        hints(v)
        closure(v)
        invalid(v)
        if v != 1:
            histories(v)
            cookies(v)
    multiplex()
    mixed_signals()
    closing_upload()
    print('Proxy acceptance checks passed')
