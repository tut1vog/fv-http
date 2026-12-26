"""Own byte-level smoke checks, run with python3 -B proxy_check.py."""
from proxy import Proxy
from proxy_wire import Leg, h2, h3, word, MAGIC
from proxy_message import Message
from proxy_pack import Decoder


def setup(p, side, v):
    if v == 2:
        p.receive(side, (None, (MAGIC if side == 'down' else b'') + h2(4, 0, 0), 'open'))
    if v == 3:
        p.receive(side, (2 if side == 'down' else 3, b'\0\4\0', 'open'))


def feed(p, side, v, seq, msg):
    port = Leg(None, v, side == 'up')
    sid = (seq, seq*2+1, seq*4)[v-1]
    port.send(sid, msg, 0)
    result = [], []
    for stream, raw, end in port.out:
        for i, b in enumerate(raw):
            d, u = p.receive(side, (stream, bytes([b]), end if i == len(raw)-1 else 'open'))
            result[0].extend(d)
            result[1].extend(u)
    return result


def wire(events):
    return b''.join(x[1] for x in events)


def check(d, u):
    p = Proxy(d, u)
    p.start()
    setup(p, 'down', d)
    setup(p, 'up', u)
    for seq, method in enumerate((b'GET', b'HEAD', b'POST')):
        msg = Message(method, [(b'cookie', b'a=b')], path=b'/x?foo=%20')
        if seq == 2:
            msg.body.extend(bytes(range(256)))
        _, events = feed(p, 'down', d, seq, msg)
        assert method in wire(events) and b'/x?foo=%20' in wire(events)
        assert b'edge' in wire(events) and bytes(msg.body) in wire(events)
    order = [0, 1, 2] if u == 1 else [2, 1, 0]
    seen = []
    for seq in order:
        method = (b'GET', b'HEAD', b'POST')[seq]
        info = Message(method, [(b'x-test', b'hints')], 103)
        seen.extend(feed(p, 'up', u, seq, info)[0])
        reply = Message(method, [(b'content-length', b'3')], 200)
        if seq != 1:
            reply.body.extend((b'abc', b'', b'xyz')[seq])
        seen.extend(feed(p, 'up', u, seq, reply)[0])
    data = wire(seen)
    assert data.count(b'hints') == 3 and data.count(b'200') == 3
    assert b'abc' in data and b'xyz' in data
    if d == 1:
        assert data.index(b'abc') < data.index(b'xyz')
    if d == 3:
        assert set(s for s, _, e in seen if e == 'fin') == {0, 4, 8}


if __name__ == '__main__':
    for d in (1, 2, 3):
        for u in (1, 2, 3):
            check(d, u)
    print('9 pairs passed')
    p = Proxy(1, 1)
    hd = (b'POST / HTTP/1.1\r\nHost: example.org\r\nTransfer-Encoding: chunked\r\n'
          b'Connection: Foo\r\nFoo: remove\r\nExpect: 100-continue\r\n\r\n')
    early = wire(p.receive('down', (None, hd, 'open'))[1])
    assert b'chunked' in early and b'remove' not in early
    assert b'100' in wire(p.receive('up', (None, b'HTTP/1.1 100 Continue\r\n\r\n', 'open'))[0])
    body = b'3;foo=bar\r\nabc\r\n0\r\nX-Test: end\r\n\r\n'
    assert wire(p.receive('down', (None, body, 'open'))[1]) == b'3\r\nabc\r\n0\r\n\r\n'
    assert b'abc' in wire(p.receive('up', (None, b'HTTP/1.1 200 OK\r\n\r\nabc', 'fin'))[0])
    p = Proxy(1, 2)
    setup(p, 'up', 2)
    req = b'POST / HTTP/1.1\r\nHost: example.org\r\nContent-Length: 70000\r\n\r\n'
    assert wire(p.receive('down', (None, req + b'x'*70000, 'open'))[1]).count(b'x') >= 65535
    more = h2(8, 0, 0, word(5000)) + h2(8, 1, 0, word(5000))
    assert wire(p.receive('up', (None, more, 'open'))[1]).endswith(b'x'*4465)
    assert b'502' in wire(p.receive('up', (None, h2(3, 1, 0, word(8)), 'open'))[0])
    print('Expect, chunks, close, window and reset passed')
    # HpackTables.v v_c41 through v_c43, sharing one dynamic table
    dec = Decoder()
    for raw, expected in [
        ('828684418cf1e3c2e5f23a6ba0ab90f4ff', b'www.example.com'),
        ('828684be5886a8eb10649cbf', b'no-cache'),
        ('828785bf408825a849e95ba97d7f8925a849e95bb8e8b4bf', b'custom-value'),
    ]:
        assert dec.decode(2, bytes.fromhex(raw))[-1][1] == expected
    assert dec.decode(3, b'\0\0\xc1') == [(b':path', b'/')]
    print('compression vectors passed')
    for v, event, error in [
        (1, (None, b'POST / HTTP/1.1\r\nHost: example.org\r\nContent-Length: 1,2\r\n\r\n', 'open'), '400'),
        (2, (None, h2(1, 1, 5, b'\x80'), 'open'), 'COMPRESSION_ERROR'),
        (2, (None, h2(6, 0, 0, b'bad'), 'open'), 'FRAME_SIZE_ERROR'),
        (3, (0, h3(1, b'\1\0'), 'fin'), 'QPACK_DECOMPRESSION_FAILED'),
        (3, (0, h3(0, b'a'), 'fin'), 'H3_FRAME_UNEXPECTED'),
        (3, (2, b'', 'fin'), 'H3_CLOSED_CRITICAL_STREAM'),
    ]:
        p = Proxy(v, 1)
        setup(p, 'down', v)
        try:
            p.receive('down', event)
        except ValueError as exc:
            assert error in str(exc)
        else:
            raise AssertionError(error)
    print('negative cases passed')
    p = Proxy(1, 1)
    transfer = b'Transfer-Encoding: , chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n'
    head = b'POST / HTTP/1.1\r\nHost: example.org\r\n'
    assert wire(p.receive('down', (None, head+transfer, 'open'))[1]).endswith(b'\r\n\r\nabc')
    assert wire(p.receive('up', (None, b'HTTP/1.1 200 OK\r\n'+transfer, 'open'))[0]).endswith(b'\r\n\r\nabc')
    for coding in (b', ', b'chunked, chunked'):
        try:
            Proxy(1, 1).receive('down', (None, head+b'Transfer-Encoding: '+coding+b'\r\n\r\n', 'open'))
        except ValueError:
            pass
        else:
            raise AssertionError(coding)
    opts = b'OPTIONS https://example.org%s HTTP/1.1\r\nHost: example.org\r\nMax-Forwards: %d\r\n\r\n'
    for suffix, projected in [(b'', b'*'), (b'/', b'/'), (b'?', b'/?'), (b'?a', b'/?a')]:
        p = Proxy(1, 1)
        d, u = p.receive('down', (None, opts % (suffix, 2), 'open'))
        assert not d and wire(u).startswith(b'OPTIONS '+projected+b' HTTP/1.1\r\n')
        assert b'max-forwards: 1\r\n' in wire(u)
        assert p.receive('down', (None, opts % (suffix, 0), 'open')) == ([], [])
        d, u = p.receive('up', (None, b'HTTP/1.1 204 No Content\r\n\r\n', 'open'))
        assert not u and wire(d).index(b'204') < wire(d).index(b'200')
    d, u = Proxy(1, 1).receive('down', (None, opts % (b'', 0), 'open'))
    assert not u and wire(d).startswith(b'HTTP/1.1 200 ')
    print('empty transfer members and OPTIONS forwarding limits passed')

    def closing_exchange(split_down, split_up):
        proxy = Proxy(1, 1)
        events = [], []
        for side, head, split in (
            ('down', b'POST / HTTP/1.1\r\nHost: example.org\r\n', split_down),
            ('up', b'HTTP/1.1 200 OK\r\n', split_up),
        ):
            data = head + b'Connection: close\r\nContent-Length: 3\r\n\r\nabc'
            parts = [(data, 'fin')] if not split else [(data, 'open'), (b'', 'fin')]
            for raw, end in parts:
                d, u = proxy.receive(side, (None, raw, end))
                events[0].extend(d)
                events[1].extend(u)
                if not raw:
                    assert not d and not u
        return events

    baseline = closing_exchange(False, False)
    assert baseline[0][-1][2] == 'fin' and wire(baseline[0]).endswith(b'abc')
    for ds in (False, True):
        for us in (False, True):
            assert closing_exchange(ds, us) == baseline
    p = Proxy(3, 3)
    d, u = p.start()
    assert d[0][0] == 3 and u[0][0] == 2
    for side, stream in [('down', 3), ('up', 2), ('up', 1), ('down', 1)]:
        try:
            p.receive(side, (stream, b'\0', 'open'))
        except ValueError as exc:
            assert 'H3_STREAM_CREATION_ERROR' in str(exc)
        else:
            raise AssertionError((side, stream))
    print('H1 separate FIN equivalence and H3 directions passed')

    for side, stream in [('down', 2), ('up', 3)]:
        p = Proxy(3, 3)
        p.start()
        assert p.receive(side, (stream, b'\0' + h3(4, b'\0\1'), 'open')) == ([], [])
        for payload in [bytes((k, 1)) for k in range(2, 6)] + [b'\0\1\0\2']:
            p = Proxy(3, 3)
            p.start()
            try:
                p.receive(side, (stream, b'\0' + h3(4, payload), 'open'))
            except ValueError as exc:
                assert str(exc) == 'connection H3_SETTINGS_ERROR'
            else:
                raise AssertionError((side, payload))
    print('H3 SETTINGS zero, duplicate zero and prohibited identifiers passed')
