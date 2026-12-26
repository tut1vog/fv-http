"""Run python3 -B proxy_flow.py for the proxy's H2 flow checks."""
from proxy import Proxy
from proxy_wire import MAGIC, MAX, h2, word
from proxy_pack import pack


def receive(p, side, raw):
    d, u = p.receive(side, (None, raw, 'open'))
    return tuple([b for _, b, _ in events] for events in (d, u))


def initial(n):
    return h2(4, 0, 0, b'\0\4' + word(n))


def grant(i, n):
    return h2(8, i, 0, word(n))


def setup():
    p = Proxy(2, 2)
    p.start()
    receive(p, 'down', MAGIC + h2(4, 0, 0))
    receive(p, 'up', h2(4, 0, 0))
    return p


def request(i, end=True, extra=()):
    fields = [(b':method', b'POST'), (b':scheme', b'https'),
              (b':path', b'/'), (b':authority', b'example.org')]
    return h2(1, i, 4 + end, pack(2, fields + list(extra)))


def reply(i):
    return h2(1, i, 4, b'\x88')


def connection_error(p, side, raw, code):
    try:
        receive(p, side, raw)
    except ValueError as e:
        assert str(e) == 'connection ' + code, e
    else:
        raise AssertionError(code)


def padded():
    p = setup()
    for side, head, idx in [('down', request(1, False), 0), ('up', reply(1), 1)]:
        data = h2(0, 1, 8, b'\2abc\0\0')
        assert receive(p, side, head + data[:-1]) == ([], [])
        out = receive(p, side, data[-1:])
        assert out[idx] == [grant(0, 6), grant(1, 6)] and not out[1-idx]
        out = receive(p, side, h2(0, 1, 9, b'\1\0'))
        assert out[idx] == [grant(0, 2)]
        assert out[1-idx][-1] == h2(0, 1, 1, b'abc')
    assert p.down.conn == p.up.conn == 65532
    assert p.down.rx_conn == p.up.rx_conn == 65535
    for side in ('down', 'up'):
        assert receive(p, side, grant(1, MAX)) == ([], [])


def shrink():
    for side, idx in [('down', 0), ('up', 1)]:
        p = setup()
        if side == 'down':
            receive(p, 'down', request(1) + request(3))
        receive(p, side, initial(4))
        for i in (1, 3):
            head = reply(i) if idx == 0 else request(i, False)
            out = receive(p, 'up' if idx == 0 else 'down', head + h2(0, i, 1, b'abcdef'))
            assert out[idx][-1] == h2(0, i, 0, b'abcd')
        ack = h2(4, 0, 1)
        assert receive(p, side, initial(1))[idx] == [ack]
        assert receive(p, side, grant(0, 12) + grant(1, 3)) == ([], [])
        assert receive(p, side, grant(3, 5))[idx] == [h2(0, 3, 1, b'ef')]
        assert receive(p, side, grant(1, 0x80000001))[idx] == [h2(0, 1, 0, b'e')]
        assert receive(p, side, initial(2))[idx] == [ack, h2(0, 1, 1, b'f')]


def scopes():
    for side, idx in [('down', 0), ('up', 1)]:
        for raw, code in [(grant(0, 0), 'PROTOCOL_ERROR'), (grant(0, MAX), 'FLOW_CONTROL_ERROR'),
                          (initial(MAX+1), 'FLOW_CONTROL_ERROR'), (grant(1, 1), 'PROTOCOL_ERROR'),
                          (h2(8, 1, 0, b'xxx'), 'FRAME_SIZE_ERROR')]:
            connection_error(setup(), side, raw, code)
        for n, code in [(0, 1), (MAX, 3)]:
            p = setup()
            receive(p, 'down', request(1) + request(3))
            out = receive(p, side, grant(1, n) + h2(0, 1, 8, b'\1x\0') + grant(3, 2))
            assert out[idx] == [h2(3, 1, 0, word(code)), grant(0, 3)]
            assert getattr(p, side).windows == {3: 65537}
        p = setup()
        receive(p, 'down', request(1))
        connection_error(p, side, grant(1, MAX-65535) + initial(65536), 'FLOW_CONTROL_ERROR')


def errors():
    p = setup()
    bad = request(1, False, [(b'content-length', b'2')]) + h2(0, 1, 1, b'x')
    d, u = receive(p, 'down', bad + request(3, False) + h2(0, 3, 0, b'good'))
    assert not u and d == [h2(3, 1, 0, word(1)), grant(0, 5), grant(3, 4)]
    assert receive(p, 'down', h2(0, 3, 1))[1][-1] == h2(0, 1, 1, b'good')
    assert receive(p, 'down', h2(0, 3, 1, b'x'))[0] == [h2(3, 3, 0, word(5)), grant(0, 1)]
    p = setup()
    frame = h2(0, 1, 8, b'\1' + b'x'*16382 + b'\0')
    connection_error(p, 'down', request(1, False) + frame*4, 'FLOW_CONTROL_ERROR')


def exhaustion():
    for side, idx in [('down', 0), ('up', 1)]:
        p = setup()
        if idx == 0:
            receive(p, 'down', request(1) + request(3))
        peer = 'up' if idx == 0 else 'down'
        head = reply(1) if idx == 0 else request(1, False)
        data = h2(0, 1, 0, b'x'*16384)
        receive(p, peer, head + data*3)
        out = receive(p, peer, h2(0, 1, 1, b'y'*16384))[idx]
        assert sum(len(frame)-9 for frame in out[1:]) == 65535
        head = reply(3) if idx == 0 else request(3, False)
        assert len(receive(p, peer, head + h2(0, 3, 1, b'z'))[idx]) == 1
        assert receive(p, side, grant(1, 1)) == ([], [])
        ping = b'12345678'
        assert receive(p, side, h2(6, 0, 0, ping))[idx] == [h2(6, 0, 1, ping)]
        assert receive(p, side, grant(0, 2))[idx] == [h2(0, 1, 1, b'y'), h2(0, 3, 1, b'z')]


def concurrency():
    p = setup()
    receive(p, 'up', h2(4, 0, 0, b'\0\3' + word(1)) + initial(0))
    _, u = receive(p, 'down', request(1, False) + h2(0, 1, 1, b'a') + request(3))
    assert len(u) == 1
    assert not receive(p, 'up', reply(1) + h2(0, 1, 1))[1]
    _, u = receive(p, 'up', grant(1, 1))
    assert u[0] == h2(0, 1, 1, b'a') and u[1][5:9] == word(3)


if __name__ == '__main__':
    padded()
    shrink()
    scopes()
    errors()
    exhaustion()
    concurrency()
    print('Proxy H2 flow checks passed')
