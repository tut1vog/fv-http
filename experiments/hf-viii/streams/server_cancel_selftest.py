"""Exercise only the cancellation origin and its own codec."""
from server import h3frame
from server_codec import encode
from server_cancel import CancelServer


def headers(method=b'POST', extra=()):
    fields = [(b':method', method), (b':scheme', b'https'),
              (b':authority', b'example.org'), (b':path', b'/a?q')]
    return h3frame(1, encode(fields + list(extra), True))


def actions(sid, code, *signals):
    return [(sid, b'', (signal, code)) for signal in signals]


def origin():
    s = CancelServer(3)
    assert s.start() == [(3, b'\0\4\0', 'open')]
    assert s.receive((2, b'\0\4\0', 'open')) == []
    return s


def check():
    head = headers()
    payload = h3frame(0, b'abc')
    reset, stop = actions(0, 268, 'reset', 'stop')
    for passed, code in [(False, 267), (True, 268)]:
        s = origin()
        assert s.receive((8, head, 'open')) == []
        assert s.receive((0, head + payload[:-1], 'open')) == []
        assert s.abort(0, passed) == actions(0, code, 'reset', 'stop')
        assert s.abort(0, not passed) == []
        assert 0 not in s.requests and 0 not in s.buffers
        for e in [stop, reset, (0, b'c', 'open'), (0, b'\4\0', 'fin')]:
            assert s.receive(e) == []
        out = s.receive((8, payload, 'fin'))
        assert len(out) == 1 and out[0][0] == 8 and out[0][2] == 'fin'
        assert out[0][1].endswith(payload)
        assert s.abort(8, True) == []
        for e in actions(8, 268, 'stop', 'reset'):
            assert s.receive(e) == []

    for first, second, expected in [(reset, stop, ['reset']), (stop, reset, ['reset', 'stop'])]:
        for n in range(len(head + payload) + 1):
            s = origin()
            if n:
                assert s.receive((0, (head + payload)[:n], 'open')) == []
            assert s.receive(first) == actions(0, 267, *expected)
            for e in [first, second, (0, (head + payload)[n:], 'fin'), second]:
                assert s.receive(e) == []
            assert s.receive((4, headers(b'GET'), 'fin'))[0][1].endswith(h3frame(0, b'/a?q'))

    # The peer code cannot change our knowledge of local processing.
    for signal, expected in [('reset', ['reset']), ('stop', ['reset', 'stop'])]:
        s = origin()
        assert s.receive((0, head, 'open')) == []
        assert s.receive((0, b'', (signal, 999))) == actions(0, 267, *expected)
        for echo in actions(0, 267, 'stop', 'reset'):
            assert s.receive(echo) == []
        assert s.receive((0, payload, 'fin')) == []

    s = origin()
    info = s.receive((0, headers(extra=[(b'expect', b'100-continue')]), 'open'))
    assert info[0][2] == 'open'
    assert s.abort(0) == actions(0, 267, 'reset', 'stop')
    s = origin()
    assert s.receive((0, headers(extra=[(b'expect', b'100-continue')]), 'open')) == info
    assert s.receive(stop) == actions(0, 267, 'reset', 'stop')
    assert s.receive(stop) == []
    assert s.receive(reset) == []
    for event in [(2, b'', ('reset', 268)), (3, b'', ('stop', 268))]:
        try:
            origin().receive(event)
        except ValueError as error:
            assert 'connection H3_CLOSED_CRITICAL_STREAM' in str(error)
        else:
            raise AssertionError(event)


if __name__ == '__main__':
    check()
