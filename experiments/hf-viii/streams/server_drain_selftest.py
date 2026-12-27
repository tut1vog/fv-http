"""Run python3 -B server_drain_selftest.py in streams."""
from server import MAGIC, frame, h3frame
from server_codec import encode
from server_drain import DrainServer


def initial(path, q=False):
    return encode([(b':method', b'POST'), (b':scheme', b'https'),
                   (b':authority', b'example.org'), (b':path', path)], q)


def start(v):
    server = DrainServer(v)
    server.start()
    if v == 2:
        server.receive((None, MAGIC + frame(4), 'open'))
        assert server.notice() == [(None, frame(7, data=b'\x7f\xff\xff\xff' + bytes(4)), 'open')]
    else:
        server.receive((2, b'\0\4\0', 'open'))
        assert server.notice() == [(3, b'\7\10' + b'\xff' * 7 + b'\xfc', 'open')]
    return server


def h2():
    s = start(2)

    def send(wire):
        return [data for _, data, _ in s.receive((None, wire, 'open'))]

    send(frame(4, data=b'\0\4' + bytes(4)))
    send(frame(1, 4, 1, initial(b'/one')) + frame(1, 5, 3, initial(b'/two')))
    send(frame(1, 4, 5, initial(b'/three')) + frame(1, 0, 7, initial(b'/late')))
    assert s.completed == [b'/two']
    assert s.finish_notice() == [(None, frame(7, data=b'\0\0\0\5' + bytes(4)), 'open')]
    # Insert a literal in the refused block. The earlier stream then refers to it.
    out = send(frame(9, 4, 7, b'\x40\x01x\x01y') + frame(0, 1, 7, b'late'))
    assert out == [frame(3, 0, 7, b'\0\0\0\7'), frame(8, 0, 0, b'\0\0\0\4')]
    send(frame(1, 5, 5, b'\xbe'))
    send(frame(0, 1, 1, b'abc'))
    assert s.completed == [b'/two', b'/three', b'/one']
    assert send(frame(8, 0, 1, b'\0\0\0\3')) == [frame(0, 1, 1, b'abc')]
    assert send(frame(1, 5, 9, initial(b'/no'))) == [frame(3, 0, 9, b'\0\0\0\7')]
    assert len(s.completed) == 3


def h3():
    s = start(3)
    first = h3frame(1, initial(b'/first', True))
    second = h3frame(1, initial(b'/second', True))
    assert not s.receive((4, second, 'open'))
    assert not s.receive((8, first[:2], 'open'))
    assert s.finish_notice() == [(3, b'\7\1\10', 'open'), (8, b'', 'reset')]
    assert not s.receive((8, first[2:], 'fin'))
    assert s.receive((12, first, 'open')) == [(12, b'', 'reset')]
    assert not s.receive((12, b'', 'fin'))
    assert s.receive((0, first, 'fin'))[0][2] == 'fin'
    assert s.receive((4, h3frame(0, b'x'), 'fin'))[0][1].endswith(b'x')
    assert s.completed == [b'/first', b'/second']


def empty():
    s = start(2)
    assert s.finish_notice() == [(None, frame(7, data=bytes(8)), 'open')]
    s.receive((None, frame(1, 5, 1, initial(b'/late')), 'open'))
    assert not s.completed
    s = start(3)
    assert s.finish_notice() == [(3, b'\7\1\0', 'open')]
    assert s.receive((0, h3frame(1, initial(b'/late', True)), 'fin')) == [(0, b'', 'reset')]
    assert not s.completed


if __name__ == '__main__':
    h2()
    h3()
    empty()
