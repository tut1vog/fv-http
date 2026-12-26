"""Independent client checks. Run with python3 -B client_flow.py."""
from client import Client, MAX_WIN, frame


def word(n):
    return n.to_bytes(4, 'big')


def update(s, n):
    return frame(8, 0, s, word(n))


def initial(n):
    return frame(4, data=b'\x00\x04' + word(n))


def receive(c, wire):
    events, replies = c.receive((None, wire, 'open'))
    return b''.join(data for _, data, _ in events), replies


def connected(settings=frame(4)):
    c = Client(2)
    c.start()
    assert receive(c, settings) == (frame(4, 1), [])
    return c


def fails(c, wire, code):
    try:
        receive(c, wire)
    except ValueError as e:
        assert e.args == (code, 'connection', None), e.args
    else:
        raise AssertionError(code)


def upload():
    c = connected(initial(3))
    for s in (1, 3):
        sent, = c.request(b'POST', b'/', [], b'abcdef')
        assert sent[1].endswith(frame(0, 0, s, b'abc'))
    assert receive(c, initial(0)) == (frame(4, 1), [])
    assert receive(c, update(3, 3) + update(1, 2)) == (b'', [])
    assert receive(c, update(3, 0x80000001)) == (frame(0, 0, 3, b'd'), [])
    assert receive(c, initial(2)) == (frame(4, 1) + frame(0, 0, 1, b'd')
                                      + frame(0, 1, 3, b'ef'), [])
    assert receive(c, update(1, 2)) == (frame(0, 1, 1, b'ef'), [])
    c = connected()
    sent, = c.request(b'POST', b'/', [], b'a' * 65536)
    assert sent[1].endswith(frame(0, 0, 1, b'a' * 16383))
    assert receive(c, update(1, 1)) == (b'', [])
    assert receive(c, update(0, 1)) == (frame(0, 1, 1, b'a'), [])


def faults():
    for wire, error in [(update(0, 0), 'PROTOCOL_ERROR'),
                        (update(1, 1), 'PROTOCOL_ERROR'),
                        (frame(8, 0, 1, b'abc'), 'FRAME_SIZE_ERROR'),
                        (initial(MAX_WIN + 1), 'FLOW_CONTROL_ERROR'),
                        (update(0, MAX_WIN - 65535) + update(0, 1), 'FLOW_CONTROL_ERROR')]:
        fails(connected(), wire, error)
    c = connected()
    c.request(b'GET', b'/', [], b'')
    fails(c, update(1, MAX_WIN - 65535) + initial(65536), 'FLOW_CONTROL_ERROR')
    for wire, code in [(update(1, 0x80000000), 1), (update(1, MAX_WIN), 3),
                       (frame(0, 0, 1, b'no status'), 1), (frame(0, 0, 1, bytes(16385)), 6)]:
        c = connected()
        for _ in range(2):
            c.request(b'GET', b'/', [], b'')
        late = frame(0, 8, 1, b'\x02x\0\0') + update(1, 0)
        response = frame(1, 5, 3, b'\x88')
        out, replies = receive(c, wire + late + response)
        assert out == frame(3, 0, 1, word(code)) + update(0, 4 + (len(wire)-9 if wire[3] == 0 else 0))
        assert replies == [(1, 200, [], b'')]


def download():
    padded = frame(0, 8, 1, b'\x01' + b'a'*16382 + b'\0')
    head = frame(1, 4, 1, b'\x88')
    c = connected()
    c.request(b'GET', b'/', [], b'')
    assert receive(c, head + padded[:-1]) == (b'', [])
    assert receive(c, padded[-1:] + padded) == (update(0, 32768) + update(1, 32768), [])
    assert receive(c, frame(0, 1, 1)) == (b'', [(0, 200, [], b'a'*32764)])
    c = connected()
    c.request(b'GET', b'/', [], b'')
    fails(c, head + padded*4, 'FLOW_CONTROL_ERROR')
    c = connected()
    c.request(b'GET', b'/', [], b'')
    assert receive(c, head + padded) == (update(0, 16384), [])
    assert receive(c, padded*3) == (frame(3, 0, 1, word(3)) + update(0, 49152), [])


if __name__ == '__main__':
    upload()
    faults()
    download()
