"""Independent HTTP/2 flow-control checks. Run python3 -B server_flow.py."""
from server import MAGIC, MAX, Server, frame

POST = b'\x83\x87\x84\x01\x0bexample.org'
GET = b'\x82' + POST[1:]


def send(s, wire):
    return [raw for _, raw, _ in s.receive((None, wire, 'open'))]


def settings(*sizes):
    return frame(4, data=b''.join(b'\0\4' + x.to_bytes(4, 'big') for x in sizes))


def control(i, amount, kind=8):
    return frame(kind, 0, i, amount.to_bytes(4, 'big'))


def start(*sizes):
    s = Server(2)
    s.start()
    assert send(s, MAGIC + settings(*sizes)) == [frame(4, 1)]
    return s


def expect_failure(s, wire, code):
    try:
        send(s, wire)
    except ValueError as error:
        assert str(error).startswith('connection ' + code), error
    else:
        raise AssertionError(code)


def check_debt():
    s = start(3)
    wire = frame(1, 4, 1, POST) + frame(0, 8, 1, b'\2abcdxy')
    result = []
    for byte in wire:
        result.extend(send(s, bytes([byte])))
    assert result == [control(0, 7), control(1, 7)]
    assert send(s, frame(0, 1, 1, b'e'))[1:] == [frame(0, 0, 1, b'abc'), control(0, 1)]
    assert send(s, settings(0)) == [frame(4, 1)]
    assert s.windows == {0:65532, 1:-3}
    assert send(s, control(1, 3)) == []
    assert len(send(s, frame(1, 5, 3, GET))) == 1
    assert send(s, control(3, 0x80000001)) == [frame(0, 1, 3, b'/')]
    assert send(s, control(1, 2)) == [frame(0, 1, 1, b'de')]
    assert send(s, control(1, MAX)) == []


def check_limits():
    expect_failure(start(), control(0, 0), 'PROTOCOL_ERROR')
    expect_failure(start(), control(3, 1), 'PROTOCOL_ERROR')
    expect_failure(start(), settings(MAX+1), 'FLOW_CONTROL_ERROR')
    s = start()
    send(s, control(0, MAX-65535))
    expect_failure(s, control(0, 1), 'FLOW_CONTROL_ERROR')
    s = start()
    send(s, frame(1, 4, 1, POST) + control(1, MAX-65535))
    expect_failure(s, settings(65536, 65535), 'FLOW_CONTROL_ERROR')
    expect_failure(start(), frame(8, 0, 1, b'abc'), 'FRAME_SIZE_ERROR')
    for value, code in [(0, 1), (MAX, 3)]:
        s = start()
        out = send(s, frame(1, 4, 1, POST) + control(1, value)
                   + frame(0, 9, 1, b'\2xy') + frame(1, 5, 3, GET))
        assert out[0] == control(1, code, 3)
        assert out[2:] == [frame(0, 1, 3, b'/'), control(0, 3)]
        assert s.windows == {0:65534}


def check_shared():
    s = start()
    chunk = b'a' * 16384
    send(s, frame(1, 4, 1, POST))
    for _ in range(3):
        assert send(s, frame(0, 0, 1, chunk)) == [control(0, len(chunk)), control(1, len(chunk))]
    out = send(s, frame(0, 1, 1, chunk))
    assert b''.join(f[9:] for f in out if f[3] == 0) == chunk * 3 + chunk[:-1]
    assert s.windows == {0:0, 1:0}
    assert len(send(s, frame(1, 5, 3, GET))) == 1
    assert send(s, control(0, 1)) == [frame(0, 1, 3, b'/')]
    assert send(s, control(1, 1)) == []
    assert send(s, control(0, 1)) == [frame(0, 1, 1, b'a')]
    s = start()
    expect_failure(s, frame(1, 4, 1, POST) + frame(1, 4, 3, POST)
                   + frame(0, 0, 1, chunk)*3 + frame(0, 8, 3, b'\0'+chunk[1:]),
                   'FLOW_CONTROL_ERROR')


def check_discard():
    s = start(0)
    send(s, frame(1, 5, 1, GET))
    assert send(s, frame(0, 0, 1, b'x')) == [control(1, 5, 3), control(0, 1)]
    assert send(s, control(1, 1)) == []
    assert send(s, frame(1, 4, 3, POST) + frame(0, 0, 3, b'a'*16385)) == [
        control(3, 6, 3), control(0, 16385)]
    bad = POST + b'\x00\x0econtent-length\x011'
    assert send(s, frame(1, 4, 5, bad) + frame(0, 1, 5, b'ab')) == [
        control(5, 1, 3), control(0, 2)]
    send(s, frame(1, 5, 7, GET))
    assert send(s, control(7, 8, 3) + control(7, 2)) == []
    assert not s.sending


if __name__ == '__main__':
    check_debt()
    check_limits()
    check_shared()
    check_discard()
