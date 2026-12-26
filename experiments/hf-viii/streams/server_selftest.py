"""Independent regression checks for the response encoder and stream identifiers."""
from server import MAGIC, Server, frame


GET = b'\x82\x87\x84\x01\x0bexample.org'


def receive(s, data):
    return [raw for _, raw, _ in s.receive((None, data, 'open'))]


def sizes(*values):
    return frame(4, data=b''.join(b'\0\1' + v.to_bytes(4, 'big') for v in values))


def check_settings():
    s = Server(2)
    s.start()
    out = []
    for b in MAGIC + sizes(0) + frame(1, 5, 1, GET):
        out.extend(receive(s, bytes([b])))
    assert out[0] == frame(4, 1)
    assert out[1][9:].startswith(b'\x20\x00\x07:status\x03200')
    assert s.decoder.capacity == 4096
    assert receive(s, frame(1, 5, 3, GET))[0][9] == 0
    receive(s, sizes(128, 7))
    receive(s, sizes(64))
    assert receive(s, frame(1, 5, 5, GET))[0][9:13] == b'\x27\x3f\x21\x00'
    receive(s, sizes(0))
    post = b'\x83' + GET[1:] + b'\x00\x06expect\x0c100-continue'
    info = receive(s, frame(1, 4, 7, post))[0]
    assert info[9:].startswith(b'\x20\x00\x07:status\x03100')
    assert receive(s, frame(0, 1, 7))[0][9] == 0


def check_h3_settings():
    s = Server(3)
    s.start()
    assert s.receive((2, bytes([0, 4, 2, 0, 1]), 'open')) == []
    assert s.settings
    for payload in ([2, 1], [3, 1], [4, 1], [5, 1], [0, 1, 0, 2]):
        s = Server(3)
        s.start()
        try:
            s.receive((2, bytes([0, 4, len(payload), *payload]), 'open'))
        except ValueError as error:
            assert 'H3_SETTINGS_ERROR' in str(error)
        else:
            raise AssertionError(payload)


def check_streams():
    s = Server(3)
    assert s.start()[0][0] == 3
    for sid, data in [(2, b'\0\4\0'), (6, b'\2'), (10, b'\3')]:
        assert s.receive((sid, data, 'open')) == []
    block = b'\0\0\xd1\xd7\xc1\x50\x0bexample.org'
    for sid in (8, 0, 4, (1 << 62) - 4):
        response = s.receive((sid, bytes([1, len(block)]) + block, 'fin'))
        assert response[0][0] == sid and response[0][2] == 'fin'
    for sid in (1, 3, 1 << 62):
        try:
            s.receive((sid, b'', 'open'))
        except ValueError as error:
            assert 'H3_STREAM_CREATION_ERROR' in str(error)
        else:
            raise AssertionError(sid)


def check_h1_close():
    close = b'GET / HTTP/1.1\r\nHost: example.org\r\nConnection: close\r\n\r\n'
    malformed = b'GET / HTTP/1.1\r\n\r\n'
    for wire in (close, close + close, malformed + close):
        whole = Server(1).receive((None, wire, 'fin'))
        assert len(whole) == 1 and whole[0][2] == 'fin'
        for split in range(len(wire) + 1):
            s = Server(1)
            out = s.receive((None, wire[:split], 'open'))
            out += s.receive((None, wire[split:], 'fin'))
            assert out == whole, split


if __name__ == '__main__':
    check_h1_close()
    check_settings()
    check_h3_settings()
    check_streams()
