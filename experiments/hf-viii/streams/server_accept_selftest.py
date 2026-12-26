"""Run python3 -B server_accept_selftest.py in streams."""
from server import MAGIC, frame, h3frame, values
from server_codec import Cursor, Decoder, encode, number
from server_service import ServiceServer
from server_store import http_date


class Probe(ServiceServer):
    def respond(self, method, path, fields, body, status=200):
        self.cookies = values(fields, b'cookie')
        return super().respond(method, path, fields, body, status)


def origin(v):
    s = Probe(v)
    s.now = 1735689600
    s.start()
    if v == 2:
        s.receive((None, MAGIC + frame(4), 'open'))
    if v == 3:
        s.receive((2, b'\0\4\0', 'open'))
    return s


def block(v, method=b'GET', path=b'/ordinary', fields=()):
    return encode([(b':method', method), (b':scheme', b'https'),
                   (b':authority', b'example.org'), (b':path', path)] + list(fields), v == 3)


def application(v):
    s = origin(v)
    sid = 0 if v == 3 else 1
    decoder = Decoder()
    for path in (b'/ordinary', b'/trace'):
        for method, name, value, code in [
            (b'GET', b'if-match', b'*', 200),
            (b'HEAD', b'if-match', b'"x"', 412),
            (b'GET', b'if-none-match', b'*', 304),
            (b'HEAD', b'if-none-match', b'*', 304),
            (b'GET', b'if-none-match', b'"x"', 200),
            (b'POST', b'if-match', b'*', 412),
            (b'POST', b'if-none-match', b'*', 200),
        ]:
            if v == 1:
                wire = method + b' ' + path + b' HTTP/1.1\r\nhost: example.org\r\n'
                wire += name + b': ' + value + b'\r\n\r\n'
                reply = s.receive((None, wire, 'open'))[0][1]
                assert int(reply.split()[1]) == code
                assert b'date: ' + http_date(s.now) in reply
                if code == 304:
                    assert b'content-length:' not in reply
                continue
            fields = [(b'cookie', b'a=1'), (name, value), (b'cookie', b'b=2')]
            data = block(v, method, path, fields)
            if v == 2:
                wire = s.receive((None, frame(1, 5, sid, data), 'open'))[0][1]
                headers = dict(decoder.hpack(wire[9:]))
                sid += 2
            else:
                c = Cursor(s.receive((sid, h3frame(1, data), 'fin'))[0][1])
                assert c.quic() == 1
                headers = dict(decoder.qpack(c.take(c.quic())))
                sid += 4
            assert int(headers[b':status']) == code and headers[b'date'] == http_date(s.now)
            assert code != 304 or b'content-length' not in headers
            assert s.cookies == [b'a=1; b=2']
    assert s.observed == [()]


def error(s, event, expected):
    try:
        s.receive(event)
    except ValueError as exc:
        assert str(exc) == expected, str(exc)
    else:
        raise AssertionError(event)


def faults():
    s = origin(1)
    (_, data, end), = s.receive((None, b'GET / HTTP/1.1\r\n\r\n', 'open'))
    assert end == 'fin' and data.startswith(b'HTTP/1.1 400 ')
    assert b'date: ' + http_date(s.now) in data
    error(origin(2), (None, frame(2, sid=1), 'open'), 'connection FRAME_SIZE_ERROR stream=1')
    s = origin(2)
    assert not s.receive((None, frame(1, 4, 1, block(2)), 'open'))
    assert s.receive((None, frame(2, sid=1), 'open')) == [(None, frame(3, 0, 1, b'\0\0\0\6'), 'open')]
    s = origin(3)
    for sid, delta in [(0, b'\x7f' + b'\x80' * 9 + b'\x01'), (4, number(1 << 62))]:
        data = b'\0' + delta + block(3)[2:]
        error(s, (sid, h3frame(1, data), 'fin'), f'stream QPACK_DECOMPRESSION_FAILED stream={sid}')
    ok = b'\0' + number((1 << 62) - 1) + block(3)[2:]
    assert s.receive((8, h3frame(1, ok), 'fin'))[0][2] == 'fin'
    assert s.completed == [b'/ordinary']
    error(s, (12, h3frame(1, b'\0\x80'), 'fin'), 'connection QPACK_DECOMPRESSION_FAILED stream=12')


if __name__ == '__main__':
    for v in (1, 2, 3):
        application(v)
    faults()
