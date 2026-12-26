"""Run python3 -B server_trail_selftest.py from streams."""
from server import MAGIC, frame, h3frame
from server_codec import Cursor, Decoder, encode
from server_trail import TrailServer, TRACE

TRAILERS = [(TRACE, b'First, B'), (b'other', b'drop'), (TRACE, b'B')]
EXPECTED = (b'First', b'B', b'B')


def split(server, sid, wire, end):
    out = []
    for octet in wire:
        out.extend(server.receive((sid, bytes([octet]), 'open')))
    if end == 'fin':
        assert not server.observed
        out.extend(server.receive((sid, b'', end)))
    return [raw for stream, raw, _ in out if stream == sid]


def h1(body, nominated):
    server = TrailServer(1)
    server.start()
    conn = b'Connection: TrAce-Step\r\n' if nominated else b''
    head = (b'POST /trace HTTP/1.1\r\nHost: example.org\r\nTrace-Step: initial\r\n'
            b'Transfer-Encoding: chunked\r\n' + conn + b'\r\n')
    data = b'%x\r\n%s\r\n' % (len(body), body) if body else b''
    wire = head + data + b'0\r\nTrace-Step: First, B\r\nOther: drop\r\ntrace-step: B\r\n\r\n'
    get = b'GET /ok HTTP/1.1\r\nHost: example.org\r\n\r\n'
    reply, after = split(server, None, wire + get, 'open')
    steps = () if nominated else EXPECTED
    assert server.observed == [steps]
    headers, payload = reply.split(b'\r\n\r\n', 1)
    assert b'content-length' not in headers and b'transfer-encoding: chunked' in headers
    assert payload == data + b'0\r\n' + b''.join(
        b'trace-step: ' + v + b'\r\n' for v in steps + (b'origin',)) + b'\r\n'
    assert after.endswith(b'\r\n\r\n/ok')
    split(server, None, head.replace(b'Transfer-Encoding: chunked', b'Content-Length: 0'), 'open')
    assert server.observed == [steps, ()]


def multiplexed(version, body, with_steps):
    server = TrailServer(version)
    server.start()
    q = version == 3
    headers = [(b':method', b'POST'), (b':scheme', b'https'), (b':authority', b'example.org'),
               (b':path', b'/trace'), (TRACE, b'initial')]
    initial = encode(headers, q)
    get = encode([(b':method', b'GET')] + headers[1:3] + [(b':path', b'/ok')], q)
    tail = encode(TRAILERS, q)
    if q:
        server.receive((2, b'\0' + h3frame(4, b''), 'open'))
        wire = h3frame(1, initial) + h3frame(0, body)
        if with_steps:
            wire += h3frame(1, tail)
        reply, = split(server, 0, wire, 'fin')
        cursor = Cursor(reply)
        blocks = []
        while cursor.pos < len(reply):
            blocks.append((cursor.quic(), bytes(cursor.take(cursor.quic()))))
        assert [k for k, _ in blocks] == ([1, 0, 1] if body else [1, 1])
        assert b''.join(v for k, v in blocks if not k) == body
        fields = Decoder().qpack(blocks[-1][1])
        assert server.receive((4, h3frame(1, get), 'fin'))[0][1].endswith(b'/ok')
    else:
        server.receive((None, MAGIC + frame(4, data=b'\0\4\0\0\0\1'), 'open'))
        wire = frame(1, 4, 1, initial) + frame(0, int(not with_steps), 1, body)
        if with_steps:
            wire += frame(1, 1, 1, tail[:2]) + frame(9, 4, 1, tail[2:])
        reply = split(server, None, wire, 'open')
        if len(body) > 1:
            assert not any(f[4] & 1 for f in reply)
            reply += split(server, None, frame(8, 0, 1, len(body).to_bytes(4, 'big')), 'open')
        blocks = [f for f in reply if f[3] != 8]
        assert blocks[0][3:5] == b'\1\4' and blocks[-1][3:5] == b'\1\5'
        assert all(f[3:5] == b'\0\0' for f in blocks[1:-1])
        assert b''.join(f[9:] for f in blocks[1:-1]) == body
        fields = Decoder().hpack(blocks[-1][9:])
        follow = frame(1, 5, 3, get) + frame(8, 0, 3, b'\0\0\0\2')
        assert b''.join(f[9:] for f in split(server, None, follow, 'open') if f[3] == 0) == b'/ok'
    steps = EXPECTED if with_steps else ()
    assert fields == [(TRACE, v) for v in steps + (b'origin',)]
    assert server.observed == [steps]


def long_section():
    server = TrailServer(2)
    server.start()
    initial = encode([(b':method', b'POST'), (b':scheme', b'https'),
                      (b':authority', b'example.org'), (b':path', b'/trace')], False)
    fields = [(TRACE, b'x' * 9000)] * 4
    tail = encode(fields, False)
    wire = (MAGIC + frame(4) + frame(1, 4, 1, initial) + frame(1, 1, 1, tail[:16000])
            + frame(9, 0, 1, tail[16000:32000]) + frame(9, 4, 1, tail[32000:]))
    out = [data for _, data, _ in server.receive((None, wire, 'open'))]
    assert [f[3:5] for f in out[2:]] == [bytes((1, 1)), bytes((9, 0)), bytes((9, 4))]
    assert Decoder().hpack(b''.join(f[9:] for f in out[2:])) == fields + [(TRACE, b'origin')]


if __name__ == '__main__':
    long_section()
    for content in (b'', b'\x00\r\n\xff', b'x' * 4095):
        for flag in (False, True):
            h1(content, flag)
            for protocol in (2, 3):
                multiplexed(protocol, content, flag)
