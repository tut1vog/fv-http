"""Acceptance checks using only client codecs and synthetic peers."""
from client import Hpack, frame, h3, qencode
from client_service import ServiceClient
from client_drain_selftest import stops


def start(v):
    c = ServiceClient(v)
    c.start()
    if v == 2:
        c.receive((None, frame(4), 'open'))
    c.request(b'GET', b'/', [], b'')
    return c


fin = [(None, b'', 'fin')]
head = b'HTTP/1.1 200 OK\r\n'
c = start(1)
block = (head + b'Connection: keep-alive,\r\n close\r\nX: abc \r\n\tdef\r\n'
         b'Transfer-Encoding: chunked\r\n\r\n')
for byte in block:
    assert c.receive((None, bytes([byte]), 'open')) == ([], [])
stops(c)
body = b'3\r\nabc\r\n0\r\nTrace-Step: a,\r\n b\r\n\r\n'
for byte in body[:-1]:
    assert c.receive((None, bytes([byte]), 'open')) == ([], [])
out, replies = c.receive((None, body[-1:], 'open'))
assert out == fin and replies[0][3] == b'abc'
assert (b'X', b'abc def') in replies[0][2]
assert c.observed == [(b'a', b'b')]
assert c.receive((None, b'', 'fin')) == ([], [])

c = start(1)
c.request(b'GET', b'/last', [(b'connection', b'close')], b'')
empty = head + b'Content-Length: 0\r\n\r\n'
assert not c.receive((None, empty, 'open'))[0]
assert c.receive((None, empty, 'open'))[0] == fin
stops(c)

for peer_close in (False, True):
    hints = b'HTTP/1.1 103 Early Hints\r\n'
    hints += b'Connection: close\r\n\r\n' if peer_close else b'\r\n'
    wire = empty + hints + empty
    for split in range(len(wire) + 1):
        c = start(1)
        c.request(b'GET', b'/last', [(b'connection', b'close')], b'')
        events, replies = c.receive((None, wire[:split], 'open'))
        terminal = len(empty + hints) if peer_close else len(wire)
        assert events == (fin if split >= terminal else [])
        more, rest = c.receive((None, wire[split:], 'open'))
        assert events + more == fin
        expected = [(0, 200), (1, 103)] + ([] if peer_close else [(1, 200)])
        assert [reply[:2] for reply in replies + rest] == expected
        assert len(c.sections) == (1 if peer_close else 2)
        assert c.receive((None, empty, 'fin')) == ([], [])
        stops(c)

c = start(1)
c.request(b'GET', b'/queued', [], b'')
closing = b'HTTP/1.1 103 Early Hints\r\nConnection: close\r\n\r\n'
out, replies = c.receive((None, closing + empty + empty, 'open'))
assert out == fin and [r[:2] for r in replies] == [(0, 103)]
assert not c.sections and not c.active

for tail, end in [(b'Content-Length: x\r\n\r\n', 'open'),
                  (b'Content-Length: 2, 3\r\n\r\n', 'open'),
                  (b'Content-Length: 3\r\n\r\na', 'fin'),
                  (b'Transfer-Encoding: chunked\r\n\r\n2\r\na', 'fin')]:
    c = start(1)
    assert c.receive((None, head + tail, end)) == (fin, [])
    assert not c.observed
    stops(c)

fields = [(b'cookie', b'a=1'), (b'set-cookie', b'p'), (b'cookie', b'b=2'),
          (b'set-cookie', b'q')]
merged = [(b'cookie', b'a=1; b=2'), (b'set-cookie', b'p'), (b'set-cookie', b'q')]
for v in (2, 3):
    c = start(v)
    initial = [(b':status', b'200')] + fields
    if v == 2:
        event = None, frame(1, 4, 1, Hpack().encode(initial)) + frame(1, 5, 1, Hpack().encode(fields)), 'open'
    else:
        event = 0, h3(1, qencode(initial)) + h3(1, qencode(fields)), 'fin'
    assert c.receive(event)[1] == [(0, 200, merged, b'')]
    assert c.sections == [merged]

overflow = b'\x80' * 9 + b'\x01'
for sid, wire, expected in [
        (0, h3(1, b'\0\x7f' + overflow + b'\xd9'), ('QPACK_DECOMPRESSION_FAILED', 'stream', 0)),
        (0, h3(1, b'\0\0\xff\x7f'), ('QPACK_DECOMPRESSION_FAILED', 'connection', None)),
        (7, b'\x02\x3f' + overflow, ('QPACK_ENCODER_STREAM_ERROR', 'connection', None)),
        (11, b'\x03\x7f' + overflow, ('QPACK_DECODER_STREAM_ERROR', 'connection', None))]:
    c = start(3)
    try:
        for byte in wire:
            c.receive((sid, bytes([byte]), 'open'))
    except ValueError as exc:
        assert exc.args == expected, exc
    else:
        raise AssertionError(expected)
    if expected[1] == 'stream':
        c.request(b'GET', b'/next', [], b'')
        assert c.receive((4, h3(1, b'\0\0\xd9'), 'fin'))[1] == [(1, 200, [], b'')]
print('ServiceClient passed acceptance checks')
