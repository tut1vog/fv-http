"""Synthetic client-only sessions with delayed response bytes."""
from client import Hpack, frame, h3, qencode, values
from client_service import ServiceClient
from client_store_selftest import deliver, sent
from client_session_selftest import trace
from client_drain_selftest import notice, response, stops


def session(v):
    c = ServiceClient(v)
    c.now = 1704067200
    c.start()
    if v == 2:
        c.receive((None, frame(4), 'open'))
    if v == 3:
        c.receive((3, b'\0' + h3(4, b''), 'open'))
    tag = [(b'etag', b'"1"')]
    c.read()
    deliver(c, 200, tag, b'alpha')
    trace(c)
    for target in (b'/clock', b'/file'):
        c.request(b'GET', target, [(b'range', b'bytes=0-0')], b'')
        deliver(c, 206, [(b'content-range', b'bytes 0-0/3')], b'a')
    c.now += 12
    assert values(sent(c.read(), v), b'if-none-match') == [b'"1"']
    deliver(c, 304, tag, size=5)
    assert c.current == b'alpha' and c.parts == {3: [(0, 0, 3, b'a')]}
    assert c.observed == [(), (b'X', b'X', b'origin'), (), (), ()]
    if v > 1:
        assert all(c.knowledge(i) == 'complete' for i in range(5))
    return c


def drain():
    c = session(2)
    for i in range(3):
        c.request(b'GET', b'/ordinary', [], b'')
    assert not response(c, 5, 200, False)
    notice(c, 2**31-1)
    stops(c)
    c.receive((None, frame(3, 0, 13, bytes(3)+b'\x07'), 'open'))
    notice(c, 13)
    assert not response(c, 7, 200, True)
    assert c.receive((None, frame(0, 1, 11, b'late'), 'open'))[1] == [(5, 200, [], b'late')]
    assert [c.knowledge(i) for i in (5, 6, 7)] == ['complete', 'unprocessed', 'unprocessed']
    assert len(c.sections) == 6 and c.current == b'alpha'


def race(first_notice, first_reset):
    c = session(3)
    for i in range(4):
        c.request(b'GET', b'/ordinary', [], b'')
    c.read()
    head = h3(1, qencode([(b':status', b'200')]))
    wire = head + h3(0, b'late')
    for i in range(5, 10):
        assert c.receive((4*i, wire[:-1], 'open')) == ([], [])
    if first_notice:
        notice(c, 2**62-4)
    assert c.cancel(5) == [(20, b'', ('stop', 268))]
    assert not c.cancel(5)
    pair = [('reset', 268), ('stop', 267)]
    if not first_reset:
        pair.reverse()
    for signal in pair:
        for _ in range(2):
            assert c.receive((24, b'', signal)) == ([], [])
    assert c.knowledge(6) == 'unprocessed'
    if not first_notice:
        notice(c, 2**62-4)
    stops(c)
    notice(c, 36)
    assert not c.cancel(9) and c.knowledge(9) == 'unprocessed'
    assert c.cancel(8) == [(32, b'', ('stop', 268))]
    for sid in (36, 32, 20, 24):
        assert c.receive((sid, wire[-1:], 'fin')) == ([], [])
    assert c.receive((28, b'', ('stop', 268))) == ([], [])
    assert c.receive((28, wire[-1:], 'fin')) == ([], [(7, 200, [], b'late')])
    assert c.receive((28, b'', ('reset', 268))) == ([], [])
    assert [c.knowledge(i) for i in range(5, 10)] == [
        'uncertain', 'unprocessed', 'complete', 'uncertain', 'unprocessed']
    assert c.current == b'alpha' and c.parts == {3: [(0, 0, 3, b'a')]}
    assert len(c.sections) == len(c.observed) == 6
    assert not c._pending and not c.active


def interrupted(v, status, cancel=False):
    c = session(v)
    c.request(b'POST', b'/item', [], b'beta')
    fields = [(b':status', status), (b'content-length', b'4')]
    sid = None
    if v == 1:
        head = b'HTTP/1.1 ' + status + b' Test\r\nContent-Length: 4\r\n\r\n'
    elif v == 2:
        head = frame(1, 4, 11, Hpack().encode(fields))
    else:
        sid = 20
        head = h3(1, qencode(fields))
    assert c.receive((sid, head[:-1], 'open')) == ([], [])
    assert c.current == b'alpha'
    assert c.receive((sid, head[-1:], 'open')) == ([], [])
    expected = None if status < b'400' else b'alpha'
    assert c.current == expected
    if v == 1:
        assert c.receive((None, b'be', 'reset')) == ([], [])
    elif v == 2:
        c.receive((None, frame(0, 0, 11, b'be') + frame(3, 0, 11, bytes(3)+b'\x08'), 'open'))
    else:
        wire = h3(0, b'beta')
        assert c.receive((sid, wire[:-1], 'open')) == ([], [])
        if cancel:
            assert c.cancel(5) == [(sid, b'', ('stop', 268))]
        assert c.receive((sid, b'', ('reset', 268))) == ([], [])
        assert c.receive((sid, wire[-1:], 'fin')) == ([], [])
    assert c.current == expected and len(c.observed) == 5
    if v > 1:
        assert c.knowledge(5) == 'uncertain'
        tags = values(sent(c.read(), v), b'if-none-match')
        assert tags == ([] if expected is None else [b'"1"'])
        deliver(c, 200, [(b'etag', b'"2"')], b'beta')
        assert c.current == b'beta'


if __name__ == '__main__':
    for code in (b'200', b'302', b'412'):
        for version in (1, 2, 3):
            interrupted(version, code)
        interrupted(3, code, cancel=True)
    session(1)
    drain()
    for before in (False, True):
        for reset in (False, True):
            race(before, reset)
    print('ServiceClient passed all versions and four HTTP/3 race orders')
