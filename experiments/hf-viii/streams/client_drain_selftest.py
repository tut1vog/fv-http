"""Synthetic shutdown signals, using only client role codecs."""
from client import Hpack, frame, h3, qencode, vi
from client_drain import DrainClient


def setup(v):
    c = DrainClient(v)
    c.start()
    c.receive((None, frame(4), 'open') if v == 2 else (3, b'\0'+h3(4, b''), 'open'))
    return c


def notice(c, cut):
    if c.v == 2:
        sid, wire = None, frame(7, data=cut.to_bytes(4, 'big') + bytes(4))
    else:
        sid, wire = 3, h3(7, vi(cut))
    old = c.cut
    for b in wire[:-1]:
        assert c.receive((sid, bytes([b]), 'open')) == ([], [])
        assert c.cut == old
    assert c.receive((sid, wire[-1:], 'open')) == ([], [])
    assert c.cut == cut


def stops(c):
    before = c.count
    try:
        c.request(b'GET', b'/late', [], b'')
    except ValueError:
        assert c.count == before
        return
    raise AssertionError('opened after GOAWAY')


def response(c, i, status, final):
    fields = [(b':status', str(status).encode())]
    if c.v == 2:
        event = None, frame(1, 4 + final, 2*i+1, Hpack().encode(fields)), 'open'
    else:
        event = 4*i, h3(1, qencode(fields)), 'fin' if final else 'open'
    return c.receive(event)[1]


def run(v):
    high = 2**31-1 if v == 2 else 2**62-4
    c = setup(v)
    notice(c, high)
    stops(c)
    notice(c, 0)
    c = setup(v)
    for i in range(5):
        c.request(b'POST', b'/work', [], bytes([i]))
        assert c.knowledge(i) == 'uncertain'
    assert response(c, 1, 200, True) == [(1, 200, [], b'')]
    assert response(c, 0, 103, False) == [(0, 103, [], b'')]
    notice(c, high)
    stops(c)
    assert c.knowledge(0) == 'uncertain' and c.knowledge(1) == 'complete'
    if v == 2:
        c.receive((None, frame(3, 0, 5, bytes(3)+b'\x08'), 'open'))
        c.receive((None, frame(3, 0, 7, bytes(3)+b'\x07'), 'open'))
        assert c.knowledge(3) == 'unprocessed'
    else:
        c.receive((8, b'', 'reset'))
        c.receive((12, b'', 'reset'))
        assert c.knowledge(3) == 'uncertain'
    assert c.knowledge(2) == 'uncertain'
    cut = 5 if v == 2 else 12
    notice(c, cut)
    notice(c, cut)
    stops(c)
    assert [c.knowledge(i) for i in range(5)] == [
        'uncertain', 'complete', 'uncertain', 'unprocessed', 'unprocessed']
    assert not response(c, 4, 200, True)
    assert c.knowledge(4) == 'unprocessed'
    assert not response(c, 0, 200, False)
    assert c.knowledge(0) == 'uncertain'
    end = (None, frame(0, 1, 1, b'x'), 'open') if v == 2 else (0, h3(0, b'x'), 'fin')
    assert c.receive(end)[1] == [(0, 200, [], b'x')]
    assert c.knowledge(0) == 'complete'
    try:
        notice(c, high)
    except ValueError:
        assert c.cut == cut
    else:
        raise AssertionError('accepted increased limit')
    c = setup(v)
    c.request(b'GET', b'/', [], b'')
    notice(c, 0)
    assert c.knowledge(0) == 'unprocessed'


def credit():
    c = setup(2)
    c.request(b'POST', b'/upload', [], b'x'*65536)
    assert len(c.active[1].remaining) == 1
    notice(c, 1)
    grant = b'\0\0\0\1'
    events, replies = c.receive((None, frame(8, 0, 0, grant)+frame(8, 0, 1, grant), 'open'))
    assert events == [(None, frame(0, 1, 1, b'x'), 'open')] and not replies
    assert c.knowledge(0) == 'uncertain'


if __name__ == '__main__':
    run(2)
    run(3)
    credit()
    print('DrainClient passed HTTP/2 and HTTP/3 notice, reset, completion and credit checks')
