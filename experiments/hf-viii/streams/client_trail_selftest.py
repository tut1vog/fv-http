"""Run with python3 -B client_trail_selftest.py from streams."""
from client import Cursor, Hpack, frame, h3, qencode, qdecode, values
from client_trail import TrailClient, TRACE


def run(v, body, steps):
    c = TrailClient(v)
    c.start()
    sid = 0 if v == 3 else None
    if v == 2:
        c.receive((None, frame(4), 'open'))
    wire = c.request(b'POST', b'/trace', [(TRACE, b'head')], body, steps)[0][1]
    if v == 1:
        head, rest = wire.split(b'\r\n\r\n', 1)
        assert b'connection: TE' in head and b'te: trailers' in head
        if steps:
            assert b'content-length' not in head and b'transfer-encoding: chunked' in head
            chunk = b'%x\r\n' % len(body) + body + b'\r\n' if body else b''
            assert rest == chunk + b'0\r\n' + b''.join(b'trace-step: '+s+b'\r\n' for s in steps) + b'\r\n'
        else:
            assert rest == body
        response = (b'HTTP/1.1 103 Early\r\n\r\nHTTP/1.1 200 OK\r\nTrace-Step: abc\r\n'
                    b'Transfer-Encoding: chunked\r\n\r\n1\r\nx\r\n0\r\n'
                    b'Trace-Step: A, B\r\nOther: drop\r\ntrace-step: A\r\n\r\n')
        follow = b'HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\n/'
    else:
        sections = []
        content = b''
        cursor = Cursor(wire)
        pack = Hpack()
        while cursor.more():
            if v == 2:
                n = int.from_bytes(cursor.take(3), 'big')
                typ, flags = cursor.take(2)
                assert cursor.take(4) == b'\0\0\0\1'
                payload = cursor.take(n)
                assert bool(flags & 1) == (not cursor.more())
            else:
                typ = cursor.var()
                payload = cursor.take(cursor.var())
            if typ == 1:
                sections.append(pack.decode(payload) if v == 2 else qdecode(payload))
            else:
                assert typ == 0 and len(sections) == 1
                content += payload
        assert values(sections[0], b'te') == [b'trailers']
        assert content == body and values(sections[0], TRACE) == [b'head']
        assert sections[1:] == ([[(TRACE, x) for x in steps]] if steps else [])
        def headers(fs, fin=False, stream=1):
            return frame(1, 4+fin, stream, pack.encode(fs)) if v == 2 else h3(1, qencode(fs))
        ok = [(b':status', b'200')]
        response = (headers([(b':status', b'103')]) + headers(ok + [(TRACE, b'abc')])
                    + (frame(0, 0, 1, b'x') if v == 2 else h3(0, b'x'))
                    + headers([(TRACE, b'A, B'), (b'other', b'drop'), (TRACE, b'A')], True))
        follow = headers(ok, stream=3) + (frame(0, 1, 3, b'/') if v == 2 else h3(0, b'/'))
    replies = []
    for b in response:
        assert not c.observed and not c.sections
        replies.extend(c.receive((sid, bytes([b]), 'open'))[1])
    if v == 3:
        assert not c.observed and not c.sections
        replies.extend(c.receive((sid, b'', 'fin'))[1])
    assert [r[1] for r in replies] == [103, 200]
    assert replies[-1][-1] == b'x' and values(replies[-1][2], TRACE) == [b'abc']
    assert c.observed == [(b'A', b'B', b'A')]
    section = ([(b'Trace-Step', b'A, B'), (b'Other', b'drop'), (TRACE, b'A')] if v == 1
               else [(TRACE, b'A, B'), (b'other', b'drop'), (TRACE, b'A')])
    assert c.sections == [section]
    c.request(b'GET', b'/', [], b'')
    reply = c.receive((4 if v == 3 else None, follow, 'fin' if v == 3 else 'open'))[1]
    assert reply[0][0] == 1 and reply[0][-1] == b'/' and c.observed[-1] == ()
    assert c.sections == [section, []]


def unsolicited(v):
    c = TrailClient(v)
    c.start()
    c.request(b'GET', b'/', [], b'')
    expected = [(b'x-test', b'1'), (TRACE, b'Z'), (b'x-test', b'2')]
    if v == 1:
        data = (b'HTTP/1.1 200 OK\r\nConnection: Trace-Step\r\nTransfer-Encoding: chunked\r\n\r\n'
                b'0\r\nx-test: 1\r\ntrace-step: Z\r\nx-test: 2\r\n\r\n')
    elif v == 2:
        pack = Hpack()
        data = (frame(4) + frame(1, 4, 1, pack.encode([(b':status', b'200')]))
                + frame(1, 5, 1, pack.encode(expected)))
    else:
        data = h3(1, qencode([(b':status', b'200')])) + h3(1, qencode(expected))
    _, replies = c.receive((0 if v == 3 else None, data, 'fin' if v == 3 else 'open'))
    assert len(replies) == 1 and c.sections == [expected]
    assert c.observed == ([()] if v == 1 else [(b'Z',)])


if __name__ == '__main__':
    for version in (1, 2, 3):
        unsolicited(version)
        for payload in (b'', b'\r\n\0' * 1365):
            for tokens in ((), (b'X', b'Y', b'X', b'Z')):
                run(version, payload, tokens)
    print('12 serial trace + GET and 3 unsolicited trailer scenarios passed')
