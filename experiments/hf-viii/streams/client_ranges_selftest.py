"""Byte-fragmented synthetic replies, independent of origin and gateway."""

from client import frame, h3
from client_ranges import RangeClient
from client_store_selftest import sent, deliver
from client_session_selftest import trace


def run(version):
    c = RangeClient(version)
    c.now = 1704067200
    c.start()
    if version == 2:
        c.receive((None, frame(4), 'open'))
    elif version == 3:
        c.receive((3, b'\0' + h3(4, b''), 'open'))

    c.read()
    deliver(c, 200, [(b'etag', b'"1"')], b'alpha')
    trace(c)
    condition = [(b'if-range', b'"f0"'), (b'range', b'bytes=-2,99-,0-1')]
    for bad in [condition[:1], condition * 2, condition + condition[:1]] + [
            [(b'If-Range', value), condition[1]] for value in
            (b'W/"f0"', b'*', b'"f0", "f1"', b'Sat, 31 Dec 2016 23:59:59 GMT')]:
        try:
            c.request(b'GET', b'/file', bad, b'')
        except ValueError:
            assert c.count == 2
        else:
            raise AssertionError(bad)
    media = [(b'content-type', b'Multipart/ByteRanges; Boundary=Ab9')]
    first = b'--Ab9\r\nContent-Range: bytes 14-15/16\r\n\r\nef\r\n'
    last = (b'--Ab9\r\nContent-Type: application/octet-stream\r\n'
            b'Content-Range: bytes 0-1/16\r\n\r\n01\r\n')
    wire = first + last + b'--Ab9--\r\n'
    outgoing = sent(c.request(b'GET', b'/file', condition, b''), version)
    assert all(pair in outgoing for pair in condition)
    deliver(c, 206, media, wire)
    assert c.parts == {2: [(14, 15, 16, b'ef'), (0, 1, 16, b'01')]}

    c.request(b'PUT', b'/file', [(b'if-match', b'"f0"')], b'\x00\xff\r\n')
    deliver(c, 200, [])
    single = [(b'content-range', b'BYTES 0-3/4')]
    ask = [(b'range', b'bytes=0-')]
    c.request(b'GET', b'/file', ask, b'')
    deliver(c, 206, single, b'\x00\xff\r\n')
    assert c.parts[4] == [(0, 3, 4, b'\x00\xff\r\n')]
    c.request(b'GET', b'/clock', ask, b'')
    deliver(c, 206, [(b'content-range', b'bytes 0-0/3')], b'a')
    c.request(b'GET', b'/file', condition, b'')
    deliver(c, 200, [], b'abcd')
    c.request(b'GET', b'/file', [(b'range', b'bytes=7-')], b'')
    deliver(c, 416, [(b'content-range', b'bytes */4')])
    assert set(c.parts) == {2, 4}

    for fields, body in [
        (single * 2, b'abcd'), (single, b'abc'), ([], b'abcd'),
        (media, wire[:-3]), (media, wire.replace(b'0-1', b'0-2')),
        (media, wire.replace(b'1/16', b'1/17')), (media + single, wire),
        (media, wire.replace(b'Ab9', b'ab9')),
        (media, wire.replace(b'Content-Range:', b'Content-Range :')),
    ] + [([(b'content-range', value)], b'a') for value in
         (b'bytes */1', b'bytes 1-1/1', b'bytes 1-0/2', b'bytes +0-0/1',
          b'bytes 0-0/*', b'other 0-0/1', b'bytes 0-0/1,2')]:
        c.request(b'GET', b'/file', condition, b'')
        deliver(c, 206, fields, body)
        assert c.parts[c.count - 1] == []
    assert c.current == b'alpha'
    trace(c)
    assert len(c.sections) == len(c.observed) == c.count


if __name__ == '__main__':
    for v in (1, 2, 3):
        run(v)
    print('RangeClient passed 3 persistent sessions')
