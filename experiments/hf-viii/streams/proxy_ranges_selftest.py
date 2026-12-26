"""Exercise the ordinary relay with fragmented conditional and partial messages."""
from proxy_ranges import RangeProxy
from proxy_check import Message, feed, setup, wire
from proxy_trail_selftest import unpack
from proxy_store_selftest import START

DATE = b'Sat, 31 Dec 2016 23:59:59 GMT'
TAG = b'"f0"'
DATA = b'0123456789abcdef'
TYPE = (b'content-type', b'application/octet-stream')
PARTS = (b'--XYZ\r\nContent-Type: application/octet-stream\r\n'
         b'Content-Range: bytes 12-15/16\r\n\r\ncdef\r\n'
         b'--XYZ\r\nContent-Type: application/octet-stream\r\n'
         b'Content-Range: bytes 0-1/16\r\n\r\n01\r\n--XYZ--\r\n')


def check(d, u):
    p = RangeProxy(d, u)
    p.start()
    setup(p, 'down', d)
    setup(p, 'up', u)
    seq = 0

    def exchange(fields, status, extra=(), content=b'', method=b'GET', body=b''):
        nonlocal seq
        p.now = START + seq
        req = Message(method, fields, path=b'/file')
        req.body.extend(body)
        events = feed(p, 'down', d, seq, req)[1]
        sent = unpack(u, events, body, [])
        assert method in wire(events) and b'/file' in wire(events)
        assert [pair for pair in sent if pair[0] in dict(fields)] == fields
        headers = [(b'cache-control', b'no-store')] + list(extra)
        res = Message(method, headers, status)
        res.body.extend(content)
        events = feed(p, 'up', u, seq, res)[0]
        got = unpack(d, events, content, [])
        if d == 1:
            assert wire(events).split(b' ', 2)[1] == str(status).encode()
        else:
            assert (b':status', str(status).encode()) in got
        assert all(pair in got for pair in headers)
        expected = dict(headers).get(b'date', b'Wed, 01 Jan 2025 00:00:%02d GMT' % seq)
        assert [v for k, v in got if k == b'date'] == [expected]
        assert not p.routes and not p.pending_exchange and not p.cache.db
        seq += 1

    meta = [(b'etag', TAG), (b'last-modified', DATE)]
    exchange([(b'range', b'bytes=12-, 56-60, 0-1'), (b'if-range', TAG)], 206,
             meta + [(b'content-type', b'multipart/byteranges; boundary=XYZ')], PARTS)
    exchange([(b'range', b'bytes=-3'), (b'if-range', DATE)], 206,
             meta + [TYPE, (b'content-range', b'bytes 13-15/16')], b'def')
    exchange([(b'range', b'bytes=16-')], 416, [(b'content-range', b'bytes */16')])
    exchange([(b'range', b'bytes=0-'), (b'if-range', b'"old"')], 200, meta + [TYPE], DATA)
    exchange([(b'if-none-match', b'"old"'), (b'if-none-match', TAG),
              (b'if-modified-since', DATE)], 304, meta)
    exchange([], 200, meta + [(b'date', DATE), TYPE, (b'content-length', b'16')], method=b'HEAD')
    exchange([(b'if-match', b'"old"')], 412, method=b'PUT', body=b'blocked')
    binary = bytes(range(256)) + b'\r\n--XYZ--\r\n'
    exchange([(b'if-match', TAG), (b'if-unmodified-since', DATE), TYPE],
             204, method=b'PUT', body=binary)
    exchange([], 200, [TYPE, (b'etag', b'"f1"')], binary)


def conflicts(u):
    p = RangeProxy(1, u)
    p.now = START
    p.start()
    setup(p, 'up', u)
    for name, value in [(b'If-Match', TAG), (b'If-None-Match', b'*'),
                        (b'If-Modified-Since', DATE), (b'If-Unmodified-Since', DATE),
                        (b'If-Range', TAG), (b'Range', b'bytes=0-2')]:
        raw = (b'PUT /file HTTP/1.1\r\nHost: example.org\r\nConnection: x-test\r\n'
               b'Connection: foo, ' + name.upper() + b'\r\n' + name + b': ' + value +
               b'\r\nExpect: 100-continue\r\nContent-Length: 3\r\n\r\n')
        down, up = p.receive('down', (None, raw, 'open'))
        assert wire(down).startswith(b'HTTP/1.1 400 ') and not up
        assert p.receive('down', (None, b'abc', 'open')) == ([], [])
        assert not p.routes and p.up.serial == 0
    raw = (b'GET /file HTTP/1.1\r\nHost: example.org\r\nConnection: If-Match, foo\r\n'
           b'Foo: discard\r\nRange: bytes=0-2\r\n\r\n')
    down, up = p.receive('down', (None, raw, 'open'))
    sent = unpack(u, up, b'', [])
    assert not down and (b'range', b'bytes=0-2') in sent and b'foo' not in dict(sent)
    if u == 1:
        head = (b'HTTP/1.1 206 Partial\r\nContent-Length: 3\r\nConnection: Date\r\n'
                b'Date: ' + DATE + b'\r\nContent-Range: bytes 0-2/16\r\n\r\n')
        assert p.receive('up', (None, head, 'open')) == ([], [])
        p.now += 5
        down, _ = p.receive('up', (None, b'012', 'open'))
        got = unpack(1, down, b'012', [])
        assert [v for k, v in got if k == b'date'] == [b'Wed, 01 Jan 2025 00:00:00 GMT']


def response_conflicts(d):
    p = RangeProxy(d, 1)
    p.now = START
    p.start()
    setup(p, 'down', d)
    single = b'Content-Range: bytes 0-2/16\r\n'
    media = b'Multipart/ByteRanges; boundary=XYZ'
    multi = b'Content-Type: ' + media + b'\r\n'
    cases = [
        (single, b'CONTENT-range', b'012', 502),
        (multi, b'content-TYPE', PARTS, 502),
        (multi, b'content-range', PARTS, 206),
        (single, b'content-type', b'012', 206),
    ]
    for seq, (fields, option, body, status) in enumerate(cases):
        ranges = b'bytes=0-2' if fields == single else b'bytes=12-,0-1'
        req = Message(b'GET', [(b'range', ranges)], path=b'/file')
        assert b'GET /file ' in wire(feed(p, 'down', d, seq, req)[1])
        head = (b'HTTP/1.1 206 Partial\r\nConnection: foo\r\nFoo: discard\r\n'
                b'Connection: bar, ' + option + b'\r\nETag: "f0"\r\n' + fields +
                b'Transfer-Encoding: chunked\r\n\r\n')
        chunk = b'%x\r\n' % len(body) + body + b'\r\n'
        assert p.receive('up', (None, head + chunk, 'open')) == ([], [])
        events, upstream = p.receive('up', (None, b'0\r\n\r\n', 'open'))
        assert not upstream and not p.routes and not p.up.active
        got = dict(unpack(d, events, body if status == 206 else b'', []))
        code = wire(events).split(b' ', 2)[1] if d == 1 else got[b':status']
        assert code == str(status).encode() and b'foo' not in got
        assert got[b'date'] == b'Wed, 01 Jan 2025 00:00:00 GMT'
        if status == 502:
            assert got[b'cache-control'] == b'no-store'
            assert not {b'content-range', b'content-type', b'etag'} & got.keys()
        else:
            assert got[b'etag'] == TAG
            if fields == multi:
                assert got[b'content-type'] == media
            else:
                assert got[b'content-range'] == b'bytes 0-2/16'


if __name__ == '__main__':
    for up in (1, 2, 3):
        conflicts(up)
    for down in (1, 2, 3):
        response_conflicts(down)
        for up in (1, 2, 3):
            check(down, up)
    print('RangeProxy passed 9 exchanges on each of 9 pairs')
