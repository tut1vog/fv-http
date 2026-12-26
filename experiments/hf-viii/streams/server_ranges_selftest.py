"""Independent serial mixed transactions, one connection per version."""
from server import MAGIC, decimal, frame, h3frame, h1field
from server_codec import Cursor, Decoder, encode
from server_ranges import RangeServer, intervals
from server_store import http_date


def check(version):
    s = RangeServer(version)
    s.now = 1704067200
    s.start()
    q = version == 3
    sid = 0 if q else 1
    decoder = Decoder()
    if q:
        s.receive((2, b'\0\4\0', 'open'))
    elif version == 2:
        s.receive((None, MAGIC + frame(4), 'open'))

    def exchange(method, path, code, expected, fields=(), body=b''):
        nonlocal sid
        headers = list(fields) + [(b'content-length', decimal(len(body)))]
        if version == 1:
            wire = method + b' ' + path + b' HTTP/1.1\r\nHost: example.org\r\n'
            wire += b''.join(k + b': ' + v + b'\r\n' for k, v in headers) + b'\r\n' + body
        else:
            block = encode([(b':method', method), (b':scheme', b'https'),
                            (b':authority', b'example.org'), (b':path', path)] + headers, q)
            if q:
                wire = h3frame(1, block) + h3frame(0, body)
            else:
                wire = frame(1, 4, sid, block) + frame(0, 1, sid, body)
        out = []
        for index, octet in enumerate(wire):
            end = 'fin' if q and index == len(wire) - 1 else 'open'
            out.extend(s.receive((sid if q else None, bytes([octet]), end)))
        if version == 1:
            (_, reply, _), = out
            head, content = reply.split(b'\r\n\r\n', 1)
            line, *lines = head.split(b'\r\n')
            assert int(line.split()[1]) == code
            result = dict(map(h1field, lines))
            if path == b'/trace':
                assert content == b'1\r\nt\r\n0\r\ntrace-step: origin\r\n\r\n'
                content = b't'
        else:
            if q:
                (stream, data, end), = out
                assert stream == sid and end == 'fin'
                cur = Cursor(data)
                frames = []
                while cur.pos < len(data):
                    frames.append((cur.quic(), bytes(cur.take(cur.quic()))))
                decode = decoder.qpack
                sid += 4
            else:
                frames = [(data[3], data[9:]) for _, data, _ in out if data[3] != 8]
                decode = decoder.hpack
                sid += 2
            result = dict(decode(frames[0][1]))
            assert int(result[b':status']) == code
            content = b''.join(data for kind, data in frames if kind == 0)
            if path == b'/trace':
                assert decode(frames[-1][1]) == [(b'trace-step', b'origin')]
        assert content == expected and result[b'date'] == http_date(s.now)
        if path == b"/file":
            assert result[b'cache-control'] == b'no-store'
        return result

    path = b'/file'
    data = b'0123456789abcdef'
    date = b'Sat, 31 Dec 2016 23:59:59 GMT'
    old = b'Sat, 31 Dec 2016 23:59:58 GMT'
    f0 = b'"f0"'
    initial = exchange(b'GET', path, 200, data)
    assert initial[b'etag'] == f0 and initial[b'last-modified'] == date
    suffix = [(b'range', b'BYTES=99-, -2')]
    assert exchange(b'HEAD', path, 200, b'', suffix)[b'content-length'] == b'16'
    for validator in [date, f0]:
        fields = exchange(b'GET', path, 206, b'ef', suffix + [(b'if-range', validator)])
        assert fields[b'content-range'] == b'bytes 14-15/16'
    for validator in [old, b'W/"f0"', b'*', http_date(s.now)]:
        exchange(b'GET', path, 200, data, suffix + [(b'if-range', validator)])
    exchange(b'GET', path, 304, b'', suffix + [(b'if-none-match', b'"x", W/"f0"')])
    exchange(b'GET', path, 412, b'', [(b'if-match', b'W/"f0"'), (b'if-none-match', b'*')])
    exchange(b'HEAD', path, 304, b'', [(b'if-modified-since', date)])
    exchange(b'GET', path, 200, data, [(b'if-none-match', b'"x"'), (b'if-modified-since', date)])
    for invalid in [b'unknown=0-1', b'bytes=0-0,3-2', b'bytes=0-0,x', b'bytes=']:
        exchange(b'GET', path, 200, data, [(b'range', invalid)])
    exchange(b'GET', path, 200, data, suffix * 2)
    unsat = exchange(b'GET', path, 416, b'', [(b'range', b'bytes=16-,-0')])
    assert unsat[b'content-range'] == b'bytes */16'
    exchange(b'PUT', path, 412, b'', [(b'if-unmodified-since', old)], b'x')
    exchange(b'PUT', path, 412, b'', [(b'if-none-match', b'*')], b'x')
    exchange(b'PUT', path, 400, b'', [(b'content-range', b'bytes 0-0/16')], b'x')
    exchange(b'PUT', path, 400, b'')
    binary = b'FilePart\x00\xff\r\n'
    put = exchange(b'PUT', path, 204, b'', [(b'if-match', f0), (b'if-unmodified-since', old)], binary)
    assert put[b'etag'] == b'"f1"' and b'content-length' not in put
    assert put[b'last-modified'] == http_date(s.now)
    exchange(b'GET', path, 200, binary, suffix + [(b'if-range', f0)])
    sep = b'--FilePartA'
    part = b'\r\nContent-Type: application/octet-stream\r\nContent-Range: bytes '
    expected = (sep + part + b'8-11/12\r\n\r\n\0\xff\r\n\r\n' +
                sep + part + b'0-1/12\r\n\r\nFi\r\n' + sep + b'--\r\n')
    result = exchange(b'GET', path, 206, expected, [(b'range', b'bytes=8-,99-,0-1')])
    assert b'content-range' not in result and result[b'content-length'] == decimal(len(expected))
    assert result[b'content-type'] == b'multipart/byteranges; boundary=FilePartA'
    s.now += 2
    assert exchange(b'PUT', path, 204, b'', body=b'z')[b'etag'] == b'"f2"'
    exchange(b'POST', b'/trace', 200, b't', body=b't')
    exchange(b'GET', b'/clock', 200, b'abc')
    exchange(b'GET', b'/item', 200, b'alpha')


if __name__ == '__main__':
    huge = b'9' * 5000
    assert intervals(b'bytes=1-' + huge, 16) == [(1, 15)]
    assert intervals(b'bytes=' + huge + b'-99', 16) is None
    for protocol in (1, 2, 3):
        check(protocol)
