"""Independent serial mixed transactions, one connection per version."""
from server import MAGIC, decimal, frame, h3frame, h1field
from server_codec import Cursor, Decoder, encode
from server_session import SessionServer
from server_store import http_date


def check(version):
    s = SessionServer(version)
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
        if path == b'/clock':
            assert result[b'cache-control'] == b'no-store' and b'etag' not in result
        return result

    path = b'/clock'
    leap = b'Sat, 31 Dec 2016 23:59:60 GMT'
    query = [(b'range', b'bytes=0-0'), (b'if-range', leap)]
    assert exchange(b'GET', b'/item', 200, b'alpha')[b'etag'] == b'"1"'
    assert exchange(b'GET', path, 200, b'abc')[b'last-modified'] == leap
    exchange(b'GET', path, 304, b'', [(b'if-modified-since', leap)])
    assert exchange(b'GET', path, 206, b'a', query)[b'content-range'] == b'bytes 0-0/3'
    exchange(b'POST', b'/trace', 200, b't', body=b't')
    exchange(b'POST', b'/item', 200, b'new', body=b'new')
    changed = http_date(s.now)
    assert exchange(b'PUT', path, 200, b'ok', [(b'if-unmodified-since', leap)], b'zero')[
        b'last-modified'] == changed
    s.now += 3
    exchange(b'PUT', path, 412, b'', [(b'if-unmodified-since', leap)], b'bad')
    exchange(b'PUT', path, 400, b'')
    exchange(b'GET', path, 200, b'zero', query)
    assert exchange(b'HEAD', path, 200, b'')[b'content-length'] == b'4'
    query[-1] = (b'if-range', changed)
    assert exchange(b'GET', path, 206, b'z', query)[b'content-range'] == b'bytes 0-0/4'
    exchange(b'GET', path, 304, b'', [(b'if-modified-since', changed)])
    exchange(b'POST', b'/trace', 200, b't', body=b't')
    assert exchange(b'GET', b'/item', 200, b'new')[b'etag'] == b'"2"'
    assert s.observed == [(), ()]


if __name__ == '__main__':
    for protocol in (1, 2, 3):
        check(protocol)
