"""Fragmented transactions on each StoreServer transport."""
from server import MAGIC, decimal, frame, h1wire, h3frame
from server_codec import encode
from server_store import StoreServer, http_date, matches


def check(version):
    s = StoreServer(version)
    s.now = 1704067200
    s.start()
    if version == 2:
        s.receive((None, MAGIC + frame(4), 'open'))
    if version == 3:
        s.receive((2, b'\0\4\0', 'open'))
    sid = 1 if version == 2 else 0

    def transaction(method, status, expected, fields=(), body=b'', path=b'/item'):
        nonlocal sid
        fs = list(fields)
        if method == b'POST':
            fs.append((b'content-length', decimal(len(body))))
        stream = sid if version == 3 else None
        if version == 1:
            raw = method + b' ' + path + b' HTTP/1.1\r\nHost: example.org\r\n'
            raw += b''.join(n + b': ' + v + b'\r\n' for n, v in fs) + b'\r\n' + body
        else:
            block = encode([(b':method', method), (b':scheme', b'https'),
                            (b':authority', b'example.org'), (b':path', path)] + fs, version == 3)
            if version == 2:
                raw = frame(1, 4 if body else 5, sid, block)
                if body:
                    raw += frame(0, 1, sid, body)
            else:
                raw = h3frame(1, block) + (h3frame(0, body) if body else b'')
        out = []
        for i, octet in enumerate(raw):
            end = 'fin' if version == 3 and i == len(raw)-1 else 'open'
            out.extend(s.receive((stream, bytes([octet]), end)))
        headers, content = expected
        if version == 1:
            assert out == [h1wire(status, headers, content)], out
        else:
            block = encode([(b':status', decimal(status))] + headers, version == 3)
            if version == 2:
                frames = [data for _, data, _ in out if data[3] != 8]
                reply = [frame(1, 4 if content else 5, sid, block)]
                if content:
                    reply.append(frame(0, 1, sid, content))
                assert frames == reply, frames
                sid += 2
            else:
                wire = h3frame(1, block) + (h3frame(0, content) if content else b'')
                assert out == [(sid, wire, 'fin')], out
                sid += 4

    date = [(b'date', b'Mon, 01 Jan 2024 00:00:00 GMT')]
    no_store = date + [(b'cache-control', b'no-store')]
    failed = (no_store + [(b'content-length', b'0')], b'')
    media = [(b'content-type', b'application/octet-stream')]
    meta = date + [(b'cache-control', b'max-age=10'), (b'etag', b'"1"')]
    full = meta + [(b'content-length', b'5')] + media
    im, inm = b'if-match', b'if-none-match'
    transaction(b'GET', 200, (full, b'alpha'))
    transaction(b'HEAD', 200, (full, b''))
    transaction(b'GET', 304, (meta, b''), [(inm, b'"x,y"'), (inm, b', W/"1",')])
    transaction(b'HEAD', 304, (meta, b''), [(inm, b'*')])
    transaction(b'GET', 304, (meta, b''), [(inm, b''), (inm, b'"1"'), (inm, b'')])
    for lines in ([b'*,'], [b'*', b''], [b'', b'*'], [b',*'], [b'*, "1"'], [b',,']):
        transaction(b'GET', 200, (full, b'alpha'), [(inm, line) for line in lines])
        transaction(b'POST', 412, failed, [(im, line) for line in lines], b'bad')
    transaction(b'GET', 412, failed, [(im, b'W/"1"'), (inm, b'*')])
    transaction(b'POST', 412, failed, [(im, b'"1", broken')], b'bad')
    transaction(b'POST', 412, failed, [(im, b'*'), (inm, b'W/"1"')], b'bad')
    transaction(b'POST', 400, failed)
    transaction(b'GET', 200, (full, b'alpha'), [(inm, b'"1", broken')])
    updated = b'\x00two'
    size = [(b'content-length', b'4')]
    transaction(b'POST', 200, (no_store + size + media, updated), [(im, b'"x,y", "1"')], updated)
    transaction(b'POST', 412, failed, [(im, b'"1"')], b'bad')
    transaction(b'POST', 200, (no_store + size + media, updated), [(im, b'*')], updated)
    s.now += 10
    date = [(b'date', b'Mon, 01 Jan 2024 00:00:10 GMT')]
    meta = date + [(b'cache-control', b'max-age=10'), (b'etag', b'"3"')]
    transaction(b'GET', 200, (meta + size + media, updated), [(inm, b'"2"')])
    transaction(b'GET', 200, (date + size + media, b'/x?q'), path=b'/x?q')


if __name__ == '__main__':
    assert matches([b' *\t'], b'"1"', strong=True)
    assert http_date(1709251199) == b'Thu, 29 Feb 2024 23:59:59 GMT'
    assert http_date(1709251200) == b'Fri, 01 Mar 2024 00:00:00 GMT'
    assert http_date(1893455999) == b'Mon, 31 Dec 2029 23:59:59 GMT'
    for version in (1, 2, 3):
        check(version)
