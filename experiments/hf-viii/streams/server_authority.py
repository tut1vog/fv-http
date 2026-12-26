"""Exercise origin selection and request-target syntax at the wire boundary."""
from server import MAGIC, Server, frame, h3frame
from server_codec import encode


SITE = b'example.org'


def h1(target, hosts, status, body=b'', method=b'GET'):
    request = method + b' ' + target + b' HTTP/1.1\r\n'
    request += b''.join(b'Host: ' + value + b'\r\n' for value in hosts) + b'\r\n'
    s = Server(1)
    s.start()
    raw = b''.join(data for _, data, _ in s.receive((None, request, 'open')))
    assert int(raw.split(b' ')[1]) == status, (request, raw)
    assert raw.partition(b'\r\n\r\n')[2] == body, (request, raw)


def multiplex(v, auth, hosts, expected, target=b'/x?', scheme=b'https', method=b'GET'):
    fields = [(b':method', method)]
    for n, value in ((b':scheme', scheme), (b':path', target), (b':authority', auth)):
        if value is not None:
            fields.append((n, value))
    fields.extend((b'host', h) for h in hosts)
    block = encode(fields, v == 3)
    s = Server(v)
    s.start()
    if v == 2:
        s.receive((None, MAGIC + frame(4), 'open'))
        out = s.receive((None, frame(1, 5, 1, block), 'open'))
        if expected is None:
            assert out == [(None, frame(3, 0, 1, b'\0\0\0\1'), 'open')], (fields, out)
            return
    else:
        s.receive((2, b'\0\4\0', 'open'))
        try:
            out = s.receive((0, h3frame(1, block), 'fin'))
        except ValueError as exc:
            assert expected is None and str(exc) == 'stream H3_MESSAGE_ERROR stream=0', (fields, exc)
            return
    raw = b''.join(d for _, d, _ in out)
    assert expected is not None and b':status\x03' + str(expected).encode() in raw, (fields, raw)
    if expected == 200:
        assert raw.endswith(target), (fields, raw)


def check():
    absolute = b'HTTPS://ExAmple.org:0443//a%2Fb??q'
    for host in (b'', b':443', b'elsewhere', b'[::ffff:127.0.0.1]', b'[v1.name]'):
        h1(absolute, [host], 200, b'//a%2Fb??q')
    for hosts in ([], [SITE, SITE], [b'a@b'], [b'[:::]'], [b'x:bad'], [b'x%a']):
        h1(absolute, hosts, 400)
    h1(b'https://example.org?q=/', [SITE], 200, b'/?q=/')
    h1(b'/', [b''], 400)
    h1(b'/', [b':443'], 400)
    h1(b'https://other/', [SITE], 421)
    h1(b'http://example.org/', [SITE], 421)
    h1(b'example.org:443', [b'other'], 501, method=b'CONNECT')
    for bad in (b'https:///x', b'https://user@example.org/', b'/%f', b'/#', b'*'):
        h1(bad, [SITE], 400)
    for variant in (b'EXAMPLE.ORG', SITE+b':', SITE+b':443', SITE+b':00443', b'%45xample%2eorg'):
        h1(b'/', [variant], 200, b'/')
        multiplex(2, variant, [SITE], 200)
        multiplex(3, variant, [SITE], None)
        multiplex(3, variant, [variant], 200)
    for v in (2, 3):
        for auth, hosts in ((None, []), (b'', []), (None, [b'']), (SITE, [b'']),
                            (b'', [SITE]), (SITE, [SITE, SITE]), (SITE, [b'other']),
                            (b'other', [SITE]), (SITE+b':444', [SITE]), (b'x@y', [])):
            multiplex(v, auth, hosts, None)
        multiplex(v, None, [SITE], 200)
        multiplex(v, SITE, [], 200)
        multiplex(v, SITE+b':444', [], 421)
        multiplex(v, SITE, [], 421, scheme=b'http')
        multiplex(v, SITE, [], None, target=b'')
        multiplex(v, SITE, [], None, target=b'/bad%')
        multiplex(v, SITE+b':443', [], 501, None, None, b'CONNECT')
        multiplex(v, SITE+b':0', [], None, None, None, b'CONNECT')


if __name__ == '__main__':
    check()
