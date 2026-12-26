"""Exercise gateway authority selection on complete input and output events."""
from proxy import Proxy
from proxy_check import setup, wire
from proxy_message import HOST, values, lines
from proxy_pack import Decoder, pack
from proxy_wire import h2, h3, read


def exchange(src, dst, fields, path=b'/', method=b'GET'):
    proxy = Proxy(src, dst)
    proxy.start()
    setup(proxy, 'down', src)
    setup(proxy, 'up', dst)
    if src == 1:
        raw = method + b' ' + path + b' HTTP/1.1\r\n'
        raw += b''.join(k + b': ' + v + b'\r\n' for k, v in fields)
        event = None, raw + b'\r\n', 'open'
    else:
        ps = [(b':method', method), (b':scheme', b'https'), (b':path', path)]
        block = pack(src, ps + fields)
        event = (None, h2(1, 1, 5, block), 'open') if src == 2 else (0, h3(1, block), 'fin')
    down, up = proxy.receive('down', event)
    if not up:
        assert src == 2 and wire(down) == h2(3, 1, 0, b'\0\0\0\1')
        return None
    raw = wire(up)
    if dst == 1:
        head = raw.split(b'\r\n')
        data = lines(head[1:-2])
        target = head[0].split()[1]
    else:
        pos = 9 if dst == 2 else read(raw, 1)[1]
        data = Decoder().decode(dst, raw[pos:])
        target, = values(data, b':path')
    assert not values(data, b'connection') and not values(data, b'x-hop')
    return target, values(data, b'host'), values(data, b':authority')


def reject(src, fields, path=b'/'):
    try:
        result = exchange(src, 1, fields, path)
    except ValueError as exc:
        assert {1: '400 Bad Request', 3: 'stream 0 H3_MESSAGE_ERROR'}[src] in str(exc)
    else:
        assert src == 2 and result is None


def check():
    alias = b'EXAMPLE.org:0443'
    host = [(b'host', HOST)]
    named = [(b'connection', b'X-hop, HoSt'), (b'x-hop', b'drop')]
    absolute = b'https://' + alias + b'?x=%2F'
    for dst in (1, 2, 3):
        def expected(path, auth):
            return (path, [auth], []) if dst == 1 else (path, [], [auth])
        for value in (b'', b'other', b'[::1]:80', b'[v1.a:b]'):
            assert exchange(1, dst, [(b'host', value)] + named, absolute) == expected(b'/?x=%2F', alias)
        for value in (alias, b'%65xample.org:', HOST):
            assert exchange(1, dst, [(b'host', value)] + named) == expected(b'/', HOST)
            assert exchange(1, 1, [(b'host', value)]) == (b"/", [HOST], [])
        for src in (2, 3):
            ps = [(b':authority', alias)]
            assert exchange(src, dst, ps) == expected(b'/', alias)
            assert exchange(src, dst, host) == expected(b'/', HOST)
            assert exchange(src, dst, ps + [(b'host', alias)]) == expected(b'/', alias)
        assert exchange(2, dst, ps + host) == expected(b'/', alias)
    for bad in ([], host * 2, [(b'host', b'a@b')], [(b'host', b'a:x')],
                [(b'host', b'%Q0')], [(b'host', b'[:::]')]):
        reject(1, bad, absolute)
    reject(1, [(b'host', b'other')] + named)
    reject(1, host, b'https://other/')
    for src in (2, 3):
        for bad in ([], host * 2, [(b':authority', b'')] + host,
                    ps + [(b'host', b'')], ps + [(b'host', b'other')],
                    [(b':authority', HOST + b':80')]):
            reject(src, bad)
    for alias in (b'EXAMPLE.ORG', HOST + b':443', HOST + b':', b'ex%61mple.org'):
        reject(3, [(b':authority', alias)] + host)
        assert exchange(2, 1, [(b':authority', alias)] + host) == (b'/', [alias], [])
    # HFTranslateIngress.view and forward use the original fields for
    # comparison and the selected spelling for the sole outgoing Host.
    explicit = [(b':authority', HOST)]
    fallback = [(b'host', b'EXAMPLE.ORG:00443')]
    assert exchange(2, 1, fallback) == (b'/', [fallback[0][1]], [])
    assert exchange(2, 1, explicit + fallback) == (b'/', [HOST], [])
    for invalid in (fallback * 2, explicit + fallback * 2, [(b'host', b'')],
                    explicit + [(b'host', HOST + b':80')],
                    [(b':authority', b'other')] + fallback):
        reject(2, invalid)
    # Gateway projection preserves the source path and query under a
    # same-origin replacement. H3 method form requires ordinary Host.
    path = b'//p%2Fq?x=%41&x=2'
    for dst in (2, 3):
        for spelling in (HOST, b'EXAMPLE.ORG:443', b'ex%61mple.org:'):
            fields = [(b'host', spelling)] + named
            assert exchange(1, dst, fields, path) == (path, [], [HOST])
        try:
            exchange(1, dst, [(b'host', b'other')] + named, path)
        except ValueError as exc:
            assert '400 Bad Request' in str(exc)
        else:
            raise AssertionError('off-route Host accepted')
    for fields in (host, fallback + named):
        assert exchange(1, 3, fields, b'*', b'OPTIONS') == (b'*', [HOST], [])
        assert exchange(1, 2, fields, b'*', b'OPTIONS') == (b'*', [], [HOST])
    print('Authority selection passed for all nine pairs')


if __name__ == '__main__':
    check()
