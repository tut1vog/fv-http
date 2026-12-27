"""Inspect requests at the wire boundary using only the client role."""
from client import Client, Cursor, Hpack, qdecode, uint


def inspect(version, method, target, expected):
    client = Client(version)
    client.start()
    extra = [(b'x-before', b'1'), (b'x-after', b'2')]
    host = (b'host', b'example.org')
    for supplied in (extra, [extra[0], (b'HoSt', host[1]), extra[1]]):
        [(stream, data, end)] = client.request(method, target, supplied, b'')
        if version == 1:
            assert (stream, end) == (None, 'open')
            line, *headers, blank, tail = data.split(b'\r\n')
            assert line == method + b' ' + expected + b' HTTP/1.1'
            assert blank == tail == b''
            assert headers == [b'Host: example.org', b'x-before: 1', b'x-after: 2']
            continue
        if version == 2:
            assert (stream, end) == (None, 'open')
            assert uint(data[:3]) == len(data) - 9 and data[3:5] == b'\x01\x05'
            fields = Hpack().decode(data[9:])
        else:
            assert end == 'fin' and stream % 4 == 0
            cursor = Cursor(data)
            assert cursor.var() == 1
            fields = qdecode(cursor.take(cursor.var()))
            assert not cursor.more()
        assert fields == [(b':method', method), (b':scheme', b'https'),
                          (b':authority', host[1]), (b':path', expected)] + extra


def reject(client, method, target, fields):
    try:
        client.request(method, target, fields, b'')
    except ValueError:
        assert not client.started and client.count == 0
        return
    raise AssertionError((client.v, method, target, fields))


def run(version):
    for method in (b'GET', b'HEAD', b'OPTIONS', b'options'):
        inspect(version, method, b'', b'*' if method == b'OPTIONS' else b'/')
        for query in (b'?', b'?x=/?a?b&y=%23'):
            inspect(version, method, query, b'/' + query)
        for target in (b'/', b'/?', b'//??', b'//other/a', b'/../%2f/%23?%3F', b'/*'):
            inspect(version, method, target, target)
    inspect(version, b'OPTIONS', b'*', b'*')
    client = Client(version)
    for target in (b'*', b'/#', b'?a#frag', b'/a#b', b'/%A', b'?%xy', b'/a b',
                   b'/\r\n', b'/\xff', b'relative', b'https://example.org/a'):
        reject(client, b'GET', target, [])
    reject(client, b'OPTIONS', b'*?', [])
    reject(client, b'options', b'*', [])
    reject(client, b'CONNECT', b'', [])
    for value in (b'', b'other', b'EXAMPLE.ORG', b'example.org:443', b'user@example.org'):
        reject(client, b'GET', b'/', [(b'HOST', value)])
    reject(client, b'GET', b'/', [(b'Host', b'example.org'), (b'host', b'example.org')])
    reject(client, b'GET', b'/', [(b'connection', b'close, HoSt')])
    for name in (b':authority', b':path', b':scheme', b':method'):
        reject(client, b'GET', b'/', [(name, b'example.org')])


if __name__ == '__main__':
    for version in (1, 2, 3):
        run(version)
