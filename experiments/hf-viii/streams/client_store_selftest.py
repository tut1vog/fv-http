"""Run directly. Uses only the client codecs and synthetic response events."""

from client import Cursor, Hpack, frame, h3, lines, qdecode, qencode, values
from client_store import StoreClient


def sent(events, version):
    wire = events[-1][1]
    if version == 1:
        return lines(wire.split(b'\r\n\r\n')[0].split(b'\r\n')[1:])
    if version == 2:
        return Hpack().decode(wire[9:9 + int.from_bytes(wire[:3], 'big')])
    c = Cursor(wire)
    assert c.var() == 1
    return qdecode(c.take(c.var()))


def deliver(client, status, fields, body=b'', size=None):
    i = client.count - 1
    code = str(status).encode()
    fields = fields + [(b'content-length', str(len(body) if size is None else size).encode())]
    section = [(b':status', code)] + fields
    stream, end = None, 'open'
    if client.v == 1:
        wire = b'HTTP/1.1 ' + code + b' Test\r\n'
        wire += b''.join(n + b': ' + v + b'\r\n' for n, v in fields) + b'\r\n' + body
    elif client.v == 2:
        wire = frame(1, 4 if body else 5, 2*i+1, Hpack().encode(section))
        if body:
            wire += frame(0, 1, 2*i+1, body)
    else:
        stream, end = 4*i, 'fin'
        wire = h3(1, qencode(section)) + (h3(0, body) if body else b'')
    old = client.current
    for octet in wire[:-1]:
        assert client.receive((stream, bytes([octet]), 'open'))[1] == []
        assert old == client.current
    assert client.receive((stream, wire[-1:], end))[1] == [(i, status, fields, body)]


def exercise(version):
    client = StoreClient(version)
    client.now = 1704067200
    client.start()
    if version == 2:
        client.receive((None, frame(4), 'open'))
    elif version == 3:
        client.receive((3, b'\0' + h3(4, b''), 'open'))

    def read(tags):
        assert values(sent(client.read(), version), b'if-none-match') == tags

    first = [(b'etag', b'"1"'), (b'cache-control', b'max-age=10')]
    second = [(b'etag', b'"2"')]
    blocked = [(b'cache-control', b'No-Store')]
    read([])
    deliver(client, 200, first, b'alpha')
    for advance in (0, 10, 11):
        client.now += advance
        read([b'"1"'])
        deliver(client, 304, first, size=5)
        assert client.current == b'alpha'

    condition = [(b'if-match', b'"0", "3"')]
    events = client.request(b'POST', b'/item', condition, b'fail')
    assert condition[0] in sent(events, version)
    deliver(client, 412, [])
    client.request(b'POST', b'/other', [], b'x')
    deliver(client, 200, [], b'x')
    read([b'"1"'])
    deliver(client, 304, first, size=5)
    client.request(b'HEAD', b'/item', [], b'')
    deliver(client, 200, first, size=5)
    assert client.current == b'alpha'

    client.request(b'POST', b'/item', [(b'if-match', b'*')], b'\0beta')
    deliver(client, 200, blocked, b'\0beta')
    assert client.current is None
    read([])
    deliver(client, 200, second, b'\0beta')
    read([b'"2"'])
    deliver(client, 304, second, size=5)
    assert client.current == b'\0beta'
    client.request(b'HEAD', b'/item', [], b'')
    deliver(client, 200, first, size=5)
    assert client.current is None
    read([])
    deliver(client, 200, blocked + first, b'alpha')
    read([])
    deliver(client, 200, first, b'alpha')
    client.request(b'GET', b'/item', [(b'if-none-match', b'*')], b'')
    deliver(client, 304, second, size=5)
    assert client.current is None


if __name__ == '__main__':
    for v in (1, 2, 3):
        exercise(v)
    print('StoreClient passed versions 1, 2 and 3')
