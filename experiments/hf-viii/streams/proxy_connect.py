"""Local CONNECT refusal on multiplexed connections."""
from proxy import Proxy
from proxy_check import setup, wire
from proxy_pack import Decoder, pack
from proxy_wire import h2, h3, read, word


def check(src, dst, ending):
    p = Proxy(src, dst)
    p.start()
    setup(p, 'down', src)
    setup(p, 'up', dst)
    sid = 1 if src == 2 else 0

    def frame(typ, data, final=False, stream=sid):
        if src == 2:
            return None, h2(typ, stream, (4 if typ == 1 else 0) + int(final), data), 'open'
        return stream, h3(typ, data), 'fin' if final else 'open'

    fields = [(b':method', b'CONNECT'), (b':authority', b'example.org:443'),
              (b'content-length', b'31')]
    stream, raw, end = frame(1, pack(src, fields), ending == 'head')
    assert p.receive('down', (stream, raw[:-1], 'open')) == ([], [])
    down, up = p.receive('down', (stream, raw[-1:], end))
    assert not up
    (stream, raw, end), = down
    if src == 2:
        assert raw[3:9] == bytes([1, 5]) + word(sid)
        pos = 9
    else:
        assert (stream, end, raw[0]) == (sid, 'fin', 1)
        pos = read(raw, 1)[1]
    assert Decoder().decode(src, raw[pos:]) == [(b':status', b'501'), (b'content-length', b'0')]
    if ending != 'head':
        down, up = p.receive('down', frame(0, b'pending'))
        assert not up and not p.down.active[sid].body
        assert wire(down) == (h2(8, 0, 0, word(7)) + h2(8, 1, 0, word(7)) if src == 2 else b'')
    sibling = [(b':method', b'GET'), (b':scheme', b'https'), (b':authority', b'example.org'),
               (b':path', b'/sibling')]
    down, up = p.receive('down', frame(1, pack(src, sibling), True, 3 if src == 2 else 4))
    assert not down and b'/sibling' in wire(up) and b'pending' not in wire(up)
    if ending == 'reset':
        event = (None, h2(3, sid, 0, word(8)), 'open') if src == 2 else (sid, b'', 'reset')
        assert p.receive('down', event) == ([], [])
    if ending == 'end':
        event = frame(0, b'', True) if src == 2 else (sid, b'', 'fin')
        assert p.receive('down', event) == ([], [])
    if ending == 'trailers':
        event = frame(1, pack(src, [(b'x-test', b'x')]), True)
        if src == 2:
            assert p.receive('down', event) == ([(None, h2(3, sid, 0, word(1)), 'open')], [])
        else:
            try:
                p.receive('down', event)
            except ValueError as exc:
                assert 'stream 0 H3_MESSAGE_ERROR' in str(exc)
                return
            raise AssertionError('CONNECT trailers accepted')
    assert sid not in p.down.active and sid in p.down.closed
    assert sid not in p.down.windows and sid not in p.down.rx_windows


if __name__ == '__main__':
    for src in (2, 3):
        for dst in (1, 2, 3):
            for ending in ('head', 'end', 'reset', 'trailers'):
                check(src, dst, ending)
    print('CONNECT refusal passed for six multiplexed input pairs')
