"""CONNECT denial when the peer keeps its sending direction open."""
from server import MAGIC, Server, frame, h3frame
from server_codec import encode


def opening(v, extra):
    s = Server(v)
    s.start()
    fields = [(b':method', b'CONNECT'), (b':authority', b'example.org:443')] + extra
    block = encode(fields, v == 3)
    if v == 2:
        s.receive((None, MAGIC + frame(4), 'open'))
        assert not s.receive((None, frame(1, 0, 1, block[:-1]), 'open'))
        out = s.receive((None, frame(9, 4, 1, block[-1:]), 'open'))
    else:
        s.receive((2, b'\0\4\0', 'open'))
        wire = h3frame(1, block)
        assert not s.receive((0, wire[:-1], 'open'))
        out = s.receive((0, wire[-1:], 'open'))
    assert len(out) == 1 and b':status\x03501' in out[0][1], out
    if v == 2:
        assert out[0][1][3:9] == b'\1\5\0\0\0\1'
    else:
        assert out[0][0] == 0 and out[0][2] == 'fin'
    return s


def check(v):
    sid = 1 if v == 2 else 0
    for ending in ('fin', 'reset', 'trailer'):
        extra = [] if ending == 'fin' else [(b'content-length', b'17'), (b'expect', b'100-continue')]
        s = opening(v, extra)
        if v == 2:
            credits = s.receive((None, frame(0, 0, sid, b'abc'), 'open'))
            assert [d for _, d, _ in credits] == [frame(8, 0, i, b'\0\0\0\3') for i in (0, sid)]
        else:
            assert not s.receive((sid, h3frame(0, b'abc'), 'open'))
        assert not s.requests[sid]['body']
        if ending == 'trailer':
            block = encode([(b'x-end', b'true')], v == 3)
            if v == 2:
                out = s.receive((None, frame(1, 5, sid, block), 'open'))
                assert out == [(None, frame(3, 0, sid, b'\0\0\0\1'), 'open')]
            else:
                try:
                    s.receive((sid, h3frame(1, block), 'fin'))
                except ValueError as error:
                    assert str(error) == 'stream H3_MESSAGE_ERROR stream=0'
                else:
                    raise AssertionError('accepted CONNECT trailers')
        elif v == 2:
            end = frame(0, 1, sid) if ending == 'fin' else frame(3, 0, sid, b'\0\0\0\x08')
            assert not s.receive((None, end, 'open'))
        else:
            assert not s.receive((sid, b'', ending))
        assert sid not in s.requests
        if v == 2:
            assert sid not in s.windows and sid not in s.incoming
        get = encode([(b':method', b'GET'), (b':scheme', b'https'),
                      (b':authority', b'example.org'), (b':path', b'/next')], v == 3)
        event = (None, frame(1, 5, 3, get), 'open') if v == 2 else (4, h3frame(1, get), 'fin')
        assert s.receive(event)[-1][1].endswith(b'/next')


if __name__ == '__main__':
    check(2)
    check(3)
