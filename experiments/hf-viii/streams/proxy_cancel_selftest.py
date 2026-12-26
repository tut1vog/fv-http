"""Synthetic peers for the cancellation gateway. Run with python3 -B."""
if __package__:
    from .proxy_cancel import CancelProxy
    from .proxy_wire import h3, pack
else:
    from proxy_cancel import CancelProxy
    from proxy_wire import h3, pack


def head(fields):
    return h3(1, pack(3, fields))


request = head([(b':method', b'POST'), (b':scheme', b'https'),
                (b':authority', b'example.org'), (b':path', b'/x'),
                (b'expect', b'100-continue'), (b'content-length', b'3')])
body = h3(0, b'abc')
response = head([(b':status', b'200')]) + body
empty = ([], [])


def signal(sid, kind, code=268):
    return sid, b'', (kind, code)


def setup():
    p = CancelProxy(3, 3)
    down, up = p.start()
    assert p.receive('down', up[0]) == empty
    assert p.receive('up', down[0]) == empty
    return p


def forward(p, sid, uid):
    assert p.receive('down', (sid, request, 'open')) == empty
    down, up = p.receive('down', (sid, body, 'fin'))
    assert not down and len(up) == 1
    s, raw, end = up[0]
    assert s == uid and raw.endswith(body) and end == 'fin'


def complete(p, sid, uid):
    down, up = p.receive('up', (uid, response, 'fin'))
    assert not up and len(down) == 1
    s, raw, end = down[0]
    assert s == sid and raw.endswith(body) and end == 'fin'
    for kind in ('reset', 'stop'):
        assert p.receive('down', signal(sid, kind)) == empty
        assert p.receive('up', signal(uid, kind)) == empty


def test():
    # Adapter owns the RESET for a writable response, including before
    # initial request bytes and after an interim response.
    for code in (256, 267, 268, 900):
        p = setup()
        stop = signal(8, 'stop', code)
        assert p.receive('down', stop) == (
            [signal(8, 'reset', 267), signal(8, 'stop', 267)], [])
        assert p.receive('down', stop) == empty
        forward(p, 12, 0)
        interim = head([(b':status', b'103')])
        assert p.receive('up', (0, interim, 'open'))[0][0][2] == 'open'
        stop = signal(12, 'stop', code)
        assert p.receive('down', stop) == (
            [signal(12, 'reset', 268)], [signal(0, 'stop', 268)])
        assert p.receive('down', stop) == empty
        assert p.receive('up', signal(0, 'stop', code)) == empty

    for first, second in [('stop', 'reset'), ('reset', 'stop')]:
        for partial in (request[:1], request, request + body):
            p = setup()
            assert p.receive('down', (8, partial, 'open')) == empty
            expected = [signal(8, 'reset', 267)]
            if first == 'stop':
                expected.append(signal(8, 'stop', 267))
            assert p.receive('down', signal(8, first)) == (expected, [])
            assert p.receive('down', signal(8, second)) == empty
            assert p.receive('down', (8, body, 'fin')) == empty
            forward(p, 0, 0)
            complete(p, 0, 0)

        p = setup()
        forward(p, 4, 0)
        forward(p, 0, 4)
        assert p.receive('up', (0, response[:-1], 'open')) == empty
        assert p.receive('down', signal(4, first, 267)) == (
            [signal(4, 'reset')], [signal(0, 'stop')])
        assert p.receive('down', signal(4, second)) == empty
        assert not p.origin_rejections
        assert p.receive('up', (0, response[-1:], 'fin')) == empty
        complete(p, 0, 4)

        for code in (267, 268):
            p = setup()
            forward(p, 8, 0)
            forward(p, 0, 4)
            interim = head([(b':status', b'103')])
            assert p.receive('up', (0, interim, 'open'))[0][0][2] == 'open'
            assert p.receive('up', (0, response[:-1], 'open')) == empty
            down, up = p.receive('up', signal(0, first, code))
            assert up == ([signal(0, 'stop')] if first == 'stop' else [])
            assert len(down) == 1 and down[0][0] == 8 and down[0][2] == 'fin'
            assert b'502' in down[0][1] and not down[0][1].endswith(body)
            for kind in (first, second):
                assert p.receive('up', signal(0, kind, code)) == empty
            assert p.receive('up', (0, response[-1:], 'fin')) == empty
            complete(p, 0, 4)
            assert p.origin_rejections == ({0} if code == 267 else set())

        for a, b in ((267, 268), (268, 267), (267, 900), (268, 900)):
            p = setup()
            forward(p, 8, 0)
            forward(p, 0, 4)
            down, _ = p.receive('up', signal(0, first, a))
            assert len(down) == 1 and b'502' in down[0][1]
            assert p.origin_rejections == ({0} if a == 267 else set())
            for _ in range(2):
                assert p.receive('up', signal(0, second, b)) == empty
            assert p.origin_rejections == ({0} if 267 in (a, b) else set())
            complete(p, 0, 4)
            assert p.receive('up', signal(4, first, 267)) == empty
            assert 4 in p.origin_rejections and 0 in p.answered

    for code in (256, 900):
        p = setup()
        forward(p, 8, 0)
        assert p.receive('up', signal(0, 'stop', code)) == empty
        complete(p, 8, 0)


if __name__ == '__main__':
    test()
    print('proxy cancellation checks passed')
