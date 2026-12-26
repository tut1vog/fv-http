"""Fragmented input and independent output frame checks using proxy codecs."""
from proxy_check import setup, feed, wire
from proxy_message import Message, lines, values, CL, TE
from proxy_pack import Decoder
from proxy_trail import TrailProxy, TraceMessage, TRACE
from proxy_wire import read, h2, word


class Sender(TraceMessage):
    def prepare_fields(self, fs, dst, early):
        fs = super().prepare_fields(fs, dst, early)
        if not self.st:
            fs.append((b'te', b'trailers'))
            if dst == 1:
                fs.append((b'connection', b'TE'))
        return fs


def unpack(version, events, body, tail):
    buf = wire(events)
    if version == 1:
        raw, _, data = buf.partition(b'\r\n\r\n')
        head = lines(raw.split(b'\r\n')[1:])
        if tail:
            assert values(head, TE) == [b'chunked'] and not values(head, CL)
            chunk = b'%x\r\n' % len(body) + body + b'\r\n' if body else b''
            assert data == chunk + b'0\r\n' + b''.join(
                k+b': '+v+b'\r\n' for k, v in tail) + b'\r\n'
        else:
            assert data == body
    else:
        parts, decoder = [], Decoder()
        if version == 3:
            assert [e for _, _, e in events].count('fin') == 1 and events[-1][2] == 'fin'
        while buf:
            if version == 2:
                n, kind, flags = int.from_bytes(buf[:3], 'big'), buf[3], buf[4]
                pos = 9
                if kind == 8:
                    buf = buf[pos+n:]
                    continue
                assert bool(flags & 1) == (len(buf) == pos+n)
            else:
                kind, i = read(buf)
                n, pos = read(buf, i)
            payload, buf = buf[pos:pos+n], buf[pos+n:]
            assert kind in (0, 1)
            parts.append(decoder.decode(version, payload) if kind else payload)
        head = parts.pop(0)
        if tail:
            assert parts.pop() == tail
        assert b''.join(parts) == body
    assert values(head, b'trailer') == ([TRACE] if tail else [])
    return head


def check(d, u):
    p = TrailProxy(d, u)
    p.start()
    setup(p, 'down', d)
    setup(p, 'up', u)
    steps = [(TRACE, b'A, b'), (TRACE, b'A')]
    for i, (body, tail) in enumerate(((b'', steps), (b'123', []), (bytes(range(255))*16, steps))):
        for j in range(2):
            seq = 2*i+j
            if j:
                req = Message(b'GET', [], path=b'/next')
                unpack(u, feed(p, 'down', d, seq, req)[1], b'', [])
                res = Message(b'GET', [], 200)
                res.body.extend(b'/next')
                unpack(d, feed(p, 'up', u, seq, res)[0], b'/next', [])
                continue
            for side, src, dst, idx in [('down', d, u, 1), ('up', u, d, 0)]:
                msg = Sender(b'POST', [(TRACE, b'Initial')], 200 if idx == 0 else 0, b'/trace')
                # Construct deliberately non-canonical incoming lists.
                msg.trace = True
                msg.body.extend(body)
                expected = tail if idx else tail + [(TRACE, b'origin')]
                msg.outgoing_trailers = [(b'x-unknown', b'ignore'), (TRACE, b', ,')]
                if tail:
                    msg.outgoing_trailers.extend([
                        (b'TraCe-SteP' if src == 1 else TRACE, b',A,, b,'),
                        (TRACE, b'A')])
                if not idx:
                    msg.outgoing_trailers.append((TRACE, b'origin'))
                head = unpack(dst, feed(p, side, src, seq, msg)[idx], body, expected)
                assert values(head, TRACE) == [b'Initial']
                if idx:
                    assert not values(head, b'te')
                    assert not values(head, b'connection')
    assert not p.routes


if __name__ == '__main__':
    for d in (1, 2, 3):
        for u in (1, 2, 3):
            check(d, u)
    p = TrailProxy(1, 1)
    raw = (b'POST /trace HTTP/1.1\r\nHost: example.org\r\nConnection: TRACE-step\r\n'
           b'Transfer-Encoding: chunked\r\nTrace-Step: Header\r\n\r\n0\r\nTrace-Step: End\r\n\r\n')
    assert TRACE not in wire(p.receive('down', (None, raw, 'open'))[1]).lower()
    p = TrailProxy(1, 1)
    raw = raw.replace(b'Connection: TRACE-step\r\n', b'').replace(b'Header', b'A,, b')
    forwarded = wire(p.receive('down', (None, raw, 'open'))[1])
    assert b'trace-step: A, b\r\n' in forwarded
    assert forwarded.endswith(b'0\r\ntrace-step: End\r\n\r\n')
    p = TrailProxy(1, 2)
    setup(p, 'up', 2)
    p.up.initial = 1
    msg = Sender(b'POST', [], path=b'/trace')
    msg.trace = True
    msg.body.extend(b'xy')
    msg.outgoing_trailers = [(TRACE, b'Delayed')]
    events = feed(p, 'down', 1, 0, msg)[1]
    assert b'Delayed' not in wire(events)
    events += p.receive('up', (None, h2(8, 1, 0, word(1)), 'open'))[1]
    unpack(2, events, b'xy', msg.outgoing_trailers)
    print('9 pairs, persistent GET, nomination and blocked DATA passed')
