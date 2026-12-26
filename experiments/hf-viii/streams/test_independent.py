"""Black-box, in-memory RFC checks. Run python3 -B -m unittest test_independent."""
import unittest

if __package__:
    from .client import Client
    from .proxy import Proxy
    from .server import Server
else:
    from client import Client
    from proxy import Proxy
    from server import Server


def tcp(data, end='open'):
    return None, data, end


def wire(events):
    return b''.join(data for _, data, _ in events)


def pieces(event, step=1):
    sid, data, end = event
    for i in range(0, len(data), step):
        yield sid, data[i:i+step], 'open'
    if end != 'open':
        yield sid, b'', end


GET = b'GET / HTTP/1.1\r\nHost: example.org\r\n\r\n'
OPTIONS = b'OPTIONS https://example.org HTTP/1.1\r\nHost: example.org\r\nMax-Forwards: %d\r\n\r\n'
CHUNKS = b'Transfer-Encoding: , chunked\r\n\r\n3;ext="a;b"\r\na\x00b\r\n0\r\nX-End: yes\r\n\r\n'
POST = b'POST / HTTP/1.1\r\nHost: example.org\r\n' + CHUNKS
OK = b'HTTP/1.1 200 OK\r\n' + CHUNKS


class Http1(unittest.TestCase):
    def test_te_option(self):
        # RFC 9112 §7.4. A client may decline to offer TE.
        c = Client(1)
        c.start()
        try:
            request = wire(c.request(b'GET', b'/', [(b'TE', b'trailers')], b''))
        except ValueError:
            return
        lines = request.lower().split(b'\r\n')
        if any(line.startswith(b'te:') for line in lines):
            self.assertIn(b'te', [v.strip() for line in lines if line.startswith(b'connection:')
                                  for v in line.split(b':', 1)[1].split(b',')])

    def test_options_target(self):
        p = Proxy(1, 1)
        p.start()
        _, sent = p.receive('down', tcp(OPTIONS % 2))
        raw = wire(sent).lower()
        self.assertTrue(raw.startswith(b'options * http/1.1\r\n'), raw)
        self.assertIn(b'max-forwards: 1\r\n', raw)

    def test_options_local(self):
        p = Proxy(1, 1)
        p.start()
        local, sent = p.receive('down', tcp(OPTIONS % 0))
        self.assertFalse(sent)
        self.assertRegex(wire(local), rb'^HTTP/1\.1 [2-5][0-9]{2} ')

    def test_chunked_client(self):
        c = Client(1)
        c.start()
        c.request(b'GET', b'/', [], b'')
        replies = [r for ev in pieces(tcp(OK)) for r in c.receive(ev)[1]]
        self.assertEqual([(r[1], r[3]) for r in replies], [(200, b'a\x00b')])

    def test_chunked_gateway(self):
        for side in ('down', 'up'):
            with self.subTest(side=side):
                p = Proxy(1, 1)
                p.start()
                if side == 'up':
                    p.receive('down', tcp(GET))
                events = p.receive(side, tcp(POST if side == 'down' else OK))
                self.assertTrue(wire(events[side == 'down']).endswith(b'a\x00b'))

    def test_chunked_server(self):
        s = Server(1)
        s.start()
        out = [item for ev in pieces(tcp(POST + GET)) for item in s.receive(ev)]
        self.assertEqual(wire(out).count(b'HTTP/1.1 200 '), 2)
        self.assertIn(b'\r\n\r\na\x00bHTTP/1.1', wire(out))
        self.assertTrue(wire(out).endswith(b'\r\n\r\n/'))

    def test_expect_and_close(self):
        s = Server(1)
        s.start()
        head = (b'POST / HTTP/1.1\r\nHost: example.org\r\nExpect: 100-continue\r\n'
                b'Content-Length: 3\r\nConnection: close\r\n\r\n')
        self.assertTrue(wire(s.receive(tcp(head))).startswith(b'HTTP/1.1 100 '))
        self.assertFalse(s.receive(tcp(b'ab')))
        end = s.receive(tcp(b'c'))
        self.assertTrue(wire(end).endswith(b'\r\n\r\nabc'))
        self.assertEqual(end[-1][2], 'fin')

    def test_absolute_and_head(self):
        s = Server(1)
        s.start()
        target = b'/a%20b?x=1?'
        raw = GET.replace(b' / ', b' https://example.org' + target + b' ')
        replies = wire(s.receive(tcp(raw.replace(b'GET', b'HEAD') + raw)))
        head, second = replies.split(b'\r\n\r\n', 1)
        self.assertIn(b'content-length: %d' % len(target), head.lower())
        self.assertTrue(second.startswith(b'HTTP/1.1 200 '))
        self.assertTrue(second.endswith(b'\r\n\r\n' + target))

    def test_missing_host(self):
        s = Server(1)
        s.start()
        self.assertTrue(wire(s.receive(tcp(b'GET / HTTP/1.1\r\n\r\n'))).startswith(b'HTTP/1.1 400 '))

    def test_close_delimiting(self):
        for end in ('reset', 'fin'):
            c = Client(1)
            c.start()
            c.request(b'GET', b'/', [], b'')
            self.assertFalse(c.receive(tcp(b'HTTP/1.1 200 OK\r\n\r\nabc'))[1])
            replies = c.receive(tcp(b'', end))[1]
            self.assertEqual([r[3] for r in replies], [b'abc'] if end == 'fin' else [])


MAGIC = b'PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n'
HP_GET = bytes.fromhex('82 87 84 41 0b') + b'example.org'
QP_GET = bytes.fromhex('00 00 d1 d7 c1 50 0b') + b'example.org'


def h2(kind, flags=0, sid=0, payload=b''):
    return (len(payload).to_bytes(3, 'big') + bytes([kind, flags]) +
            sid.to_bytes(4, 'big') + payload)


def frames(raw):
    while raw:
        n = int.from_bytes(raw[:3], 'big')
        if len(raw) < n+9:
            raise AssertionError('incomplete H2 frame')
        yield raw[3], raw[4], int.from_bytes(raw[5:9], 'big'), raw[9:9+n]
        raw = raw[9+n:]


def h3(kind, data):
    assert kind < 64 and len(data) < 64
    return bytes([kind, len(data)]) + data


def peers(version):
    c, s = Client(version), Server(version)
    p = Proxy(version, version)
    c.start()
    s.start()
    p.start()
    return {'client': lambda e: c.receive(e)[0], 'server': s.receive,
            'down': lambda e: p.receive('down', e)[0],
            'up': lambda e: p.receive('up', e)[1]}


class Http2(unittest.TestCase):
    def test_control(self):
        payload = b'12345678'
        for role, receive in peers(2).items():
            with self.subTest(role=role):
                pre = MAGIC if role in ('server', 'down') else b''
                batch = pre + h2(4) + h2(199) + h2(6, 0, 0, payload)
                raw = wire([o for e in pieces(tcp(batch)) for o in receive(e)])
                self.assertEqual(raw, h2(4, 1) + h2(6, 1, 0, payload))

    def test_table_reduction(self):
        setting = h2(4, payload=bytes.fromhex('0001 00000000'))
        request = h2(1, 5, 1, HP_GET)
        for role in ('server', 'down', 'client', 'up'):
            with self.subTest(role=role):
                if role == 'server':
                    s = Server(2)
                    s.start()
                    raw = wire(s.receive(tcp(MAGIC + setting + request)))
                elif role == 'client':
                    c = Client(2)
                    c.start()
                    raw = wire(c.receive(tcp(setting))[0]) + wire(c.request(b'GET', b'/', [], b''))
                else:
                    p = Proxy(2, 1) if role == 'down' else Proxy(1, 2)
                    p.start()
                    if role == 'down':
                        raw = wire(p.receive('down', tcp(MAGIC + setting + request))[0])
                        raw += wire(p.receive('up', tcp(b'HTTP/1.1 204 OK\r\n\r\n'))[0])
                    else:
                        raw = wire(p.receive('up', tcp(setting))[1])
                        raw += wire(p.receive('down', tcp(GET))[1])
                parsed = list(frames(raw))
                self.assertEqual(parsed[0], (4, 1, 0, b''))
                self.assertEqual(next(f[3][:1] for f in parsed if f[0] == 1), b'\x20')

    def test_huffman_and_dynamic(self):
        # RFC 7541 Appendix C.6.1 and C.6.2. Set the example's 256-byte capacity.
        a = bytes.fromhex('3f e1 01 4882 6402 5885 aec3 771a 4b61 96d0 7abe '
                          '9410 54d4 44a8 2005 9504 0b81 66e0 82a6 '
                          '2d1b ff6e 919d 29ad 1718 63c7 8f0b 97c8 e9ae 82ae 43d3')
        b = bytes.fromhex('4883 640e ffc1 c0bf')
        data = h2(4) + h2(1, 1, 3, a[:8]) + h2(9, 4, 3, a[8:]) + h2(1, 5, 1, b)
        c = Client(2)
        c.start()
        p = Proxy(1, 2)
        p.start()
        for _ in range(2):
            c.request(b'GET', b'/', [], b'')
            p.receive('down', tcp(GET))
        results = [r for e in pieces(tcp(data)) for r in c.receive(e)[1]]
        self.assertEqual([(r[0], r[1]) for r in results], [(1, 302), (0, 307)])
        self.assertEqual(dict(results[1][2])[b'location'], b'https://www.example.com')
        ordered = wire(p.receive('up', tcp(data))[0])
        self.assertLess(ordered.index(b'307 '), ordered.index(b'302 '))
        self.assertEqual(ordered.count(b'https://www.example.com'), 2)

    def test_request_dynamic_and_padding(self):
        req = (MAGIC + h2(4) + h2(1, 8, 1, b'\x01' + HP_GET[:4] + b'\0') +
               h2(9, 4, 1, HP_GET[4:]) + h2(0, 9, 1, b'\x02\0\0') +
               h2(1, 5, 3, bytes.fromhex('828784be')))
        s = Server(2)
        s.start()
        response = list(frames(wire(s.receive(tcp(req)))))
        self.assertIn((8, 0, 0, b'\0\0\0\3'), response)
        self.assertEqual([f[3] for f in response if f[0] == 0], [b'/', b'/'])
        p = Proxy(2, 1)
        p.start()
        self.assertEqual(wire(p.receive('down', tcp(req))[1]).count(b'GET / HTTP/1.1'), 2)

    def test_continuation_required(self):
        for role, receive in peers(2).items():
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, 'PROTOCOL_ERROR'):
                pre = MAGIC if role in ('server', 'down') else b''
                receive(tcp(pre + h2(4) + h2(1, 0, 1) + h2(199)))


class Http3(unittest.TestCase):
    def test_control(self):
        for role, receive in peers(3).items():
            with self.subTest(role=role):
                sid = 2 if role in ('server', 'down') else 3
                for e in pieces((sid, b'\0' + h3(4, b'!\0') + h3(33, b'x'), 'open')):
                    receive(e)
                receive((sid+4, b'\x02\x20', 'open'))
                receive((sid+8, b'!unknown', 'fin'))
                with self.assertRaisesRegex(ValueError, 'H3_CLOSED_CRITICAL_STREAM'):
                    receive((sid, b'', 'fin'))

    def test_settings_defined_in_h2(self):
        # RFC 9114 §§7.2.4, 7.2.4.1 and RFC 9113 §6.5.2.
        # Exercise the DefinedInH2 reading separately from RegistryRow.
        for identifier in (0, 2, 3, 4, 5):
            for role, receive in peers(3).items():
                sid = 2 if role in ('server', 'down') else 3
                data = b'\0' + h3(4, bytes([identifier, 1]))
                with self.subTest(role=role, identifier=identifier):
                    if identifier:
                        with self.assertRaisesRegex(ValueError, 'H3_SETTINGS_ERROR'):
                            receive((sid, data, 'open'))
                    else:
                        for event in pieces((sid, data, 'open')):
                            self.assertFalse(receive(event))
                        with self.assertRaisesRegex(ValueError, 'H3_FRAME_UNEXPECTED'):
                            receive((sid, h3(4, b''), 'open'))

    def test_invalid_control(self):
        for data, code in [(h3(7, b'\0'), 'H3_MISSING_SETTINGS'),
                           (h3(4, b'\x02\0'), 'H3_SETTINGS_ERROR'),
                           (h3(4, b'')*2, 'H3_FRAME_UNEXPECTED')]:
            for role, receive in peers(3).items():
                with self.subTest(role=role, code=code), self.assertRaisesRegex(ValueError, code):
                    receive((2 if role in ('server', 'down') else 3, b'\0'+data, 'open'))

    def test_static_request(self):
        req = h3(1, QP_GET) + h3(33, b'') + h3(1, b'\0\0\x21x\x01y')
        s = Server(3)
        s.start()
        p = Proxy(3, 1)
        p.start()
        for e in pieces((4, req, 'open')):
            self.assertFalse(s.receive(e))
            self.assertFalse(p.receive('down', e)[1])
        fin = (4, b'', 'fin')
        self.assertTrue(wire(s.receive(fin)).endswith(h3(0, b'/')))
        self.assertIn(b'GET / HTTP/1.1', wire(p.receive('down', fin)[1]))

    def test_static_response(self):
        # QPACK :status 200 at 25, literal x with Huffman value from RFC 7541 C.4.1.
        section = bytes.fromhex('0000 d9 21 78 8c f1e3 c2e5 f23a 6ba0 ab90 f4ff')
        msg = h3(1, section) + h3(0, b'abc') + h3(1, b'\0\0')
        c = Client(3)
        c.start()
        c.request(b'GET', b'/', [], b'')
        p = Proxy(1, 3)
        p.start()
        p.receive('down', tcp(GET))
        replies = [r for e in pieces((0, msg, 'fin')) for r in c.receive(e)[1]]
        self.assertEqual(replies, [(0, 200, [(b'x', b'www.example.com')], b'abc')])
        raw = wire(p.receive('up', (0, msg, 'fin'))[0])
        self.assertIn(b'x: www.example.com', raw)
        self.assertTrue(raw.endswith(b'abc'))


def exchange(down, up, body, step):
    from collections import deque
    c, p, s = Client(down), Proxy(down, up), Server(up)
    q = deque()
    replies = []

    def send(to, batch):
        for event in batch:
            q.extend((to, piece) for piece in pieces(event, step))

    send('down', c.start())
    a, b = p.start()
    send('client', a)
    send('server', b)
    send('up', s.start())
    send('down', c.request(b'GET', b'/a%20b?q=?', [], b''))
    send('down', c.request(b'HEAD', b'/abc', [], b''))
    send('down', c.request(b'POST', b'/echo', [(b'Expect', b'100-continue')], body))
    while q:
        side, event = q.popleft()
        if side == 'client':
            out, completed = c.receive(event)
            replies.extend(completed)
            send('down', out)
        elif side == 'server':
            send('up', s.receive(event))
        else:
            a, b = p.receive(side, event)
            send('client', a)
            send('server', b)
    return replies


class Interop(unittest.TestCase):
    def test_all_pairs(self):
        for down in (1, 2, 3):
            for up in (1, 2, 3):
                for step, body in [(1, b'a\x00\xff'), (4093, bytes(range(256))*270)]:
                    with self.subTest(down=down, up=up, step=step):
                        replies = exchange(down, up, body, step)
                        final = sorted((i, code, value) for i, code, _, value in replies if code >= 200)
                        self.assertEqual(final, [(0, 200, b'/a%20b?q=?'), (1, 200, b''), (2, 200, body)])
                        for i, code, fields, _ in replies:
                            headers = {k.lower(): v for k, v in fields}
                            self.assertIn(b'edge', headers[b'via'])
                            if code == 200:
                                self.assertEqual(headers[b'content-type'], b'application/octet-stream')
                            else:
                                self.assertEqual((i, code), (2, 100))
                        if down == 1:
                            self.assertEqual([r[0] for r in replies], sorted(r[0] for r in replies))

    def test_interim_and_reset(self):
        for down in (1, 2, 3):
            for up in (2, 3):
                with self.subTest(down=down, up=up):
                    p, c = Proxy(down, up), Client(down)
                    a, _ = p.start()
                    for event in c.start():
                        p.receive('down', event)
                    for event in a:
                        c.receive(event)
                    for _ in range(2):
                        for event in c.request(b'GET', b'/', [], b''):
                            p.receive('down', event)
                    if up == 2:
                        events = [tcp(h2(4) + h2(1, 4, 3, b'\x08\x03103') +
                                      h2(1, 5, 3, b'\x88') + h2(3, 0, 1, b'\0\0\0\x08'))]
                    else:
                        events = [(4, h3(1, b'\0\0\xd8') + h3(1, b'\0\0\xd9'), 'fin'),
                                  (0, b'', 'reset')]
                    replies = [r[:2] for e in events for out in p.receive('up', e)[0]
                               for r in c.receive(out)[1]]
                    expected = [(0, 502), (1, 103), (1, 200)]
                    self.assertEqual(replies if down == 1 else sorted(replies, key=lambda r: r[0]), expected)


class Boundaries(unittest.TestCase):
    def test_separate_fin_after_close(self):
        req = GET[:-2] + b'Connection: close\r\n\r\n'
        resp = b'HTTP/1.1 200 OK\r\nConnection: close\r\nContent-Length: 1\r\n\r\nx'
        for role in ('server', 'down', 'up'):
            with self.subTest(role=role):
                outputs = []
                for separate in (False, True):
                    if role == 'server':
                        s = Server(1)
                        s.start()
                        receive = s.receive
                    else:
                        p = Proxy(1, 1)
                        p.start()
                        if role == 'up':
                            p.receive('down', tcp(GET))
                        receive = lambda event: p.receive(role, event)[role == 'down']
                    first = receive(tcp(resp if role == 'up' else req, 'open' if separate else 'fin'))
                    if separate:
                        first += receive(tcp(b'', 'fin'))
                    outputs.append(wire(first))
                self.assertTrue(outputs[0])
                self.assertEqual(*outputs)

    def test_goaway(self):
        for version in (2, 3):
            c = Client(version)
            c.start()
            c.request(b'GET', b'/', [], b'')
            if version == 2:
                event = tcp(h2(4) + h2(7, payload=bytes.fromhex('00000001 00000000')))
                finish = tcp(h2(1, 5, 1, b'\x88'))
            else:
                event = (3, b'\0' + h3(4, b'') + h3(7, b'\4'), 'open')
                finish = (0, h3(1, b'\0\0\xd9'), 'fin')
            c.receive(event)
            self.assertEqual(c.receive(finish)[1][0][:2], (0, 200))
            with self.assertRaises(ValueError):
                c.request(b'GET', b'/', [], b'')

    def test_incomplete_message(self):
        for version in (2, 3):
            c = Client(version)
            c.start()
            c.request(b'GET', b'/', [], b'')
            if version == 2:
                event = tcp(h2(4) + h2(1, 5, 1, bytes.fromhex('88 0f 0d 01 32')))
                control, replies = c.receive(event)
                self.assertEqual(replies, [])
                self.assertEqual(list(frames(wire(control))),
                                 [(4, 1, 0, b''), (3, 0, 1, (1).to_bytes(4, 'big'))])
                continue
            else:
                event = (0, h3(1, bytes.fromhex('0000 d9 54 01 32')), 'fin')
                error = 'H3_MESSAGE_ERROR'
            with self.subTest(version=version), self.assertRaisesRegex(ValueError, error):
                c.receive(event)

    def test_qpack_zero_capacity(self):
        for role, receive in peers(3).items():
            with self.subTest(role=role), self.assertRaisesRegex(ValueError, 'QPACK_ENCODER_STREAM_ERROR'):
                receive((2 if role in ('server', 'down') else 3, b'\x02\x21', 'open'))

    def test_zero_window(self):
        setting = h2(4, payload=bytes.fromhex('0004 00000000'))
        grant = tcp(h2(8, 0, 1, bytes.fromhex('00000001')))
        for role in ('client', 'server', 'down', 'up'):
            with self.subTest(role=role):
                if role == 'client':
                    c = Client(2)
                    c.start()
                    c.receive(tcp(setting))
                    first = c.request(b'POST', b'/', [], b'x')
                    last = c.receive(grant)[0]
                elif role == 'server':
                    s = Server(2)
                    s.start()
                    first = s.receive(tcp(MAGIC + setting + h2(1, 5, 1, HP_GET)))
                    last = s.receive(grant)
                elif role == 'down':
                    p = Proxy(2, 1)
                    p.start()
                    p.receive('down', tcp(MAGIC + setting + h2(1, 5, 1, HP_GET)))
                    first = p.receive('up', tcp(b'HTTP/1.1 200 OK\r\nContent-Length: 1\r\n\r\nx'))[0]
                    last = p.receive('down', grant)[0]
                else:
                    p = Proxy(1, 2)
                    p.start()
                    p.receive('up', tcp(setting))
                    first = p.receive('down', tcp(b'POST / HTTP/1.1\r\nHost: example.org\r\nContent-Length: 1\r\n\r\nx'))[1]
                    last = p.receive('up', grant)[1]
                self.assertFalse(any(f[0] == 0 for f in frames(wire(first))))
                self.assertIn((0, 1, 1, b'/' if role == 'server' else b'x'), list(frames(wire(last))))

    def test_compression_errors(self):
        for v in (2, 3):
            for role in ('client', 'server', 'down', 'up'):
                c, s, p = Client(v), Server(v), Proxy(v, v)
                c.start()
                s.start()
                p.start()
                if role == 'client':
                    c.request(b'GET', b'/', [], b'')
                if role == 'up':
                    p = Proxy(1, v)
                    p.start()
                    p.receive('down', tcp(GET))
                if v == 2:
                    pre = MAGIC if role in ('server', 'down') else b''
                    event = tcp(pre + h2(4) + h2(1, 5, 1, b'\x80'))
                    code = 'COMPRESSION_ERROR'
                else:
                    event = (0, h3(1, b'\x01\0'), 'fin')
                    code = 'QPACK_DECOMPRESSION_FAILED'
                with self.subTest(v=v, role=role), self.assertRaisesRegex(ValueError, code):
                    if role in ('client', 'server'):
                        (c if role == 'client' else s).receive(event)
                    else:
                        p.receive(role, event)
