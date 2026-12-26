"""Independent request fixtures. RFC 9112 §3.2, 9113 §8.3.1, 9114 §4.3.1."""
import unittest
from test_independent import Server, Proxy, MAGIC, h2, h3, tcp, wire, frames
from test_channels import Transport


def inbound(v, authority, host):
    # Static indexes for GET, HTTPS and root. Literal values, no dynamic table.
    block = b'\x82\x87\x84' if v == 2 else b'\0\0\xd1\xd7\xc1'
    if authority is not None:
        block += (b'\x01' if v == 2 else b'\x50') + bytes([len(authority)]) + authority
    if host is not None:
        block += (b'\0\x04' if v == 2 else b'\x24') + b'host' + bytes([len(host)]) + host
    if v == 2:
        return tcp(MAGIC + h2(4) + h2(1, 5, 1, block))
    return (0, h3(1, block), 'fin')


def forward(v, event):
    p = Proxy(v, 1)
    p.start()
    return wire(p.receive('down', event)[1])


def origin(v, event):
    s = Server(v)
    s.start()
    return wire(s.receive(event))


class AuthorityReview(unittest.TestCase):
    def test_paths(self):
        for d in (1, 2, 3):
            for u in (1, 2, 3):
                with self.subTest(down=d, up=u):
                    t = Transport(d, u, 1)
                    for path in (b'', b'?', b'?a=/', b'/x%23z?'):
                        t.ask(b'GET', path)
                        t.flush()
                    self.assertEqual(t.finals(), list(enumerated_replies()))

    def test_absolute(self):
        for host in (b'other.invalid', b'', b'[::1]:80'):
            with self.subTest(host=host):
                e = tcp(b'GET https://example.org? HTTP/1.1\r\nHost: ' + host + b'\r\n\r\n')
                raw = forward(1, e).lower()
                self.assertTrue(raw.startswith(b'get /? http/1.1\r\n'))
                self.assertEqual(raw.count(b'\r\nhost:'), 1)
                self.assertIn(b'\r\nhost: example.org\r\n', raw)
                self.assertTrue(origin(1, e).endswith(b'/?'))

    def refused_h1(self, event):
        p = Proxy(1, 1)
        p.start()
        try:
            down, up = p.receive('down', event)
        except ValueError as error:
            self.assertIn('connection 400', str(error))
        else:
            self.assertFalse(up)
            self.assertTrue(wire(down).startswith(b'HTTP/1.1 400 '))
            self.assertEqual(down[-1][2], 'fin')

    def test_absolute_bad_host(self):
        for fields in (b'', b'Host: bad@name\r\n', b'Host: a\r\nHost: b\r\n'):
            with self.subTest(fields=fields):
                e = tcp(b'GET https://example.org/ HTTP/1.1\r\n' + fields + b'\r\n')
                self.assertTrue(origin(1, e).startswith(b'HTTP/1.1 400 '))
                self.refused_h1(e)

    def test_gateway(self):
        def named(host):
            return tcp(b'GET / HTTP/1.1\r\nHost: ' + host + b'\r\nConnection: Host, X-Hop\r\nX-Hop: 1\r\n\r\n')
        a = forward(1, named(b'EXAMPLE.ORG:443'))
        b = forward(1, named(b'example.org'))
        self.assertEqual(a, b)
        self.assertIn(b'\r\nhost: example.org\r\n', a.lower())
        self.assertNotIn(b'x-hop', a.lower())
        self.refused_h1(named(b'other.invalid'))

    def test_multiplexed(self):
        for v in (2, 3):
            for auth, host in [(None, b'example.org'), (b'example.org', None),
                               (b'EXAMPLE.ORG:443', b'EXAMPLE.ORG:443')]:
                with self.subTest(v=v, auth=auth, host=host):
                    event = inbound(v, auth, host)
                    raw = forward(v, event)
                    self.assertIn(b'\r\nhost: ' + (auth or host) + b'\r\n', raw)
                    self.assertTrue(origin(v, event).endswith(b'/'))

    def test_two_comparisons(self):
        e = inbound(2, b'EXAMPLE.ORG:443', b'example.org')
        self.assertIn(b'\r\nhost: EXAMPLE.ORG:443\r\n', forward(2, e))
        self.assertTrue(origin(2, e).endswith(b'/'))
        e = inbound(3, b'EXAMPLE.ORG:443', b'example.org')
        with self.assertRaises(ValueError):
            forward(3, e)
        with self.assertRaisesRegex(ValueError, 'H3_MESSAGE_ERROR'):
            origin(3, e)

    def test_missing(self):
        for v in (2, 3):
            for auth, host in [(None, None), (b'', b'example.org'), (b'example.org', b''),
                               (b'example.org', b'user@example.org')]:
                with self.subTest(v=v, auth=auth, host=host):
                    e = inbound(v, auth, host)
                    if v == 2:
                        reset = (3, 0, 1, b'\0\0\0\1')
                        proxy = Proxy(2, 1)
                        proxy.start()
                        reply, upstream = proxy.receive('down', e)
                        self.assertEqual(upstream, [])
                        self.assertIn(reset, list(frames(wire(reply))))
                        self.assertIn(reset, list(frames(origin(v, e))))
                    else:
                        with self.assertRaises(ValueError):
                            forward(v, e)
                        with self.assertRaisesRegex(ValueError, 'H3_MESSAGE_ERROR'):
                            origin(v, e)


    def test_open_connect_denied(self):
        for v in (2, 3):
            for upstream in (None, 1, 2, 3):
                with self.subTest(version=v, upstream=upstream):
                    peer = Proxy(v, upstream) if upstream else Server(v)
                    peer.start()

                    def receive(event):
                        if upstream is None:
                            return peer.receive(event)
                        response, sent = peer.receive('down', event)
                        self.assertEqual(sent, [])
                        return response

                    endpoint = b'example.org:443'
                    if v == 2:
                        block = b'\x02\x07CONNECT\x01\x0f' + endpoint
                        receive(tcp(MAGIC + h2(4)))
                        self.assertFalse(receive(tcp(h2(1, 0, 1, block[:-1]))))
                        reply = receive(tcp(h2(9, 4, 1, block[-1:])))
                        self.assertEqual([f[:3] for f in frames(wire(reply))], [(1, 5, 1)])
                        end = tcp(h2(0, 1, 1))
                    else:
                        hdr = h3(1, b'\0\0\xcf\x50\x0f' + endpoint)
                        receive((2, b'\0' + h3(4, b''), 'open'))
                        self.assertFalse(receive((0, hdr[:-1], 'open')))
                        reply = receive((0, hdr[-1:], 'open'))
                        self.assertEqual([(i, e) for i, _, e in reply], [(0, 'fin')])
                        end = (0, b'', 'fin')
                    self.assertEqual(wire(reply).count(b':status\x03501'), 1)
                    self.assertFalse(receive(end))


def enumerated_replies():
    for i, path in enumerate((b'/', b'/?', b'/?a=/', b'/x%23z?')):
        yield i, 200, path
