"""Independent offline checks. Run python3 -B -m unittest -v test_review."""
import unittest

from client import Client
from proxy import Proxy
from server import Server


HOST = b'Example.test:80'
GET = b'GET http://Example.test:80/ HTTP/1.1\r\nHost: Example.test:80\r\n\r\n'
DATA = b'\x00\xff\r\n?'
CHUNKS = (b'2;key="a\\"b"\r\n\x00\xff\r\n3\r\n\r\n?\r\n'
          b'00;done\r\nX-Note: end\r\n\r\n')


def wire(events, kind):
    return b''.join(e[1] for e in events if e[0] == kind)


def deliver(feed, data, step):
    return [e for i in range(0, len(data), step) for e in feed(data[i:i+step])]


class Mandatory(unittest.TestCase):
    def test_http10_transfer_coding_ends_connection(self):
        # RFC 9112 §6.1 applies even when §6.3 implies no body.
        for method, code in [(b'HEAD', 200), (b'GET', 304), (b'GET', 204),
                             (b'GET', 103), (b'GET', 200)]:
            with self.subTest(method=method, code=code):
                c = Client()
                c.request(method, HOST, b'/')
                events = c.feed(b'HTTP/1.0 %d Test\r\nConnection: keep-alive\r\n'
                                b'Transfer-Encoding: chunked\r\n\r\n' % code)
                self.assertIn('error', [e[0] for e in events])
                self.assertIn(('close',), events)
                with self.assertRaises(ValueError):
                    c.request(b'GET', HOST, b'/')

    def test_proxy_http10_transfer_coding(self):
        # RFC 9112 §6.1. The local policy also generates a 502 for HEAD.
        p = Proxy()
        p.down(GET.replace(b'GET ', b'HEAD '))
        events = p.up(b'HTTP/1.0 200 OK\r\nConnection: keep-alive\r\n'
                      b'Transfer-Encoding: chunked\r\n\r\n')
        self.assertIn('error', [e[0] for e in events])
        self.assertIn(('close_up',), events)
        self.assertIn(('close_down',), events)
        head, sep, body = wire(events, 'down').partition(b'\r\n\r\n')
        self.assertTrue(head.startswith(b'HTTP/1.1 502 '))
        self.assertTrue(sep)
        self.assertEqual(body, b'')

    def test_426_requires_local_upgrade(self):
        # RFC 9110 §§7.6.1, 7.8, 15.5.22. No blind replay of upstream options.
        p = Proxy()
        p.down(GET)
        events = p.up(b'HTTP/1.1 426 Upgrade Required\r\nConnection: Upgrade\r\n'
                      b'Upgrade: HTTP/3.0\r\nContent-Length: 0\r\n\r\n')
        head = wire(events, 'down').partition(b'\r\n\r\n')[0].lower()
        self.assertTrue(head.startswith(b'http/1.1 '))
        if head.split()[1] == b'426':
            self.assertIn(b'\r\nupgrade: ', head)
            self.assertIn(b'upgrade', [x.strip() for line in head.split(b'\r\n')
                                       if line.startswith(b'connection:')
                                       for x in line.split(b':', 1)[1].split(b',')])
        else:
            self.assertTrue(head.startswith(b'http/1.1 5'), head)

    def test_intermediary(self):
        # RFC 9110 §§7.6.1, 7.6.3, 15.2 and RFC 9112 §3.2.2.
        p = Proxy()
        up = wire(p.down(GET[:-2] + b'Via: 1.1 previous\r\nConnection: X-Hop\r\n'
                         b'X-Hop: a\r\nX-End: one\r\n\r\n'), 'up').lower()
        self.assertTrue(up.startswith(b'get / http/1.1\r\n'))
        self.assertIn(b'host: example.test:80\r\n', up)
        self.assertIn(b'1.1 previous', up)
        self.assertGreater(up.count(b'1.1 '), 1)
        self.assertNotIn(b'x-hop', up)
        self.assertIn(b'x-end: one', up)
        down = wire(p.up(b'HTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 204 Done\r\n'
                         b'Connection: X-Hop\r\nX-Hop: b\r\n\r\n'), 'down').lower()
        self.assertLess(down.index(b' 103 '), down.index(b' 204 '))
        self.assertEqual(down.count(b'\r\nvia:'), 2)
        self.assertNotIn(b'x-hop', down)
        self.assertNotIn(b'content-length:', down)

    def test_host_required_and_colon(self):
        # RFC 9112 §§3.2, 5.1
        for fields in (b'', b'Host : a\r\n', b'Host: a\r\nHost: a\r\n'):
            req = GET.split(b'\r\n')[0] + b'\r\n' + fields + b'\r\n'
            for feed, kind in [(Server().feed, 'send'), (Proxy().down, 'down')]:
                events = feed(req)
                self.assertTrue(wire(events, kind).startswith(b'HTTP/1.1 400 '))
                self.assertFalse(any(e[0] in ('request', 'up') for e in events))

    def test_invalid_length(self):
        # RFC 9112 §6.3 item 5
        c, p = Client(), Proxy()
        c.request(b'GET', HOST, b'/')
        p.down(GET)
        data = b'HTTP/1.1 200 OK\r\nContent-Length: abc\r\n\r\n'
        events = c.feed(data)
        self.assertIn(('close',), events)
        self.assertFalse(any(e[0] == 'reply' for e in events))
        events = p.up(data)
        self.assertIn(('close_up',), events)
        self.assertTrue(wire(events, 'down').startswith(b'HTTP/1.1 502 '))

    def test_chunk_extensions_and_trailers(self):
        # RFC 9112 §§7.1–7.1.2
        fields = b'Transfer-Encoding: chunked\r\nTrailer: X-Note\r\n\r\n'
        req = b'POST / HTTP/1.1\r\nHost: a\r\n' + fields + CHUNKS
        res = b'HTTP/1.1 200 OK\r\n' + fields + CHUNKS
        for step in (1, 7, 1024):
            self.assertIn(('request', b'POST', b'a', b'/', DATA),
                          deliver(Server().feed, req, step))
            for proxied in (False, True):
                c = Client()
                c.request(b'GET', HOST, b'/', proxy=proxied)
                if proxied:
                    p = Proxy()
                    p.down(GET)
                    response = wire(deliver(p.up, res, step), 'down')
                else:
                    response = res
                self.assertEqual(deliver(c.feed, response, step), [('reply', 200, DATA)])

    def test_truncated_responses(self):
        # RFC 9112 §§6.3, 8
        for data, end in [(b'Content-Length: 2\r\n\r\na', 'fin'),
                          (b'Transfer-Encoding: chunked\r\n\r\n1\r\na\r\n', 'fin'),
                          (b'\r\na', 'lost')]:
            c = Client()
            c.request(b'GET', HOST, b'/')
            events = c.feed(b'HTTP/1.1 200 OK\r\n' + data, end)
            self.assertIn(('close',), events)
            self.assertNotIn('reply', [e[0] for e in events])


class Profile(unittest.TestCase):
    """Local interface and application choices, including in-memory scheduling."""
    def test_pipeline_expect(self):
        for proxied in (False, True):
            for step in (1, 11, 1024):
                for chunked in (False, True):
                    with self.subTest(proxy=proxied, step=step, chunked=chunked):
                        c, p, s = Client(), Proxy(), Server()

                        def exchange(data):
                            if proxied:
                                data = wire(deliver(p.down, data, step), 'up')
                            answer = wire(deliver(s.feed, data, step), 'send')
                            if proxied:
                                answer = wire(deliver(p.up, answer, step), 'down')
                            return deliver(c.feed, answer, step)

                        data = c.request(b'HEAD', HOST, b'/', proxy=proxied)
                        data += c.request(b'GET', HOST, b'?x=%20', proxy=proxied)
                        data += c.request(b'POST', HOST, b'/', DATA, expect=True,
                                          close=True, chunked=chunked, proxy=proxied)
                        events = exchange(data)
                        self.assertEqual(events[:3], [('reply', 200, b''),
                                                      ('reply', 200, HOST + b' /?x=%20'),
                                                      ('info', 100)])
                        self.assertEqual([e[0] for e in events[3:]], ['send'])
                        self.assertEqual(exchange(events[3][1]), [('reply', 200, DATA), ('close',)])
                        self.assertEqual(c.tick(), [])

    def test_early_final(self):
        c, p, s = Client(), Proxy(), Server()
        req = c.request(b'POST', HOST, b'/reject', DATA, expect=True, proxy=True)
        response = wire(s.feed(wire(p.down(req), 'up')), 'send')
        self.assertEqual(c.feed(wire(p.up(response), 'down')), [('reply', 403, b''), ('close',)])
        self.assertEqual(c.tick(), [])


class Compatibility(unittest.TestCase):
    def test_higher_minor(self):
        # RFC 9110 §6.2 SHOULD. Record a narrower version policy separately.
        req = GET.replace(b'HTTP/1.1', b'HTTP/1.2')
        self.assertTrue(wire(Server().feed(req), 'send').startswith(b'HTTP/1.1 200 '))
        events = Proxy().down(req)
        self.assertIn(b'Via: 1.2 ', wire(events, 'up'))
        self.assertTrue(wire(events, 'up').startswith(b'GET / HTTP/1.1\r\n'))


class Preconditions(unittest.TestCase):
    def test_current_representation(self):
        # RFC 9110 §13.1.2 MUST for a current representation.
        s = Server()
        self.assertTrue(wire(s.feed(GET), 'send').startswith(b'HTTP/1.1 200 '))
        req = GET[:-2] + b'If-None-Match: *\r\n\r\n'
        self.assertTrue(wire(s.feed(req), 'send').startswith(b'HTTP/1.1 304 '))

    def test_precedence_and_methods(self):
        # RFC 9110 §§13.1.1–2, 13.2.2. Current representation has no ETag.
        for method in (b'GET', b'HEAD', b'POST'):
            blocked = 412 if method == b'POST' else 304
            for fields, expected in [
                (b'If-None-Match: *\r\n', blocked),
                (b'If-None-Match: *\r\nIf-Match: "other"\r\n', 412),
                (b'If-Match: *\r\nIf-None-Match: *\r\n', blocked),
                (b'If-Match: *\r\nIf-None-Match: "other"\r\n', 200),
            ]:
                with self.subTest(method=method, fields=fields):
                    s = Server()
                    req = GET[:-2].replace(b'GET ', method + b' ') + fields
                    if method == b'POST':
                        req += b'Content-Length: 5\r\n\r\n' + DATA
                    else:
                        req += b'\r\n'
                    events = deliver(s.feed, req, 1)
                    head, sep, body = wire(events, 'send').partition(b'\r\n\r\n')
                    self.assertEqual(head.split()[1], str(expected).encode())
                    self.assertTrue(sep)
                    self.assertEqual(sum(e[0] == 'request' for e in events), int(expected == 200))
                    if method == b'HEAD' or expected == 304:
                        self.assertEqual(body, b'')
                    if expected == 304:
                        self.assertNotIn(b'content-length:', head.lower())
                    if method == b'POST' and expected == 200:
                        self.assertEqual(body, DATA)
                    self.assertTrue(wire(s.feed(GET), 'send').startswith(b'HTTP/1.1 200 '))

    def test_refusal_precedes_conditions(self):
        # RFC 9110 §13.2.1. Normal rejection of /reject takes precedence.
        req = GET[:-2].replace(b':80/ ', b':80/reject ') + b'If-None-Match: *\r\n\r\n'
        events = Server().feed(req)
        self.assertTrue(wire(events, 'send').startswith(b'HTTP/1.1 403 '))
        self.assertNotIn('request', [e[0] for e in events])


if __name__ == '__main__':
    unittest.main()
