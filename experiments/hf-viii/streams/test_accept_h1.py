"""RFC 9112 fixtures. Run in streams with PYTHONPATH=../cache python3 -B -m unittest test_accept_h1."""
from pathlib import Path
import sys
import unittest

sys.path.append(str(Path(__file__).resolve().parents[1] / "cache"))

from client_service import ServiceClient
from server_service import ServiceServer
from proxy_service import ServiceProxy


GET = b'GET /a HTTP/1.1\r\nHost: example.org\r\n\r\n'
OK = b'HTTP/1.1 200 OK\r\n'
ONE = b'Content-Length: 1\r\n\r\n'
CLOSE = OK + b'Connection: Close\r\n' + ONE
CHUNKS = (b'Transfer-Encoding: Chunked\r\n\r\n'
          b'03;unknown="a;b"\r\na\x00b\r\n00;end\r\nX-Note: later\r\n\r\n')


def tcp(data, end='open'):
    return None, data, end


def wire(events):
    return b''.join(data for _, data, _ in events)


def client(fields=()):
    c = ServiceClient(1)
    c.start()
    c.request(b'GET', b'/a', list(fields), b'')
    return c


def gateway():
    p = ServiceProxy(1, 1)
    p.start()
    return p


class HTTP11(unittest.TestCase):
    def test_request_wire(self):
        c = ServiceClient(1)
        c.start()
        raw = wire(c.request(b'POST', b'/a?b', [(b'TE', b'trailers')], b'x'))
        head, body = raw.lower().split(b'\r\n\r\n')
        lines = head.split(b'\r\n')
        self.assertEqual(lines[0], b'post /a?b http/1.1')
        self.assertEqual([s for s in lines if s.startswith(b'host:')], [b'host: example.org'])
        self.assertIn(b'connection: te', lines)
        self.assertIn(b'te: trailers', lines)
        self.assertIn(b'content-length: 1', lines)
        self.assertNotIn(b'transfer-encoding:', head)
        self.assertEqual(body, b'x')

    def test_absolute_form(self):
        req = b'GET https://example.org?a HTTP/1.1\r\nHost: elsewhere.example\r\n\r\n'
        s = ServiceServer(1)
        s.start()
        self.assertTrue(wire(s.receive(tcp(req))).endswith(b'\r\n\r\n/?a'))
        down, up = gateway().receive('down', tcp(req))
        self.assertFalse(down)
        self.assertTrue(wire(up).startswith(b'GET /?a HTTP/1.1\r\n'))
        self.assertIn(b'\r\nhost: example.org\r\n', wire(up).lower())
        self.assertNotIn(b'elsewhere.example', wire(up))

    def test_rejected_requests(self):
        for fields in (b'', b'Host: example.org\r\n' * 2, b'Host: example.org:bad\r\n',
                       b'Host : example.org\r\n', b'Host: example.org\r\nContent-Length: bad\r\n',
                       b'Host: example.org\r\nTransfer-Encoding: gzip\r\n'):
            with self.subTest(fields=fields):
                req = tcp(b'POST / HTTP/1.1\r\n' + fields + b'\r\n')
                s = ServiceServer(1)
                s.start()
                events = s.receive(req)
                self.assertTrue(wire(events).startswith(b'HTTP/1.1 400 '))
                self.assertEqual(events[-1][2], 'fin')
                down, up = gateway().receive('down', req)
                self.assertFalse(wire(up))
                self.assertTrue(wire(down).startswith(b'HTTP/1.1 400 '))
                self.assertEqual(down[-1][2], 'fin')

    def test_chunked_split(self):
        req = b'POST /a HTTP/1.1\r\nHost: example.org\r\n' + CHUNKS
        s = ServiceServer(1)
        s.start()
        c, p = client(), gateway()
        for i, byte in enumerate(req):
            event = tcp(bytes([byte]))
            down, up = p.receive('down', event)
            actual = s.receive(event)
            self.assertFalse(down)
            if i + 1 < len(req):
                self.assertFalse(actual or up)
        for events in (actual, up):
            self.assertTrue(wire(events).endswith(b'\r\n\r\na\x00b'))
            self.assertNotIn(b'x-note:', wire(events).lower())
        rsp = OK + CHUNKS
        for i, byte in enumerate(rsp):
            event = tcp(bytes([byte]))
            down, _ = p.receive('up', event)
            _, replies = c.receive(event)
            if i + 1 < len(rsp):
                self.assertFalse(down or replies)
        self.assertTrue(wire(down).endswith(b'\r\n\r\na\x00b'))
        self.assertEqual(replies[0][3], b'a\x00b')
        self.assertNotIn(b'x-note', [k.lower() for k, v in replies[0][2]])

    def test_association(self):
        c = client()
        for method in (b'HEAD', b'GET', b'GET', b'GET'):
            c.request(method, b'/a', [], b'')
        raw = (b'HTTP/1.1 103 Early Hints\r\n\r\n' + OK + ONE + b'x' + OK + ONE +
               b'HTTP/1.1 204 No Content\r\n\r\nHTTP/1.1 304 Not Modified\r\n' +
               ONE + OK + ONE + b'y')
        _, replies = c.receive(tcp(raw))
        self.assertEqual([(i, st, b) for i, st, _, b in replies],
                         [(0, 103, b''), (0, 200, b'x'), (1, 200, b''), (2, 204, b''),
                          (3, 304, b''), (4, 200, b'y')])

    def test_incomplete(self):
        for payload in (ONE, b'Transfer-Encoding: chunked\r\n\r\n1\r\nx\r\n'):
            c = client()
            self.assertFalse(c.receive(tcp(OK + payload, 'fin'))[1])
        for end, expected in [('fin', [b'x']), ('reset', [])]:
            c = client()
            self.assertFalse(c.receive(tcp(OK + b'\r\nx'))[1])
            self.assertEqual([r[3] for r in c.receive(tcp(b'', end))[1]], expected)

    def test_invalid_response_length(self):
        rsp = tcp(OK + b'Content-Length: invalid\r\n\r\n')
        events, replies = client().receive(rsp)
        self.assertFalse(replies)
        self.assertEqual(events[-1][2], 'fin')
        p = gateway()
        p.receive('down', tcp(GET))
        down, up = p.receive('up', rsp)
        self.assertTrue(wire(down).startswith(b'HTTP/1.1 502 '))
        self.assertEqual(up[-1][2], 'fin')

    def test_response_unfold(self):
        fold = b'X-Note: a\r\n b\r\n\tc\r\n'
        for trailer in (False, True):
            with self.subTest(trailer=trailer):
                raw = (OK + b'Transfer-Encoding: chunked\r\n\r\n0\r\n' + fold + b'\r\n'
                       if trailer else OK + fold + ONE + b'x')
                c = client()
                _, replies = c.receive(tcp(raw))
                fs = c.sections[0] if trailer else replies[0][2]
                values = [v for k, v in fs if k.lower() == b'x-note']
                self.assertEqual(len(values), 1)
                self.assertRegex(values[0], rb'^a +b +c$')

    def test_client_peer_close(self):
        c = client()
        self.assertFalse(c.receive(tcp(CLOSE))[1])
        with self.assertRaises(ValueError):
            c.request(b'GET', b'/later', [], b'')
        events, replies = c.receive(tcp(b'x'))
        self.assertEqual(replies[0][3], b'x')
        self.assertEqual(events, [tcp(b'', 'fin')])

    def test_client_own_close(self):
        c = client([(b'Connection', b'close')])
        with self.assertRaises(ValueError):
            c.request(b'GET', b'/later', [], b'')
        self.assertFalse(c.receive(tcp(b'HTTP/1.1 103 Early Hints\r\n\r\n'))[0])
        self.assertEqual(c.receive(tcp(OK + ONE + b'x'))[0], [tcp(b'', 'fin')])

    def test_close_on_informational(self):
        info = b'HTTP/1.1 103 Early Hints\r\nConnection: close\r\n\r\n'
        for split in (False, True):
            for more in (b'', OK + ONE + b'x'):
                with self.subTest(split=split, more=more):
                    c, p = client(), gateway()
                    p.receive('down', tcp(GET))
                    if split:
                        self.assertEqual(c.receive(tcp(info[:-1])), ([], []))
                        self.assertEqual(p.receive('up', tcp(info[:-1])), ([], []))
                    incoming = tcp((info[-1:] if split else info) + more)
                    events, replies = c.receive(incoming)
                    self.assertEqual(events, [tcp(b'', 'fin')])
                    self.assertEqual([(i, status) for i, status, _, _ in replies], [(0, 103)])
                    with self.assertRaises(ValueError):
                        c.request(b'GET', b'/next', [], b'')
                    down, up = p.receive('up', incoming)
                    self.assertEqual(up, [tcp(b'', 'fin')])
                    data = wire(down)
                    self.assertNotIn(b'HTTP/1.1 200 ', data)
                    self.assertEqual(data.count(b'HTTP/1.1 502 '), 1)
                    if b'HTTP/1.1 103 ' in data:
                        self.assertLess(data.index(b'HTTP/1.1 103 '), data.index(b'HTTP/1.1 502 '))

    def test_gateway_peer_close(self):
        p = gateway()
        p.receive('down', tcp(GET))
        p.receive('up', tcp(CLOSE))
        down, up = p.receive('down', tcp(GET))
        self.assertFalse(wire(up))
        self.assertFalse(down)
        down, up = p.receive('up', tcp(b'x'))
        self.assertTrue(wire(down).startswith(b'HTTP/1.1 200 '))
        self.assertIn(b'\r\n\r\nxHTTP/1.1 502 ', wire(down))
        self.assertEqual(up, [tcp(b'', 'fin')])

    def test_server_close(self):
        req = GET[:-2] + b'Connection: close\r\n\r\n'
        s = ServiceServer(1)
        s.start()
        events = s.receive(tcp(req))
        self.assertEqual(events[-1][2], 'fin')
        self.assertFalse(s.receive(tcp(GET)))
        p = gateway()
        _, up = p.receive('down', tcp(req))
        self.assertNotIn(b'connection: close', wire(up).lower())
        down, _ = p.receive('up', tcp(OK + ONE + b'x'))
        self.assertEqual(down[-1][2], 'fin')


if __name__ == '__main__':
    unittest.main()
