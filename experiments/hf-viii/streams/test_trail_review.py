"""End-to-end trailer checks with independent field-section fixtures."""
from collections import deque
import unittest

from client_trail import TrailClient
from server_trail import TrailServer
from proxy_trail import TrailProxy
from test_channels import Transport
from test_independent import MAGIC, h2, h3, tcp, wire

STEP = b'trace-step'


class Path(Transport):
    def __init__(self, down, up=None, stride=0):
        self.stride = stride
        self.upstream = up or down
        self.client = TrailClient(down)
        self.server = TrailServer(self.upstream)
        self.proxy = TrailProxy(down, up) if up else None
        self.inbox = deque()
        self.held = []
        self.replies = []
        self.counts = {}
        self.send('down', self.client.start())
        self.send('up', self.server.start())
        if self.proxy:
            self.relay(self.proxy.start())
        self.flush()


def request(v):
    # Independent HPACK/QPACK literals. First line contains two tokens.
    if v == 1:
        return (tcp(b'POST /trace HTTP/1.1\r\nHost: example.org\r\n'
                    b'Transfer-Encoding: chunked\r\nTE: trailers\r\nConnection: TE\r\n'
                    b'Trailer: Trace-Step\r\n\r\n1\r\nz\r\n0\r\nTrace-Step: a, b\r\n'
                    b'X-Other: none\r\nTrace-Step: a\r\n'), tcp(b'\r\n'))
    if v == 2:
        header = b'\x83\x87\x04\x06/trace\x01\x0bexample.org'
        tr = b'\x00\x0atrace-step\x04a, b\x00\x07x-other\x04none\x00\x0atrace-step\x01a'
        return (tcp(MAGIC + h2(4) + h2(1, 4, 1, header) + h2(0, 0, 1, b'z')
                    + h2(1, 1, 1, tr[:8])), tcp(h2(9, 4, 1, tr[8:])))
    header = b'\0\0\xd4\xd7\x51\x06/trace\x50\x0bexample.org'
    tr = b'\0\0\x27\x03trace-step\x04a, b\x27\x00x-other\x04none\x27\x03trace-step\x01a'
    return (0, h3(1, header) + h3(0, b'z') + h3(1, tr), 'open'), (0, b'', 'fin')


class TrailReview(unittest.TestCase):
    def test_paths(self):
        for down in (1, 2, 3):
            for up in (None, 1, 2, 3):
                for stride in (0, 1):
                    with self.subTest(down=down, up=up, stride=stride):
                        t = Path(down, up, stride)
                        cases = [(b'', (b'a',)), (b'y\0z', (b'z', b'a', b'z')), (b'plain', ())]
                        for i, (data, steps) in enumerate(cases):
                            events = t.client.request(b'POST', b'/trace', [(STEP, b'initial')], data, steps)
                            t.send('down', events)
                            t.flush()
                            self.assertEqual(t.server.observed[i], steps)
                            self.assertEqual(t.client.observed[i], steps + (b'origin',))
                            self.assertEqual(t.finals()[-1], (i, 200, data))
                            self.assertNotIn(STEP, [k.lower() for k, _ in t.replies[-1][2]])
                        t.ask(b'GET', b'/next')
                        t.flush()
                        self.assertEqual(t.finals()[-1], (3, 200, b'/next'))
                        self.assertEqual(t.client.observed[-1], ())
                        self.assertEqual((len(t.replies), len(t.client.observed), len(t.server.observed)),
                                         (4, 4, 3))

    def test_completion(self):
        for v in (1, 2, 3):
            with self.subTest(version=v):
                s = TrailServer(v)
                s.start()
                start, finish = request(v)
                s.receive(start)
                self.assertEqual(s.observed, [])
                s.receive(finish)
                self.assertEqual(s.observed, [(b'a', b'b', b'a')])

    def test_to_chunked(self):
        for v in (1, 2, 3):
            with self.subTest(version=v):
                p = TrailProxy(v, 1)
                p.start()
                raw = b''.join(wire(p.receive('down', e)[1]) for e in request(v))
                head, rest = raw.lower().split(b'\r\n\r\n', 1)
                self.assertIn(b'transfer-encoding: chunked', head)
                self.assertNotIn(b'content-length:', head)
                self.assertNotIn(b'\r\ntrace-step:', head)
                self.assertNotIn(b'x-other:', rest)
                tail = rest.split(b'\r\n0\r\n', 1)[1]
                tokens = [v.strip() for line in tail.split(b'\r\n') if line.startswith(STEP+b':')
                          for v in line.partition(b':')[2].split(b',')]
                self.assertEqual(tokens, [b'a', b'b', b'a'])
                self.assertTrue(tail.endswith(b'\r\n\r\n'))

    def test_nominated(self):
        for up in (1, 2, 3):
            with self.subTest(up=up):
                t = Path(1, up, 1)
                start, finish = request(1)
                event = tcp(start[1].replace(b'Connection: TE', b'Connection: TE, Trace-Step'))
                # The client did not issue this synthetic request. Inspect only the origin leg.
                t.send('down', [event, finish])
                t.flush(hold=lambda side, _: side == 'client')
                self.assertEqual(t.server.observed, [()])

    def test_response_retention(self):
        for v in (1, 2, 3):
            with self.subTest(version=v):
                c = TrailClient(v)
                c.start()
                c.request(b'POST', b'/trace', [], b'')
                if v == 1:
                    first = tcp(b'HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n'
                                b'0\r\nX-Other: none\r\nTrace-Step: T\r\n')
                    end = tcp(b'\r\n')
                elif v == 2:
                    tail = b'\x00\x07x-other\x04none\x00\x0atrace-step\x01T'
                    first = tcp(h2(4) + h2(1, 4, 1, b'\x88') + h2(1, 1, 1, tail[:8]))
                    end = tcp(h2(9, 4, 1, tail[8:]))
                else:
                    tail = b'\0\0\x27\x00x-other\x04none\x27\x03trace-step\x01T'
                    first = (0, h3(1, b'\0\0\xd9') + h3(1, tail), 'open')
                    end = (0, b'', 'fin')
                self.assertFalse(c.receive(first)[1])
                self.assertEqual(c.sections, [])
                self.assertEqual(len(c.receive(end)[1]), 1)
                self.assertEqual([[(k.lower(), x) for k, x in section] for section in c.sections],
                                 [[(b'x-other', b'none'), (STEP, b'T')]])
                self.assertEqual(c.observed, [(b'T',)])

    def test_empty_members(self):
        for up in (1, 2, 3):
            with self.subTest(up=up):
                t = Path(1, up, 1)
                start, finish = request(1)
                event = tcp(start[1].replace(b'a, b', b', A,, b,'))
                t.send('down', [event, finish])
                t.flush(hold=lambda side, _: side == 'client')
                self.assertEqual(t.server.observed, [(b'A', b'b', b'a')])

    def test_no_false_promise(self):
        p = TrailProxy(1, 1)
        p.start()
        raw = b''.join(wire(p.receive('down', e)[1]) for e in request(1))
        head = raw.lower().split(b'\r\n\r\n', 1)[0]
        self.assertNotIn(b'\r\nte:', head)
        self.assertIn(b'\r\ntrailer: trace-step', head)
