"""Receiver knowledge, application admission and per-leg shutdown."""
from collections import deque
import unittest

from test_channels import Transport
from test_independent import Client, pieces, h2, h3, tcp, wire
from test_queue_review import terminal
from client_drain import DrainClient
from server_drain import DrainServer
from proxy_drain import DrainProxy


def notice(v, n):
    # n is the number of first request IDs still eligible for processing.
    if v == 2:
        last = max(0, 2*n - 1)
        return tcp(h2(7, payload=last.to_bytes(4, 'big') + bytes(4)))
    return 3, h3(7, bytes([4*n])), 'open'


def settings(v):
    return tcp(h2(4)) if v == 2 else (3, b'\0'+h3(4, b''), 'open')


class DrainPath(Transport):
    def __init__(self, v, stride, downstream=None):
        self.stride = stride
        self.upstream = v
        self.client = Client(downstream) if downstream else DrainClient(v)
        self.server = DrainServer(v)
        self.proxy = DrainProxy(downstream, v) if downstream else None
        self.inbox = deque()
        self.held = []
        self.replies = []
        self.counts = {}
        self.send('down', self.client.start())
        self.send('up', self.server.start())
        if self.proxy:
            self.relay(self.proxy.start())
        self.flush()

    def deliver(self, side, events):
        self.send(side, events)
        self.flush()


class DrainReview(unittest.TestCase):
    def test_pending_body(self):
        for v in (2, 3):
            for stride in (0, 1):
                with self.subTest(v=v, stride=stride):
                    t = DrainPath(v, stride)
                    t.ask(b'GET', b'/done')
                    t.flush()
                    part = t.client.request(b'POST', b'/pending', [], b'abc')
                    late = t.client.request(b'POST', b'/late', [], b'xyz')
                    t.deliver('up', t.server.notice())
                    self.assertEqual(t.client.knowledge(0), 'complete')
                    self.assertEqual(t.client.knowledge(1), 'uncertain')
                    with self.assertRaises(ValueError):
                        t.client.request(b'GET', b'/after', [], b'')
                    sid = None if v == 2 else 4
                    raw = wire(part)
                    # Leave the last octet and any transport end outstanding.
                    t.deliver('down', [(sid, raw[:-1], 'open')])
                    self.assertEqual(t.server.completed, [b'/done'])
                    t.deliver('up', t.server.finish_notice())
                    self.assertEqual(t.client.knowledge(1), 'uncertain')
                    self.assertEqual(t.client.knowledge(2), 'unprocessed')
                    t.deliver('down', [(sid, raw[-1:], part[-1][2])])
                    t.deliver('down', late)
                    self.assertEqual(t.server.completed, [b'/done', b'/pending'])
                    self.assertEqual(t.finals(), [(0, 200, b'/done'), (1, 200, b'abc')])
                    self.assertEqual(t.client.knowledge(1), 'complete')
                    self.assertEqual(t.client.knowledge(2), 'unprocessed')

    def test_none_admitted(self):
        for v in (2, 3):
            with self.subTest(v=v):
                t = DrainPath(v, 1)
                delayed = t.client.request(b'POST', b'/late', [], b'data')
                t.deliver('up', t.server.notice())
                t.deliver('up', t.server.finish_notice())
                self.assertEqual(t.client.knowledge(0), 'unprocessed')
                t.deliver('down', delayed)
                self.assertEqual((t.server.completed, t.finals()), ([], []))

    def test_client_bounds(self):
        for v in (2, 3):
            c = DrainClient(v)
            c.start()
            c.receive(settings(v))
            for i in range(3):
                c.request(b'POST', b'/', [], bytes([i]))
            for n in (3, 2, 2, 1, 0):
                for e in pieces(notice(v, n)):
                    c.receive(e)
                self.assertEqual([c.knowledge(i) for i in range(3)],
                                 ['uncertain']*n + ['unprocessed']*(3-n))

    def test_gateway_bounds(self):
        for d in (1, 2, 3):
            for u in (2, 3):
                for n in range(4):
                    with self.subTest(d=d, u=u, n=n):
                        self.gateway(d, u, n)

    def gateway(self, d, u, n):
        c, p = Client(d), DrainProxy(d, u)
        replies = []

        def client(events):
            for event in events:
                controls, out = c.receive(event)
                replies.extend((i, status, data) for i, status, _, data in out)
                for control in controls:
                    p.receive('down', control)

        def origin(event):
            for piece in pieces(event):
                client(p.receive('up', piece)[0])

        initial = p.start()[0]
        for event in c.start():
            initial.extend(p.receive('down', event)[0])
        client(initial)
        origin(settings(u))
        for i in range(3):
            for e in c.request(b'GET', b'/pending', [], b''):
                client(p.receive('down', e)[0])
        origin(notice(u, 3))
        origin(notice(u, n))
        for event in c.request(b'GET', b'/later', [], b''):
            down, up = p.receive('down', event)
            self.assertFalse(up)
            client(down)
        for i in reversed(range(n)):
            origin(terminal(u, i, False))
        expected = [(i, 200, bytes([65+i])) if i < n else (i, 502, b'') for i in range(4)]
        self.assertEqual(replies if d == 1 else sorted(replies), expected)

    def test_delayed_requests(self):
        # Traffic sent before the first notice can reach the origin after
        # its final notice. The downstream must see one outcome per request.
        for d in (1, 2, 3):
            for u in (2, 3):
                for reset_first in ((False,) if u == 2 else (False, True)):
                    with self.subTest(down=d, up=u, reset_first=reset_first):
                        t = DrainPath(u, 1, d)
                        t.ask(b'POST', b'/first', b'1')
                        t.flush()
                        t.ask(b'POST', b'/second', b'2')
                        t.flush(hold=lambda side, _: side == 'origin')
                        self.assertTrue(t.held)
                        inflight, t.held = t.held, []
                        t.send('up', t.server.notice())
                        t.flush()
                        t.ask(b'GET', b'/third')
                        t.flush()
                        final = t.server.finish_notice()
                        if not reset_first:
                            t.send('up', final)
                            t.flush()
                        t.inbox.extend(inflight)
                        t.flush()
                        if reset_first:
                            t.send('up', final)
                            t.flush()
                        self.assertEqual(t.server.completed, [b'/first'])
                        expected = [(0, 200, b'1'), (1, 502, b''), (2, 502, b'')]
                        self.assertEqual(t.finals() if d == 1 else sorted(t.finals()), expected)
