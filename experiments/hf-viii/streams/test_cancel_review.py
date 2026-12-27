"""RFC 9114 §4.1.1. Independently schedule the two directions of QUIC."""
from collections import deque
import unittest

from client_cancel import CancelClient
from server_cancel import CancelServer
from proxy_cancel import CancelProxy
from test_channels import Transport, fragments


class Path(Transport):
    def __init__(self, gateway, stride):
        self.client = CancelClient(3)
        self.server = CancelServer(3)
        self.proxy = CancelProxy(3, 3) if gateway else None
        self.upstream = 3
        self.stride = stride
        self.held = []
        self.replies = []
        self.inbox = deque()
        self.counts = {}
        self.signals = []
        self.send('down', self.client.start())
        self.send('up', self.server.start())
        if self.proxy:
            self.relay(self.proxy.start())
        self.flush()

    def send(self, side, events):
        for sid, data, end in events:
            if not self.proxy:
                target = {'down': 'origin', 'up': 'client'}[side]
            else:
                target = side
            if isinstance(end, tuple):
                assert data == b''
                self.signals.append((target, sid, end))
                self.inbox.append((target, (sid, data, end)))
            else:
                for piece in fragments((sid, data, end), self.stride):
                    self.inbox.append((target, piece))

    def partial(self):
        self.ask(b'POST', b'/pending', b'abcdefgh')
        self.flush(lambda side, ev: side == 'origin' and ev[2] == 'fin')
        (side, (sid, data, end)), = self.held
        self.held.clear()
        assert data
        if len(data) > 1:
            self.inbox.append((side, (sid, data[:-1], 'open')))
            self.flush()
        self.held.append((side, (sid, data[-1:], end)))
        return sid


class CancelReview(unittest.TestCase):
    def test_abort_before_fin(self):
        for gateway in (False, True):
            for passed in (False, True):
                for reverse in (False, True):
                    for stride in (0, 1):
                        with self.subTest(gateway=gateway, passed=passed, reverse=reverse, stride=stride):
                            t = Path(gateway, stride)
                            sid = t.partial()
                            t.ask(b'GET', b'/other')
                            t.flush()
                            self.assertEqual(t.finals(), [(1, 200, b'/other')])
                            signals = t.server.abort(sid, passed)
                            code = 268 if passed else 267
                            self.assertCountEqual(signals, [(sid, b'', (op, code)) for op in ('reset', 'stop')])
                            for ev in signals[::-1] if reverse else signals:
                                t.send('up', [ev])
                                t.flush()
                            t.resume()
                            t.ask(b'GET', b'/after')
                            t.flush()
                            self.assertEqual(t.client.knowledge(2), 'complete')
                            self.assertIn((2, 200, b'/after'), t.finals())
                            self.assertEqual(t.client.knowledge(1), 'complete')
                            pending = [entry for entry in t.finals() if entry[0] == 0]
                            if not gateway:
                                self.assertFalse(pending)
                                self.assertEqual(t.client.knowledge(0), 'uncertain' if passed else 'unprocessed')
                            elif pending:
                                self.assertEqual(pending, [(0, 502, b'')])
                            else:
                                self.assertIn(('client', 0, ('reset', 268)), t.signals)
                                self.assertEqual(t.client.knowledge(0), 'uncertain')

    def test_local_cancel(self):
        for gateway in (False, True):
            for stride in (0, 1):
                with self.subTest(gateway=gateway, stride=stride):
                    t = Path(gateway, stride)
                    sid = t.partial()
                    actions = t.client.cancel(0)
                    self.assertEqual(actions, [(0, b'', ('stop', 268))])
                    t.send('down', actions)
                    t.flush()
                    t.resume()
                    t.ask(b'GET', b'/next')
                    t.flush()
                    self.assertEqual(t.finals(), [(1, 200, b'/next')])
                    if gateway:
                        self.assertIn(('origin', sid, ('stop', 268)), t.signals)
                        self.assertNotIn(('client', 0, ('reset', 267)), t.signals)

    def test_interrupted_response(self):
        for stride in (0, 1):
            t = Path(False, stride)
            t.ask(b'GET', b'/cut')
            t.flush(lambda side, ev: side == 'client' and ev[2] == 'fin')
            (_, (sid, data, _)), = t.held
            t.send('up', [(sid, data[:-1], 'open'), (sid, b'', ('reset', 268))])
            t.flush()
            self.assertEqual(t.replies, [])
            self.assertEqual(t.client.knowledge(0), 'uncertain')
            t.ask(b'GET', b'/done')
            t.flush()
            self.assertEqual(t.finals(), [(1, 200, b'/done')])
            self.assertEqual(t.client.knowledge(1), 'complete')

    def test_crossed_stream_numbers(self):
        for stride in (0, 1):
            t = Path(True, stride)
            # Deliver request 4 first. It becomes upstream request 0.
            t.ask(b'GET', b'/first')
            t.ask(b'GET', b'/second')
            t.flush(lambda side, ev: (side == 'down' and ev[0] == 0) or side == 'origin')
            first = [item for item in t.held if item[0] == 'down']
            second = [item for item in t.held if item[0] == 'origin']
            self.assertEqual({ev[0] for _, ev in second}, {0})
            t.held.clear()
            t.inbox.extend(first)
            t.flush(lambda side, ev: side == 'origin')
            self.assertEqual({ev[0] for _, ev in t.held}, {4})
            t.send('down', t.client.cancel(1))
            t.flush()
            self.assertIn(('origin', 0, ('stop', 268)), t.signals)
            self.assertNotIn(('origin', 4, ('stop', 268)), t.signals)
            t.held.extend(second)
            t.resume()
            self.assertEqual(t.finals(), [(0, 200, b'/first')])
            self.assertEqual(t.client.knowledge(1), 'uncertain')

    def test_knowledge_requires_rejection(self):
        for op in ('reset', 'stop'):
            for code in (256, 267, 268, 269, 271, 0x2431):
                with self.subTest(op=op, code=code):
                    t = Path(False, 0)
                    t.ask(b'POST', b'/work', b'input')
                    t.flush(lambda side, ev: side == 'origin')
                    for _ in range(2):
                        t.send('up', [(0, b'', (op, code))])
                        t.flush()
                        self.assertEqual(t.client.knowledge(0),
                                         'unprocessed' if code == 267 else 'uncertain')
                        self.assertFalse(t.finals())

    def test_open_sender_reset_required(self):
        # The adapter owns RESET_STREAM. Check transport output, even if
        # HTTP already abandoned the exchange and ignores all future data.
        for gateway in (False, True):
            for stride in (0, 1):
                with self.subTest(gateway=gateway, stride=stride):
                    t = Path(gateway, stride)
                    sid = t.partial()
                    t.send('down', t.client.cancel(0))
                    t.flush()
                    t.resume()
                    peer = 'up' if gateway else 'client'
                    resets = [code for target, stream, (op, code) in t.signals
                              if target == peer and stream == sid and op == 'reset']
                    self.assertEqual(len(resets), 1)
                    self.assertIn(resets[0], (267, 268))
                    if gateway:
                        self.assertEqual(t.signals.count(('client', 0, ('reset', 268))), 1)
