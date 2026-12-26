"""Review a single set of service entry points under mixed lifetime events."""
import unittest

import test_session_review as persistent
import test_ranges_review as binary
from test_store_review import Channel, values
from client_service import ServiceClient
from server_service import ServiceServer
from proxy_service import ServiceProxy


class Service(Channel):
    client_type = ServiceClient
    server_type = ServiceServer
    proxy_type = ServiceProxy

    def send(self, side, events):
        for event in events:
            if isinstance(event[2], tuple):
                target = side if self.proxy else {'down': 'origin', 'up': 'client'}[side]
                self.inbox.append((target, event))
            else:
                super().send(side, [event])

    def deliver(self, side, events):
        self.send(side, events)
        self.flush()

    def shutdown(self):
        self.deliver('up', self.server.notice())
        self.deliver('up', self.server.finish_notice())


class Review(unittest.TestCase):
    multipart = binary.RangeReview.multipart

    def test_same_connection(self):
        for down in (1, 2, 3):
            for up in (None, 1, 2, 3):
                for stride in (0, 1):
                    with self.subTest(down=down, up=up, stride=stride):
                        t = Service(down, up, stride)
                        persistent.SessionReview.exercise(self, t)
                        # Keep all connection, application and request indices.
                        binary.RangeReview.exercise(self, t)
                        self.assertEqual(len(t.replies), 39)
                        self.assertEqual(t.client.current, b'beta')
                        if t.upstream in (2, 3):
                            t.shutdown()
                            self.assertEqual(len(t.replies), 39)
                            if not t.proxy:
                                self.assertEqual(t.client.knowledge(38), 'complete')
                                with self.assertRaises(ValueError):
                                    t.client.request(b'GET', b'/late', [], b'')

    def test_cache_after_shutdown(self):
        for down in (1, 2, 3):
            for up in (2, 3):
                with self.subTest(down=down, up=up):
                    t = Service(down, up, 1)
                    self.assertEqual(t.exchange(0)[2], b'alpha')
                    t.shutdown()
                    code, _, data, contact = t.exchange(1)
                    self.assertEqual((code, data, contact), (304, b'', False))
                    self.assertEqual(t.client.current, b'alpha')
                    t.ask(b'GET', b'/file')
                    t.flush()
                    self.assertEqual(t.finals()[-1], (2, 502, b''))
                    self.assertEqual(values(t.replies[-1][2], b'date'), [persistent.date(1)])
                    self.assertEqual(t.exchange(2)[0], 304)

    def test_conditional_before_cache(self):
        for up in (1, 2, 3):
            for path in (b'/item', b'/clock', b'/trace', b'/file', b'/ordinary'):
                with self.subTest(up=up, path=path):
                    t = Service(1, up, 1)
                    t.exchange(0)
                    raw = (b'GET ' + path + b' HTTP/1.1\r\nHost: example.org\r\n'
                           b'Connection: If-Match\r\nIf-Match: "missing"\r\n\r\n')
                    t.send('down', [(None, raw, 'open')])
                    t.flush(lambda side, event: side in ('client', 'origin'))
                    self.assertFalse(any(side == 'origin' for side, _ in t.held))
                    reply = b''.join(ev[1] for _, ev in t.held)
                    self.assertTrue(reply.startswith(b'HTTP/1.1 400 '), reply)

    def test_draining_cancel(self):
        for down, up in ((3, None), (1, 3), (2, 3), (3, 3)):
            for passed in (False, True):
                for late in (False, True):
                    with self.subTest(down=down, up=up, passed=passed, late=late):
                        t = Service(down, up, 1)
                        self.assertEqual(t.exchange(0)[2], b'alpha')
                        t.ask(b'POST', b'/pending', b'input')
                        t.flush(lambda side, ev: side == 'origin' and ev[2] == 'fin')
                        (_, (sid, _, _)), = t.held
                        t.deliver('up', t.server.notice())
                        signals = t.server.abort(sid, passed)
                        self.assertCountEqual([ev[2] for ev in signals],
                                              [(op, 268 if passed else 267) for op in ('reset', 'stop')])
                        if not late:
                            t.deliver('up', signals)
                        t.deliver('up', t.server.finish_notice())
                        if late:
                            t.deliver('up', signals[::-1])
                        t.resume()
                        self.assertEqual(t.server.completed.count(b'/pending'), int(passed))
                        if up:
                            self.assertEqual(t.finals()[-1], (1, 502, b''))
                            self.assertEqual(t.exchange(1)[0], 304)
                        else:
                            self.assertEqual(t.client.knowledge(1), 'uncertain' if passed else 'unprocessed')
                            self.assertEqual(t.finals(), [(0, 200, b'alpha')])

    def test_receipt_date_all_routes(self):
        for down in (1, 2, 3):
            for path in (b'/item', b'/clock', b'/trace', b'/file', b'/ordinary'):
                with self.subTest(down=down, path=path):
                    t = Service(down, 1, 1)
                    t.tick(23)
                    t.ask(b'GET', path)
                    t.flush(lambda side, ev: side == 'origin')
                    self.assertTrue(t.held)
                    t.deliver('up', [(None, b'HTTP/1.1 200 OK\r\nCache-Control: no-store\r\n'
                                      b'Content-Length: 1\r\n\r\nz', 'open')])
                    (n, code, fields, body), = t.replies
                    self.assertEqual((n, code, body), (0, 200, b'z'))
                    self.assertEqual(values(fields, b'date'), [persistent.date(23)])

    def test_cancel_validation(self):
        for up in (None, 1, 2, 3):
            with self.subTest(up=up):
                t = Service(3, up, 1)
                self.assertEqual(t.exchange(0)[2], b'alpha')
                t.tick(12)
                t.send('down', t.client.read())
                t.flush(lambda side, ev: side == ('up' if up else 'client'))
                self.assertTrue(t.held)
                t.send('down', t.client.cancel(1))
                t.flush()
                t.resume()
                self.assertEqual(t.finals(), [(0, 200, b'alpha')])
                self.assertEqual(t.client.current, b'alpha')
                t.tick(13)
                t.deliver('down', t.client.read())
                self.assertEqual(t.finals()[-1], (2, 304, b''))
                self.assertEqual(t.client.current, b'alpha')

    def test_cancel_write(self):
        for up in (None, 1, 2, 3):
            for stage in ('before', 'during', 'client'):
                if up is None and stage != 'client':
                    continue
                with self.subTest(up=up, stage=stage):
                    t = Service(3, up, 1)
                    self.assertEqual(t.exchange(0)[2], b'alpha')
                    t.tick(1)
                    t.ask(b'POST', b'/item', b'changed')
                    side = 'client' if stage == 'client' else 'up'
                    t.flush(lambda dest, ev: dest == side)
                    self.assertTrue(t.held)
                    if stage != 'before':
                        # Release all response headers and part of the body.
                        data = b''.join(ev[1] for _, ev in t.held)
                        cut = data.rindex(b'changed') + 3
                        while cut:
                            target, event = t.held.pop(0)
                            cut -= len(event[1])
                            t.inbox.append((target, event))
                        t.flush()
                    self.assertEqual(len(t.replies), 1)
                    t.deliver('down', t.client.cancel(1))
                    t.resume()
                    self.assertEqual(len(t.replies), 1)
                    if stage == 'client':
                        self.assertIsNone(t.client.current)
                    t.tick(2)
                    t.deliver('down', t.client.read())
                    self.assertEqual(t.finals()[-1], (2, 200, b'changed'))
                    self.assertEqual(t.client.current, b'changed')
