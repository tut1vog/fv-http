"""Evaluator fixtures for RFC 8470, RFC 9113 §9.2.3 and RFC 9114 §7.2.4.2."""
import unittest
import itertools

from client import use, early_streams, resume, finish
from proxy import relay, on425
from server import decide, accept

FLAG = b'early-data'
TAG = (b'x', b'v')
MARK = (FLAG, b'1')
BAD = [(FLAG, b'0'), TAG, (FLAG, b'n')]


def frame(k, stream, flags, data):
    return len(data).to_bytes(3, 'big') + bytes((k, flags)) + stream.to_bytes(4, 'big') + data


class Early(unittest.TestCase):
    def test_every_cut(self):
        settings = frame(4, 0, 0, b'')
        block = b'\x82\x87\x01\x01a\x84'
        first = frame(1, 1, 1, block[:2]) + frame(9, 1, 4, block[2:])
        ping = frame(6, 0, 0, b'12345678')
        second = frame(1, 3, 5, block)
        wire = settings + first + ping + second
        for cut in range(len(wire)+1):
            expected = set()
            if cut > len(settings):
                expected.add(1)
            if cut > len(settings + first + ping):
                expected.add(3)
            self.assertEqual(early_streams(wire, cut), expected, cut)

    def test_methods(self):
        for method in (b'GET', b'HEAD', b'OPTIONS', b'TRACE'):
            self.assertTrue(use(method, True))
            self.assertFalse(use(method, False))
        for method in (b'POST', b'PUT', b'PATCH', b'DELETE', b'CONNECT', b'get', b'EXT'):
            self.assertFalse(use(method, True))
            self.assertTrue(use(method, True, extra=True))

    def test_accepted_settings(self):
        old = {1: 1024, 6: 4096, 7: 2}
        for fresh, errors in [
            (dict(old), set()), ({**old, 7: 3}, set()),
            ({**old, 7: 1}, {265}), ({**old, 6: 4095}, {265}),
            ({**old, 1: 2048}, {514}), ({**old, 1: 0}, {265, 514}),
            ({6: 4096, 7: 2}, {265, 514}), ({1: 1024, 7: 2}, {265}),
        ]:
            self.assertEqual(resume(old, fresh), errors, fresh)
        self.assertEqual(resume({1: 0, 7: 0}, {}), set())

    def test_origin(self):
        for flags in itertools.product((False, True), repeat=5):
            early, complete, configured, consistent, protected = flags
            self.assertEqual(decide(BAD, early, complete, configured, consistent, False, protected), 425)
            result = decide([], early, complete, configured, consistent, True, protected)
            self.assertIn(result, ('wait', 425, 'perform'))
            if early and not complete and not (configured and consistent):
                self.assertNotEqual(result, 'perform')
        batch = [([], True, False, True, True, True, True),
                 (BAD, True, False, True, True, False, True)]
        self.assertEqual(accept(batch, False), (True, ['perform', 425]))
        self.assertEqual(accept(batch, True), (False, []))

    def test_gateway(self):
        for flags in itertools.product((False, True), repeat=7):
            early, complete, capable, replay, prior, available, safe = flags
            for fields in ([TAG], BAD):
                action, out, send_early = relay(fields, *flags)
                if early and not complete and not capable:
                    self.assertIn(action, ('wait', 425))
                if action != 'send':
                    self.assertIn(action, ('wait', 425))
                    self.assertFalse(out or send_early)
                    continue
                self.assertIn(TAG, out)
                if send_early:
                    self.assertTrue(available and (early or fields == BAD or safe))
                markers = [f for f in out if f[0] == FLAG]
                self.assertIn(markers, ([], [MARK]))
                if fields == BAD or not complete or (replay and prior):
                    self.assertEqual(markers, [MARK])

    def test_end_to_end(self):
        self.assertTrue(use(b'GET', True))
        action, fields, _ = relay([TAG], True, False, True, False, False, False, False)
        self.assertEqual(action, 'send')
        self.assertIn(MARK, fields)
        self.assertEqual(decide(fields, False, True, True, True, False, True), 425)
        self.assertEqual(on425(fields, False, True), 'pass')
        self.assertEqual(on425([TAG], True, False), 'wait')
        self.assertEqual(on425([TAG], True, True), 'retry-late')
        self.assertEqual(finish(True, False, 425), 'retry-late')
        self.assertEqual(finish(True, True, None), 'restart')
        self.assertEqual(finish(False, False, 200), 'done')
