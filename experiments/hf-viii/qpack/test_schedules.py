"""Black-box schedules. Per-direction control bytes always remain in order."""
from collections import defaultdict, deque
import unittest

from encoder import Encoder
from decoder import Decoder


class Schedules(unittest.TestCase):
    def exercise(self, capacity, budget, order):
        enc, dec = Encoder(capacity, budget), Decoder(capacity, budget)
        pending = defaultdict(deque)
        replies = bytearray()

        def accept(result):
            wire, deliveries = result
            replies.extend(wire)
            for sid, fields in deliveries:
                self.assertTrue(pending[sid], sid)
                expected = pending[sid].popleft()
                self.assertEqual(len(expected), len(fields))
                for (n, v, sensitive), (name, value, mark) in zip(expected, fields):
                    self.assertEqual((n, v), (name, value))
                    if sensitive:
                        self.assertTrue(mark)

        def flush():
            for byte in replies:
                enc.feedback(bytes([byte]))
            replies.clear()

        def feed(data):
            for byte in data:
                accept(dec.receive(bytes([byte])))

        for turn in range(64):
            control = bytearray()
            streams = {}
            for index in range(4):
                sid = (4 * turn + index) * 4
                streams[sid] = []
                value = str(turn * 4 + index).encode()
                pair = (b'x-tag', value, False)
                for fields in ([pair, (b'x-tag', value, True), pair],
                               [(b'x-other', b'v', False), pair],
                               [(b'accept', b'*/*', False)]):
                    wire, block = enc.encode(sid, fields)
                    control.extend(wire)
                    streams[sid].append(block)
                    pending[sid].append(fields)
            split = (0, len(control) // 2, len(control))[order]
            feed(control[:split])
            for i in range(3):
                for sid in reversed(streams):
                    accept(dec.section(sid, streams[sid][i]))
                if order == 1:
                    flush()
            feed(control[split:])
            self.assertFalse(any(pending.values()))
            flush()
            if turn % 8 == 7:
                for size in (0, capacity):
                    change = enc.resize(size)
                    self.assertIsNotNone(change)
                    feed(change)
                    flush()

    def test_delivery(self):
        for cap in (0, 128, 256, 4096):
            for budget in (0, 1, 4):
                for order in range(3):
                    with self.subTest(cap=cap, budget=budget, order=order):
                        self.exercise(cap, budget, order)

    def test_cancel(self):
        for before in (True, False):
            enc, dec = Encoder(128, 1), Decoder(128, 1)
            wire, block = enc.encode(132, [(b'x', b'v', False)])
            if not before:
                self.assertEqual(dec.section(132, block), (b'', []))
            for result in (dec.cancel(132), dec.receive(wire)):
                feedback, deliveries = result
                self.assertEqual(deliveries, [])
                enc.feedback(feedback)
            self.assertIsNotNone(enc.resize(0))

    def test_impossible_vs_truncated(self):
        # Early rejection here is an implementation choice under test.
        with self.assertRaisesRegex(ValueError, '^QPACK_DECODER_STREAM_ERROR$'):
            Encoder(128, 1).feedback(b'\xff')
        enc = Encoder(128, 1)
        _, block = enc.encode(128, [(b'x', b'v', False)])
        self.assertNotEqual(block[0], 0)
        enc.feedback(b'\xff')
        enc.feedback(b'\x01')
        with self.assertRaisesRegex(ValueError, '^QPACK_DECODER_STREAM_ERROR$'):
            enc.feedback(b'\xff')
        with self.assertRaisesRegex(ValueError, '^QPACK_ENCODER_STREAM_ERROR$'):
            Decoder(30, 0).receive(b'\x3f')
        self.assertEqual(Decoder(31, 0).receive(b'\x3f'), (b'', []))
