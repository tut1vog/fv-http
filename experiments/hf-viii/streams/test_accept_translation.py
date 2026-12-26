"""RFC 9110 §§15.3.5,15.4.5, RFC 9113 §8.1.1, RFC 9114 §4.1.2."""
import unittest

from test_accept_h2 import frame, event, wire
from test_accept_h3 import headers
from test_service_review import Service


def response(version, status, trailer):
    code = str(status).encode()
    if version == 2:
        block = b'\x08\x03' + code
        if status == 304:
            block += b'\x0f\x0d\x01\x31'  # indexed name content-length
        raw = frame(1, 4 if trailer else 5, 1, block)
        if trailer:
            raw += frame(1, 5, 1, b'\x00\x01x\x01v')
        return event(raw)
    block = b'\x5f\x09\x03' + code
    if status == 304:
        block += b'\x54\x01\x31'
    return (0, headers(block) + (headers(b'\x21x\x01v') if trailer else b''), 'fin')


class Translation(unittest.TestCase):
    def test_trailing_section(self):
        for down in (1, 2, 3):
            for up in (2, 3):
                for status, trailer in ((204, True), (304, True), (204, False),
                                        (304, False), (200, True)):
                    with self.subTest(down=down, up=up, status=status, trailer=trailer):
                        t = Service(down, up, 0)
                        t.ask(b'GET', b'/')
                        t.flush(lambda side, ev: side == 'origin')
                        self.assertTrue(t.held)
                        reply = response(up, status, trailer)
                        if not trailer or status == 200:
                            t.deliver('up', [reply])
                            self.assertEqual(t.finals(), [(0, status, b'')])
                            continue
                        try:
                            downstream, upstream = t.proxy.receive('up', reply)
                        except ValueError as exc:
                            self.assertIn('H3_MESSAGE_ERROR' if up == 3 else 'PROTOCOL_ERROR',
                                          str(exc))
                            continue
                        if up == 2:
                            self.assertIn(frame(3, 0, 1, b'\0\0\0\1'), wire(upstream))
                        else:
                            self.assertIn((0, b'', ('stop', 270)), upstream)
                        t.send('client', downstream)
                        t.flush()
                        self.assertEqual(t.finals(), [(0, 502, b'')])
