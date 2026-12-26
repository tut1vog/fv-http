"""Independent RFC 9113 and HPACK vectors through the Service TCP API."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.append(str(Path(__file__).resolve().parents[1] / 'cache'))
from client_service import ServiceClient
from proxy_service import ServiceProxy
from server_service import ServiceServer


def frame(kind, flags=0, sid=0, payload=b''):
    return (len(payload).to_bytes(3, 'big') + bytes([kind, flags])
            + sid.to_bytes(4, 'big') + payload)


def event(data):
    return None, data, 'open'


def wire(events):
    return b''.join(data for _, data, _ in events)


PREFACE = b'PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n' + frame(4)
GET = b'\x82\x87\x84\x01\x0bexample.org'
PING = frame(6, payload=b'12345678')
PONG = frame(6, 1, payload=b'12345678')


class Acceptance(unittest.TestCase):
    def test_idle_priority_size(self):
        # §6.3 stream error, but §6.4 prohibits a wire reset on idle.
        for role in (ServiceServer(2), ServiceProxy(2, 1)):
            with self.subTest(role=type(role)):
                role.start()
                receive = (role.receive if isinstance(role, ServiceServer)
                           else lambda ev: role.receive('down', ev))
                receive(event(PREFACE))
                with self.assertRaises(ValueError) as err:
                    receive(event(frame(2, 0, 1)))
                # §5.4.1 permits escalation to connection scope.
                words = str(err.exception).split()
                self.assertIn('FRAME_SIZE_ERROR', words)
                self.assertTrue('stream' in words or 'connection' in words)
                if 'stream' in words:
                    self.assertTrue('1' in words or 'stream=1' in words)

    def test_skipped_stream_window(self):
        # §§5.1.1, 6.9. Opening 3 closes 1, but leaves 5 idle.
        for role in (ServiceServer(2), ServiceProxy(2, 1)):
            with self.subTest(role=type(role)):
                role.start()
                receive = (role.receive if isinstance(role, ServiceServer)
                           else lambda ev: role.receive('down', ev)[0])
                receive(event(PREFACE + frame(1, 5, 3, GET)))
                self.assertEqual(wire(receive(event(frame(8, 0, 1, bytes.fromhex('00000001'))
                                                    + PING))), PONG)
                with self.assertRaisesRegex(ValueError, 'PROTOCOL_ERROR'):
                    receive(event(frame(8, 0, 5, bytes.fromhex('00000001'))))

    def test_continuation(self):
        for role in (ServiceServer(2), ServiceProxy(2, 1)):
            with self.subTest(role=type(role)):
                role.start()
                receive = (role.receive if isinstance(role, ServiceServer)
                           else lambda ev: role.receive('down', ev))
                receive(event(PREFACE + frame(1, 1, 1, GET[:2])))
                with self.assertRaisesRegex(ValueError, 'PROTOCOL_ERROR'):
                    receive(event(PING))

    def test_late_hpack(self):
        # §5.1. A reset stream still updates the shared compression context.
        c = ServiceClient(2)
        c.start()
        c.receive(event(frame(4)))
        for _ in range(2):
            c.request(b'GET', b'/', [], b'')
        events, replies = c.receive(event(frame(0, 0, 1, b'x')))
        self.assertIn(frame(3, 0, 1, bytes.fromhex('00000001')), wire(events))
        self.assertEqual(replies, [])
        # Indexed literal name x, Huffman "www.example.com" from RFC 7541 C.4.1.
        block = bytes.fromhex('88 40 01 78 8c f1e3c2e5f23a6ba0ab90f4ff')
        raw = (frame(1, 1, 1, block[:6]) + frame(9, 4, 1, block[6:])
               + frame(1, 5, 3, b'\x88\xbe') + frame(3, 0, 3, bytes(4)))
        _, replies = c.receive(event(raw))
        self.assertEqual(replies, [(1, 200, [(b'x', b'www.example.com')], b'')])

    def test_compression_scope(self):
        for invalid in (b'\x80', b'\x88\x20', b'\x00\x01x\x81\xff'):
            with self.subTest(invalid=invalid):
                c = ServiceClient(2)
                c.start()
                c.request(b'GET', b'/', [], b'')
                with self.assertRaisesRegex(ValueError, 'COMPRESSION_ERROR.*connection'):
                    c.receive(event(frame(4) + frame(1, 5, 1, invalid)))

    def test_cookie(self):
        p = ServiceProxy(2, 1)
        p.start()
        cookies = bytes.fromhex('1f11') + b'\x03a=b' + bytes.fromhex('1f11') + b'\x03c=d'
        _, events = p.receive('down', event(PREFACE + frame(1, 5, 1, GET + cookies)))
        self.assertIn(b'\r\ncookie: a=b; c=d\r\n', wire(events).lower())

    def test_cookie_application(self):
        cookies = (b'\x1f\x11\x03a=b' + b'\x1f\x11\x03c=d')
        def check(fields):
            self.assertEqual([v for k, v in fields if k == b'cookie'], [b'a=b; c=d'])
        req = event(PREFACE + frame(1, 5, 1, GET + cookies))
        s = ServiceServer(2)
        s.start()
        with patch.object(s, 'respond', wraps=s.respond) as app:
            s.receive(req)
            check(app.call_args.args[2])
        c = ServiceClient(2)
        c.start()
        c.request(b'GET', b'/', [], b'')
        _, replies = c.receive(event(frame(4) + frame(1, 5, 1, b'\x88' + cookies)))
        check(replies[0][2])
        p = ServiceProxy(2, 2)
        p.start()
        fields = b'\x82\x87\x04\x05/item\x01\x0bexample.org' + cookies
        with patch.object(p.cache, 'exchange', wraps=p.cache.exchange) as cache:
            p.receive('down', event(PREFACE + frame(1, 5, 1, fields)))
            check(cache.call_args.args[3])
