"""RFC 9114/9204 service checks using independent, short field sections."""
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.append(str(Path(__file__).resolve().parents[1] / 'cache'))
from client_service import ServiceClient
from proxy_service import ServiceProxy
from server_service import ServiceServer

# RFC 9204 Appendix A. GET, https, :authority literal, :path literal.
REQUEST = b'\xd1\xd7\x50\x0bexample.org\x51\x05/item'
OK = b'\xd9'
COOKIES = b'\x55\x03a=1\x55\x03b=2'
ROLES = ('client', 'server', 'down', 'up')


def headers(lines, prefix=b'\0\0'):
    section = prefix + lines
    assert len(section) < 64
    return bytes((1, len(section))) + section


def receiver(role):
    if role == 'client':
        obj = ServiceClient(3)
        obj.start()
        obj.request(b'GET', b'/item', [], b'')
        return obj.receive
    if role == 'server':
        obj = ServiceServer(3)
        obj.start()
        return obj.receive
    obj = ServiceProxy(3, 3)
    obj.start()
    if role == 'up':
        obj.receive('down', (0, headers(REQUEST), 'fin'))
    return lambda event: obj.receive(role, event)


class Acceptance(unittest.TestCase):
    def fault(self, receive, event, code, scope='connection'):
        with self.assertRaises(ValueError) as raised:
            receive(event)
        words = ' '.join(map(str, raised.exception.args)).split()
        self.assertIn(code, words)
        self.assertIn(scope, words)
        if scope == 'stream':
            self.assertTrue(str(event[0]) in words or f"stream={event[0]}" in words)

    def test_control(self):
        for role in ROLES:
            sid = 3 if role in ('client', 'up') else 2
            for wire, error in [
                (b'\0\x21\0', 'H3_MISSING_SETTINGS'),
                (b'\0\4\2\2\0', 'H3_SETTINGS_ERROR'),
                (b'\0\4\1\x21', 'H3_FRAME_ERROR'),
                (b'\0\4\0\4\0', 'H3_FRAME_UNEXPECTED'),
                (b'\0\4\0\7\1\0\7\1\4', 'H3_ID_ERROR'),
            ]:
                with self.subTest(role=role, wire=wire):
                    self.fault(receiver(role), (sid, wire, 'open'), error)

    def test_extensions_and_critical_streams(self):
        for role in ROLES:
            sid = 3 if role in ('client', 'up') else 2
            for kind in (0, 2, 3):
                with self.subTest(role=role, kind=kind):
                    read = receiver(role)
                    read((sid + 4, b'\x21anything', 'fin'))
                    read((sid + 8, b'\x40', 'fin'))
                    wire = b'\0\4\2\x21\0\x21\0' if not kind else bytes([kind])
                    for n in wire:
                        read((sid, bytes([n]), 'open'))
                    self.fault(read, (sid, b'', ('reset', 256)), 'H3_CLOSED_CRITICAL_STREAM')
                    read = receiver(role)
                    read((sid, wire, 'open'))
                    self.fault(read, (sid+4, wire, 'open'), 'H3_STREAM_CREATION_ERROR')

    def test_request_stream(self):
        for role in ROLES:
            lines = OK if role in ('client', 'up') else REQUEST
            for wire, error, scope in [
                (b'\0\0', 'H3_FRAME_UNEXPECTED', 'connection'),
                (headers(lines) + headers(b'') + b'\0\0', 'H3_FRAME_UNEXPECTED', 'connection'),
                (b'\1\2\0', 'H3_FRAME_ERROR', 'connection'),
                (headers(b'\xff\x24'), 'QPACK_DECOMPRESSION_FAILED', 'connection'),
                (headers(lines, b'\0\x80'), 'QPACK_DECOMPRESSION_FAILED', 'connection'),
                (headers(lines + b'\x21X\0'), 'H3_MESSAGE_ERROR', 'stream'),
                (headers(lines + b'\x54\x011'), 'H3_MESSAGE_ERROR', 'stream'),
            ]:
                with self.subTest(role=role, wire=wire):
                    self.fault(receiver(role), (0, wire, 'fin'), error, scope)

    def test_integer_scope(self):
        for role in ROLES:
            lines = OK if role in ('client', 'up') else REQUEST
            sid = 3 if role in ('client', 'up') else 2
            with self.subTest(role=role, location='request'):
                # Positive Delta Base, no dynamic references. 2**61 is supported.
                receiver(role)((0, headers(lines, b'\0\x7f\x81' + b'\xff'*7 + b'\x1f'), 'fin'))
                wire = headers(lines, b'\0\x7f' + b'\x80'*9 + b'\1')
                self.fault(receiver(role), (0, wire, 'fin'), 'QPACK_DECOMPRESSION_FAILED', 'stream')
            for tag, error in [(b'\2\x3f', 'QPACK_ENCODER_STREAM_ERROR'),
                               (b'\3\x7f', 'QPACK_DECODER_STREAM_ERROR')]:
                with self.subTest(role=role, location=error):
                    self.fault(receiver(role), (sid, tag + b'\x80'*9 + b'\1', 'open'), error)

    def test_cookie_export(self):
        def check(fields):
            self.assertEqual([v for k, v in fields if k == b'cookie'], [b'a=1; b=2'])

        req = (0, headers(REQUEST + COOKIES), 'fin')
        with self.subTest(role='server'):
            server = ServiceServer(3)
            server.start()
            with patch.object(server, 'respond', wraps=server.respond) as app:
                server.receive(req)
                check(app.call_args.args[2])
        with self.subTest(role='client'):
            _, replies = receiver('client')((0, headers(OK + COOKIES), 'fin'))
            check(replies[0][2])
        with self.subTest(role='cache'):
            proxy = ServiceProxy(3, 3)
            proxy.start()
            with patch.object(proxy.cache, 'exchange', wraps=proxy.cache.exchange) as cache:
                proxy.receive('down', req)
                check(cache.call_args.args[3])
        with self.subTest(role='http1'):
            proxy = ServiceProxy(3, 1)
            proxy.start()
            _, out = proxy.receive('down', req)
            wire = b''.join(data for _, data, _ in out).lower()
            self.assertEqual([line for line in wire.split(b'\r\n') if line.startswith(b'cookie:')],
                             [b'cookie: a=1; b=2'])


if __name__ == '__main__':
    unittest.main()
