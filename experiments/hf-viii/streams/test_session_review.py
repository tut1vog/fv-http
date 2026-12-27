"""Persistent wire sessions. The evaluator supplies clock and byte delivery only."""
from email.utils import formatdate
import unittest

from test_store_review import Channel, START, ONE, TWO, TAG, values
from client_session import SessionClient
from server_session import SessionServer
from proxy_session import SessionProxy

LEAP = b'Sat, 31 Dec 2016 23:59:60 GMT'
MIDNIGHT = b'Sun, 01 Jan 2017 00:00:00 GMT'
FIRST = (b'range', b'bytes=0-0')
LM = b'last-modified'
IMS = b'if-modified-since'
IUS = b'if-unmodified-since'
IR = b'if-range'


def date(offset):
    return formatdate(START + offset, usegmt=True).encode()


class Session(Channel):
    client_type = SessionClient
    server_type = SessionServer
    proxy_type = SessionProxy


class SessionReview(unittest.TestCase):
    def exercise(self, t):
        def send(at, verb, path, expected, fields=(), body=b'', steps=()):
            t.tick(at)
            number = len(t.replies)
            events = t.client.request(verb, path, list(fields), body, steps)
            t.send('down', events)
            t.flush()
            self.assertEqual(len(t.replies), number + 1)
            index, status, headers, data = t.replies[number]
            self.assertEqual((index, status, data), (number,) + expected, (at, verb, path))
            self.assertEqual(len(t.client.sections), number + 1)
            self.assertEqual(len(t.client.observed), number + 1)
            self.assertEqual(t.client.observed[-1], steps + (b'origin',) if path == b'/trace' else ())
            self.assertEqual(values(headers, b'date'), [date(at)], (at, path))
            if path == b'/clock':
                self.assertIn(b'no-store', b','.join(values(headers, b'cache-control')))
            return headers

        def check_read(at, expected, copy, contact):
            status, head, data, visited = t.exchange(at)
            self.assertEqual((status, data, t.client.current), expected + (copy,))
            self.assertEqual(visited, contact or t.proxy is None)
            self.assertEqual(t.client.sections[-1], [])
            self.assertEqual(t.client.observed[-1], ())
            return head

        item = b'/item'
        clock = b'/clock'
        self.assertEqual(values(check_read(0, (200, b'alpha'), b'alpha', True), TAG), [ONE])
        head = send(1, b'GET', clock, (200, b'abc'))
        self.assertEqual(values(head, LM), [LEAP])
        send(2, b'POST', b'/trace', (200, b''), steps=(b'origin', b'A'))
        self.assertEqual(values(send(3, b'GET', clock, (206, b'a'), [FIRST, (IR, LEAP)]),
                                b'content-range'), [b'bytes 0-0/3'])
        check_read(4, (304, b''), b'alpha', False)
        send(5, b'GET', clock, (200, b'abc'), [FIRST, (IR, MIDNIGHT)])
        send(6, b'GET', clock, (304, b''), [(IMS, LEAP)])
        send(7, b'PUT', clock, (200, b'ok'), [(IUS, LEAP)], b'Zyxw')
        send(8, b'PUT', clock, (412, b''), [(IUS, LEAP)], b'bad')
        send(9, b'POST', b'/trace', (200, b'\0x'), body=b'\0x', steps=(b'B', b'B', b'z'))
        check_read(10, (304, b''), b'alpha', True)
        changed = send(11, b'GET', clock, (200, b'Zyxw'), [(IMS, LEAP)])
        self.assertEqual(values(changed, LM), [date(7)])
        send(12, b'POST', item, (200, b'beta'), [(b'if-match', ONE)], b'beta')
        self.assertEqual(values(check_read(13, (200, b'beta'), b'beta', True), TAG), [TWO])
        send(14, b'HEAD', clock, (200, b''))
        head = send(15, b'GET', clock, (206, b'Z'), [FIRST, (IR, date(7))])
        self.assertEqual(values(head, b'content-range'), [b'bytes 0-0/4'])
        send(16, b'GET', b'/last', (200, b'/last'))
        self.assertEqual(t.server.observed, [(b'origin', b'A'), (b'B', b'B', b'z')])
        self.assertEqual(t.client.current, b'beta')
        self.assertEqual(len(t.replies), 17)

    def test_one_session(self):
        for down in (1, 2, 3):
            for up in (None, 1, 2, 3):
                for stride in (0, 1):
                    with self.subTest(down=down, up=up, stride=stride):
                        self.exercise(Session(down, up, stride))

    def test_credit_across_transactions(self):
        # 17 * 4095 > the initial HTTP/2 connection window. Exercise both
        # directions on each leg and intersperse local cache hits.
        for down, up in ((2, None), (2, 1), (2, 2), (2, 3), (1, 2), (3, 2)):
            with self.subTest(down=down, up=up):
                t = Session(down, up, 0)
                self.assertEqual(t.exchange(0)[2], b'alpha')
                for i in range(17):
                    t.tick(i + 1)
                    body = bytes([i])*4095
                    steps = (str(i).encode(), b'X')
                    t.send('down', t.client.request(b'POST', b'/trace', [], body, steps))
                    t.flush()
                    self.assertEqual(t.finals()[-1], (2*i + 1, 200, body))
                    self.assertEqual(t.client.observed[-1], steps + (b'origin',))
                    self.assertEqual(t.server.observed[-1], steps)
                    status, _, data, reached = t.exchange(i + 1)
                    self.assertEqual((status, data), (304, b''))
                    self.assertEqual(reached, up is None or i == 9)
                    self.assertEqual(t.client.current, b'alpha')
                self.assertEqual(len(t.replies), 35)
                self.assertEqual(len(t.client.sections), 35)
