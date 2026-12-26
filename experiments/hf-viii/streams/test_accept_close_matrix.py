"""RFC 9112 §9.6 peer close on an informational response."""
import unittest

from test_accept_h1 import GET, OK, ONE, client, gateway, tcp, wire


class InformationalClose(unittest.TestCase):
    def test_close_with_pipelined_requests(self):
        final = OK + ONE + b'x'
        fin = tcp(b'', 'fin')
        for status in (100, 102, 103, 199):
            info = b'HTTP/1.1 %d Info\r\nConnection: X, ClOsE\r\n\r\n' % status
            for cut in range(len(info)):
                for extra in (b'', final):
                    with self.subTest(status=status, cut=cut, coalesced=bool(extra)):
                        c = client()
                        c.request(b'GET', b'/next', [], b'')
                        p = gateway()
                        p.receive('down', tcp(GET + GET))
                        if cut:
                            prefix = tcp(info[:cut])
                            self.assertEqual(c.receive(prefix), ([], []))
                            self.assertEqual(p.receive('up', prefix), ([], []))

                        incoming = tcp(info[cut:] + extra)
                        events, replies = c.receive(incoming)
                        self.assertEqual(events, [fin])
                        self.assertEqual([(i, code) for i, code, _, _ in replies], [(0, status)])
                        down, up = p.receive('up', incoming)
                        self.assertEqual(up, [fin])
                        # This gateway fails both unanswered slots locally.
                        self.assertEqual(wire(down).count(b'HTTP/1.1 502 '), 2)
                        self.assertNotIn(b'HTTP/1.1 200 ', wire(down))

                        late = tcp(final, 'fin')
                        self.assertEqual(p.receive('up', late), ([], []))
                        self.assertEqual(c.receive(late), ([], []))


if __name__ == '__main__':
    unittest.main()
