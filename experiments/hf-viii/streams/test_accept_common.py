"""RFC 9110 §§6.6.1, 10.1.1 and 13 on the integrated service."""
import unittest
from test_service_review import Service, persistent, values


def split_post(events, version):
    (sid, raw, end), = events
    # Split immediately after the header section, before any DATA frame.
    if version == 1:
        cut = raw.index(b'\r\n\r\n') + 4
    elif version == 2:
        cut = 9 + int.from_bytes(raw[:3], 'big')
    else:
        width = 1 << (raw[1] >> 6)
        cut = 1 + width + (int.from_bytes(raw[1:1+width], 'big') & ((1 << (8*width-2))-1))
    return [(sid, raw[:cut], 'open')], [(sid, raw[cut:], end)]


class CommonReview(unittest.TestCase):
    def test_wait_for_continue(self):
        for down in (1, 2, 3):
            for up in (None, 1, 2, 3):
                for path in (b'/echo', b'/item'):
                    with self.subTest(down=down, up=up, path=path):
                        t = Service(down, up, 1)
                        events = t.client.request(b'POST', path, [(b'expect', b'100-continue')], b'abc')
                        headers, body = split_post(events, down)
                        t.deliver('down', headers)
                        self.assertEqual([r[1] for r in t.replies], [100])
                        self.assertGreater(t.counts.get('origin', 0), 0)
                        t.deliver('down', body)
                        self.assertEqual(t.finals(), [(0, 200, b'abc')])
                        t.ask(b'GET', path)
                        t.flush()
                        self.assertEqual(t.finals()[-1], (1, 200, b'abc' if path == b'/item' else path))

    def test_untagged_representation(self):
        for down in (1, 2, 3):
            for up in (None, 1, 2, 3):
                for path in (b'/ordinary', b'/trace', b'/clock'):
                    with self.subTest(down=down, up=up, path=path):
                        t = Service(down, up, 1)
                        for i, (field, tag, status) in enumerate((
                                (b'if-none-match', b'*', 304), (b'if-match', b'"x"', 412),
                                (b'if-match', b'*', 200), (b'if-none-match', b'"x"', 200))):
                            t.ask(b'HEAD' if i in (1, 2) else b'GET', path, fields=[(field, tag)])
                            t.flush()
                            index, code, fields, _ = t.replies[-1]
                            self.assertEqual((index, code), (i, status))
                            self.assertEqual(values(fields, b'date'), [persistent.date(0)])

    def test_date_on_client_error(self):
        t = Service(1, None, 0)
        for event in t.server.receive((None, b'GET / HTTP/1.1\r\n\r\n', 'open')):
            if event[1].startswith(b'HTTP/1.1 400 '):
                self.assertIn(b'\r\ndate: ' + persistent.date(0).lower(), event[1].lower())
                return
        self.fail('missing response')
