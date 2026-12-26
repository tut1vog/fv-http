"""Black-box association checks. RFC 9112 §§9.2,9.3.2."""
from itertools import permutations
import unittest

from test_independent import Client, Proxy, h2, h3, tcp, pieces


def hints(v, i):
    if v == 2:
        return tcp(h2(1, 4, 2*i+1, b'\x08\x03103'))
    return (4*i, h3(1, b'\0\0\xd8'), 'open')


def terminal(v, i, failed):
    if failed:
        if v == 2:
            return tcp(h2(3, 0, 2*i+1, b'\0\0\0\x08'))
        return (4*i, b'', 'reset')
    # Same status and size on every stream. Different ordered field values and body.
    content = bytes([65+i])
    if v == 2:
        literal = b'\0\x01x\x01'
        fields = b'\x88' + literal + content + literal + b'z'
        return tcp(h2(1, 4, 2*i+1, fields) + h2(0, 1, 2*i+1, content))
    literal = b'\x21x\x01'
    fields = b'\0\0\xd9' + literal + content + literal + b'z'
    return (4*i, h3(1, fields) + h3(0, content), 'fin')


class QueueReview(unittest.TestCase):
    def exercise(self, v, order, fault):
        client = Client(1)
        proxy = Proxy(1, v)
        client.start()
        proxy.start()
        proxy.receive('up', tcp(h2(4)) if v == 2 else (3, b'\0' + h3(4, b''), 'open'))
        for i in range(3):
            req = client.request(b'GET', b'/' + bytes([65+i]), [], b'')
            for event in req:
                proxy.receive('down', event)
        replies = []

        def feed(event):
            for part in pieces(event):
                for raw in proxy.receive('up', part)[0]:
                    for e in pieces(raw):
                        _, out = client.receive(e)
                        for index, status, fields, body in out:
                            replies.append((index, status, [x for k, x in fields if k.lower() == b'x'], body))

        # Hold all hints except those for the current head of the pipeline.
        for i in reversed(order):
            feed(hints(v, i))
        self.assertEqual(replies, [(0, 103, [], b'')])
        complete = set()
        for i in order:
            feed(terminal(v, i, i == fault))
            complete.add(i)
            expected = []
            for j in range(3):
                expected.append((j, 103, [], b''))
                if j not in complete:
                    break
                tag = bytes([65+j])
                expected.append((j, 502, [], b'') if j == fault else (j, 200, [tag, b'z'], tag))
            self.assertEqual(replies, expected)

    def test_release_prefixes(self):
        for v in (2, 3):
            for order in permutations(range(3)):
                for fault in (None, 0, 1, 2):
                    with self.subTest(v=v, order=order, fault=fault):
                        self.exercise(v, order, fault)
