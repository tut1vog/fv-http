"""Black-box transport for the HF-only implementers. No HTTP parser here."""
from collections import deque
import unittest

from client import Client
from server import Server
from proxy import Proxy


def fragments(event, stride):
    sid, data, end = event
    assert end in ("open", "fin", "reset") and isinstance(data, bytes)
    if not stride or not data:
        yield event
        return
    for i in range(0, len(data), stride):
        final = i + stride >= len(data)
        yield sid, data[i:i + stride], end if final else "open"


class Transport:
    """A FIFO per channel. TCP and each ordered QUIC stream preserve bytes."""

    def __init__(self, downstream, upstream=None, stride=0):
        self.stride = stride
        self.upstream = upstream or downstream
        self.client = Client(downstream)
        self.server = Server(self.upstream)
        self.proxy = Proxy(downstream, upstream) if upstream else None
        self.inbox = deque()
        self.held = []
        self.replies = []
        self.counts = {}
        self.send("down", self.client.start())
        self.send("up", self.server.start())
        if self.proxy:
            self.relay(self.proxy.start())
        self.flush()

    def send(self, side, events):
        if not self.proxy:
            side = {"down": "origin", "up": "client"}.get(side, side)
        for event in events:
            for piece in fragments(event, self.stride):
                self.inbox.append((side, piece))

    def relay(self, pair):
        client, origin = pair
        self.send("client", client)
        self.send("origin", origin)

    def ask(self, method, path, body=b"", fields=()):
        self.send("down", self.client.request(method, path, list(fields), body))

    def flush(self, hold=None):
        for _ in range(100000):
            if not self.inbox:
                return
            side, event = self.inbox.popleft()
            if hold and hold(side, event):
                self.held.append((side, event))
                continue
            self.counts[side] = self.counts.get(side, 0) + 1
            if side == "client":
                control, replies = self.client.receive(event)
                self.replies.extend(replies)
                self.send("down", control)
            elif side == "origin":
                self.send("up", self.server.receive(event))
            else:
                self.relay(self.proxy.receive(side, event))
        raise AssertionError("transport failed to quiesce")

    def resume(self):
        self.inbox.extend(self.held)
        self.held.clear()
        self.flush()

    def finals(self):
        return [(i, status, content) for i, status, fields, content in self.replies
                if status >= 200]


CASES = [
    (b"GET", b"/a?x=1&x=2", b""),
    (b"HEAD", b"/head", b""),
    (b"POST", b"/receive", b"post\x00\r\n\xff"),
    (b"GET", b"//path/%2F?u=9", b""),
]


class Channels(unittest.TestCase):
    def check_pair(self, downstream, upstream, stride, concurrent):
        channel = Transport(downstream, upstream, stride)
        expected = []
        for number, (method, path, body) in enumerate(CASES):
            channel.ask(method, path, body, [(b"x-sequence", str(number).encode())])
            result = path if method == b"GET" else body
            expected.append((number, 200, result))
            if not concurrent:
                channel.flush()
                self.assertEqual(channel.finals(), expected)
        channel.flush()
        actual = channel.finals()
        self.assertEqual(actual if downstream == 1 else sorted(actual), expected)

    def test_direct(self):
        for version in (1, 2, 3):
            for stride in (0, 1, 7):
                with self.subTest(version=version, stride=stride):
                    self.check_pair(version, None, stride, False)

    def test_pairs(self):
        for upstream in (1, 2, 3):
            for downstream in (1, 2, 3):
                for stride in (0, 1, 7):
                    for concurrent in (False, True):
                        with self.subTest(down=downstream, up=upstream,
                                          stride=stride, concurrent=concurrent):
                            self.check_pair(downstream, upstream, stride, concurrent)

    def test_window(self):
        data = bytes(range(256)) * 275
        for down in (1, 2, 3):
            for up in (1, 2, 3):
                with self.subTest(down=down, up=up):
                    channel = Transport(down, up, 4000)
                    channel.ask(b"POST", b"/echo", data)
                    channel.flush()
                    self.assertEqual(channel.finals(), [(0, 200, data)])

    def test_expect(self):
        # This delivery schedule triggers an interim response in these
        # implementations. Other schedules can legitimately omit it.
        for down in (1, 2, 3):
            for up in (1, 2, 3):
                with self.subTest(down=down, up=up):
                    channel = Transport(down, up, 3)
                    channel.ask(b"POST", b"/echo", b"xyz", [(b"expect", b"100-continue")])
                    channel.flush()
                    self.assertEqual([(i, status, body) for i, status, _, body in channel.replies],
                                     [(0, 100, b""), (0, 200, b"xyz")])

    def test_out_of_order_upstream(self):
        # Deliver the second QUIC stream before the first, as allowed by
        # the transport. HTTP/1.1 replies still have to be in request order.
        channel = Transport(1, 3, 3)
        channel.ask(b"GET", b"/first")
        channel.ask(b"GET", b"/second")
        channel.flush(lambda side, event: side == "up" and event[0] == 0)
        self.assertTrue(channel.held)
        self.assertEqual(channel.finals(), [])
        channel.resume()
        self.assertEqual(channel.finals(), [(0, 200, b"/first"), (1, 200, b"/second")])


if __name__ == "__main__":
    unittest.main()
