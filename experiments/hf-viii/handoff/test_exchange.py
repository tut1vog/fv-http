"""End-to-end checks. Only transport slicing and delivery are provided here."""
from collections import deque
from itertools import product
import unittest

from client import Client
from proxy import Proxy
from server import Server

VERSIONS = (1, 2, 3)
PAIRS = tuple(product(VERSIONS, repeat=2))
OPEN = ("open", None)
FIN = ("fin", None)
RESET = ("reset", None)


class Channel:
    def __init__(self, down, up, allow, slice_size=0):
        self.down = Client(down)
        self.edge = Proxy(down, up)
        self.up = Server(up, allow)
        self.client = []
        self.server = []
        self.queue = deque()
        self.slice_size = slice_size
        self.delivered = 0
        self.links = {
            "client": ((self.edge, "down", "proxy"), self.client),
            "proxy": ((self.down, "wire", "client"), (self.up, "wire", "server")),
            "server": ((self.edge, "up", "proxy"), self.server),
        }

    def send(self, role, outputs):
        if len(outputs) != 2:
            raise AssertionError("wrong interface shape")
        for dest, events in zip(self.links[role], outputs):
            if isinstance(dest, list):
                dest.extend(events)
                continue
            for kind, data in events:
                if kind == "wire" and self.slice_size:
                    for i in range(0, len(data), self.slice_size):
                        self.queue.append((*dest, (kind, data[i:i+self.slice_size])))
                else:
                    self.queue.append((*dest, (kind, data)))

    def pump(self, role, outputs):
        self.send(role, outputs)
        while self.queue:
            obj, side, label, event = self.queue.popleft()
            self.delivered += 1
            if self.delivered > 50000:
                raise AssertionError("transport did not become idle")
            self.send(label, obj.receive(side, event))

    def start(self):
        self.pump("client", self.down.start())

    def from_client(self, event):
        self.pump("client", self.down.receive("app", event))

    def from_server(self, event):
        self.pump("server", self.up.receive("app", event))


def content(events):
    return b"".join(data for kind, data in events if kind == "data")


class Exchange(unittest.TestCase):
    def opened(self, down, up, width):
        c = Channel(down, up, True, width)
        c.start()
        self.assertEqual(c.server, [OPEN])
        self.assertEqual(c.client, [OPEN])
        return c

    def test_duplex(self):
        for (down, up), width in product(PAIRS, (0, 1, 13)):
            with self.subTest(down=down, up=up, width=width):
                c = self.opened(down, up, width)
                a, b = bytes(range(256)), b"\r\n\r\n\x00\xff"
                for x in (a, b, a[::-1]):
                    c.from_client(("data", x))
                    c.from_server(("data", x[::-1]))
                self.assertEqual(content(c.server), a + b + a[::-1])
                self.assertEqual(content(c.client), a[::-1] + b[::-1] + a)
                for events in (c.server, c.client):
                    self.assertTrue(all(k == "data" for k, _ in events[1:]))

    def test_refused(self):
        for (down, up), width in product(PAIRS, (0, 1)):
            with self.subTest(down=down, up=up, width=width):
                c = Channel(down, up, False, width)
                c.start()
                self.assertEqual(c.server, [])
                self.assertNotIn(OPEN, c.client)
                self.assertEqual(c.client.count(("refused", 403)), 1)

    def test_final_data(self):
        for (down, up), origin in product(PAIRS, (True, False)):
            with self.subTest(down=down, up=up, from_origin=origin):
                c = self.opened(down, up, 3)
                send = c.from_server if origin else c.from_client
                sink = c.client if origin else c.server
                send(("data", b"end"))
                send(FIN)
                self.assertEqual(content(sink), b"end")
                self.assertEqual(sink.count(FIN), 1)
                self.assertEqual(sink[-1], FIN)

    def test_reset(self):
        for (down, up), origin in product(PAIRS, (True, False)):
            with self.subTest(down=down, up=up, from_origin=origin):
                c = self.opened(down, up, 0)
                send = c.from_server if origin else c.from_client
                sink = c.client if origin else c.server
                if origin and up in (2, 3):
                    # The interface reports the protocol error separately.
                    # Turn the verified stream error into a transport reset.
                    with self.assertRaises(ValueError) as caught:
                        c.up.receive("app", RESET)
                    code = "CONNECT_ERROR" if up == 2 else "H3_CONNECT_ERROR"
                    self.assertEqual(caught.exception.args, ("stream", code))
                    c.pump("server", ([RESET], []))
                else:
                    send(RESET)
                self.assertTrue(any(e in (RESET, FIN) for e in sink))
                self.assertEqual(content(sink), b"")
