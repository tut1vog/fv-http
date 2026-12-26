"""Evaluator. Real octets in both directions, with no live sockets."""
from collections import deque
import unittest

from client import Client
from server import Server

HOST = b"example.org"
EOL = b"\r\n\r\n"
CONTINUE = b"HTTP/1.1 100 Continue" + EOL


def payload(events, label="send"):
    return b"".join(e[1] for e in events if e[0] == label)


class Session:
    def __init__(self, relay, width):
        self.client = Client()
        self.server = Server()
        if relay:
            from proxy import Proxy
            self.proxy = Proxy()
        else:
            self.proxy = None
        self.width = width
        self.queue = deque()
        self.trace = []

    def request(self, method, path, **options):
        return self.client.request(method, HOST, path, proxy=bool(self.proxy), **options)

    def run(self, data):
        self.queue.append(("client", ("send", data)))
        edges = {("client", "send"): "down" if self.proxy else "server",
                 ("server", "send"): "up" if self.proxy else "client",
                 ("up", "up"): "server", ("down", "up"): "server",
                 ("up", "down"): "client", ("down", "down"): "client"}
        readers = {"client": self.client.feed, "server": self.server.feed}
        if self.proxy:
            readers.update(down=self.proxy.down, up=self.proxy.up)
        while self.queue:
            source, event = self.queue.popleft()
            self.trace.append((source, event))
            if len(self.trace) > 10000:
                raise AssertionError("exchange failed to settle")
            if event[0] == "error":
                raise AssertionError((source, event))
            target = edges.get((source, event[0]))
            if target is None:
                continue
            wire = event[1]
            step = self.width or len(wire) or 1
            for i in range(0, len(wire), step):
                for out in readers[target](wire[i:i + step]):
                    self.queue.append((target, out))

    def events(self, label):
        return [e for _, e in self.trace if e[0] == label]


class Exchange(unittest.TestCase):
    def sessions(self):
        for relay in [False, True]:
            for width in [None, 1, 7]:
                yield Session(relay, width)

    def test_route_pipeline_and_reuse(self):
        for s in self.sessions():
            one = s.request(b"GET", b"/a?x=%2F")
            two = s.request(b"HEAD", b"/b")
            s.run(one + two)
            s.run(s.request(b"GET", b"/c"))
            self.assertEqual(s.events("reply"), [
                ("reply", 200, HOST + b" /a?x=%2F"),
                ("reply", 200, b""), ("reply", 200, HOST + b" /c")])
            self.assertEqual([e[2] for e in s.events("request")], [HOST] * 3)

    def test_expect_and_next(self):
        for chunked in [False, True]:
            for s in self.sessions():
                body = b"a\x00\r\n\xff"
                head = s.request(b"POST", b"/", body=body, expect=True, chunked=chunked)
                self.assertTrue(head.endswith(EOL))
                s.run(head)
                self.assertEqual(s.events("info"), [("info", 100)])
                self.assertEqual(s.events("request"), [("request", b"POST", HOST, b"/", body)])
                self.assertLess(s.trace.index(("client", ("info", 100))),
                                s.trace.index(("server", s.events("request")[0])))
                s.run(s.request(b"GET", b"/after"))
                self.assertEqual(s.events("reply"), [("reply", 200, body),
                                                     ("reply", 200, HOST + b" /after")])

    def test_early_final(self):
        for s in self.sessions():
            head = s.request(b"POST", b"/reject", body=b"queued", expect=True)
            s.run(head)
            self.assertEqual(s.events("request"), [])
            self.assertEqual(s.events("reply"), [("reply", 403, b"")])
            self.assertEqual([e[1] for src, e in s.trace if src == "client" and e[0] == "send"], [head])
            self.assertEqual(s.client.tick(), [])

    def test_finish(self):
        for s in self.sessions():
            s.run(s.request(b"GET", b"/last", close=True))
            self.assertEqual(s.events("reply"), [("reply", 200, HOST + b" /last")])
            self.assertIn(("client", ("close",)), s.trace)
            with self.assertRaises(ValueError):
                s.request(b"GET", b"/later")


class Endpoints(unittest.TestCase):
    def test_deadline(self):
        c = Client()
        c.request(b"POST", HOST, b"/", b"late", expect=True)
        self.assertEqual(c.feed(b"HTTP/1.1 103 Early Hints" + EOL), [("info", 103)])
        self.assertEqual(c.tick(), [("send", b"late")])
        self.assertEqual(c.tick(), [])
        self.assertEqual(c.feed(CONTINUE), [("info", 100)])
        self.assertEqual(c.feed(b"HTTP/1.1 204 No Content" + EOL), [("reply", 204, b"")])

    def test_informational_splits(self):
        wire = (b"HTTP/1.1 103 Early Hints" + EOL) * 3 + b"HTTP/1.1 204 Empty" + EOL
        for cut in range(len(wire) + 1):
            c = Client()
            c.request(b"GET", HOST, b"/")
            self.assertEqual(c.feed(wire[:cut]) + c.feed(wire[cut:]),
                             [("info", 103)] * 3 + [("reply", 204, b"")])

    def test_eof(self):
        for end in ("fin", "lost"):
            c = Client()
            c.request(b"GET", HOST, b"/")
            self.assertEqual(c.feed(b"HTTP/1.1 200 OK" + EOL + b"last"), [])
            events = c.feed(b"", end)
            self.assertEqual(("reply", 200, b"last") in events, end == "fin")
            self.assertIn(("close",), events)

    def test_short_response(self):
        for end in ("fin", "lost"):
            c = Client()
            c.request(b"GET", HOST, b"/")
            result = c.feed(b"HTTP/1.1 200 OK\r\nContent-Length: 8" + EOL + b"short", end)
            self.assertIn("error", [e[0] for e in result])
            self.assertNotIn("reply", [e[0] for e in result])

    def test_refusal_after_continue(self):
        s = Server()
        h = b"POST / HTTP/1.1\r\nHost: example.org\r\nExpect: 100-continue\r\nContent-Length: 5" + EOL
        self.assertEqual(payload(s.feed(h)), CONTINUE)
        result = s.feed(b"abc", "fin")
        self.assertTrue(payload(result).startswith(b"HTTP/1.1 400 "))
        self.assertIn(("close",), result)
        self.assertNotIn("request", [e[0] for e in result])

    def test_host_at_header_end(self):
        s = Server()
        bad = b"POST / HTTP/1.1\r\nContent-Length: 9" + EOL
        result = s.feed(bad)
        self.assertTrue(payload(result).startswith(b"HTTP/1.1 400 "))
        self.assertIn(("close",), result)
