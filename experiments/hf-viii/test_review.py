"""Independent buffered HTTP/1.1 review. Run with python3 -B test_review.py."""
import unittest

import client
import proxy
import server


class Review(unittest.TestCase):
    def exchange(self, method, wire, expected):
        upstream, tail = proxy.forward(wire)
        self.assertEqual(tail, b"")
        reply, tail = server.serve(upstream)
        self.assertEqual(tail, b"")
        downstream, tail = proxy.relay(method, reply)
        self.assertEqual(tail, b"")
        self.assertEqual(client.response(method, downstream), (200, expected, b""))
        return upstream, downstream

    def test_query(self):
        req = client.request(b"GET", b"example.org:8080", b"?q=a%2Fb", b"")
        self.assertTrue(req.startswith(b"GET http://example.org:8080/?q=a%2Fb HTTP/1.1\r\n"))
        self.assertIn(b"host:example.org:8080", req.lower().splitlines())
        self.assertEqual(client.response(b"GET", server.serve(req)[0]), (200, b"ok", b""))
        sent, _ = self.exchange(b"GET", req, b"ok")
        self.assertEqual(sent.splitlines()[0], b"GET /?q=a%2Fb HTTP/1.1")
        self.assertIn(b"host:example.org:8080", sent.lower().splitlines())

    def test_binary(self):
        data = b"\x00\r\n\xff"
        req = client.request(b"POST", b"example.org", b"/echo", data)
        sent, reply = self.exchange(b"POST", req, data)
        for message in (req, sent, reply):
            self.assertIn(b"content-length:4", message.lower().splitlines())

    def test_head_then_get(self):
        def respond(method):
            request = client.request(method, b"example.org", b"/", b"")
            return server.serve(proxy.forward(request)[0])[0]

        head, get = respond(b"HEAD"), respond(b"GET")
        first, rest = proxy.relay(b"HEAD", head + get)
        self.assertEqual(rest, get)
        self.assertIn(b"content-length:2", first.lower().splitlines())
        second, rest = proxy.relay(b"GET", rest)
        self.assertEqual(rest, b"")
        self.assertEqual(client.response(b"HEAD", first + second), (200, b"", second))
        self.assertEqual(client.response(b"GET", second), (200, b"ok", b""))

    def test_hop(self):
        req = (b"GET http://example.org/ HTTP/1.1\r\nHost: example.org\r\n"
               b"Connection: X-Local\r\nx-local: here\r\nX-End: keep\r\n\r\n")
        sent, reply = self.exchange(b"GET", req, b"ok")
        self.assertNotIn(b"x-local", sent.lower())
        self.assertNotIn(b"connection:", sent.lower())
        self.assertIn(b"x-end:keep", sent.lower().splitlines())
        for message in (sent, reply):
            self.assertIn(b"via:1.1 hf-proxy", message.lower().splitlines())

    def test_receive_single_empty_list_member(self):
        # RFC 9110 §5.6.1.2 recipient requirement only.
        framing = b"Transfer-Encoding: chunked,\r\n\r\n2\r\nok\r\n0\r\n\r\n"
        request = b"POST http://example.org/ HTTP/1.1\r\nHost: example.org\r\n" + framing
        response = b"HTTP/1.1 200 OK\r\n" + framing
        self.assertEqual(client.response(b"POST", server.serve(request)[0]), (200, b"ok", b""))
        self.assertEqual(client.response(b"GET", response), (200, b"ok", b""))
        with self.subTest(direction="forward"):
            self.exchange(b"POST", request, b"ok")
        with self.subTest(direction="relay"):
            reply, tail = proxy.relay(b"GET", response)
            self.assertEqual(tail, b"")
            self.assertEqual(client.response(b"GET", reply), (200, b"ok", b""))

    def test_chunk_extension(self):
        framing = (b'Transfer-Encoding: Chunked\r\n\r\n'
                   b'1;note="a;b"\r\na\r\n2\r\nbc\r\n0\r\n\r\n')
        req = b"POST http://example.org/ HTTP/1.1\r\nHost: example.org\r\n" + framing
        self.exchange(b"POST", req, b"abc")
        response = b"HTTP/1.1 200 OK\r\n" + framing
        reply, tail = proxy.relay(b"GET", response)
        self.assertEqual(tail, b"")
        for message in (response, reply):
            self.assertEqual(client.response(b"GET", message), (200, b"abc", b""))


if __name__ == "__main__":
    unittest.main()
