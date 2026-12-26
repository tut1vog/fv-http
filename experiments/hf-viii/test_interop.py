"""Independent, in-memory HF-VIII pilot oracle. No network or shared parser."""
import unittest

import client
import proxy
import server

AUTH = b"example.test"
PATH = b"/demo?part=1"
TAIL = b"GET /more HTTP/1.1\r\nHost: example.test\r\n\r\n"
NEXT = b"HTTP/1.1 204 No Content\r\n\r\n"
OK = b"HTTP/1.1 200 OK\r\n"
INFO = b"HTTP/1.1 103 Early Hints\r\n\r\n"
CHUNKS = b"1\r\na\r\n2\r\nbc\r\n0\r\n\r\n"
TE = b"Transfer-Encoding: chunked\r\n\r\n"
CL = b"Content-Length: 3\r\n\r\n"


def head(wire):
    lines, content = wire.split(b"\r\n\r\n", 1)
    first, *fields = lines.split(b"\r\n")
    headers = {}
    for f in fields:
        name, value = f.split(b":", 1)
        if not name or name.strip() != name:
            raise AssertionError("invalid field name")
        headers.setdefault(name.lower(), []).append(value.strip(b" \t"))
    return first, headers, content


class Pilot(unittest.TestCase):
    def test_direct_proxy_request(self):
        # RFC 9112 §§3.2, 3.2.2
        first, h, _ = head(client.request(b"GET", AUTH, PATH, b""))
        self.assertEqual(first, b"GET http://" + AUTH + PATH + b" HTTP/1.1")
        self.assertEqual(h[b"host"], [AUTH])

    def test_hop(self):
        # RFC 9110 §§7.6.1, 7.6.3 and RFC 9112 §§3.2.1-2
        wire = (b"GET http://example.test/demo?part=1 HTTP/1.1\r\nHost: example.test\r\n"
                b"Connection: Local-Flag\r\nLocal-Flag: 1\r\nX-Trace: alpha\r\n\r\n")
        out, tail = proxy.forward(wire + TAIL)
        self.assertEqual(tail, TAIL)
        line, fields, _ = head(out)
        self.assertEqual(line, b"GET " + PATH + b" HTTP/1.1")
        self.assertEqual(fields[b"host"], [AUTH])
        self.assertNotIn(b"local-flag", fields)
        self.assertEqual(fields[b"x-trace"], [b"alpha"])
        self.assertTrue(fields[b"via"])

    def test_client_boundaries(self):
        # RFC 9112 §§6.3, 7.1, 9.2
        for method, wire, code, body in [
            (b"GET", INFO + OK + CL + b"abc", 200, b"abc"),
            (b"GET", OK + TE + CHUNKS, 200, b"abc"),
            (b"HEAD", OK + CL, 200, b""),
            (b"GET", NEXT, 204, b""),
            (b"GET", b"HTTP/1.1 304 Not Modified\r\n" + CL, 304, b""),
        ]:
            with self.subTest(method=method, code=code, wire=wire):
                self.assertEqual(client.response(method, wire + NEXT), (code, body, NEXT))

    def test_relay(self):
        # RFC 9110 §15.2, RFC 9112 §6.3
        for method, wire, body in [(b"GET", OK + TE + CHUNKS, b"abc"),
                                   (b"HEAD", OK + CL, b"")]:
            with self.subTest(method=method):
                out, tail = proxy.relay(method, INFO + wire + NEXT)
                self.assertEqual(tail, NEXT)
                first, _, final = head(out)
                self.assertEqual(first.split()[1], b"103")
                self.assertEqual(head(final)[0].split()[1], b"200")
                self.assertTrue(head(final)[1][b"via"])
                self.assertEqual(client.response(method, out), (200, body, b""))

    def test_pipeline(self):
        # Application oracle is fixed separately from the HTTP contract.
        for m, body, expected in [(b"GET", b"", b"ok"), (b"HEAD", b"", b""),
                                  (b"POST", b"abc", b"abc"), (b"POST", b"a\x00b", b"a\x00b")]:
            with self.subTest(method=m, body=body):
                first = client.request(m, AUTH, PATH, body)
                second = client.request(b"GET", AUTH, b"/more", b"")
                upstream, tail = proxy.forward(first + second)
                self.assertEqual(tail, second)
                reply, tail = server.serve(upstream + TAIL)
                self.assertEqual(tail, TAIL)
                downstream, tail = proxy.relay(m, reply + NEXT)
                self.assertEqual(tail, NEXT)
                self.assertEqual(client.response(m, downstream + NEXT), (200, expected, NEXT))

    def test_chunked_request(self):
        wire = b"POST / HTTP/1.1\r\nHost: example.test\r\n" + TE + CHUNKS
        reply, tail = server.serve(wire + TAIL)
        self.assertEqual(tail, TAIL)
        self.assertEqual(client.response(b"POST", reply), (200, b"abc", b""))

    def test_absolute_at_origin(self):
        # RFC 9112 §3.2.2 covers origin servers as well as proxies.
        wire = b"GET http://example.test/demo HTTP/1.1\r\nHost: example.test\r\n\r\n"
        out, rest = server.serve(wire + TAIL)
        self.assertEqual(rest, TAIL)
        self.assertEqual(head(out)[0].split()[1], b"200")

    def test_quoted_extension(self):
        # RFC 9112 §7.1.1 and RFC 9110 §5.6.4
        chunk = b'1;note="a;b=c"\r\nx\r\n0\r\n\r\n'
        out, rest = proxy.relay(b"GET", OK + TE + chunk + NEXT)
        self.assertEqual(rest, NEXT)
        self.assertEqual(client.response(b"GET", out), (200, b"x", b""))
        post = b"POST http://example.test/ HTTP/1.1\r\nHost: example.test\r\n"
        req, rest = proxy.forward(post + TE + chunk + TAIL)
        self.assertEqual(rest, TAIL)
        reply, rest = server.serve(req)
        self.assertEqual(rest, b"")
        self.assertEqual(client.response(b"POST", reply), (200, b"x", b""))

    def test_continue_order(self):
        # This complete-buffer example elects to send 100. Timing is unobserved.
        msg = (b"POST http://example.test/ HTTP/1.1\r\nHost: example.test\r\n"
               b"Expect: 100-continue\r\n" + CL + b"abc")
        req, _ = proxy.forward(msg)
        reply, _ = server.serve(req)
        out, tail = proxy.relay(b"POST", reply + NEXT)
        self.assertEqual(tail, NEXT)
        first, _, final = head(out)
        self.assertEqual(first.split()[1], b"100")
        self.assertEqual(head(final)[0].split()[1], b"200")
        self.assertEqual(client.response(b"POST", out), (200, b"abc", b""))

    def test_server_host(self):
        # RFC 9112 §3.2
        out, _ = server.serve(b"GET / HTTP/1.1\r\n\r\n")
        self.assertEqual(head(out)[0].split()[1], b"400")


if __name__ == "__main__":
    unittest.main()
