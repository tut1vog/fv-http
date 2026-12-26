"""Independent RFC 9113 §§5.2, 6.9 checks at the transport boundary."""
import unittest
from test_independent import Client, Server, Proxy, MAGIC, HP_GET, h2, tcp, frames, wire
from test_channels import Transport


def resize(n):
    return h2(4, payload=b'\0\4' + n.to_bytes(4, 'big'))


def grant(i, n):
    return h2(8, 0, i, n.to_bytes(4, 'big'))


def sender(role, size=4):
    # For overflow, exhaust connection credit with one byte still pending.
    setting = resize(3 if size == 4 else size)
    body = (b'abcd' * (size // 4))
    cl = str(size).encode()
    head = b'POST / HTTP/1.1\r\nHost: example.org\r\nContent-Length: ' + cl + b'\r\n\r\n'
    req = h2(1, 4, 1, b'\x83' + HP_GET[1:]) + b''.join(
        h2(0, int(i + 16384 >= size), 1, body[i:i+16384]) for i in range(0, size, 16384))
    def deliver(receive):
        initial = receive(tcp(MAGIC + setting + req[:40000]))
        if len(req) <= 40000:
            return initial
        # A 65536-byte upload must wait for both grants before the last byte.
        for sid in (0, 1):
            assert any(k == 8 and i == sid and int.from_bytes(pl, 'big') > 0
                       for k, _, i, pl in frames(wire(initial)))
        return initial + receive(tcp(req[40000:]))

    if role == 'client':
        c = Client(2)
        c.start()
        c.receive(tcp(setting))
        return c.request(b'POST', b'/', [], body), lambda data: c.receive(tcp(data))[0]
    if role == 'server':
        s = Server(2)
        s.start()
        return deliver(s.receive), lambda data: s.receive(tcp(data))
    if role == 'down':
        p = Proxy(2, 1)
        p.start()
        deliver(lambda e: p.receive('down', e)[0])
        first = p.receive('up', tcp(b'HTTP/1.1 200 OK\r\nContent-Length: ' + cl + b'\r\n\r\n' + body))
        return first[0], lambda data: p.receive('down', tcp(data))[0]
    p = Proxy(1, 2)
    p.start()
    p.receive('up', tcp(setting))
    return p.receive('down', tcp(head + body))[1], lambda data: p.receive('up', tcp(data))[1]


def data(events):
    return [f for f in frames(wire(events)) if f[0] == 0]


class FlowReview(unittest.TestCase):
    roles = ('client', 'server', 'down', 'up')

    def test_debt_and_control(self):
        for role in self.roles:
            with self.subTest(role=role):
                first, receive = sender(role)
                self.assertEqual(data(first), [(0, 0, 1, b'abc')])
                # -3, then -1, then 0. Connection credit cannot repair stream debt.
                raw = resize(0) + grant(0, 10) + grant(1, 2) + resize(1) + h2(6, payload=b'abcdefgh')
                out = [e for b in raw for e in receive(bytes([b]))]
                self.assertFalse(data(out))
                self.assertIn((6, 1, 0, b'abcdefgh'), list(frames(wire(out))))
                self.assertEqual(data(receive(grant(1, 0x80000001))), [(0, 1, 1, b'd')])

    def test_connection_overflow(self):
        for role in self.roles:
            with self.subTest(role=role):
                _, receive = sender(role)
                with self.assertRaisesRegex(ValueError, '(?=.*connection)(?=.*FLOW_CONTROL_ERROR)'):
                    receive(grant(0, 0x7fffffff))

    def test_maximum_grant(self):
        for role in self.roles:
            with self.subTest(role=role):
                _, receive = sender(role)
                # Reach zero from debt before granting exactly the maximum.
                receive(resize(2))
                self.assertFalse(data(receive(grant(1, 1))))
                out = receive(grant(1, 0x7fffffff))
                self.assertEqual(data(out), [(0, 1, 1, b'd')])

    def test_shared_connection(self):
        for down, up in [(2, None), (2, 2), (2, 3), (3, 2), (1, 2), (2, 1)]:
            with self.subTest(down=down, up=up):
                t = Transport(down, up, 3079)
                bodies = [bytes([i]) * size for i, size in enumerate((70003, 65535, 65536))]
                for body in bodies:
                    t.ask(b'POST', b'/echo', body)
                t.flush()
                self.assertEqual(sorted((i, code, len(b)) for i, code, b in t.finals()),
                                 [(i, 200, len(b)) for i, b in enumerate(bodies)])
                for i, _, b in t.finals():
                    self.assertTrue(b == bodies[i])

    def test_stream_overflow(self):
        # Hold the last byte on the connection window. The stream still
        # has one byte of credit, so a single maximum grant overflows it.
        for role in self.roles:
            with self.subTest(role=role):
                first, receive = sender(role, 65536)
                self.assertEqual(sum(len(f[3]) for f in data(first)), 65535)
                out = receive(grant(1, 0x7fffffff))
                self.assertIn((3, 0, 1, (3).to_bytes(4, 'big')), list(frames(wire(out))))
                ping = receive(h2(6, payload=b'survives'))
                self.assertIn((6, 1, 0, b'survives'), list(frames(wire(ping))))
