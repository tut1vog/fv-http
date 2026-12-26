"""Strict RFC 9113 §6.9.2 sender duty on the wire of all four HTTP/2 senders.

The monitor is the Python reading of HFH2DebtHistory.audit. It sees only the
frames that pass, in the order in which the sender processed them.
"""
import random
import unittest

from test_independent import HP_GET, MAGIC, Client, Proxy, Server, frames, h2, tcp, wire
from test_flow_review import grant, resize

TOP = 0x7fffffff


class Debt(AssertionError):
    pass


class Monitor:
    """One sending direction. Marks a stream whose window went negative."""

    def __init__(self):
        self.initial = self.total = 65535
        self.credit = {}
        self.owed = set()

    def settle(self, sid):
        if self.credit[sid] < 0:
            self.owed.add(sid)
        elif self.credit[sid] > 0:
            self.owed.discard(sid)

    def open(self, sid):
        self.credit[sid] = self.initial
        self.owed.discard(sid)

    def received(self, raw):
        for kind, flags, sid, pl in frames(raw):
            if kind == 4 and not flags & 1:
                for at in range(0, len(pl), 6):
                    if pl[at:at+2] == b'\0\4':
                        new = int.from_bytes(pl[at+2:at+6], 'big')
                        for i in self.credit:
                            self.credit[i] += new - self.initial
                            self.settle(i)
                        self.initial = new
            elif kind == 8:
                n = int.from_bytes(pl, 'big') & TOP
                if sid == 0:
                    self.total += n
                elif sid in self.credit:
                    self.credit[sid] += n
                    self.settle(sid)

    def sent(self, raw):
        """Return the octets of DATA and whether the stream ended."""
        size = 0
        done = False
        for kind, flags, sid, pl in frames(raw):
            if kind == 1 and sid not in self.credit:
                self.open(sid)
            if kind == 0:
                if sid in self.owed:
                    raise Debt(f'DATA of {len(pl)} on stream {sid} in debt')
                if not (len(pl) == 0 and flags & 1) and len(pl) > min(self.total, self.credit[sid]):
                    raise AssertionError('credit exceeded')
                self.total -= len(pl)
                self.credit[sid] -= len(pl)
                self.settle(sid)
                size += len(pl)
            done |= bool(kind in (0, 1) and flags & 1)
        return size, done


ROLES = ('client', 'server', 'down', 'up')


def start(role, body):
    """The sender with one pending message, its input function, and its first output."""
    n = str(len(body)).encode()
    upload = h2(1, 4, 1, b'\x83' + HP_GET[1:]) + h2(0, 1, 1, body)
    if role == 'client':
        c = Client(2)
        c.start()
        return (lambda raw: c.receive(tcp(raw))[0],
                lambda: c.request(b'POST', b'/', [], body))
    if role == 'server':
        s = Server(2)
        s.start()
        s.receive(tcp(MAGIC + h2(4)))
        return (lambda raw: s.receive(tcp(raw))), (lambda: s.receive(tcp(upload)))
    if role == 'down':
        p = Proxy(2, 1)
        p.start()
        p.receive('down', tcp(MAGIC + h2(4)))
        p.receive('down', tcp(upload))
        answer = b'HTTP/1.1 200 OK\r\nContent-Length: ' + n + b'\r\n\r\n' + body
        return (lambda raw: p.receive('down', tcp(raw))[0],
                lambda: p.receive('up', tcp(answer))[0])
    p = Proxy(1, 2)
    p.start()
    head = b'POST / HTTP/1.1\r\nHost: example.org\r\nContent-Length: ' + n + b'\r\n\r\n'
    return (lambda raw: p.receive('up', tcp(raw))[1],
            lambda: p.receive('down', tcp(head + body))[1])


def run(role, rng):
    size = rng.randrange(1, 40)
    receive, begin = start(role, bytes(rng.randrange(256) for _ in range(size)))
    m = Monitor()

    def take(raw):
        # One frame at a time, so that the monitor and the sender agree
        # about the order of processing.
        m.received(raw)
        return m.sent(b''.join(data for _, data, _ in receive(raw)))

    count, ended = take(resize(rng.randrange(8)))
    n, done = m.sent(b''.join(data for _, data, _ in begin()))
    count, ended, debts, zeros = count + n, ended or done, 0, 0
    for _ in range(12):
        if ended:
            break
        raw = rng.choice((lambda: resize(rng.randrange(12)), lambda: grant(1, rng.randrange(1, 6)),
                          lambda: grant(0, rng.randrange(1, 9))))()
        n, done = take(raw)
        count, ended = count + n, ended or done
        if 1 in m.owed and not ended:
            debts += 1
            zeros += m.credit[1] == 0
    if not ended:
        need = size - count - m.credit[1]
        n, done = take(grant(1, max(need, 1)))
        count, ended = count + n, done
    return size, count, ended, debts, zeros


class DebtReview(unittest.TestCase):
    def test_random_interleavings(self):
        for role in ROLES:
            with self.subTest(role=role):
                rng = random.Random(6992)
                debts = zeros = 0
                for _ in range(400):
                    size, count, ended, d, z = run(role, rng)
                    # Repayment always lets the message finish.
                    self.assertTrue(ended)
                    self.assertEqual(count, size)
                    debts += d
                    zeros += z
                # The interesting states were reached, zero from a debt too.
                self.assertGreater(debts, 200)
                self.assertGreater(zeros, 20)

    def test_monitor_three_zeros(self):
        fin = h2(0, 1, 1)
        cases = [([resize(3)], True),                       # zero, never owed
                 ([resize(0), grant(1, 3)], False),         # zero after a debt
                 ([resize(0), grant(0, 9), resize(3)], False),
                 ([resize(0), grant(1, 4)], True),          # positive after a debt
                 ([resize(0), resize(5)], True)]            # repaid by SETTINGS
        for events, allowed in cases:
            with self.subTest(events=events):
                m = Monitor()
                m.received(resize(5))
                m.sent(h2(1, 4, 1, b'\x88') + h2(0, 0, 1, b'abc'))
                for raw in events:
                    m.received(raw)
                if allowed:
                    m.sent(fin)
                else:
                    self.assertRaises(Debt, m.sent, fin)


if __name__ == '__main__':
    unittest.main()
