"""HTTP/3 against two implementations that share nothing with this one.
Acceptance only. Never imported by the implementation or proof build.

    interop3.py ref-http [nghttp3_worker] [quic-go program]

nghttp3 (C) is driven without sockets, so that the order in which streams
arrive and the way they are cut are chosen here, by seed. It inserts every
field line into its dynamic table. ls-qpack reads the same octets in the same
order and has to agree wherever ref-http gives a connection up. quic-go (Go)
brings its own QUIC and talks over loopback. See ref/README.md for the build.
"""
import asyncio
from collections import Counter
from pathlib import Path
from random import Random
import subprocess
import sys
import tempfile

import pylsqpack

NGHTTP3, QUIC_GO = sys.argv[2], sys.argv[3]
sys.argv[2:] = []
import quic
from test_mux import A3, BEGIN3, EXE, HERE, HOST, came, certificate, running

JOBS = [(b"GET", b"/", b""), (b"GET", b"/a?b", b""), (b"POST", b"/", b"a\0b"*9), (b"GET", b"/", b""), (b"POST", b"/", b"z"*3000), (b"GET", b"/", b"")]
WHOLE = [(4*i, "status=200", b or b"REF") for i, (_, _, b) in enumerate(JOBS)]


class LsQpack:
    """The third reader, for what a server writes."""

    def __init__(self, room):
        self.decoder = pylsqpack.Decoder(*room)
        self.typed, self.left, self.waiting, self.fails = False, {}, set(), False

    def came(self, sid, data):
        try:
            if sid == 7:
                if data and not self.typed:
                    self.typed, data = True, data[1:]
                for i in self.decoder.feed_encoder(data):
                    self.decoder.resume_header(i)
                    self.waiting.discard(i)
            elif sid % 4 == 0:
                self.left[sid] = self.left.get(sid, b"") + data
            for i in self.left:
                self.sections(i)
        except (pylsqpack.DecompressionFailed, pylsqpack.EncoderStreamError):
            self.fails = True

    def sections(self, sid):
        while sid not in self.waiting:
            numbers, x = [], self.left[sid]
            for _ in range(2):
                n = 1 << (x[0] >> 6) if x else 1
                if len(x) < n:
                    return
                numbers.append(int.from_bytes(x[:n], "big") & ((1 << (8*n - 2)) - 1))
                x = x[n:]
            kind, n = numbers
            if len(x) < n:
                return
            self.left[sid] = x[n:]
            if kind == 1:
                try:
                    self.decoder.feed_header(sid, x[:n])
                except pylsqpack.StreamBlocked:
                    self.waiting.add(sid)


def between(theirs, seed, room, wishes=(), third=None):
    """One run; [theirs] is the side that nghttp3 plays, 0 the client. Gives
    the outcomes, who closed with what, and what went over each stream."""
    rnd = Random(seed)
    modes = [["client", A3, str(len(JOBS))], ["server", A3]]
    ps = [subprocess.Popen([*([NGHTTP3] if who == theirs else [EXE, "quic-worker"]), *mode, *map(str, room)],
                           stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) for who, mode in enumerate(modes)]
    ways, notices, done = [{}, {}], [[], []], [set(), set()]
    wishes, given, closes, written = list(wishes), [], [], Counter()

    def event(who, line):
        p = ps[who]
        p.stdin.write(line)
        p.stdin.flush()
        while (action := p.stdout.readline()) != b"end\n":
            match action.split():
                case [b"send", i, fin, n]:
                    way = ways[1-who].setdefault(int(i), [b"", False])
                    assert not way[1], action
                    way[0] += p.stdout.read(int(n))
                    way[1] = fin == b"1"
                    written[who, int(i)] += int(n)
                case [b"drop", i, code]:
                    notices[1-who].append((b"reset", int(i), code))
                case [b"quit", i, code]:
                    notices[1-who].append((b"stopped", int(i), code))
                case [b"give", i, what, n]:
                    given.append((int(i), what.decode(), p.stdout.read(int(n))))
                case [b"given"]:
                    pass
                case [b"close", code]:
                    closes.append((who, int(code)))
                case _:
                    raise AssertionError((who, action))

    try:
        ps[0].stdin.write(b"".join(b"job %s %s %d\n" % (m, p, len(b)) + b for m, p, b in JOBS))
        for who in rnd.sample((0, 1), 2):
            event(who, BEGIN3)
        while not closes:
            ready = [(who, i) for who in (0, 1) for i, w in ways[who].items() if (w[0] or w[1]) and i not in done[who]]
            told = [(who, x) for who in (0, 1) for x in notices[who]]
            if wishes and rnd.random() < .15:
                event(*wishes.pop(rnd.randrange(len(wishes))))
            elif told and (not ready or rnd.random() < .3):
                who, x = rnd.choice(told)
                notices[who].remove(x)
                if x[0] == b"reset":
                    done[who].add(x[1])
                event(who, b"%s %d %s\n" % x)
            else:
                assert ready, ("nothing to deliver, and not done", seed)
                who, i = rnd.choice(ready)
                way = ways[who][i]
                n = rnd.choice((1, 2, 7, 40, len(way[0]))) if way[0] else 0
                data, way[0] = way[0][:n], way[0][n:]
                fin = way[1] and not way[0] and rnd.random() < .7
                if fin:
                    del ways[who][i]
                    done[who].add(i)
                if third and who == 0:
                    third.came(i, data)
                if data or fin:
                    event(who, came(i, data, fin))
        return given, closes, written
    finally:
        for p in ps:
            p.stdin.close()
            p.stdout.close()
            p.wait()


def nghttp3():
    for theirs in 0, 1:
        for room in (), (4096, 16), (4096, 0), (1000, 5):
            for seed in range(25):
                given, closes, written = between(theirs, seed, room)
                assert (given, closes) == (WHOLE, [(0, 256)]), (theirs, room, seed, given, closes)
            if room and room[1]:
                # The table of the client is in use, whichever wrote for it.
                assert written[1, 11 if theirs == 0 else 7] > 30, (theirs, room, written)
    # Each may also take back, decline, or take no more. No connection is
    # given up, and an outcome with a status is the right one.
    for theirs, wishes in (0, [(1, b"cancel 4\n"), (1, b"leave\n")]), (1, [(0, b"cancel 0\n"), (0, b"cancel 8\n"), (0, b"leave\n"), (1, b"leave\n")]):
        seen = set()
        for room in (), (4096, 16):
            for seed in range(60):
                given, closes, _ = between(theirs, seed, room, wishes)
                assert closes == [(0, 256)] and len(given) == len(WHOLE), (theirs, room, seed, closes)
                assert all(g == w or g[1] in ("cancelled", "unprocessed", "reset=267") for g, w in zip(given, WHOLE)), (theirs, room, seed, given)
                seen |= {g[1] for g in given}
        assert seen == ({"status=200", "reset=267"} if theirs == 0 else {"status=200", "cancelled", "unprocessed", "reset=267"}), seen
    # With a very small table nghttp3 1.12.0 now and then drops an entry
    # whose insertion has not been acknowledged (RFC 9204 §2.1.1 does not
    # allow that), and then writes a Required Insert Count that §4.5.1.1
    # calls an error. ref-http refuses it, and exactly then so does ls-qpack.
    refused = 0
    for room in (100, 16), (200, 3), (400, 2):
        for seed in range(100):
            third = LsQpack(room)
            given, closes, _ = between(1, seed, room, third=third)
            assert closes == [(0, 512 if third.fails else 256)] and (third.fails or given == WHOLE), (room, seed, closes, third.fails)
            refused += third.fails
    print("PASS HTTP/3 with nghttp3, both ways, streams in any order, dynamic tables, cancellation and GOAWAY;", refused, "of 300 runs with a tiny table refused, and by ls-qpack too", flush=True)


def quic_go():
    with tempfile.TemporaryDirectory() as tmp:
        key, cert = certificate(Path(tmp))
        for table in (), (4096, 16), (256, 4):
            with running(sys.executable, HERE/"quic.py", "server", "0", cert, key, *(["--table", *map(str, table)] if table else [])) as port:
                out = subprocess.run([QUIC_GO, "client", cert, f"{HOST}:{port}"], capture_output=True, timeout=60, text=True, check=True).stdout.splitlines()
                assert len(out) == 24 and all(x.endswith(" true <nil>") for x in out), (table, out)
            with running(QUIC_GO, "server", cert, key) as port:
                jobs = [("GET", "/", b""), ("POST", "/", b"abc"), ("POST", "/", b"z"*40000), ("HEAD", "/", b""), ("GET", "/a?b", b""), ("DELETE", "/", b"")]
                got = asyncio.run(quic.request(HOST, port, str(cert), jobs*3, table))
                want = [("status=200", b"REF"), ("status=200", b"abc"), ("status=200", b"z"*40000), ("status=200", b""), ("status=200", b"REF"), ("status=405", b"")]
                assert [g[1:] for g in got] == want*3, (table, [g[:2] for g in got])
    print("PASS HTTP/3 with quic-go over its own QUIC, both ways, 24 and 18 requests at once, contents of 42001 octets, a trailer section", flush=True)


if __name__ == "__main__":
    nghttp3()
    quic_go()
