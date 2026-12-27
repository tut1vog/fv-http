"""Acceptance tests. Third-party HTTP implementations appear only here."""
from pathlib import Path
import asyncio
import http.client
import itertools
import select
import socket
import subprocess
import sys
import tempfile
from test import EXE, HOST, client, exchange, running

HERE = Path(__file__).resolve().parent
DATA = b"\x00hello\xff"


def proxy():
    with running(EXE, "server", "0") as upstream, running(EXE, "proxy", "0", str(upstream)) as p:
        c = http.client.HTTPConnection(HOST, p, timeout=6)
        try:
            c.request("GET", "/")
            s = c.sock
            r = c.getresponse()
            assert r.getheader("Via") == "1.1 ref" and r.read() == b"REF"
            c.request("POST", "/chunk", body=iter([DATA[:2], DATA[2:]]), encode_chunked=True)
            r = c.getresponse()
            assert r.read() == DATA and r.getheader("Via") == "1.1 ref" and s is c.sock
        finally:
            c.close()
        url = f"http://{HOST}:{upstream}/chunk"
        out = subprocess.check_output(["curl", "-q", "-fsS", "--noproxy", "", "--proxy",
                                       f"http://{HOST}:{p}", "--data-binary", "@-", url],
                                      input=DATA, timeout=8)
        assert out == DATA
        assert client(p, "GET / --count=3")[0] == b"REF" * 3
        old = b"GET / HTTP/1.0\r\nHost:a\r\nConnection:keep-alive\r\n\r\n"
        assert exchange(p, [old + old]).count(b"HTTP/1.1 200") == 1
        out, log = client(p, "POST / --expect --stdin", DATA)
        assert b"status=417" in log and b"status=100" not in log
        req = b"GET / HTTP/1.1\r\nHost:a\r\nVia:1.1 ref\r\n\r\n"
        assert exchange(p, [req]).startswith(b"HTTP/1.1 403 ")
        assert exchange(p, [b"GET / HTTP/1.1\r\n\r\n"]).startswith(b"HTTP/1.1 400 ")
        # A CONNECT is answered on its head. Its content never arrives.
        with socket.create_connection((HOST, p), timeout=6) as down:
            down.sendall(b"CONNECT a:80 HTTP/1.1\r\nHost:a:80\r\nContent-Length:9\r\n\r\n")
            assert down.makefile("rb").read().startswith(b"HTTP/1.1 403 ")
    with running(EXE, "proxy", "0", str(upstream)) as p:
        assert b"status=502" in client(p, "GET /")[1]
    # A real upstream emits an interim and a final response in one write.
    with socket.socket() as listener:
        listener.bind((HOST, 0))
        listener.listen()
        listener.settimeout(6)
        with running(EXE, "proxy", "0", str(listener.getsockname()[1])) as p:
            with socket.create_connection((HOST, p), timeout=6) as down:
                down.sendall(b"GET / HTTP/1.1\r\nHost:a\r\nConnection:close, x-drop\r\nx-drop:1\r\n\r\n")
                peer, _ = listener.accept()
                with peer:
                    peer.settimeout(6)
                    request = b""
                    while b"\r\n\r\n" not in request:
                        piece = peer.recv(4096)
                        assert piece
                        request += piece
                    assert b"x-drop" not in request.lower() and b"via:1.1 ref" in request.lower()
                    peer.sendall(b"HTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 200 OK\r\n"
                                 b"Connection: x-drop\r\nx-drop: 1\r\nContent-Length:2\r\n\r\nok")
                answer = down.makefile("rb").read().lower()
                assert b" 103 " in answer and answer.endswith(b"ok") and b"x-drop" not in answer
                assert answer.count(b"via:1.1 ref") == 2
                # The connection ends here, and only the last response says so.
                first, last = answer.split(b"http/1.1 200", 1)
                assert b"connection:close" in last and b"connection:close" not in first
            # An interim response that announces the end has no successor.
            with socket.create_connection((HOST, p), timeout=6) as down:
                down.sendall(b"GET / HTTP/1.1\r\nHost:a\r\nConnection:close\r\n\r\n")
                peer, _ = listener.accept()
                with peer:
                    peer.settimeout(6)
                    assert peer.recv(4096)
                    peer.sendall(b"HTTP/1.1 103 Early Hints\r\nConnection: close\r\n\r\n"
                                 b"HTTP/1.1 200 OK\r\nContent-Length:2\r\n\r\nok")
                    answer = down.makefile("rb").read()
                assert answer.startswith(b"HTTP/1.1 502 ") and b"103" not in answer
            # A 206 is of no use without its Content-Range, so one that names
            # that field as a hop's own is not passed on without it.
            for option, status in ((b"x-drop", b"206"), (b"content-range", b"502")):
                with socket.create_connection((HOST, p), timeout=6) as down:
                    down.sendall(b"GET / HTTP/1.1\r\nHost:a\r\nRange:bytes=0-1\r\nConnection:close\r\n\r\n")
                    peer, _ = listener.accept()
                    with peer:
                        peer.settimeout(6)
                        assert peer.recv(4096)
                        peer.sendall(b"HTTP/1.1 206 Partial Content\r\nConnection: " + option +
                                     b"\r\nContent-Range: bytes 0-1/3\r\nContent-Length:2\r\n\r\nok")
                        answer = down.makefile("rb").read()
                assert answer.startswith(b"HTTP/1.1 " + status + b" ")
                assert (b"bytes 0-1/3" in answer) == (status == b"206")
    print("PASS proxy, curl and Python, binary, chunking, Via, reuse, loop and errors", flush=True)


def h2_client(p, m, n, data=b"", ok=True):
    r = subprocess.run([EXE, "h2-client", HOST, str(p), m, "/", str(n)],
                       input=data, capture_output=True, timeout=30)
    assert (r.returncode == 0) == ok, r
    if ok:
        assert r.stderr.count(b"status=200") == n, r
        assert r.stdout == (b"REF" if m == "GET" else data) * n, (len(r.stdout), r.stderr)
    return r


MAGIC = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"
SETTINGS, ACK, GOAWAY = (4, 0, 0, b""), (4, 1, 0, b""), 7


def frame(kind, flags, sid, data=b""):
    return len(data).to_bytes(3, "big") + bytes([kind, flags]) + sid.to_bytes(4, "big") + data


def frames(x):
    out = []
    while x:
        n = int.from_bytes(x[:3], "big")
        assert len(x) >= 9 + n, x
        out.append((x[3], x[4], int.from_bytes(x[5:9], "big"), x[9:9+n]))
        x = x[9+n:]
    return out


def frames_so_far(x):
    """The whole frames, while the last one may still be on its way."""
    n = 0
    while len(x) >= n + 9 and len(x) >= n + 9 + int.from_bytes(x[n:n+3], "big"):
        n += 9 + int.from_bytes(x[n:n+3], "big")
    return frames(x[:n])


def fields(*pairs):
    """Literal field lines, not indexed and not compressed."""
    return b"".join(b"\0" + bytes([len(n)]) + n + bytes([len(v)]) + v for n, v in pairs)


def ask(method=b"GET", *more, scheme=b"http"):
    return fields((b":method", method), (b":scheme", scheme), (b":authority", b"a"), (b":path", b"/"), *more)


def status(code):
    return fields((b":status", code))


def h2_server(p):
    """Our server against frames written by hand."""
    def answers(*fs, settings=SETTINGS):
        got = frames(exchange(p, [MAGIC + frame(*settings) + b"".join(frame(*f) for f in fs)]))
        assert got[:2] == [SETTINGS, ACK], got
        return got[2:]
    # SETTINGS and PING are answered in order, whatever the cuts.
    text = MAGIC + frame(*SETTINGS) + frame(6, 0, 0, b"REFPING!")
    for cut in ([text], [text[:30], text[30:44], text[44:]], [text[i:i+1] for i in range(len(text))]):
        assert frames(exchange(p, cut)) == [SETTINGS, ACK, (6, 1, 0, b"REFPING!")]
    kind, flags, sid, head = answers((1, 5, 1, ask()))[0]
    assert (kind, flags, sid) == (1, 4, 1) and head.startswith(status(b"200"))
    assert answers((1, 5, 1, ask()))[1:] == [(0, 1, 1, b"REF")]
    # The same decisions as over HTTP/1.1, and the connection goes on.
    for block, code in ((ask(scheme=b"https"), b"421"), (ask(b"BREW"), b"501"),
                        (fields((b":method", b"GET"), (b":scheme", b"http"), (b":path", b"/")), b"400")):
        got = answers((1, 5, 1, block), (1, 5, 3, ask()))
        assert got[0][3].startswith(status(code)) and got[0][:3] == (1, 4, 1), (code, got)
        assert got[-1] == (0, 1, 3, b"REF")
    # 100 at once, then the content, the window given back, the answer.
    got = answers((1, 4, 1, ask(b"POST", (b"expect", b"100-continue"))), (0, 0, 1, b"he"), (0, 1, 1, b"llo"))
    assert got[0] == (1, 4, 1, status(b"100")), got
    assert [f for f in got if f[0] == 8] == [(8, 0, 0, b"\0\0\0\2"), (8, 0, 1, b"\0\0\0\2"), (8, 0, 0, b"\0\0\0\3")]
    assert got[-1] == (0, 1, 1, b"hello")
    # A request with trailers, in two pieces of a field block.
    block = ask(b"POST")
    got = answers((1, 0, 1, block[:7]), (9, 4, 1, block[7:]), (0, 0, 1, b"x"), (1, 5, 1, fields((b"x-check", b"1"))))
    assert got[-1] == (0, 1, 1, b"x")
    # Two bytes at a time, then nothing until the window opens again, and
    # an answer that the client no longer wants.
    small = (4, 0, 0, b"\0\4\0\0\0\2")
    assert [f for f in answers((1, 5, 1, ask()), settings=small) if f[0] == 0] == [(0, 0, 1, b"RE")]
    assert [f for f in answers((1, 5, 1, ask()), (8, 0, 1, b"\0\0\0\1"), settings=small) if f[0] == 0] == [(0, 0, 1, b"RE"), (0, 1, 1, b"F")]
    got = answers((1, 5, 1, ask()), (3, 0, 1, b"\0\0\0\x08"), (1, 5, 3, ask()), (8, 0, 3, b"\0\0\0\1"), settings=small)
    assert got[-1] == (0, 1, 3, b"F") and GOAWAY not in [f[0] for f in got], got
    # A lawful CONNECT is turned down on its head, while its stream is open
    # and before, between or after other requests. What follows on the
    # stream is read, the window given back, and the connection goes on.
    tunnel = fields((b":method", b"CONNECT"), (b":authority", b"a:443"))
    with socket.create_connection((HOST, p), timeout=8) as s:
        def hear(until):
            got = b""
            while not until(frames_so_far(got)):
                piece = s.recv(65536)
                assert piece, got
                got += piece
            return frames(got)
        s.sendall(MAGIC + b"".join(frame(*f) for f in (SETTINGS, ACK, (1, 4, 1, tunnel))))
        got = hear(lambda fs: (0, 1, 1, b"403") in fs)
        assert [f for f in got if f[2] == 1][0][3].startswith(status(b"403")), got
        s.sendall(frame(1, 5, 3, ask()) + frame(0, 0, 1, b"tunnel"))
        got = hear(lambda fs: (0, 1, 3, b"REF") in fs and (8, 0, 1, b"\0\0\0\6") in fs)
        s.sendall(frame(0, 1, 1, b"more") + frame(1, 5, 5, ask()))
        got = hear(lambda fs: (0, 1, 5, b"REF") in fs)
        assert GOAWAY not in [f[0] for f in got], got
    # Ended with its head, and reset by the client.
    got = answers((1, 5, 1, tunnel), (1, 4, 3, tunnel), (3, 0, 3, b"\0\0\0\x08"), (1, 5, 5, ask()))
    assert (0, 1, 1, b"403") in got and (0, 1, 3, b"403") in got and got[-1] == (0, 1, 5, b"REF"), got
    # Two that are not lawful, and the extended one that was not offered.
    for more in ((b":path", b"/"), (b":scheme", b"http"), (b":protocol", b"websocket")):
        bad = fields((b":method", b"CONNECT"), (b":authority", b"a:443"), more)
        assert answers((1, 4, 1, bad))[-1] == (GOAWAY, 0, 0, bytes(7) + b"\1"), more
    # A limit of the program, and a refusal that shows no fault: INTERNAL_ERROR.
    for odd in ((1, 5, 1, ask(scheme=b"ftp")), (4, 1, 0, b"")):
        assert answers(ACK, odd)[-1] == (GOAWAY, 0, 0, bytes(7) + b"\2"), odd
    # What ends the connection, with its error and the last stream.
    for bad, last, code in (([(0, 0, 1)], 0, 1), ([(1, 5, 2, ask())], 0, 1), ([(1, 5, 1, ask()), (1, 5, 1, ask())], 1, 5),
                            ([(1, 5, 1, b"\x80")], 0, 9), ([(8, 0, 0, b"\0\0\0\0")], 0, 1), ([(8, 0, 0, b"\x7f\xff\xff\xff")], 0, 3),
                            ([(6, 0, 0, b"short")], 0, 6), ([(3, 0, 1, b"\0\0\0\x08")], 0, 1), ([(5, 4, 1, b"\0\0\0\2" + ask())], 0, 1),
                            ([(1, 4, 1, ask()), (6, 0, 0, b"REFPING!"), (1, 5, 1, ask())], 1, 1)):
        got = answers(*bad)
        assert got[-1] == (GOAWAY, 0, 0, last.to_bytes(4, "big") + code.to_bytes(4, "big")), (bad, got)
    # Another protocol gets the preface of this one and no GOAWAY.
    assert frames(exchange(p, [b"GET / HTTP/1.1\r\nHost:a\r\n\r\n"])) == [SETTINGS]


def h2_peer(script):
    """Our client against a server whose frames are written by hand."""
    with socket.create_server((HOST, 0)) as listener:
        c = subprocess.Popen([EXE, "h2-client", HOST, str(listener.getsockname()[1]), "GET", "/", "2"],
                             stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        s, _ = listener.accept()
        with s:
            s.settimeout(8)
            s.sendall(b"".join(frame(*f) for f in script))
            got = b""
            while piece := s.recv(65536):
                got += piece
        out, err = c.communicate(timeout=8)
    assert got.startswith(MAGIC)
    return frames(got[len(MAGIC):]), out, err, c.returncode


def h2_between(p, m, n, data, sizes, stop=None):
    """Our client and our server, with every read on the way between them
    cut to the next of `sizes`; after `stop` octets from the server the
    connection breaks."""
    sizes = itertools.cycle(sizes)
    with socket.create_server((HOST, 0)) as listener, tempfile.TemporaryFile() as shown:
        c = subprocess.Popen([EXE, "h2-client", HOST, str(listener.getsockname()[1]), m, "/", str(n)],
                             stdin=subprocess.PIPE, stdout=shown, stderr=subprocess.PIPE)
        c.stdin.write(data)
        c.stdin.close()
        c.stdin = None
        near, _ = listener.accept()
        with near, socket.create_connection((HOST, p), timeout=8) as far:
            for s in (near, far):
                s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
            other, seen, open_ = {near: far, far: near}, 0, [near, far]
            while open_ and (stop is None or seen < stop):
                ready = select.select(open_, [], [], 8)[0]
                assert ready
                for s in ready:
                    size = next(sizes)
                    piece = s.recv(size if s is near or stop is None else min(size, max(stop - seen, 1)))
                    if not piece:
                        open_.remove(s)
                        other[s].shutdown(socket.SHUT_WR)
                        continue
                    other[s].sendall(piece)
                    seen += len(piece) if s is far else 0
        err = c.communicate(timeout=20)[1]
        shown.seek(0)
        out = shown.read()
    return out, err, c.returncode


def h2():
    big = bytes(range(256)) * 300
    with running(EXE, "h2-server", "0") as p:
        h2_client(p, "GET", 3)
        h2_client(p, "HEAD", 1)
        h2_client(p, "POST", 4, DATA)
        h2_client(p, "POST", 2, big)
        # Any cut of the octets, with both windows used up and given back.
        for data, sizes in ((DATA, [1]), (DATA, [1, 2, 9, 30]), (big, [1009, 7, 16384])):
            out, err, code = h2_between(p, "POST", 2, data, sizes)
            assert code == 0 and out == data * 2 and err.count(b"status=200") == 2, (len(out), err, code)
        # The connection breaks: each request is answered or lost, in full
        # or not at all, and the server is there for the next connection.
        whole = 0
        for stop in (30, 90, 150, 180):
            out, err, code = h2_between(p, "POST", 2, DATA, [64], stop)
            done = err.count(b"status=200")
            assert out == DATA * done and done + err.count(b" lost") + err.count(b" unprocessed") == 2 and (code == 0) == (done == 2), (stop, out, err)
            whole += done
        assert 0 < whole < 8, whole
        h2_server(p)
        print("PASS HTTP/2 REF streams, limits, resets and errors", flush=True)
        node = """
const c = require('node:http2').connect('http://127.0.0.1:' + process.argv[1], {settings: {initialWindowSize: 1000}});
const big = Buffer.alloc(70000, 'node');
let pending = 6;
const done = () => { if (!--pending) c.close(); };
c.on('goaway', () => process.exit(3));
for (const x of [Buffer.from('one'), Buffer.from('two'), big]) {
  const s = c.request({ ':method': 'POST', ':path': '/' });
  const b = [];
  s.on('data', y => b.push(y)).on('end', () => { if (!Buffer.concat(b).equals(x)) process.exit(1); done(); });
  s.end(x);
}
const e = c.request({ ':method': 'POST', ':path': '/', expect: '100-continue' });
let went = false, b = '';
e.on('continue', () => { went = true; e.end('later'); });
e.on('data', y => b += y).on('end', () => { if (!went || b !== 'later') process.exit(2); done(); });
const t = c.request({ ':method': 'CONNECT', ':authority': 'a:443' });
t.on('response', h => { if (h[':status'] !== 403) process.exit(4); t.end('late'); }).on('error', () => process.exit(5)).on('close', done).resume();
const r = c.request({ ':method': 'POST', ':path': '/' });
r.on('error', () => {}).on('close', done);
r.write('part', () => r.close(8));
"""
        subprocess.run(["node", "-e", node, str(p)], check=True, timeout=30)
    node = """
const s = require('node:http2').createServer({settings: {maxConcurrentStreams: 2, initialWindowSize: 5000}});
s.on('stream', (x,h) => {let b=[]; x.additionalHeaders({':status':103, link:'</a>'}); x.on('data',y=>b.push(y)).on('end',()=>{
 x.respond({':status':200, 'x-long':'y'.repeat(300)}, {waitForTrailers:true}); x.on('wantTrailers',()=>x.sendTrailers({'x-check':'1'}));
 x.end(h[':method']==='GET'?'REF':Buffer.concat(b))})});
s.listen(0,'127.0.0.1',()=>console.log('READY',s.address().port))
"""
    with running("node", "-e", node) as p:
        h2_client(p, "GET", 5)
        h2_client(p, "POST", 3, DATA)
        h2_client(p, "POST", 3, big)
    print("PASS HTTP/2 Node in both directions", flush=True)
    ok = status(b"200")
    # Interim responses, one stream reset, one answered.
    got, out, err, code = h2_peer([SETTINGS, ACK, (1, 4, 1, status(b"103")), (1, 5, 1, ok), (3, 0, 3, b"\0\0\0\7")])
    assert code != 0 and b"stream=1 status=200" in err and b"stream=3 reset" in err, err
    assert got[-1] == (GOAWAY, 0, 0, bytes(8)), got
    # A GOAWAY that leaves the second request out, which may be sent again.
    got, out, err, code = h2_peer([SETTINGS, ACK, (GOAWAY, 0, 0, b"\0\0\0\1" + bytes(4)), (1, 5, 1, ok)])
    assert code != 0 and b"stream=1 status=200" in err and b"stream=3 unprocessed" in err, err
    # One stream at a time.
    got, out, err, code = h2_peer([(4, 0, 0, b"\0\3\0\0\0\1"), ACK, (1, 5, 1, ok), (1, 5, 3, ok)])
    assert code == 0 and [f[2] for f in got if f[0] == 1] == [1, 3], (got, err)
    # A promise, although push is off, and a response that is not one.
    for bad in ((5, 4, 1, b"\0\0\0\2" + ask()), (1, 5, 1, fields((b"x", b"y")))):
        got, out, err, code = h2_peer([SETTINGS, ACK, bad])
        assert code != 0 and got[1:2] != [] and got[-1] == (GOAWAY, 0, 0, bytes(7) + b"\1"), (got, err)
        assert got[0] == (4, 0, 0, b"\0\2\0\0\0\0")
    # What was answered before the connection failed is still reported.
    for bad, last in (((0, 0, 0), b"\1"), ((4, 1, 0, b""), b"\2")):
        got, out, err, code = h2_peer([SETTINGS, ACK, (1, 4, 1, ok), (0, 1, 1, b"done"), bad])
        assert code != 0 and out == b"done" and b"stream=1 status=200" in err and b"stream=3 lost" in err, (out, err)
        assert got[-1] == (GOAWAY, 0, 0, bytes(7) + last) and (b"the peer broke the protocol" in err) == (last == b"\1"), (got, err)
    print("PASS HTTP/2 client, interim responses, limits, resets and GOAWAY", flush=True)


def convert(kind, a, b, x, ok=True):
    key = "https" if kind == "request" else "POST"
    r = subprocess.run([EXE, "translate", kind, str(a), str(b), key],
                       input=x, capture_output=True, timeout=8)
    assert (r.returncode == 0) == ok, (a,b,r)
    return r.stdout


def bridge():
    for kind, start in [("request", b"POST / HTTP/1.1\r\nHost:a\r\n"),
                        ("response", b"HTTP/1.1 200 OK\r\n")]:
        x = start + b"Content-Length:7\r\n\r\n" + DATA
        for i,j in itertools.permutations((1,2,3),2):
            u = convert(kind, 1, i, x) if i != 1 else x
            v = convert(kind, i, j, u)
            y = convert(kind, j, 1, v) if j != 1 else v
            assert y.split(b"\r\n\r\n", 1)[1] == DATA
            convert(kind, i, j, u[:-1], False)
    convert("request", 1, 2, b"GET / HTTP/1.1\r\nHost::80\r\n\r\n", False)
    convert("request", 1, 2, b"GET / HTTP/1.1\r\nHost:a:80\r\n\r\n")
    print("PASS six directed conversions, requests and responses, invalid inputs", flush=True)


def independent():
    """aioquic's own HTTP/3 layer, with ls-qpack. It shares the QUIC
    transport with quic.py and nothing above it."""
    from aioquic.asyncio import QuicConnectionProtocol
    from aioquic.h3.connection import H3Connection
    from aioquic.h3.events import DataReceived, HeadersReceived
    from aioquic.quic.events import ConnectionTerminated, HandshakeCompleted, StreamReset

    class Independent(QuicConnectionProtocol):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.http, self.heads, self.bodies = None, {}, {}
            self.done, self.resets, self.ended = asyncio.Queue(), {}, None

        def quic_event_received(self, event):
            if isinstance(event, HandshakeCompleted):
                self.http = H3Connection(self._quic)
            if isinstance(event, ConnectionTerminated):
                self.ended = event.error_code
                self.done.put_nowait(None)
            if isinstance(event, StreamReset):
                self.resets[event.stream_id] = event.error_code
                self.done.put_nowait(event.stream_id)
            for e in self.http.handle_event(event) if self.http else ():
                if isinstance(e, HeadersReceived):
                    self.heads.setdefault(e.stream_id, []).append(e.headers)
                elif isinstance(e, DataReceived):
                    self.bodies[e.stream_id] = self.bodies.get(e.stream_id, b"") + e.data
                else:
                    continue
                if e.stream_ended:
                    self.finished(e.stream_id)

        def finished(self, sid):
            self.done.put_nowait(sid)
    return Independent


async def independent_client(port, cert):
    """That client against our server: concurrent requests in pieces, with
    a trailer section, then two that we do not serve."""
    from aioquic.asyncio import connect
    from aioquic.quic.configuration import QuicConfiguration
    config = QuicConfiguration(is_client=True, alpn_protocols=["h3"], cafile=str(cert))
    async with connect(HOST, port, configuration=config, create_protocol=independent()) as c:
        def ask(method, *parts, authority=f"{HOST}:{port}", extra=(), trailer=None):
            sid = c._quic.get_next_available_stream_id()
            c.http.send_headers(sid, [(b":method", method), (b":scheme", b"https"), (b":authority", authority.encode()),
                                      (b":path", b"/"), (b"user-agent", b"independent"), *extra], end_stream=not parts and not trailer)
            for i, part in enumerate(parts):
                c.http.send_data(sid, part, end_stream=i == len(parts)-1 and not trailer)
            if trailer:
                c.http.send_headers(sid, trailer, end_stream=True)
            c.transmit()
            return sid
        wanted = {ask(b"GET"): b"REF", ask(b"POST", DATA, b"more"): DATA + b"more", ask(b"POST", b"z"*9000, extra=[(b"content-length", b"9000")]): b"z"*9000,
                  ask(b"POST", b"t", trailer=[(b"x-check", b"1")]): b"t"}
        refused = [ask(b"PUT", b"x"), ask(b"GET", authority="other.invalid")]
        for _ in range(len(wanted) + len(refused)):
            await asyncio.wait_for(c.done.get(), 10)
        assert c.ended is None, c.ended
        assert {i: c.bodies[i] for i in wanted} == wanted and all(c.heads[i] == [[(b":status", b"200")]] for i in wanted)
        assert c.resets == dict.fromkeys(refused, 267)
        assert await asyncio.wait_for(settle(c, ask(b"GET")), 10) == b"REF"


async def settle(c, sid):
    while sid != await c.done.get():
        pass
    return c.bodies[sid]


async def independent_server(cert, key):
    """Our client against that server."""
    import quic
    from aioquic.asyncio import serve
    from aioquic.quic.configuration import QuicConfiguration

    class Server(independent()):
        def finished(self, sid):
            fields = dict(self.heads[sid][0])
            body = self.bodies.get(sid, b"") if fields[b":method"] == b"POST" else b"independent"
            assert fields[b":scheme"] == b"https" and fields[b":path"] == b"/"
            self.http.send_headers(sid, [(b":status", b"200"), (b"server", b"independent"), (b"content-length", str(len(body)).encode())])
            self.http.send_data(sid, body, end_stream=True)
            self.transmit()
    config = QuicConfiguration(is_client=False, alpn_protocols=["h3"])
    config.load_cert_chain(cert, key)
    server = await serve(HOST, 0, configuration=config, create_protocol=Server)
    try:
        port = server._transport.get_extra_info("sockname")[1]
        assert await quic.request(HOST, port, str(cert), [("GET", b""), ("POST", DATA), ("POST", b"z"*4097)]) == [b"independent", DATA, b"z"*4097]
    finally:
        server.close()


def h3():
    import quic
    from cryptography import x509
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import ec
    from datetime import datetime, timedelta, timezone
    from ipaddress import ip_address
    a = b"127.0.0.1:7777"
    wrong = convert("request", 1, 3, b"GET / HTTP/1.1\r\nHost:a\r\n\r\n")
    good = convert("request", 1, 3, b"GET / HTTP/1.1\r\nHost:" + a + b"\r\n\r\n")
    begin, control = b"begin 2\nh3", b"\x00\x04\x00"
    def came(sid, data, fin=1):
        return b"came %d %d %d\n" % (sid, fin, len(data)) + data
    hello = b"send 3 0 3\n" + control + b"end\n"
    def server(*events):
        out = subprocess.check_output([EXE, "quic-worker", "server", a], input=b"".join(events))
        assert out.startswith(hello) or events[0] != begin
        return out.removeprefix(hello)
    quiet = b"end\n"
    def closed(code):
        return b"close %d\nend\n" % code
    def dropped(sid, code):
        return b"drop %d %d\nend\n" % (sid, code)
    answer = server(begin, came(2, control, 0), came(0, good))
    assert answer.startswith(quiet + b"send 0 1 ") and answer.endswith(b"REF" + quiet), answer
    # However the octets are cut, and whichever stream comes first.
    assert server(begin, came(0, good), came(2, control, 0)) == answer.removeprefix(quiet) + quiet
    assert server(begin, came(0, good[:5], 0), came(2, control[:1], 0), came(0, good[5:]), came(2, control[1:], 0)) == quiet + answer + quiet
    # Any order and numbering of the peer's unidirectional streams, and
    # types that nobody knows: a GREASE one, ended, and one that is reset.
    grease = b"\x21"
    assert server(begin, came(2, b"\x02", 0), came(6, grease + b"anything"), came(10, b"\x03", 0), came(14, control, 0),
                  came(18, b"\x40\x5fpart", 0), b"reset 18 256\n", b"reset 22 0\n", came(0, good)) == quiet*6 + answer
    # Extension frames on the control stream and before the request.
    assert server(begin, came(2, control + b"\x21\x03abc", 0), came(0, b"\x21\x00" + good)) == answer
    assert server(begin, came(2, control, 0), came(0, good), came(0, b"")) == answer + quiet
    block = b"\x00\x00\xd5\xd7\x50" + bytes([len(a)]) + a + b"\xc1"       # PUT https / from the static table
    other = b"\x01" + bytes([len(block)]) + block + b"\x00\x02hi"
    short = b"\x01" + bytes([len(block)+1]) + block + b"\xc4\x00\x02hi"             # content-length: 0
    # One request is refused, or taken back, and the others are served.
    for sid, bad, code in [(4, wrong, 267), (4, other, 267), (8, b"", 269), (4, short, 270)]:
        out = server(begin, came(2, control, 0), came(sid, bad), came(0, good))
        assert out == quiet + dropped(sid, code) + answer.removeprefix(quiet), (bad, out)
    assert server(begin, came(2, control, 0), came(4, good[:4], 0), b"reset 4 268\n", came(0, good)) == quiet*2 + dropped(4, 267) + answer.removeprefix(quiet)
    assert server(begin, came(2, control, 0), came(4, good[:4], 0), b"stopped 4 268\n", came(4, good[4:]), came(0, good)) == quiet*4 + answer.removeprefix(quiet)
    for bad, code in [((came(2, b"\x00\x07\x01\x00", 0),), 266),                         # no SETTINGS first
                      ((came(2, control, 0), came(2, control[1:], 0)), 261),            # second SETTINGS
                      ((came(2, b"\x00\x04\x02\x02\x00", 0),), 265),                      # a setting of HTTP/2
                      ((came(2, b"\x00\x04\x01\x40", 0),), 262),                           # SETTINGS cut short
                      ((came(2, control + b"\x03\x01\x00", 0),), 264),                     # CANCEL_PUSH of no push
                      ((came(2, control, 0), came(6, control, 0)), 259),                # second control stream
                      ((came(2, b"\x01\x00", 0),), 259),                # a push stream from a client
                      ((came(2, control, 0), came(2, b"", 1)), 260),                    # the control stream ends
                      ((came(2, control, 0), b"reset 2 256\n"), 260),
                      ((b"stopped 3 256\n",), 260),
                      ((came(2, b"\x02\x3f", 0),), 513),
                      ((came(2, b"\x03\x80", 0),), 514),
                      ((came(0, good[:-1]),), 262),                                      # a frame cut short
                      ((came(0, b"\x04\x00" + good),), 261),                             # SETTINGS on a request
                      ((came(0, b"\x00\x00" + good),), 261),                             # DATA first
                      ((came(0, b"\x01\x03\x02\x00\x80"),), 512)]:                        # a dynamic table
        out = server(begin, *bad)
        assert out.endswith(closed(code)) and out.count(b"close") == 1, (bad, out)
        assert server(begin, *bad, came(0, good)) == out + quiet, bad
    assert server(begin, came(0, good), b"ends\n").endswith(quiet + quiet)
    assert server(b"begin 2\nh2") == closed(258)
    with tempfile.TemporaryDirectory() as tmp:
        key, cert = Path(tmp)/"key.pem", Path(tmp)/"cert.pem"
        k = ec.generate_private_key(ec.SECP256R1())
        name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, HOST)])
        now = datetime.now(timezone.utc)
        c = (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(k.public_key())
             .serial_number(x509.random_serial_number()).not_valid_before(now-timedelta(minutes=5))
             .not_valid_after(now+timedelta(hours=1))
             .add_extension(x509.SubjectAlternativeName([x509.IPAddress(ip_address(HOST))]), False)
             .sign(k, hashes.SHA256()))
        cert.write_bytes(c.public_bytes(serialization.Encoding.PEM))
        key.write_bytes(k.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8,
                                        serialization.NoEncryption()))
        with running(sys.executable, HERE/"quic.py", "server", "0", cert, key) as p:
            jobs = [("GET", b""), ("POST", DATA), ("POST", b"z"*4097)]
            got = asyncio.run(quic.request(HOST, p, str(cert), jobs))
            assert got == [b"REF", DATA, jobs[-1][1]]
            asyncio.run(independent_client(p, cert))
        asyncio.run(independent_server(cert, key))
    print("PASS HTTP/3 over QUIC, authenticated loopback, concurrent streams, both ways with an independent HTTP/3", flush=True)


if __name__ == "__main__":
    for test in (proxy, h2, bridge, h3):
        if len(sys.argv) == 2 or test.__name__ in sys.argv[2:]:
            test()
