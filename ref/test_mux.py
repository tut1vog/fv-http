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
    from aioquic.quic.events import ConnectionTerminated, HandshakeCompleted, StreamDataReceived, StreamReset

    class Independent(QuicConnectionProtocol):
        def __init__(self, *args, **kwargs):
            super().__init__(*args, **kwargs)
            self.http, self.heads, self.bodies = None, {}, {}
            self.done, self.resets, self.ended = asyncio.Queue(), {}, None
            self.octets, send = {}, self._quic.send_stream_data         # by stream

            def counted(sid, data, end_stream=False):
                self.octets[sid] = self.octets.get(sid, 0) + len(data)
                send(sid, data, end_stream)
            self._quic.send_stream_data = counted

        def quic_event_received(self, event):
            if isinstance(event, HandshakeCompleted):
                self.http = H3Connection(self._quic)
            if isinstance(event, ConnectionTerminated):
                self.ended = event.error_code
                self.done.put_nowait(None)
            if isinstance(event, StreamReset):
                self.resets[event.stream_id] = event.error_code
                self.done.put_nowait(event.stream_id)
            if isinstance(event, StreamDataReceived) and event.stream_id % 4 > 1:
                self.octets[event.stream_id] = self.octets.get(event.stream_id, 0) + len(event.data)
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
    a trailer section, with field lines that go into the dynamic table, and
    some that are refused."""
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
        assert await asyncio.wait_for(settle(c, ask(b"GET")), 10) == b"REF"
        wanted = {ask(b"GET"): b"REF", ask(b"POST", DATA, b"more"): DATA + b"more", ask(b"POST", b"z"*9000, extra=[(b"content-length", b"9000")]): b"z"*9000,
                  ask(b"POST", b"z"*40000): b"z"*40000,                    # one DATA frame, REF-F27
                  ask(b"POST", b"t", trailer=[(b"x-check", b"1")]): b"t",
                  **{ask(b"GET", extra=[(b"x-round", b"%d" % (i % 3)), (b"cookie", b"a=%d" % i)]): b"REF" for i in range(20)}}
        refused = {ask(b"PUT", b"x"): b"405", ask(b"GET", authority="other.invalid"): b"421", ask(b"FROB"): b"501"}
        for _ in range(len(wanted) + len(refused)):
            await asyncio.wait_for(c.done.get(), 10)
        assert c.ended is None, c.ended
        assert {i: c.bodies[i] for i in wanted} == wanted and all(c.heads[i][0][0] == (b":status", b"200") for i in wanted)
        assert all(c.heads[i][0][0] == (b":status", st) for i, st in refused.items()) and c.resets == {}
        waits = ask(b"POST", b"later", extra=[(b"expect", b"100-continue")])
        assert await asyncio.wait_for(settle(c, waits), 10) == b"later"
        # ls-qpack has used its dynamic table, and has heard about it.
        assert c.octets[6] > 20 and c.octets[7] > 10, c.octets


async def settle(c, sid):
    while sid != await c.done.get():
        pass
    return c.bodies[sid]


async def independent_server(cert, key, table=()):
    """Our client against that server."""
    import quic
    from aioquic.asyncio import serve
    from aioquic.quic.configuration import QuicConfiguration

    class Server(independent()):
        def finished(self, sid):
            fields = dict(self.heads[sid][0])
            assert fields[b":scheme"] == b"https" and fields[b":path"] in (b"/", b"/a?b")
            if fields[b":method"] == b"DELETE":
                self._quic.reset_stream(sid, 0x10b)
                self.transmit()
                return
            body = self.bodies.get(sid, b"") if fields[b":method"] == b"POST" else b"independent"
            self.http.send_headers(sid, [(b":status", b"103"), (b"link", b"</a>")])
            self.http.send_headers(sid, [(b":status", b"200"), (b"server", b"independent"), (b"content-length", str(len(body)).encode())])
            self.http.send_data(sid, body, end_stream=False)
            self.http.send_headers(sid, [(b"x-sum", b"1")], end_stream=True)
            self.transmit()
    config = QuicConfiguration(is_client=False, alpn_protocols=["h3"])
    config.load_cert_chain(cert, key)
    server = await serve(HOST, 0, configuration=config, create_protocol=Server)
    try:
        port = server._transport.get_extra_info("sockname")[1]
        got = await quic.request(HOST, port, str(cert), [("GET", "/a?b", b""), ("DELETE", "/", b""), ("POST", "/", DATA), ("POST", "/", b"z"*40000)] + [("GET", "/", b"")]*12, table)
        assert [g[0] for g in got] == list(range(0, 64, 4))
        assert [g[1:] for g in got] == [("status=200", b"independent"), ("reset=267", b""), ("status=200", DATA), ("status=200", b"z"*40000)] + [("status=200", b"independent")]*12, got
    finally:
        server.close()


A3 = b"127.0.0.1:7777"
BEGIN3, CONTROL3 = b"begin 2\nh3", b"\x00\x04\x00"
QUIET = b"end\n"


def came(sid, data, fin=1):
    return b"came %d %d %d\n" % (sid, fin, len(data)) + data


def worker3(*events, jobs=None, table=()):
    """What the controller does on each event, as a list of lists."""
    mode = [*(["server", A3] if jobs is None else ["client", A3, str(len(jobs))]), *map(str, table)]
    given = b"".join(b"job %s %s %d\n" % (m, p, len(b)) + b for m, p, b in jobs or ())
    done = subprocess.run([EXE, "quic-worker", *mode], input=given + b"".join(events), capture_output=True, timeout=20, check=True)
    out, worker3.why = done.stdout, done.stderr
    said, now = [], []
    while out:
        line, out = out.split(b"\n", 1)
        words = line.split()
        if words == [b"end"]:
            said.append(now)
            now = []
        elif words[0] == b"send":
            n = int(words[3])
            now.append(("send", int(words[1]), int(words[2]), out[:n]))
            out = out[n:]
        elif words[0] == b"give":
            n = int(words[3])
            now.append((int(words[1]), words[2].decode(), out[:n]))
            out = out[n:]
        elif words != [b"given"]:
            now.append((words[0].decode(), *map(int, words[1:])))
    assert len(said) == len(events), said
    return said


def text(tag, bits, v):
    """A string without Huffman code, RFC 9204 §4.1.2."""
    top = (1 << bits) - 1
    if len(v) < top:
        return bytes([tag + len(v)]) + v
    assert len(v) - top < 128
    return bytes([tag + top, len(v) - top]) + v


def section(*lines, prefix=b"\0\0"):
    b = prefix + b"".join(x if isinstance(x, bytes) else text(0x20, 3, x[0]) + text(0, 7, x[1]) for x in lines)
    assert len(b) < 64
    return b"\1" + bytes([len(b)]) + b


def ask3(method, *lines, path=b"\xc1", scheme=b"\xd7", authority=A3):
    return section(method, scheme, b"\x50" + text(0, 7, authority), path, *lines)


def h3_server():
    hello = [("send", 3, 0, b"\x00\x04\x05\x01\x50\x00\x07\x10"), ("send", 7, 0, b"\x03")]
    def server(*events):
        out = worker3(BEGIN3, *events)
        assert out[0] == hello
        return out[1:]
    get, post = ask3(b"\xd1"), ask3(b"\xd4")
    def status(actions, sid):
        """The status of a response that is there from its head to its end."""
        (kind, i, fin, b), = [a for a in actions if a[0] == "send" and a[1] == sid]
        assert fin == 1 and b[0] == 1 and b[2:4] == b"\0\0", actions
        if b[4] == 0xff:
            return {4: 400, 5: 403, 6: 421}[b[5]]                                # from the static table
        return 200 if b[4] == 0xd9 else int(b.split(b":status\x03")[1][:3])
    ref = ("send", 0, 1, section(b"\xd9", (b"content-length", b"3")) + b"\x00\x03REF")
    assert server(came(2, CONTROL3, 0), came(0, get)) == [[], [ref]]
    # However the octets are cut, and whichever stream comes first.
    assert server(came(0, get), came(2, CONTROL3, 0)) == [[ref], []]
    assert server(came(0, get[:5], 0), came(2, CONTROL3[:1], 0), came(0, get[5:]), came(2, CONTROL3[1:], 0)) == [[], [], [ref], []]
    # Any order and numbering of the peer's unidirectional streams, and
    # types that nobody knows: a GREASE one, ended, and one that is reset.
    assert server(came(2, b"\x02", 0), came(6, b"\x21anything"), came(10, b"\x03", 0), came(14, CONTROL3, 0),
                  came(18, b"\x40\x5fpart", 0), b"reset 18 256\n", b"reset 22 0\n", came(0, get)) == [[]]*7 + [[ref]]
    # Extension frames on the control stream and before the request.
    assert server(came(2, CONTROL3 + b"\x21\x03abc", 0), came(0, b"\x21\x00" + get)) == [[], [ref]]
    # One request is refused, or taken back, and the others are served.
    for bad, code in [(b"", 269), (ask3(b"\xd1", b"\xc4") + b"\0\2hi", 270), (ask3(b"\xd1", (b"Upper", b"x")), 270),
                      (ask3(b"\xd1", scheme=b"\xd6"), 267), (section(b"\xd1", b"\xd7", b"\xc1"), 270)]:
        assert server(came(4, bad), came(0, get)) == [[("drop", 4, code)], [ref]], bad
    assert status(server(came(0, ask3(b"\xd1", authority=b"other.invalid")))[0], 0) == 421
    assert status(server(came(0, ask3((b":method", b"PUT")) + b"\0\2hi"))[0], 0) == 405
    assert server(came(4, get[:4], 0), b"reset 4 268\n", came(0, get)) == [[], [("send", 7, 0, b"\x44"), ("drop", 4, 267)], [ref]]
    assert server(came(4, get[:4], 0), b"stopped 4 268\n", came(4, get[4:]), came(0, get))[2:] == [[], [ref]]
    # A tunnel is refused on its head, and nothing more is read.
    tunnel = section(b"\xcf", b"\x50" + text(0, 7, b"a:80"))
    out = server(came(0, tunnel, 0), came(0, b"\x00\x05hello", 0), came(4, get))
    assert 400 <= status(out[0], 0) < 500 and out[0][-1] == ("quit", 0, 256) and out[1] == [] and out[2][0][1] == 4, out
    # One that is malformed gets no answer: its stream is reset, once it is
    # whole, and the connection goes on (RFC 9114, 4.1.2 and 4.4).
    host = b"\x50" + text(0, 7, b"a:80")
    for more in ((b"\xc1",), (b"\xd7",), (b"\xd7", b"\xc1", (b":protocol", b"websocket")), ((b"X", b"1"),), (b"\xcf",)):
        assert server(came(0, section(b"\xcf", host, *more)), came(4, get)) == [[("drop", 0, 270)], [("send", 4, *ref[2:])]], more
    assert server(came(0, section(b"\xcf")), came(4, get))[0] == [("drop", 0, 270)]
    # Content that waits for a go-ahead.
    waits = ask3(b"\xd4", (b"expect", b"100-continue"))
    go = ("send", 0, 0, section(b"\xff\x00"))
    assert server(came(0, waits, 0), came(0, b"\x00\x02hi")) == [[go], [("send", 0, 1, section(b"\xd9", (b"content-length", b"2")) + b"\0\2hi")]]
    # The peer's dynamic table: a section that comes before what it refers
    # to waits for it alone, and is acknowledged.
    insert = b"\x02\x3f\xe1\x1f" + b"\xc0" + text(0, 7, A3)            # capacity 4096, :authority with a value
    early = section(b"\xd1", b"\xd7", b"\x80", b"\xc1", prefix=b"\x02\x00")
    assert server(came(0, early), came(4, get), came(6, insert, 0)) == [[], [("send", 4, *ref[2:])], [("send", 7, 0, b"\x80"), ref]]
    assert server(came(6, insert, 0), came(0, early)) == [[("send", 7, 0, b"\x01")], [("send", 7, 0, b"\x80"), ref]]
    assert server(came(6, insert[:7], 0), came(6, insert[7:], 0)) == [[], [("send", 7, 0, b"\x01")]]
    # One that will not be read is cancelled.
    assert server(came(0, early, 0), b"reset 0 268\n", came(6, insert, 0)) == [[], [("send", 7, 0, b"\x40"), ("drop", 0, 267)], [("send", 7, 0, b"\x01")]]
    # No more requests: what is under way is answered.
    out = server(came(0, get[:3], 0), b"leave\n", came(0, get[3:]), came(4, get), b"leave\n")
    assert out == [[], [("send", 3, 0, b"\x07\x01\x04")], [ref], [("send", 7, 0, b"\x44"), ("drop", 4, 267)], []], out
    for bad, code in [((came(2, b"\x00\x07\x01\x00", 0),), 266),                         # no SETTINGS first
                      ((came(2, CONTROL3, 0), came(2, CONTROL3[1:], 0)), 261),            # second SETTINGS
                      ((came(2, b"\x00\x04\x02\x02\x00", 0),), 265),                      # a setting of HTTP/2
                      ((came(2, b"\x00\x04\x01\x40", 0),), 262),                           # SETTINGS cut short
                      ((came(2, CONTROL3 + b"\x03\x01\x00", 0),), 264),                     # CANCEL_PUSH of no push
                      ((came(2, CONTROL3, 0), came(6, CONTROL3, 0)), 259),                # second control stream
                      ((came(2, b"\x01\x00", 0),), 259),                # a push stream from a client
                      ((came(2, CONTROL3, 0), came(2, b"", 1)), 260),                    # the control stream ends
                      ((came(2, CONTROL3, 0), b"reset 2 256\n"), 260),
                      ((b"stopped 3 256\n",), 260),
                      ((b"stopped 7 256\n",), 260),
                      ((came(2, b"\x02\x3f\xe2\x1f", 0),), 513),                           # more room than was offered
                      ((came(2, b"\x02\x81\x00", 0),), 513),                               # an entry that is not there
                      ((came(2, b"\x03\x80", 0),), 514),                                  # an acknowledgment of nothing
                      ((came(2, b"\x03\x01", 0),), 514),
                      ((came(0, get[:-1]),), 262),                                      # a frame cut short
                      ((came(0, b"\x04\x00" + get),), 261),                             # SETTINGS on a request
                      ((came(0, b"\x05\x01\x00" + get),), 261),                         # a promise from a client
                      ((came(0, b"\x00\x00" + get),), 261),                             # DATA first
                      ((came(0, get + get + get),), 261),
                      ((came(0, b"\x01\x03\x02\x00\x80"),), None),                       # waits for the table
                      (tuple(came(4*i, early) for i in range(17)), 512),                # too many that wait
                      ((came(6, insert, 0), came(0, section(b"\x81", prefix=b"\x02\x00"))), 512)]:
        out = server(*bad)
        assert [a for x in out for a in x if a[0] == "close"] == ([("close", code)] if code else []), (bad, out)
        assert worker3.why == (b"the peer broke the protocol\n" if code else b""), (bad, worker3.why)
        if code:
            assert server(*bad, came(0, get)) == out + [[]], bad
    assert server(came(0, get), b"ends\n", came(4, get)) == [[ref], [], []]
    # What HF allows and a bound of the program refuses, and what QUIC
    # excludes, are not called faults of the peer.
    endless = b"\x02\x3f" + b"\xff"*11 + b"\x01"                                     # an integer of twelve octets
    assert server(came(2, endless, 0)) == [[("close", 513)]] and b"went past a limit" in worker3.why, worker3.why
    assert server(came(0, section(b"\xff" + b"\x80"*11 + b"\0"))) == [[("close", 512)]] and b"went past a limit" in worker3.why, worker3.why
    assert worker3(b"begin 2\nh2") == [[("close", 258)]] and b"what QUIC excludes" in worker3.why, worker3.why


def h3_client():
    hello = [("send", 2, 0, b"\x00\x04\x05\x01\x50\x00\x07\x10"), ("send", 6, 0, b"\x03")]
    jobs = [(b"GET", b"/", b""), (b"POST", b"/x", b"abc")]
    def client(*events):
        out = worker3(BEGIN3, *events, jobs=jobs)
        assert out[0][:2] == hello and [a[1:3] for a in out[0][2:]] == [(0, 1), (4, 1)]
        return out[1:]
    ok, early = section(b"\xd9"), section(b"\xd8", prefix=b"\0\0")
    fine, over = (0, "status=200", b""), ("close", 256)
    assert client(came(4, ok + b"\0\2hi"), came(0, ok)) == [[], [fine, (4, "status=200", b"hi"), over]]
    hint = section((b":status", b"103"), (b"link", b"x"))
    assert client(came(0, hint + ok), came(4, ok + b"\0\1h\0\1i" + section((b"x-sum", b"1")))) == [[], [fine, (4, "status=200", b"hi"), over]]
    assert client(came(0, ok), b"reset 4 267\n") == [[], [("send", 6, 0, b"\x44"), fine, (4, "reset=267", b""), over]]
    assert client(came(0, ok), came(3, CONTROL3 + b"\x07\x01\x04", 0)) == [[], [("send", 6, 0, b"\x44"), ("quit", 4, 268), fine, (4, "unprocessed", b""), over]]
    assert client(came(3, CONTROL3 + b"\x07\x01\x08", 0), came(0, ok), came(4, ok)) == [[], [], [fine, (4, "status=200", b""), over]]
    # Responses that are malformed are not reported as responses.
    for bad in (section(b"\xd9", b"\xc4") + b"\0\1x", section((b"x-a", b"b")), hint, section(b"\xd9", (b"connection", b"close")), section((b":status", b"204")) + b"\0\1x", b""):
        assert client(came(4, bad), came(0, ok)) == [[], [fine, (4, "malformed", b""), over]], bad
    assert client(came(0, ok), b"ends\n") == [[], [fine, (4, "lost", b"")]]
    for bad, code in [(came(1, b""), 259), (came(3, b"\x01\x00", 0), 264), (came(0, b"\x05\x01\x00"), 264), (came(0, ok + b"\x01\x01\x00"), 512),
                      (came(0, b"\0\1x"), 261), (came(3, CONTROL3 + b"\x0d\x01\x00", 0), 261), (came(3, CONTROL3 + b"\x07\x01\x05", 0), 264)]:
        assert client(came(4, ok), bad) == [[], [(0, "lost", b""), (4, "status=200", b""), ("close", code)]], (bad, code, client(came(4, ok), bad))


def h3_between(jobs, seed, cut=None, wishes=None, rooms=((), ()), written=None):
    """The two extracted programs, with a transport that delivers in order on
    each stream, cut anywhere, streams in any order; stopped after [cut].
    [wishes] are what the user (0) or the operator (1) wants, at any time.
    With [rooms] the programs use the dynamic table: its size, and how many
    streams may wait, as each side announces them. [written] collects the
    octets of each stream."""
    from random import Random
    rnd = Random(seed)
    modes = [["client", A3, str(len(jobs)), *map(str, rooms[0])], ["server", A3, *map(str, rooms[1])]]
    ps = [subprocess.Popen([EXE, "quic-worker", *m], stdin=subprocess.PIPE, stdout=subprocess.PIPE) for m in modes]
    ways = [{}, {}]  # what is on its way to each side: stream -> [octets, ended]
    notices, done = [[], []], [set(), set()]  # resets and refusals on their way; streams that have ended there
    wishes, sent = list(wishes or ()), set()
    given, over = [], False

    def event(who, line, data=b""):
        nonlocal over
        p = ps[who]
        p.stdin.write(line + data)
        p.stdin.flush()
        while (action := p.stdout.readline()) != b"end\n":
            match action.split():
                case [b"send", i, fin, n]:
                    way = ways[1-who].setdefault(int(i), [b"", False])
                    assert not way[1], action
                    octets = p.stdout.read(int(n))
                    way[0] += octets
                    way[1] = fin == b"1"
                    if written is not None:
                        written[who, int(i)] = written.get((who, int(i)), b"") + octets
                    sent.add((who, int(i)))
                case [b"drop", i, b"267"] if who == 1 and wishes is not None:
                    assert (1, int(i)) not in sent, action      # nothing was written for it
                    notices[0].append((b"reset", int(i), b"267"))
                case [b"quit", i, code] if code == (b"268", b"267")[who]:
                    notices[1-who].append((b"stopped", int(i), code))
                    if rnd.random() < .5:                        # QUIC may answer with a reset of its own
                        notices[who].append((b"reset", int(i), code))
                case [b"give", i, what, n]:
                    given.append((int(i), what.decode(), p.stdout.read(int(n))))
                case [b"given"]:
                    pass
                case [b"close", b"256"] if who == 0:
                    over = True
                case _:
                    raise AssertionError((who, action))

    try:
        ps[0].stdin.write(b"".join(b"job %s %s %d\n" % (m, p, len(b)) + b for m, p, b in jobs))
        for who in rnd.sample((0, 1), 2):
            event(who, BEGIN3)
        steps = 0
        while not over and steps != cut:
            ready = [(who, i) for who in (0, 1) for i, w in ways[who].items() if (w[0] or w[1]) and i not in done[who]]
            told = [(who, x) for who in (0, 1) for x in notices[who] if x[0] == b"stopped" or x[1] not in done[who]]
            if wishes and rnd.random() < .2:
                who, line = wishes.pop(rnd.randrange(len(wishes)))
                event(who, line)
                continue
            if told and (not ready or rnd.random() < .3):
                who, x = rnd.choice(told)
                notices[who].remove(x)
                if x[0] == b"reset":
                    done[who].add(x[1])
                event(who, b"%s %d %s\n" % x)
                steps += 1
                continue
            assert ready, "nothing to deliver, and not done"
            who, i = rnd.choice(ready)
            way = ways[who][i]
            n = rnd.choice((1, 2, 7, len(way[0]))) if way[0] else 0
            data, way[0] = way[0][:n], way[0][n:]
            fin = way[1] and not way[0] and rnd.random() < .7
            if fin:
                del ways[who][i]
                done[who].add(i)
            if data or fin:
                event(who, came(i, data, fin))
                steps += 1
        for who in rnd.sample((0, 1), 2):
            event(who, b"ends\n")
        return given, steps
    finally:
        for p in ps:
            p.stdin.close()
            p.stdout.close()
            p.wait()


def h3_pair():
    jobs = [(b"GET", b"/", b""), (b"GET", b"/", b""), (b"POST", b"/", b"a\0b"*9), (b"HEAD", b"/", b""), (b"PUT", b"/", b"hi")]
    whole, _ = h3_between(jobs, 0)
    assert [g[:2] for g in whole] == [(4*i, "status=%d" % s) for i, s in enumerate((200, 200, 200, 200, 405))], whole
    assert whole[0][2] == whole[1][2] == b"REF" and whole[2][2] == b"a\0b"*9
    for seed in range(1, 20):
        got, steps = h3_between(jobs, seed)
        assert got == whole, seed
        cut, _ = h3_between(jobs, seed, steps*seed//20)
        assert len(cut) == len(whole) and all(c in (w, (w[0], "lost", b"")) for c, w in zip(cut, whole)), (seed, cut)
    # Requests taken back (0, 8) or declined (4), and a GOAWAY: an outcome
    # for each, the right answer to what nobody has given up.
    wishes = [(0, b"cancel 0\n"), (1, b"cancel 4\n"), (0, b"cancel 8\n"), (0, b"cancel 40\n"), (0, b"leave\n")]
    seen = set()
    for seed in range(60):
        got, _ = h3_between(jobs, seed, wishes=wishes + [(1, b"leave\n")]*(seed % 2))
        may = {0: {"cancelled"}, 4: {"reset=267"}, 8: {"cancelled"}, 12: set(), 16: set()}
        assert [g[0] for g in got] == list(may), (seed, got)
        for g, w in zip(got, whole):
            assert g == w or g[2] == b"" and g[1] in may[g[0]] | ({"reset=267", "unprocessed"} if seed % 2 else set()), (seed, g)
            seen.add(g[1])
    assert seen == {"status=200", "status=405", "cancelled", "reset=267", "unprocessed"}, seen


def h3_long_frames():
    """REF-F27, kept for good: a frame of more than 16383 octets, which these
    programs accept and never write. The layer with the dynamic table once
    garbled its length, and no run between two of these programs could show
    it. DATA and HEADERS, requests and responses; with the dynamic table as
    without. [independent_client] and [independent_server] do the same with
    DATA frames of another implementation."""
    def frame(kind, b):
        return bytes([kind]) + (0x80000000 + len(b)).to_bytes(4, "big") + b
    def head(first, n):                      # with a line whose value has n octets
        octets, rest = b"\0\0" + first + text(0x20, 3, b"x-a") + b"\x7f", n - 127
        while rest >= 128:
            octets, rest = octets + bytes([rest % 128 + 128]), rest // 128
        return frame(1, octets + bytes([rest]) + b"b"*n)
    ask = b"\xd7\x50" + text(0, 7, A3) + b"\xc1"
    for table in (), (4096, 16):
        def answer(sent):                    # the end of what the server says
            out = worker3(BEGIN3, came(0, sent[:100], 0), came(0, sent[100:]), table=table)
            assert out[1] == [] and [a[:3] for a in out[2]] == [("send", 0, 1)], (table, out)
            return out[2][0][3]
        def outcome(sent):
            return worker3(BEGIN3, came(0, sent[:100], 0), came(0, sent[100:]), jobs=[(b"GET", b"/", b"")], table=table)[1:]
        for n in 16383, 16384, 40000, 70000:
            z = b"z"*n
            got = answer(head(b"\xd4" + ask, n) + frame(0, z))
            assert got.count(b"z") == n, (table, n)
            assert answer(head(b"\xd1" + ask, n)).endswith(b"\0\3REF"), (table, n)
            assert outcome(head(b"\xd9", n) + frame(0, z)) == [[], [(0, "status=200", z), ("close", 256)]], (table, n)
            assert outcome(section(b"\xd9") + frame(0, z) + head(b"", n)) == [[], [(0, "status=200", z), ("close", 256)]], (table, n)


def h3_dynamic():
    """The programs with the dynamic table: every run gives what the static
    ones give, whatever each side allows, and however the streams overtake
    each other."""
    jobs = [(b"GET", b"/", b""), (b"GET", b"/", b""), (b"POST", b"/", b"a\0b"*9), (b"HEAD", b"/", b""), (b"PUT", b"/", b"hi")]
    whole, _ = h3_between(jobs, 0)
    for rooms in ((4096, 16), (4096, 16)), ((4096, 1), (0, 0)), ((200, 2), (100, 1)), ((100, 16), (64, 3)), ((33, 0), (4096, 16)), ((16383, 100), (1, 1)):
        fills = answers = 0
        for seed in range(8):
            written = {}
            assert h3_between(jobs, seed, rooms=rooms, written=written)[0] == whole, (rooms, seed)
            fills = max(fills, len(written.get((1, 11), b"")))      # insertions by the server
            answers = max(answers, len(written.get((0, 6), b"")))   # what the client reports
            # The requests went out before the SETTINGS of the server came: the
            # client's encoder has said its capacity at most.
            assert len(written.get((0, 10), b"")) <= 4, (rooms, seed, written[0, 10])
        assert (fills > 40 and answers > 2) == (rooms[0][0] >= 100), (rooms, fills, answers)
    wishes = [(0, b"cancel 0\n"), (1, b"cancel 4\n"), (0, b"cancel 8\n"), (1, b"leave\n")]
    seen = set()
    for seed in range(40):
        got, steps = h3_between(jobs, seed, wishes=wishes, rooms=((4096, 4), (4096, 4)))
        assert [g[0] for g in got] == [w[0] for w in whole] and all(g == w or g[1] in ("cancelled", "reset=267", "unprocessed") and not g[2] for g, w in zip(got, whole)), (seed, got)
        seen |= {g[1] for g in got}
        cut, _ = h3_between(jobs, seed, steps//2, rooms=((4096, 4), (4096, 4)))
        assert all(c in (w, (w[0], "lost", b"")) for c, w in zip(cut, whole)), (seed, cut)
    assert seen == {"status=200", "status=405", "cancelled", "reset=267", "unprocessed"}, seen
    # Both answers refer to a line that is still on its way; they wait, and
    # are read when it comes.
    lines, uses = b"\x02\x3f\xe1\x1f\x4e" + b"content-length\x013", b"\1\4\2\0\xd9\x80\0\3REF"
    two = [(b"GET", b"/", b"")]*2
    ok = (0, "status=200", b"REF"), (4, "status=200", b"REF")
    out = worker3(BEGIN3, came(4, uses), came(0, uses), came(11, lines[:-1], 0), came(11, lines[-1:], 0), jobs=two, table=(4096, 4))
    assert out[1:] == [[], [], [], [("send", 6, 0, b"\x80\x84"), *ok, ("close", 256)]], out
    # Such a server and what a peer must not do.
    insert = b"\x02\x3f\xe1\x1f" + b"\xc0" + text(0, 7, A3)
    early = section(b"\xd1", b"\xd7", b"\x80", b"\xc1", prefix=b"\x02\x00")
    def server(*events, table=(4096, 2)):
        return worker3(BEGIN3, *events, table=table)[1:]
    for bad, code in [((came(2, b"\x02\x3f\xe2\x1f", 0),), 513),                       # more room than was offered
                      ((came(2, b"\x02\x81\x00", 0),), 513),
                      ((came(2, b"\x02", 0), came(6, b"\x02", 0)), 259),               # a second encoder stream
                      ((came(2, b"\x03", 0), came(6, b"\x03", 0)), 259),
                      ((came(2, CONTROL3, 0), came(6, CONTROL3, 0)), 259),
                      # At once, before either has said its SETTINGS; and a
                      # control stream that ends before them.
                      ((came(2, b"\0", 0), came(6, b"\0", 0)), 259),
                      ((came(2, CONTROL3, 0), came(6, b"\0", 0)), 259),
                      ((came(2, b"\0", 0), b"reset 2 256\n"), 260),
                      ((came(2, b"\0\4", 1),), 260),
                      ((came(2, b"\x02", 1),), 260),
                      ((came(2, b"\x03", 0), b"reset 2 256\n"), 260),
                      ((b"stopped 11 256\n",), 260), ((b"stopped 7 256\n",), 260),
                      ((came(2, b"\x03\x80", 0),), 514), ((came(2, b"\x03\x01", 0),), 514),
                      ((came(2, b"\x00\x07\x01\x00", 0),), 266),
                      ((came(2, CONTROL3 + CONTROL3[1:], 0),), 261),
                      ((came(2, b"\x00\x04\x02\x02\x00", 0),), 265),
                      (tuple(came(4*i, early) for i in range(3)), 512),                 # one more than may wait
                      ((came(6, insert, 0), came(0, section(b"\x81", prefix=b"\x02\x00"))), 512)]:
        out = server(*bad)
        assert [a[1] for x in out for a in x if a[0] == "close"] == [code], (bad, out)
        assert worker3.why == b"the peer broke the protocol\n", (bad, worker3.why)
    assert server(came(0, early), came(6, insert, 0))[1][0] == ("send", 7, 0, b"\x80")


def certificate(where):
    from cryptography import x509
    from cryptography.hazmat.primitives import hashes, serialization
    from cryptography.hazmat.primitives.asymmetric import ec
    from datetime import datetime, timedelta, timezone
    from ipaddress import ip_address
    key, cert = where/"key.pem", where/"cert.pem"
    k = ec.generate_private_key(ec.SECP256R1())
    name = x509.Name([x509.NameAttribute(x509.NameOID.COMMON_NAME, HOST)])
    now = datetime.now(timezone.utc)
    c = (x509.CertificateBuilder().subject_name(name).issuer_name(name).public_key(k.public_key())
         .serial_number(x509.random_serial_number()).not_valid_before(now-timedelta(minutes=5))
         .not_valid_after(now+timedelta(hours=1))
         .add_extension(x509.SubjectAlternativeName([x509.IPAddress(ip_address(HOST))]), False)
         .sign(k, hashes.SHA256()))
    cert.write_bytes(c.public_bytes(serialization.Encoding.PEM))
    key.write_bytes(k.private_bytes(serialization.Encoding.PEM, serialization.PrivateFormat.PKCS8, serialization.NoEncryption()))
    return key, cert


def h3():
    import quic
    h3_server()
    h3_client()
    h3_pair()
    h3_dynamic()
    h3_long_frames()
    with tempfile.TemporaryDirectory() as tmp:
        key, cert = certificate(Path(tmp))
        for table in (), (4096, 16):
            with running(sys.executable, HERE/"quic.py", "server", "0", cert, key, *(["--table", *map(str, table)] if table else [])) as p:
                jobs = [("GET", "/", b""), ("POST", "/", DATA), ("POST", "/", b"z"*40000), ("HEAD", "/", b"")]
                got = asyncio.run(quic.request(HOST, p, str(cert), jobs, table))
                assert [g[1:] for g in got] == [("status=200", b) for b in (b"REF", DATA, b"z"*40000, b"")], got
                asyncio.run(independent_client(p, cert))
            asyncio.run(independent_server(cert, key, table))
    print("PASS HTTP/3 over QUIC, authenticated loopback, concurrent streams, both ends under random schedules, with the static and with the dynamic table, both ways with an independent HTTP/3", flush=True)


if __name__ == "__main__":
    for test in (proxy, h2, bridge, h3):
        if len(sys.argv) == 2 or test.__name__ in sys.argv[2:]:
            test()
