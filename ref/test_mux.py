"""Acceptance tests. Third-party HTTP implementations appear only here."""
from pathlib import Path
import asyncio
import http.client
import itertools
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
    print("PASS proxy, curl and Python, binary, chunking, Via, reuse, loop and errors", flush=True)


def h2_client(p, m, n, data=b""):
    r = subprocess.run([EXE, "h2-client", HOST, str(p), m, "/", str(n)],
                       input=data, capture_output=True, timeout=12)
    assert r.returncode == 0, r
    assert r.stderr.count(b"status=200") == n, r
    assert r.stdout == (b"REF" if m == "GET" else data) * n, r


def h2():
    with running(EXE, "h2-server", "0") as p:
        h2_client(p, "GET", 3)
        h2_client(p, "HEAD", 1)
        h2_client(p, "POST", 4, DATA)
        secure = convert("request", 1, 2, b"GET / HTTP/1.1\r\nHost:a\r\n\r\n")
        rejected = exchange(p, [secure])
        assert rejected == b"\x00\x00\x00\x04\x00\x00\x00\x00\x00"
        # SETTINGS and PING are answered in order, whatever the cuts.
        empty = b"\x00\x00\x00\x04\x00\x00\x00\x00\x00"
        ping = b"\x00\x00\x08\x06\x00\x00\x00\x00\x00REFPING!"
        text = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n" + empty + ping
        due = empty + empty[:4] + b"\x01" + empty[5:] + ping[:4] + b"\x01" + ping[5:]
        for cut in ([text], [text[:30], text[30:44], text[44:]]):
            assert exchange(p, cut) == due
        # DATA on an idle stream ends the connection without an answer.
        assert exchange(p, [text, b"\x00\x00\x00\x00\x01\x00\x00\x00\x01"]).startswith(empty)
        print("PASS HTTP/2 REF streams", flush=True)
        node = """
const c = require('node:http2').connect('http://127.0.0.1:' + process.argv[1]);
let pending = 3;
for (const x of ['one','two','three']) {
  const s = c.request({ ':method': 'POST', ':path': '/' });
  let b = '';
  s.on('data', y => b += y).on('end', () => {
    if (b !== x) process.exit(1);
    if (!--pending) c.close();
  });
  s.end(x);
}
"""
        subprocess.run(["node", "-e", node, str(p)], check=True, timeout=10)
    node = """
const s = require('node:http2').createServer();
s.on('stream', (x,h) => {let b=[]; x.on('data',y=>b.push(y)).on('end',()=>{
 x.respond({':status':200}); x.end(h[':method']==='GET'?'REF':Buffer.concat(b))})});
s.listen(0,'127.0.0.1',()=>console.log('READY',s.address().port))
"""
    with running("node", "-e", node) as p:
        h2_client(p, "GET", 2)
        h2_client(p, "POST", 3, DATA)
    print("PASS HTTP/2 Node in both directions", flush=True)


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
    reject, quiet = b"close 257\nend\n", b"end\n"
    answer = server(begin, came(2, control, 0), came(0, good))
    assert answer.startswith(quiet + b"send 0 1 ") and answer.endswith(b"REF" + quiet), answer
    # However the octets are cut, and with the request before the control stream.
    assert server(begin, came(0, good[:5], 0), came(0, good[5:]), came(2, control[:1], 0), came(2, control[1:], 0)) == quiet*2 + answer
    for bad in [(came(2, control, 0), came(0, wrong)),          # another authority
                (came(2, control, 0), came(0, good[:-1])),      # cut short
                (came(2, control, 0), came(0, good), came(0, b"x")),  # after FIN
                (came(2, control, 0), came(1, good)),           # a server's stream
                (came(2, control, 0), came(2, b"", 1)),         # the control stream ends
                (came(2, control, 0), came(2, control[1:], 0)), # second SETTINGS
                (came(2, b"\x00\x07\x01\x00", 0),),              # no SETTINGS first
                (came(0, good), b"ends\n")]:
        assert server(begin, *bad).endswith(reject), bad
        assert server(begin, *bad, came(0, good)).endswith(reject + quiet), bad
    assert server(b"begin 2\nh2") == reject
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
    print("PASS HTTP/3 over QUIC, authenticated loopback, concurrent streams", flush=True)


if __name__ == "__main__":
    for test in (proxy, h2, bridge, h3):
        if len(sys.argv) == 2 or test.__name__ in sys.argv[2:]:
            test()
