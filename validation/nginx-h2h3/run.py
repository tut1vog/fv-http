#!/usr/bin/env python3
"""Measure nginx's HTTP/2 and HTTP/3 request handling against fv-http's models.

    python3 validation/nginx-h2h3/run.py NGINX_BINARY DRIVER [--n N] [--seed S]

NGINX_BINARY is an nginx built with --with-http_v2_module and
--with-http_v3_module; DRIVER is _build/default/validation/nginx-h2h3/ngxh2h3.exe
(the extracted NgxH2.ngx_h2_section / NgxH3.ngx3_section).

nginx proxies every request to a backend in this script that answers with the
HTTP/1.1 request it received, so a request nginx accepts shows the regular
fields it kept (and how it wrote the request upstream).  Each case is sent on
a fresh connection: HTTP/2 with the h2 library (outbound validation and
normalization off), HTTP/3 with aioquic (which does not validate outbound
fields).  The case passes when nginx's outcome (accepted with these kept
fields, or refused) is the model's.

Then the stream-state witnesses of NgxH2 (DATA on an idle stream, DATA on a
half-closed (remote) stream) and the downgrade observations (what nginx writes
to the HTTP/1.1 upstream) are run on raw frames.

Requirements: pip install h2 aioquic.
"""
import argparse, asyncio, os, random, shutil, socket, ssl, subprocess, sys
import tempfile, threading, time

import h2.config, h2.connection, h2.events, h2.settings
from aioquic.asyncio.client import connect as quic_connect
from aioquic.asyncio.protocol import QuicConnectionProtocol
from aioquic.h3.connection import H3_ALPN, H3Connection
from aioquic.h3.events import DataReceived, HeadersReceived
from aioquic.quic.configuration import QuicConfiguration
from aioquic.quic.events import ConnectionTerminated, StreamReset

HERE = os.path.dirname(os.path.abspath(__file__))

# Fields the proxy module replaces or removes on the way upstream
# (ngx_http_proxy_headers and proxy_set_header defaults); they are left out of
# the comparison of kept fields.
PROXY_OWN = {b"host", b"connection", b"content-length", b"transfer-encoding",
             b"te", b"keep-alive", b"expect", b"upgrade"}

# --------------------------------------------------------------------------
# Backend: answers with the request it received.

class Backend:
    def __init__(self):
        self.sock = socket.socket()
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(64)
        self.port = self.sock.getsockname()[1]
        threading.Thread(target=self.loop, daemon=True).start()

    def loop(self):
        while True:
            c, _ = self.sock.accept()
            threading.Thread(target=self.serve, args=(c,), daemon=True).start()

    def serve(self, c):
        c.settimeout(5)
        data = b""
        try:
            while b"\r\n\r\n" not in data:
                d = c.recv(65536)
                if not d:
                    return
                data += d
            head, _, body = data.partition(b"\r\n\r\n")
            lines = head.split(b"\r\n")
            cl = None
            chunked = False
            for l in lines[1:]:
                n, _, v = l.partition(b":")
                if n.lower() == b"content-length":
                    cl = int(v.strip())
                if n.lower() == b"transfer-encoding" and b"chunked" in v.lower():
                    chunked = True
            if cl is not None:
                while len(body) < cl:
                    d = c.recv(65536)
                    if not d:
                        break
                    body += d
            elif chunked:
                while not body.endswith(b"0\r\n\r\n"):
                    d = c.recv(65536)
                    if not d:
                        break
                    body += d
            req = head + b"\r\n\r\n" + body
            c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\nConnection: close\r\n\r\n"
                      % len(req) + req)
        except OSError:
            pass
        finally:
            c.close()


def upstream_fields(req):
    """The regular fields of the request nginx wrote upstream, in order."""
    head = req.split(b"\r\n\r\n", 1)[0]
    out = []
    for l in head.split(b"\r\n")[1:]:
        n, sep, v = l.partition(b": ")
        assert sep, l
        out.append((n, v))
    return out

# --------------------------------------------------------------------------
# nginx

class Nginx:
    def __init__(self, binary, backend_port):
        self.dir = tempfile.mkdtemp(prefix="ngx-h2h3-")
        os.makedirs(os.path.join(self.dir, "tmp"))
        os.makedirs(os.path.join(self.dir, "logs"))
        subprocess.run(["openssl", "req", "-x509", "-newkey", "rsa:2048", "-nodes",
                        "-keyout", os.path.join(self.dir, "key.pem"),
                        "-out", os.path.join(self.dir, "cert.pem"),
                        "-days", "2", "-subj", "/CN=a"], check=True, capture_output=True)
        s = socket.socket(); s.bind(("127.0.0.1", 0)); self.port = s.getsockname()[1]; s.close()
        conf = open(os.path.join(HERE, "nginx.conf")).read()
        conf = (conf.replace("@DIR@", self.dir).replace("@PORT@", str(self.port))
                    .replace("@BACKEND@", str(backend_port)))
        cpath = os.path.join(self.dir, "nginx.conf")
        open(cpath, "w").write(conf)
        self.proc = subprocess.Popen([binary, "-p", self.dir, "-c", cpath],
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(100):
            try:
                socket.create_connection(("127.0.0.1", self.port), 0.2).close()
                return
            except OSError:
                time.sleep(0.05)
        raise SystemExit("nginx did not start; see " + self.dir)

    def stop(self):
        self.proc.terminate()
        self.proc.wait()
        shutil.rmtree(self.dir, ignore_errors=True)

# --------------------------------------------------------------------------
# HTTP/2

def tls_h2(port):
    ctx = ssl.create_default_context()
    ctx.check_hostname = False
    ctx.verify_mode = ssl.CERT_NONE
    ctx.set_alpn_protocols(["h2"])
    s = socket.create_connection(("127.0.0.1", port), 5)
    s = ctx.wrap_socket(s, server_hostname="a")
    assert s.selected_alpn_protocol() == "h2"
    return s


def h2_conn():
    cfg = h2.config.H2Configuration(client_side=True, header_encoding=None,
                                    validate_outbound_headers=False,
                                    normalize_outbound_headers=False,
                                    validate_inbound_headers=False,
                                    normalize_inbound_headers=False)
    return h2.connection.H2Connection(cfg)


def h2_events(s, conn, until, timeout=3.0):
    """Feed frames to conn until `until(event)` holds; returns all events."""
    evs = []
    s.settimeout(timeout)
    end = time.time() + timeout
    while time.time() < end:
        try:
            d = s.recv(65536)
        except (socket.timeout, ssl.SSLError, OSError):
            break
        if not d:
            evs.append("EOF")
            break
        for e in conn.receive_data(d):
            evs.append(e)
            if until(e):
                return evs
        out = conn.data_to_send()
        if out:
            s.sendall(out)
    return evs


def outcome_of(status, body, reset, goaway):
    if goaway is not None:
        return ("REFUSED", "GOAWAY %d" % goaway)
    if reset is not None:
        return ("REFUSED", "RST_STREAM %d" % reset)
    if status == b"200":
        return ("ACCEPT", upstream_fields(body))
    if status in (b"400", b"405"):
        return ("REFUSED", status.decode())
    return ("OTHER", "status %r" % status)


def h2_request(port, fields, body=None):
    s = tls_h2(port)
    conn = h2_conn()
    conn.initiate_connection()
    s.sendall(conn.data_to_send())
    conn.send_headers(1, fields, end_stream=body is None)
    if body is not None:
        conn.send_data(1, body, end_stream=True)
    s.sendall(conn.data_to_send())
    status = None; data = b""; reset = None; goaway = None
    for e in h2_events(s, conn, lambda e: isinstance(e, (h2.events.StreamEnded, h2.events.StreamReset,
                                                          h2.events.ConnectionTerminated))):
        if isinstance(e, h2.events.ResponseReceived):
            status = dict(e.headers).get(b":status")
        elif isinstance(e, h2.events.DataReceived):
            data += e.data
            conn.acknowledge_received_data(e.flow_controlled_length, e.stream_id)
        elif isinstance(e, h2.events.StreamReset):
            reset = e.error_code
        elif isinstance(e, h2.events.ConnectionTerminated):
            goaway = e.error_code
    s.close()
    return outcome_of(status, data, reset, goaway)

# --------------------------------------------------------------------------
# HTTP/3

class H3Client(QuicConnectionProtocol):
    def __init__(self, *a, **k):
        super().__init__(*a, **k)
        self.h3 = H3Connection(self._quic)
        self.done = asyncio.get_event_loop().create_future()
        self.status = None; self.data = b""; self.reset = None; self.closed = None

    def quic_event_received(self, ev):
        if isinstance(ev, StreamReset):
            self.reset = ev.error_code
            if not self.done.done(): self.done.set_result(None)
        if isinstance(ev, ConnectionTerminated):
            self.closed = ev.error_code
            if not self.done.done(): self.done.set_result(None)
        for e in self.h3.handle_event(ev):
            if isinstance(e, HeadersReceived):
                self.status = dict(e.headers).get(b":status")
                if e.stream_ended and not self.done.done(): self.done.set_result(None)
            elif isinstance(e, DataReceived):
                self.data += e.data
                if e.stream_ended and not self.done.done(): self.done.set_result(None)


async def h3_request_async(port, fields):
    cfg = QuicConfiguration(is_client=True, alpn_protocols=H3_ALPN, verify_mode=ssl.CERT_NONE,
                            server_name="a")
    async with quic_connect("127.0.0.1", port, configuration=cfg, create_protocol=H3Client) as c:
        sid = c._quic.get_next_available_stream_id()
        c.h3.send_headers(sid, fields, end_stream=True)
        c.transmit()
        try:
            await asyncio.wait_for(c.done, 3)
        except asyncio.TimeoutError:
            return ("OTHER", "timeout")
        return outcome_of(c.status, c.data, c.reset, c.closed)


def h3_request(port, fields):
    return asyncio.run(h3_request_async(port, fields))

# --------------------------------------------------------------------------
# The model

class Model:
    def __init__(self, driver):
        self.p = subprocess.Popen([driver], stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def ask(self, ver, fields):
        enc = ",".join(n.hex() + ":" + v.hex() for n, v in fields) or "-"
        self.p.stdin.write(("%s %s\n" % (ver, enc)).encode()); self.p.stdin.flush()
        out = self.p.stdout.readline().decode().rstrip("\n")
        head, rfc = out.split("\t")
        if head == "REJECT":
            return ("REFUSED", None), rfc
        kept = head.split(" ", 1)[1]
        kept = [] if kept == "-" else [tuple(bytes.fromhex(x) for x in p.split(":")) for p in kept.split(",")]
        return ("ACCEPT", kept), rfc


def comparable(kept):
    return [(n, v) for n, v in kept if n.lower() not in PROXY_OWN]


def agrees(model, real):
    if model[0] != real[0]:
        return False
    if model[0] == "ACCEPT":
        return comparable(model[1]) == comparable(real[1])
    return True

# --------------------------------------------------------------------------
# Cases

def req(extra=(), m=b"GET", sch=b"https", auth=b"a", path=b"/"):
    return [(b":method", m), (b":scheme", sch), (b":authority", auth), (b":path", path)] + list(extra)

# The witnesses of theories/NgxH2.v and theories/NgxH3.v, by theorem name.
WITNESSES = [
    ("ngx_dev_drop_high_name", "H2", req([(b"a\x80", b"b")])),
    ("ngx_dev_drop_at_name", "H2", req([(b"a@b", b"1")])),
    ("ngx_dev_edge_ws", "H2", req([(b"a", b" b")])),
    ("ngx_refuses_proxy_connection", "H2", req([(b"proxy-connection", b"x")])),
    ("ngx_lim_dup_unique", "H2", req([(b"if-match", b"1"), (b"if-match", b"2")])),
    ("ngx_refuses_empty_name", "H2", req([(b"", b"b")])),
    ("ngx_checks_bad_host", "H2", [(b":method", b"GET"), (b":scheme", b"https"), (b":path", b"/"), (b"host", b"a/b")]),
    ("ngx_lim_trace", "H2", req(m=b"TRACE")),
    ("ngx_lim_method", "H2", req(m=b"get")),
    ("ngx_lim_asterisk", "H2", req(m=b"OPTIONS", path=b"*")),
    ("ngx_lim_no_authority", "H2", [(b":method", b"GET"), (b":scheme", b"https"), (b":path", b"/")]),
    ("ngx_lim_host_spelling", "H2", req([(b"host", b"A:443")])),
    ("ngx_checks_host", "H2", req([(b"host", b"b")])),
    ("ngx_path_is_byte_class", "H2", req(path=b"/\x80")),
    ("ngx3_dev_drop_pseudo", "H3", [(b":x_y", b"1")] + req()),
    ("ngx3_dev_drop_name", "H3", req([(b"a@b", b"1")])),
    ("ngx3_dev_edge_ws", "H3", req([(b"a", b" b")])),
    ("ngx3_refuses_proxy_connection", "H3", req([(b"proxy-connection", b"x")])),
    ("ngx3_path_is_not_h3_conforming", "H3", req(path=b"/\x80")),
    ("ngx3_host_same_value (differs)", "H3", req([(b"host", b"b")])),
    ("ngx3_host_same_value (spelling)", "H3", req([(b"host", b"A:443")])),
    ("ngx3_lim_trace", "H3", req(m=b"TRACE")),
    ("ngx3_lim_method", "H3", req(m=b"get")),
    ("（`ngx3_dev_drop_pseudo` 在 HTTP/2 上）", "H2", [(b":x_y", b"1")] + req()),
]

# URI normalization (ngx_http_process_request_uri) is left out of the models on
# purpose (it only makes nginx refuse more, NgxH2's header comment): nginx
# refuses these, the models accept them.
KNOWN_WIDER = [
    ("URI 规范化：坏的 %-编码", "H2", req(path=b"/%zz")),
    ("URI 规范化：根之上的 ..", "H2", req(path=b"/..")),
    ("URI 规范化：%00", "H3", req(path=b"/%00")),
    ("URI 规范化：%2e%2e", "H3", req(path=b"/%2e%2e")),
]

NAMES = [b"a", b"b", b"x-y", b"a@b", b"a_b", b"A", b"aB", b"a\x80", b"a b", b"a\x7f", b"a:b",
         b"", b":x_y", b":a", b"proxy-connection", b"connection", b"keep-alive", b"upgrade",
         b"te", b"host", b"x\xff", b"if-match", b"content-length", b"user-agent", b"expect"]
VALUES = [b"1", b" b", b"b ", b"", b"trailers", b"TRAILERS", b"x\x01y", b"a\x00", b"a\rb", b"a\nb",
          b"a", b"\t", b"a\x80", b"A:443", b"b", b"0", b"00", b"x", b"-1", b"a b", b"[::1]"]
METHODS = [b"TRACE", b"CONNECT", b"GET", b"get", b"OPTIONS", b"POST", b"FOO", b"FO_O", b"G T", b"", b"GE\x80T", b"PATCH", b"M-1"]
SCHEMES = [b"https", b"http", b"1x", b"h+t.-p", b"", b"ht_p"]
PATHS = [b"/", b"*", b"/a b", b"/\x80", b"a", b"", b"/a?b#c", b"/\x7f", b"/%41", b"/a/../b", b"//"]
AUTHS = [b"a", b"A:443", b"a:443", b"a:99999", b"[::1]", b"a/b", b"", b"a b", b"a..b", b"a\x80"]


def random_case(rng):
    ps = [(b":method", rng.choice(METHODS) if rng.random() < .3 else b"GET"),
          (b":scheme", rng.choice(SCHEMES) if rng.random() < .2 else b"https"),
          (b":authority", rng.choice(AUTHS) if rng.random() < .3 else b"a"),
          (b":path", rng.choice(PATHS) if rng.random() < .3 else b"/")]
    if rng.random() < .1:
        ps.pop(rng.randrange(len(ps)))
    if rng.random() < .1:
        ps.append(rng.choice(ps))
    rng.shuffle(ps) if rng.random() < .1 else None
    regs = [(rng.choice(NAMES), rng.choice(VALUES) if rng.random() < .5 else b"1")
            for _ in range(rng.randrange(4))]
    regs = [(n, x if n != b"content-length" or x in (b"0", b"00", b"x", b"-1", b"") else b"0")
            for n, x in regs]   # a positive length without DATA is refused as a premature close
    fs = ps + regs
    if regs and rng.random() < .1:            # a pseudo-header after a regular field
        i = rng.randrange(len(ps))
        fs = ps[:i] + ps[i + 1:] + regs + [ps[i]]
    return fs


def esc(b):
    return repr(b)[2:-1].replace("|", "\\|").replace("`", "\\`")


def show(fs):
    return ", ".join("%s: %s" % (esc(n), esc(v)) for n, v in fs) or "（空）"

# --------------------------------------------------------------------------
# Stream state and downgrade observations (raw frames)

def frame(ftype, flags, sid, payload):
    return len(payload).to_bytes(3, "big") + bytes([ftype, flags]) + sid.to_bytes(4, "big") + payload


def raw_h2(port):
    s = tls_h2(port)
    conn = h2_conn()
    conn.initiate_connection()
    s.sendall(conn.data_to_send())
    return s, conn


def idle_data(port):
    """DATA on idle stream 3, then a request on stream 1.  RFC 9113 §5.1: a
    connection error PROTOCOL_ERROR.  NgxH2.ngx_idle_data_is_dropped: dropped."""
    s, conn = raw_h2(port)
    s.sendall(frame(0, 0, 3, b"xyz"))
    conn.send_headers(1, req(), end_stream=True)
    s.sendall(conn.data_to_send())
    status = goaway = None
    for e in h2_events(s, conn, lambda e: isinstance(e, (h2.events.StreamEnded, h2.events.ConnectionTerminated))):
        if isinstance(e, h2.events.ResponseReceived): status = dict(e.headers).get(b":status")
        if isinstance(e, h2.events.ConnectionTerminated): goaway = e.error_code
    s.close()
    return "status %s, GOAWAY %s" % (status.decode() if status else None, goaway)


def hc_remote_data(port):
    """DATA on stream 1 after END_STREAM.  NgxH2 (in_closed): RST_STREAM
    STREAM_CLOSED (5), a stream error."""
    s, conn = raw_h2(port)
    conn.send_headers(1, req(m=b"POST"), end_stream=True)
    s.sendall(conn.data_to_send() + frame(0, 0, 1, b"xyz"))     # one TLS record
    rst = goaway = None
    for e in h2_events(s, conn, lambda e: isinstance(e, (h2.events.StreamReset, h2.events.ConnectionTerminated)), 2):
        if isinstance(e, h2.events.StreamReset): rst = e.error_code
        if isinstance(e, h2.events.ConnectionTerminated): goaway = e.error_code
    s.close()
    return "RST_STREAM %s, GOAWAY %s" % (rst, goaway)


def upstream_request(port, fields, body):
    """What nginx writes to the HTTP/1.1 upstream for an HTTP/2 request."""
    s, conn = raw_h2(port)
    conn.send_headers(1, fields, end_stream=body is None)
    if body is not None:
        conn.send_data(1, body, end_stream=True)
    s.sendall(conn.data_to_send())
    data = b""
    for e in h2_events(s, conn, lambda e: isinstance(e, h2.events.StreamEnded)):
        if isinstance(e, h2.events.DataReceived):
            data += e.data
            conn.acknowledge_received_data(e.flow_controlled_length, e.stream_id)
    s.close()
    return data

# --------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("nginx"); ap.add_argument("driver")
    ap.add_argument("--n", type=int, default=500); ap.add_argument("--seed", type=int, default=1)
    a = ap.parse_args()
    be = Backend()
    ngx = Nginx(a.nginx, be.port)
    model = Model(a.driver)
    ver = subprocess.run([a.nginx, "-v"], capture_output=True, text=True).stderr.strip()
    fails = 0
    try:
        print("# nginx 的 HTTP/2、HTTP/3 实测结果\n")
        print("`%s`，`run.py --n %d --seed %d` 生成。\n" % (ver, a.n, a.seed))
        print("## 见证\n")
        print("| 定理 | 版本 | 请求的字段 | 模型 | RFC | nginx | 一致 |")
        print("| --- | --- | --- | --- | --- | --- | --- |")
        for name, v, fs in WITNESSES:
            m, rfc = model.ask(v, fs)
            r = h2_request(ngx.port, fs) if v == "H2" else h3_request(ngx.port, fs)
            ok = agrees(m, r)
            fails += not ok
            fmt = lambda o: o[0] if o[0] != "ACCEPT" else "ACCEPT [%s]" % show(comparable(o[1]))
            print("| `%s` | %s | `%s` | %s | %s | %s %s | %s |" % (
                name, v, show(fs), fmt(m), rfc, fmt(r), "" if r[0] == "ACCEPT" else "(%s)" % r[1],
                "是" if ok else "**否**"))
        print("\n模型有意比 nginx 宽的地方（URI 规范化不在模型里，见 `NgxH2` 文件头）：\n")
        print("| 情形 | 版本 | 请求的字段 | 模型 | nginx |")
        print("| --- | --- | --- | --- | --- |")
        for name, v, fs in KNOWN_WIDER:
            m, _ = model.ask(v, fs)
            r = h2_request(ngx.port, fs) if v == "H2" else h3_request(ngx.port, fs)
            fails += not (m[0] == "ACCEPT" and r[0] == "REFUSED")
            print("| %s | %s | `%s` | %s | %s (%s) |" % (name, v, show(fs), m[0], r[0], r[1]))
        print("\n## 流状态（HTTP/2）\n")
        print("- DATA 发到空闲的流 3，再在流 1 上发请求（`ngx_idle_data_is_dropped`、`ngx_violates_5_1`；RFC 9113 §5.1 要求连接错误 PROTOCOL_ERROR）：%s" % idle_data(ngx.port))
        print("- 流 1 带 END_STREAM 之后再发 DATA（半关闭（远端），模型：RST_STREAM STREAM_CLOSED = 5）：%s" % hc_remote_data(ngx.port))
        print("\n## 降级：nginx 写给 HTTP/1.1 上游的请求\n")
        for title, fs, body in [
            ("POST，没有 content-length，DATA 3 字节", req(m=b"POST"), b"abc"),
            ("POST，content-length: 3，DATA 3 字节", req([(b"content-length", b"3")], m=b"POST"), b"abc"),
            ("path `/a%2Fb/../c?x=%41`", req(path=b"/a%2Fb/../c?x=%41"), None),
            ("path `/\\x80`", req(path=b"/\x80"), None),
        ]:
            up = upstream_request(ngx.port, fs, body)
            print("- %s：\n\n  ```\n%s\n  ```" % (title, "\n".join(
                "  " + repr(l)[2:-1] for l in up.split(b"\r\n") if l)))
        print("\n## 随机用例\n")
        rng = random.Random(a.seed)
        counts = {}
        mism = []
        for i in range(a.n):
            v = "H2" if i % 2 == 0 else "H3"
            fs = random_case(rng)
            if v == "H3" and any(n == b"" for n, _ in fs):
                fs = [(n, x) for n, x in fs if n != b""]   # aioquic cannot send an empty name
            m, _ = model.ask(v, fs)
            r = h2_request(ngx.port, fs) if v == "H2" else h3_request(ngx.port, fs)
            ok = agrees(m, r)
            key = (v, m[0], ok)
            counts[key] = counts.get(key, 0) + 1
            if not ok:
                mism.append((v, fs, m, r))
        print("| 版本 | 模型 | 一致 | 不一致 |")
        print("| --- | --- | --- | --- |")
        for v in ("H2", "H3"):
            for o in ("ACCEPT", "REFUSED"):
                print("| %s | %s | %d | %d |" % (v, o, counts.get((v, o, True), 0), counts.get((v, o, False), 0)))
        if mism:
            print("\n不一致的用例：\n")
            for v, fs, m, r in mism:
                print("- %s `%s`：模型 %s，nginx %s" % (v, show(fs), m, r))
        fails += len(mism)
    finally:
        ngx.stop()
    sys.exit(1 if fails else 0)


if __name__ == "__main__":
    main()
