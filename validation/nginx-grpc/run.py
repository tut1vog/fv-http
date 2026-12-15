"""Measure nginx grpc_pass against the witnesses of theories/NgxGrpc.v.

Usage: run.py NGINX_BINARY

Starts a fake gRPC server (h2c, the `h2` package) and an nginx with
`grpc_pass` in front of it, sends each case with an h2c client (or a raw
HTTP/1.1 request), and prints a Markdown table of what the server and the
client saw.  Exits non-zero if any observation differs from the model.
"""
import os
import socket
import subprocess
import sys
import tempfile
import threading
import time

import h2.config
import h2.connection
import h2.events

UP_PORT = 18081
NGX_PORT = 18080
MSG = b"\x00\x00\x00\x00\x02hi"

# What the fake server answers with, per case.
RESP_NORMAL = "normal"
RESP_CL0 = "cl0"
RESP_TONLY = "trailers-only"

state = {"resp": RESP_NORMAL, "seen": None}


def serve_conn(sock):
    conn = h2.connection.H2Connection(h2.config.H2Configuration(client_side=False, header_encoding=None))
    conn.initiate_connection()
    sock.sendall(conn.data_to_send())
    seen = {"headers": None, "body": b"", "chunks": [], "trailers": None}
    done = False
    while not done:
        data = sock.recv(65535)
        if not data:
            break
        for ev in conn.receive_data(data):
            if isinstance(ev, h2.events.RequestReceived):
                seen["headers"] = [(k, v) for k, v in ev.headers]
            elif isinstance(ev, h2.events.DataReceived):
                seen["body"] += ev.data
                seen["chunks"].append(len(ev.data))
                conn.acknowledge_received_data(ev.flow_controlled_length, ev.stream_id)
            elif isinstance(ev, h2.events.TrailersReceived):
                seen["trailers"] = list(ev.headers)
            if isinstance(ev, h2.events.StreamEnded):
                sid = ev.stream_id
                state["seen"] = seen
                mode = state["resp"]
                if mode == RESP_TONLY:
                    conn.send_headers(sid, [(b":status", b"200"), (b"content-type", b"application/grpc"),
                                            (b"grpc-status", b"12")], end_stream=True)
                elif mode == RESP_CL0:
                    conn.send_headers(sid, [(b":status", b"200"), (b"content-type", b"application/grpc"),
                                            (b"content-length", b"0")])
                    conn.send_headers(sid, [(b"grpc-status", b"0")], end_stream=True)
                else:
                    conn.send_headers(sid, [(b":status", b"200"), (b"content-type", b"application/grpc")])
                    conn.send_data(sid, MSG)
                    conn.send_headers(sid, [(b"grpc-status", b"0")], end_stream=True)
                done = True
        out = conn.data_to_send()
        if out:
            sock.sendall(out)
    time.sleep(0.2)
    sock.close()


def upstream():
    ls = socket.socket()
    ls.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    ls.bind(("127.0.0.1", UP_PORT))
    ls.listen(16)
    while True:
        s, _ = ls.accept()
        threading.Thread(target=serve_conn, args=(s,), daemon=True).start()


def h2_call(extra, body_chunks):
    """Send one gRPC-shaped request over h2c; return what the client read."""
    s = socket.create_connection(("127.0.0.1", NGX_PORT))
    conn = h2.connection.H2Connection(h2.config.H2Configuration(client_side=True, header_encoding=None))
    conn.initiate_connection()
    hdrs = [(b":method", b"POST"), (b":scheme", b"http"), (b":authority", b"a"),
            (b":path", b"/pkg.Svc/M"), (b"content-type", b"application/grpc"), (b"te", b"trailers")] + extra
    conn.send_headers(1, hdrs)
    for i, c in enumerate(body_chunks):
        conn.send_data(1, c, end_stream=(i == len(body_chunks) - 1))
    s.sendall(conn.data_to_send())
    got = {"headers": None, "hdr_end": False, "data": [], "trailers": None}
    end = False
    s.settimeout(5)
    while not end:
        data = s.recv(65535)
        if not data:
            break
        for ev in conn.receive_data(data):
            if isinstance(ev, h2.events.ResponseReceived):
                got["headers"] = list(ev.headers)
                got["hdr_end"] = ev.stream_ended is not None
            elif isinstance(ev, h2.events.DataReceived):
                got["data"].append(ev.data)
                conn.acknowledge_received_data(ev.flow_controlled_length, ev.stream_id)
            elif isinstance(ev, h2.events.TrailersReceived):
                got["trailers"] = list(ev.headers)
            if isinstance(ev, (h2.events.StreamEnded, h2.events.StreamReset)):
                end = True
        out = conn.data_to_send()
        if out:
            s.sendall(out)
    s.close()
    return got


def h1_call(te):
    s = socket.create_connection(("127.0.0.1", NGX_PORT))
    req = (b"POST /pkg.Svc/M HTTP/1.1\r\nHost: a\r\nContent-Type: application/grpc\r\nTE: " + te +
           b"\r\nContent-Length: " + str(len(MSG)).encode() + b"\r\nConnection: close\r\n\r\n" + MSG)
    s.sendall(req)
    s.settimeout(5)
    try:
        while s.recv(65535):
            pass
    except socket.timeout:
        pass
    s.close()


def names(hs):
    return [k for k, _ in hs or []]


def main():
    nginx = os.path.abspath(sys.argv[1])
    threading.Thread(target=upstream, daemon=True).start()
    d = tempfile.mkdtemp()
    os.makedirs(os.path.join(d, "logs"))
    with open(os.path.join(d, "nginx.conf"), "w") as f:
        f.write(f"""daemon off; master_process off; error_log {d}/logs/error.log;
pid {d}/nginx.pid;
events {{}}
http {{
  access_log off;
  client_body_temp_path {d}; proxy_temp_path {d}; fastcgi_temp_path {d};
  uwsgi_temp_path {d}; scgi_temp_path {d};
  server {{
    listen 127.0.0.1:{NGX_PORT};
    http2 on;
    location / {{ grpc_pass grpc://127.0.0.1:{UP_PORT}; }}
  }}
}}
""")
    p = subprocess.Popen([nginx, "-p", d, "-c", os.path.join(d, "nginx.conf")])
    time.sleep(1)
    rows, bad = [], 0

    def check(name, theorem, ok, saw):
        nonlocal bad
        rows.append(f"| {name} | `{theorem}` | {'yes' if ok else 'NO'} | {saw} |")
        bad += 0 if ok else 1

    try:
        # plain metadata, body cut differently: forwarded unchanged
        state["resp"] = RESP_NORMAL
        got = h2_call([(b"x-id", b"7")], [MSG[:2], MSG[2:6], MSG[6:]])
        up = state["seen"]
        hs = dict(up["headers"])
        ok = (hs.get(b"x-id") == b"7" and hs.get(b"te") == b"trailers" and up["body"] == MSG
              and hs.get(b":path") == b"/pkg.Svc/M" and got["trailers"] == [(b"grpc-status", b"0")]
              and b"".join(got["data"]) == MSG)
        check("x-id: 7, body in 3 DATA frames", "ngx_grpc_plain / ngx_grpc_resp_agree", ok,
              f"server fields {names(up['headers'])}, DATA sizes {up['chunks']}; client trailers {got['trailers']}")

        got = h2_call([(b"x_id", b"7")], [MSG])
        hs = dict(state["seen"]["headers"])
        check("metadata x_id: 7", "ngx_drops_underscore_meta", b"x_id" not in hs and b"te" in hs,
              f"server fields {names(state['seen']['headers'])}")

        got = h2_call([(b"expect", b"x")], [MSG])
        hs = dict(state["seen"]["headers"])
        check("metadata expect: x", "ngx_drops_expect_meta", b"expect" not in hs,
              f"server fields {names(state['seen']['headers'])}")

        state["seen"] = None
        h1_call(b"xtrailers")
        hs = dict(state["seen"]["headers"]) if state["seen"] else {}
        check("HTTP/1.1 client, TE: xtrailers", "ngx_te_substring", hs.get(b"te") == b"trailers",
              f"server te: {hs.get(b'te')}")

        state["resp"] = RESP_TONLY
        got = h2_call([], [MSG])
        ok = got["hdr_end"] and (b"grpc-status", b"12") in got["headers"]
        check("Trailers-Only, grpc-status 12", "ngx_trailers_only", ok,
              f"client header section ends stream: {got['hdr_end']}, fields {names(got['headers'])}")

        state["resp"] = RESP_CL0
        got = h2_call([], [MSG])
        ok = got["hdr_end"] and b"grpc-status" not in names(got["headers"]) and got["trailers"] is None
        check("upstream content-length: 0 then trailers grpc-status 0", "ngx_cl0_drops_status", ok,
              f"client header section ends stream: {got['hdr_end']}, fields {names(got['headers'])}, "
              f"trailers {got['trailers']}")
    finally:
        p.terminate()
        p.wait()

    print("| case | theorem | as modelled | observed |")
    print("| --- | --- | --- | --- |")
    print("\n".join(rows))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
