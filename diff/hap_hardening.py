#!/usr/bin/env python3
"""HAProxy 3.5.0: the same request under the "untrusted" and "trusted"
hardening profiles, and under the default ("auto") reached from 127.0.0.1.

Evidence for [HapReqLine.hap_profile] (untrusted) and
[HapReqLine.hap_profile_trusted]: "auto" gives the trusted profile to any
client on a loopback or private address, so a HAProxy behind a load
balancer on a private network usually runs the trusted one.

Usage: hap_hardening.py /path/to/haproxy      (built from tag v3.5.0)
Exit status 1 if an outcome differs from EXPECT.
"""
import os, socket, subprocess, sys, tempfile, threading, time

CFG = """global
    maxconn 100
defaults
    mode http
    timeout connect 2s
    timeout client 2s
    timeout server 2s
    option http-server-close
frontend fe_auto
    bind 127.0.0.1:18001
    default_backend be
frontend fe_untrusted
    bind 127.0.0.1:18002 http-hardening untrusted
    default_backend be
frontend fe_trusted
    bind 127.0.0.1:18003 http-hardening trusted
    default_backend be
backend be
    server s1 127.0.0.1:18000
"""
H = b"Host: h\r\n"
P = {  # name: (request bytes, expected (auto, untrusted, trusted) statuses)
 "obs_fold":      (b"GET /a HTTP/1.1\r\n" + H + b"X: a\r\n b\r\n\r\n", "200 400 200"),
 "cl_te":         (b"POST /b HTTP/1.1\r\n" + H + b"Content-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n", "200 400 200"),
 "cl_dup":        (b"POST /c HTTP/1.1\r\n" + H + b"Content-Length: 1\r\nContent-Length: 1\r\n\r\nx", "200 400 200"),
 "cl_lead0":      (b"POST /d HTTP/1.1\r\n" + H + b"Content-Length: 01\r\n\r\nx", "200 400 200"),
 "ctl_value":     (b"GET /e HTTP/1.1\r\n" + H + b"X: a\x01b\r\n\r\n", "200 400 200"),
 "lc_method":     (b"get /f HTTP/1.1\r\n" + H + b"\r\n", "200 400 200"),
 "tlr_fold":      (b"POST /q HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n0\r\nT: a\r\n b\r\n\r\n", "200 400 200"),
 "tlr_ctl":       (b"POST /r HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n0\r\nT: a\x01b\r\n\r\n", "200 400 200"),
 "uscore":        (b"GET /g HTTP/1.1\r\n" + H + b"X_Y: 1\r\n\r\n", "200 200 200"),
 "nul_value":     (b"GET /h HTTP/1.1\r\n" + H + b"X: a\x00b\r\n\r\n", "400 400 400"),
 "bare_lf":       (b"GET /i HTTP/1.1\nHost: h\n\n", "200 200 200"),
 "ws_colon":      (b"GET /j HTTP/1.1\r\n" + H + b"X : 1\r\n\r\n", "400 400 400"),
 "te_http10":     (b"POST /k HTTP/1.0\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n0\r\n\r\n", "200 200 200"),
 "chunk_ext_bws": (b"POST /l HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n1 ;a=b\r\nx\r\n0\r\n\r\n", "200 200 200"),
 "chunk_bws_cr":  (b"POST /o HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n1 \r\nx\r\n0\r\n\r\n", "400 400 400"),
 "tlr_cl":        (b"POST /m HTTP/1.1\r\n" + H + b"Transfer-Encoding: chunked\r\n\r\n0\r\nContent-Length: 1\r\n\r\n", "400 400 400"),
 "host_dup_diff": (b"GET /n HTTP/1.1\r\nHost: a\r\nHost: b\r\n\r\n", "400 400 400"),
 # CL with TE under trusted: read by TE, then the connection is closed (one response)
 "cl_te_pipe":    (b"POST /b HTTP/1.1\r\n" + H + b"Content-Length: 5\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\nGET /b2 HTTP/1.1\r\n" + H + b"\r\n", "200 400 200"),
}
RECEIVED = []

def backend():
    s = socket.socket(); s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    s.bind(("127.0.0.1", 18000)); s.listen(50)
    def handle(c):
        c.settimeout(0.5); data = b""
        try:
            while True:
                d = c.recv(65536)
                if not d: break
                data += d
        except socket.timeout: pass
        RECEIVED.append(data)
        c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\nConnection: close\r\n\r\nok"); c.close()
    while True:
        c, _ = s.accept(); threading.Thread(target=handle, args=(c,), daemon=True).start()

def exchange(port, data):
    s = socket.create_connection(("127.0.0.1", port)); s.settimeout(3)
    s.sendall(data); out = b""
    try:
        while True:
            d = s.recv(65536)
            if not d: break
            out += d
    except socket.timeout: pass
    s.close(); return out

def main():
    threading.Thread(target=backend, daemon=True).start()
    d = tempfile.mkdtemp(); cfg = os.path.join(d, "h.cfg"); open(cfg, "w").write(CFG)
    hp = subprocess.Popen([sys.argv[1], "-f", cfg, "-q"]); time.sleep(1.0)
    bad = 0
    try:
        print("%-14s %-6s %-9s %-7s  %s" % ("request", "auto", "untrusted", "trusted", "expected"))
        for k, (req, exp) in P.items():
            got = []
            for port in (18001, 18002, 18003):
                out = exchange(port, req)
                st = out[9:12].decode() if out.startswith(b"HTTP/1.1 ") else "-"
                if k == "cl_te_pipe" and st == "200":
                    st = "200" if out.count(b"HTTP/1.1 ") == 1 else "200x2"
                got.append(st)
            ok = " ".join(got) == exp
            bad += not ok
            print("%-14s %-6s %-9s %-7s  %s%s" % (k, *got, exp, "" if ok else "  MISMATCH"))
    finally:
        hp.terminate()
    print("%d requests, %d mismatches" % (len(P), bad))
    sys.exit(1 if bad else 0)

if __name__ == "__main__":
    main()
