#!/usr/bin/env python3
"""Capturing upstream for diff/envoy.py.  Reads each request Envoy forwards
(re-framing it exactly as Envoy did), and answers with a 200 whose body is the
Garden JSON of that request: method, uri, version, headers, body.  The
differential reads this back on the client side, so Envoy's response stream is
the sequence of requests it framed out of the client's bytes.

A request with no body-framing header (GET and the like) has no body here, so
the next bytes on the connection are the next request: that is how a framing
disagreement on, e.g., a bodyless POST becomes two echoed requests."""
import base64, json, socket, sys, threading


def read_req(f):
    head = b""
    while not head.endswith(b"\r\n\r\n"):
        c = f.read(1)
        if not c:
            return None
        head += c
    lines = head.split(b"\r\n")
    try:
        method, uri, version = lines[0].split(b" ", 2)
    except ValueError:
        return None
    cl, chunked = None, False
    hdrs = []
    for ln in lines[1:]:
        if not ln:
            continue
        k, _, v = ln.partition(b":")
        hdrs.append((k, v.strip()))
        kl = k.strip().lower()
        if kl == b"content-length":
            cl = int(v.strip())
        if kl == b"transfer-encoding" and b"chunked" in v.lower():
            chunked = True
    body = b""
    if chunked:
        while True:
            ln = f.readline()
            n = int(ln.split(b";")[0].strip() or b"0", 16)
            body += f.read(n)
            f.read(2)
            if n == 0:
                break
    elif cl:
        body = f.read(cl)
    b64 = lambda s: base64.b64encode(s).decode()
    return json.dumps({
        "method": b64(method), "uri": b64(uri),
        "version": b64(version.replace(b"HTTP/", b"")),
        "headers": [[b64(k), b64(v)] for k, v in hdrs],
        "body": b64(body),
    }).encode()


def serve(c):
    f = c.makefile("rb")
    try:
        while True:
            r = read_req(f)
            if r is None:
                break
            c.sendall(b"HTTP/1.1 200 OK\r\nContent-Length: %d\r\n\r\n%s" % (len(r), r))
    except (BrokenPipeError, ConnectionResetError, OSError):
        pass
    finally:
        c.close()


def main():
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 10001
    s = socket.socket()
    s.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    s.bind(("127.0.0.1", port))
    s.listen(128)
    while True:
        c, _ = s.accept()
        threading.Thread(target=serve, args=(c,), daemon=True).start()


if __name__ == "__main__":
    main()
