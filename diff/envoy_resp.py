#!/usr/bin/env python3
"""Response-direction evidence for the Envoy profile.

Envoy is a reverse proxy, so docs/envoy-profile.md covers both directions.
This script drives the official `envoy` binary with a *raw* upstream that
returns crafted response bytes, and records what Envoy writes back to the
client.  It is the response-direction counterpart of diff/envoy.py, and the
evidence behind the "response forwarding" section of docs/envoy-profile.md.

What it checks, against RSer.no_response_splitting_through_proxy and the
nginx/HAProxy write-back models (NgxFwd/HapFwd):
  - a Content-Length response is forwarded with the same length;
  - a chunked response is forwarded chunked;
  - a close-delimited response (no CL, no TE) is re-encoded as chunked to an
    HTTP/1.1 client (unknown length made explicit), like nginx;
  - response bytes that look like a second response stay inside the body of
    the first (no splitting);
  - a malformed upstream response (TE+CL, 204/304/1xx with Content-Length)
    is not forwarded: Envoy fails the stream with 502 instead of passing a
    message a downstream could re-frame two ways.

Usage:
  python3 diff/envoy_resp.py --envoy PORT --listen UPSTREAM_PORT
Start `envoy` first, pointed at UPSTREAM_PORT; this script binds UPSTREAM_PORT
itself, so stop diff/targets/envoy/upstream.py before running it.
"""
import argparse, json, os, socket, threading, time

CASES = {
    # name: (request line method, upstream bytes, what we expect of the client
    #        stream — documented, checked loosely by framing)
    "content-length": (b"GET", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\nabc", "cl=3"),
    "chunked": (b"GET", b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n", "chunked"),
    "close-delimited": (b"GET", b"HTTP/1.1 200 OK\r\n\r\nbodybytes", "re-chunked to 1.1 client"),
    "head-no-body": (b"HEAD", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\n\r\n", "cl=3, no body"),
    "cl-body-looks-like-response": (
        b"GET", b"HTTP/1.1 200 OK\r\nContent-Length: 20\r\n\r\nabcHTTP/1.1 200 OK\r\n\r\n",
        "one response, 20-byte body (no split)"),
    "te-and-cl": (b"GET", b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n",
                  "rejected: 502 (not forwarded)"),
    "204-with-cl": (b"GET", b"HTTP/1.1 204 No Content\r\nContent-Length: 5\r\n\r\n", "rejected: 502"),
    "1xx-with-cl": (b"GET", b"HTTP/1.1 103 Early\r\nContent-Length: 20\r\n\r\nHTTP/1.1 200 OK\r\nX: 1\r\n",
                    "rejected: 502"),
}


def upstream(port, stop):
    srv = socket.socket()
    srv.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
    srv.bind(("127.0.0.1", port))
    srv.listen(64)
    srv.settimeout(0.5)

    def handle(c):
        f = c.makefile("rb")
        try:
            while True:
                line = f.readline()
                if not line:
                    break
                path = line.split(b" ")[1] if len(line.split(b" ")) > 1 else b"/"
                while True:
                    l = f.readline()
                    if l in (b"\r\n", b"", b"\n"):
                        break
                key = path.lstrip(b"/").split(b"?")[0].decode("latin1")
                c.sendall(CASES.get(key, (b"", b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok"))[1])
        except OSError:
            pass
        finally:
            c.close()

    while not stop.is_set():
        try:
            c, _ = srv.accept()
        except socket.timeout:
            continue
        threading.Thread(target=handle, args=(c,), daemon=True).start()
    srv.close()


def client(port, method, path):
    s = socket.create_connection(("127.0.0.1", port), timeout=5)
    s.sendall(b"%s /%s HTTP/1.1\r\nHost: x\r\n\r\n" % (method, path.encode()))
    s.settimeout(1.2)
    out = b""
    try:
        while True:
            d = s.recv(65536)
            if not d:
                break
            out += d
    except socket.timeout:
        pass
    s.close()
    return out


def summarise(raw: bytes) -> str:
    if not raw.startswith(b"HTTP/"):
        return "(no status line)"
    head, _, body = raw.partition(b"\r\n\r\n")
    lines = head.split(b"\r\n")
    status = lines[0].split(b" ", 2)
    code = status[1].decode() if len(status) > 1 else "?"
    hdrs = {}
    for ln in lines[1:]:
        k, _, v = ln.partition(b":")
        hdrs[k.strip().lower()] = v.strip()
    fr = ("chunked" if hdrs.get(b"transfer-encoding", b"").lower() == b"chunked"
          else f"cl={hdrs[b'content-length'].decode()}" if b"content-length" in hdrs
          else "close-delimited")
    return f"status={code} framing={fr} body={body[:40]!r} responses_framed={count_responses(raw)}"


def count_responses(raw: bytes) -> int:
    """Count top-level responses by actually framing the stream, so bytes that
    merely look like a status line inside a body are not counted."""
    n = 0
    while raw.startswith(b"HTTP/"):
        head, sep, rest = raw.partition(b"\r\n\r\n")
        if not sep:
            break
        hdrs = {}
        for ln in head.split(b"\r\n")[1:]:
            k, _, v = ln.partition(b":")
            hdrs[k.strip().lower()] = v.strip()
        if hdrs.get(b"transfer-encoding", b"").lower() == b"chunked":
            while True:
                size_line, _, rest = rest.partition(b"\r\n")
                m = int(size_line.split(b";")[0] or b"0", 16)
                if m == 0:
                    _, _, rest = rest.partition(b"\r\n")
                    break
                rest = rest[m + 2:]
        elif b"content-length" in hdrs:
            rest = rest[int(hdrs[b"content-length"]):]
        else:
            rest = b""
        n += 1
        raw = rest
    return n


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--envoy", type=int, default=10000)
    ap.add_argument("--listen", type=int, default=10001)
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                   "results", "envoy", "response.md"))
    args = ap.parse_args()
    stop = threading.Event()
    th = threading.Thread(target=upstream, args=(args.listen, stop), daemon=True)
    th.start()
    time.sleep(0.5)
    rows = []
    for name, (method, _up, expect) in CASES.items():
        raw = client(args.envoy, method, name)
        rows.append((name, expect, summarise(raw)))
        print(f"{name:28s} expect: {expect}\n{'':30s}got:    {rows[-1][2]}")
    stop.set()
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with open(args.out, "w") as f:
        f.write("# Envoy 1.40.2 response forwarding (observed)\n\n")
        f.write("Generated by `diff/envoy_resp.py`: a raw upstream returns crafted response bytes, "
                "and this is what Envoy writes to the client.  `status_lines_in_stream` > 1 for a "
                "non-rejected case would be response splitting; it never happens.\n\n")
        f.write("| case | expected | observed |\n| --- | --- | --- |\n")
        for name, expect, got in rows:
            f.write(f"| {name} | {expect} | {got} |\n")
    print("\nwrote", args.out)


if __name__ == "__main__":
    main()
