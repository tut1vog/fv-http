#!/usr/bin/env python3
"""Check the curl profile by testing: serve each response to the real curl
and read it with fvh_resp (the extracted [rstream curl_rprofile]), then
compare what the two read.

curl's profile (theories/CurlProfile.v, docs/curl-profile.md) was read from
the source, not proved.  This script is the evidence behind it.  Each
response is served twice:

  eof   the server writes the bytes and closes; curl fetches one URL.
        Compared with [rstream curl_rprofile true [(m, false)] bytes].
  keep  the server writes the bytes and keeps the connection open; curl
        fetches a second URL right after.  If curl sends the second request
        on the same connection the server answers 299, on a new one 298.
        Compared with [rstream curl_rprofile false ...]: a response the
        spec keeps open with nothing after it must be followed by 299, one
        it closes by 298, one it is still waiting for by a curl timeout.

Every request the server receives is also parsed with [spec strict] and
checked with [client_ok] (request serialisation).

A payload on which curl and the spec read differently is either one of the
deviations listed in TRIAGE (curl accepts something no RFC profile does, or
reads it differently), a limit (curl rejects something the profile
accepts), or a mistake in the profile.  Nothing is left unexplained.

Corpora:
  curl      the witnesses below, one per row of docs/curl-profile.md
  servers   the response-side deviation witnesses of nginx and HAProxy
            (NgxResp.v, HapResp.v, NgxFwd.v, HapFwd.v), as curl would
            receive them directly or through the proxy
  gen       generated responses and one-byte mutations of them

Usage: curl.py --curl PATH --spec PATH [--n N] [--seed S] [--out DIR] [-j J]
"""
import argparse, base64, json, os, random, re, socket, subprocess, sys, tempfile, threading, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)

CRLF = b"\r\n"


def resp(*lines, body=b""):
    return b"".join(l + CRLF for l in lines) + CRLF + body


OK = b"HTTP/1.1 200 OK"
CL0 = b"Content-Length: 0"
TE = b"Transfer-Encoding: chunked"
AFTER = resp(b"HTTP/1.1 404 After", b"Content-Length: 5", body=b"after")

# (name, method, bytes).  "dev-" and "lim-" name the payloads expected to
# differ; the others are controls for the profile's choices.
CURL = [
    # status line
    ("sl-basic", "GET", resp(OK, b"Content-Length: 2", body=b"hi")),
    ("sl-no-reason", "GET", resp(b"HTTP/1.1 200 ", b"Content-Length: 2", body=b"hi")),
    ("sl-no-sp-after-code", "GET", resp(b"HTTP/1.1 200", b"Content-Length: 2", body=b"hi")),
    ("sl-htab", "GET", resp(b"HTTP/1.1\t200 OK", b"Content-Length: 2", body=b"hi")),
    ("sl-http10", "GET", resp(b"HTTP/1.0 200 OK", b"Content-Length: 2", body=b"hi")),
    ("sl-reason-obs-text", "GET", resp(b"HTTP/1.1 200 \xe9t\xe9", b"Content-Length: 2", body=b"hi")),
    ("sl-code-600", "GET", resp(b"HTTP/1.1 600 X", b"Content-Length: 2", body=b"hi")),
    ("dev-sl-code-glued", "GET", resp(b"HTTP/1.1 200OK", b"Content-Length: 2", body=b"hi")),
    ("dev-sl-four-digits", "GET", resp(b"HTTP/1.1 2000 OK", b"Content-Length: 2", body=b"hi")),
    ("dev-sl-reason-ctl", "GET", resp(b"HTTP/1.1 200 O\x01K", b"Content-Length: 2", body=b"hi")),
    ("lim-sl-two-sp", "GET", resp(b"HTTP/1.1  200 OK", b"Content-Length: 2", body=b"hi")),
    ("lim-sl-leading-sp", "GET", resp(b" HTTP/1.1 200 OK", b"Content-Length: 2", body=b"hi")),
    ("lim-sl-http12", "GET", resp(b"HTTP/1.2 200 OK", b"Content-Length: 2", body=b"hi")),
    ("lim-sl-code-099", "GET", resp(b"HTTP/1.1 099 X", b"Content-Length: 2", body=b"hi")),
    ("lim-sl-leading-crlf", "GET", CRLF + resp(OK, b"Content-Length: 2", body=b"hi")),
    ("sl-http09", "GET", b"hello"),
    ("sl-v2", "GET", resp(b"HTTP/2.0 200 OK", CL0)),
    ("sl-bare-cr", "GET", resp(b"HTTP/1.1 200 O\rK", b"Content-Length: 2", body=b"hi")),
    ("sl-lowercase", "GET", resp(b"http/1.1 200 OK", b"Content-Length: 2", body=b"hi")),
    # line ends
    ("lf-all", "GET", b"HTTP/1.1 200 OK\nContent-Length: 2\n\nhi"),
    ("lf-status-only", "GET", b"HTTP/1.1 200 OK\nContent-Length: 2\r\n\r\nhi"),
    ("crcrlf-field", "GET", b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\r\n\r\nhi"),
    ("crcrlf-end", "GET", b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\r\nhi"),
    # field lines
    ("f-obs-fold", "GET", resp(OK, b"X: a", b" b", b"Content-Length: 2", body=b"hi")),
    ("f-obs-fold-cl", "GET", resp(OK, b"Content-Length:", b" 2", body=b"hi")),
    ("f-ws-first-line", "GET", resp(OK, b" X: a", b"Content-Length: 2", body=b"hi")),
    ("f-ws-first-cl", "GET", resp(OK, b" Content-Length: 5", b"Content-Length: 2", body=b"hi")),
    ("lim-f-ws-first-nocolon", "GET", resp(OK, b" junk", b"Content-Length: 2", body=b"hi")),
    ("f-nul", "GET", resp(OK, b"X: a\x00b", b"Content-Length: 2", body=b"hi")),
    ("f-bare-cr", "GET", resp(OK, b"X: a\rb", b"Content-Length: 2", body=b"hi")),
    ("f-ctl", "GET", resp(OK, b"X: a\x01b", b"Content-Length: 2", body=b"hi")),
    ("f-no-colon", "GET", resp(OK, b"Xyz", b"Content-Length: 2", body=b"hi")),
    ("dev-f-bad-name", "GET", resp(OK, b"a@b: 1", b"Content-Length: 2", body=b"hi")),
    ("dev-f-name-sp", "GET", resp(OK, b"X Y: 1", b"Content-Length: 2", body=b"hi")),
    ("dev-f-empty-name", "GET", resp(OK, b": 1", b"Content-Length: 2", body=b"hi")),
    ("dev-f-iis-status", "GET", resp(OK, b"HTTP/1.1 200 OK", b"Content-Length: 2", body=b"hi")),
    ("dev-ws-colon-cl", "GET", resp(OK, b"Content-Length : 2", body=b"hi" + AFTER)),
    ("dev-ws-colon-te", "GET", resp(OK, b"Transfer-Encoding : chunked", body=b"2\r\nhi\r\n0\r\n\r\n")),
    # Content-Length
    ("cl-list", "GET", resp(OK, b"Content-Length: 2, 2", body=b"hi")),
    ("cl-dup", "GET", resp(OK, b"Content-Length: 2", b"Content-Length: 2", body=b"hi")),
    ("cl-differ", "GET", resp(OK, b"Content-Length: 2", b"Content-Length: 3", body=b"hi!")),
    ("cl-plus", "GET", resp(OK, b"Content-Length: +2", body=b"hi")),
    ("cl-neg", "GET", resp(OK, b"Content-Length: -1", body=b"hi")),
    ("cl-empty", "GET", resp(OK, b"Content-Length:", body=b"hi")),
    ("cl-hex", "GET", resp(OK, b"Content-Length: 0x2", body=b"hi")),
    ("cl-trailing-junk", "GET", resp(OK, b"Content-Length: 2a", body=b"hi")),
    ("cl-leading-zeros", "GET", resp(OK, b"Content-Length: 002", body=b"hi")),
    ("cl-list-empty-elem", "GET", resp(OK, b"Content-Length: 2,,2", body=b"hi")),
    ("cl-list-leading-comma", "GET", resp(OK, b"Content-Length: ,2", body=b"hi")),
    ("dev-cl-overflow", "GET", resp(OK, b"Content-Length: 99999999999999999999", body=b"hi")),
    ("cl-short", "GET", resp(OK, b"Content-Length: 5", body=b"hi")),
    ("cl-excess", "GET", resp(OK, b"Content-Length: 2", body=b"hi" + AFTER)),
    # Transfer-Encoding
    ("te-basic", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-cl", "GET", resp(OK, TE, b"Content-Length: 50", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("dev-te-cl-keep", "GET", resp(OK, TE, b"Content-Length: 50", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-chunked-twice", "GET", resp(OK, b"Transfer-Encoding: chunked, chunked", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-two-lines", "GET", resp(OK, TE, TE, body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-identity", "GET", resp(OK, b"Transfer-Encoding: identity", body=b"hi")),
    ("lim-te-gzip", "GET", resp(OK, b"Transfer-Encoding: gzip", body=b"hi")),
    ("te-gzip-chunked", "GET", resp(OK, b"Transfer-Encoding: gzip, chunked", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-chunked-gzip", "GET", resp(OK, b"Transfer-Encoding: chunked, gzip", body=b"hi")),
    ("te-params", "GET", resp(OK, b"Transfer-Encoding: chunked;a=b", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-uppercase", "GET", resp(OK, b"Transfer-Encoding: CHUNKED", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("dev-te-vt", "GET", resp(OK, b"Transfer-Encoding: chunked\x0b", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-http10", "GET", resp(b"HTTP/1.0 200 OK", TE, body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("te-http10-keepalive", "GET", resp(b"HTTP/1.0 200 OK", TE, b"Connection: keep-alive", body=b"2\r\nhi\r\n0\r\n\r\n")),
    # chunked
    ("ch-ext", "GET", resp(OK, TE, body=b"2;a=b\r\nhi\r\n0\r\n\r\n")),
    ("ch-ext-quoted", "GET", resp(OK, TE, body=b'2;a="x"\r\nhi\r\n0\r\n\r\n')),
    ("ch-bws", "GET", resp(OK, TE, body=b"2 ;a\r\nhi\r\n0\r\n\r\n")),
    ("dev-ch-ext-junk", "GET", resp(OK, TE, body=b"2 junk!\r\nhi\r\n0\r\n\r\n")),
    ("dev-ch-size-lf", "GET", resp(OK, TE, body=b"2\nhi\r\n0\r\n\r\n")),
    ("dev-ch-size-bare-cr", "GET", resp(OK, TE, body=b"2\rX\nhi\r\n0\r\n\r\n")),
    ("dev-ch-data-lf", "GET", resp(OK, TE, body=b"2\r\nhi\n0\r\n\r\n")),
    ("dev-ch-data-crcr", "GET", resp(OK, TE, body=b"2\r\nhi\r\r\n0\r\n\r\n")),
    ("ch-data-nocrlf", "GET", resp(OK, TE, body=b"2\r\nhiX0\r\n\r\n")),
    ("ch-0x", "GET", resp(OK, TE, body=b"0x2\r\nhi\r\n0\r\n\r\n")),
    ("ch-leading-sp", "GET", resp(OK, TE, body=b" 2\r\nhi\r\n0\r\n\r\n")),
    ("ch-size-17", "GET", resp(OK, TE, body=b"00000000000000002\r\nhi\r\n0\r\n\r\n")),
    ("lim-ch-size-18", "GET", resp(OK, TE, body=b"000000000000000002\r\nhi\r\n0\r\n\r\n")),
    ("ch-trailer", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\nX: 1\r\n\r\n")),
    ("ch-trailer-lf", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\nX: 1\n\n")),
    ("ch-last-lf", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\n\n")),
    ("ch-trailer-fold", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\nX: 1\r\n 2\r\n\r\n")),
    ("ch-trailer-nocolon", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\nXyz\r\n\r\n")),
    ("ch-trailer-bare-cr", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\nX: a\rb\r\n\r\n")),
    ("ch-trailer-nul", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\nX: a\x00b\r\n\r\n")),
    ("dev-ch-trailer-bad-name", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\na@b: 1\r\n\r\n")),
    ("ch-excess", "GET", resp(OK, TE, body=b"2\r\nhi\r\n0\r\n\r\n" + AFTER)),
    ("ch-truncated", "GET", resp(OK, TE, body=b"2\r\nhi\r\n")),
    # no body / close / 1xx
    ("nb-204-cl", "GET", resp(b"HTTP/1.1 204 No Content", b"Content-Length: 5", body=AFTER)),
    ("nb-304-te", "GET", resp(b"HTTP/1.1 304 Not Modified", TE, body=AFTER)),
    ("nb-head-cl", "HEAD", resp(OK, b"Content-Length: 5", body=AFTER)),
    ("nb-head-te", "HEAD", resp(OK, TE, body=AFTER)),
    ("close-delimited", "GET", resp(OK, body=b"until close")),
    ("close-conn", "GET", resp(OK, b"Connection: close", b"Content-Length: 2", body=b"hi")),
    ("close-conn-list", "GET", resp(OK, b"Connection: foo, close", b"Content-Length: 2", body=b"hi")),
    ("close-conn-substr", "GET", resp(OK, b"Connection: closed", b"Content-Length: 2", body=b"hi")),
    ("http10-ka", "GET", resp(b"HTTP/1.0 200 OK", b"Connection: keep-alive", b"Content-Length: 2", body=b"hi")),
    ("x-100", "GET", resp(b"HTTP/1.1 100 Continue") + resp(OK, b"Content-Length: 2", body=b"hi")),
    ("x-103-two", "GET", resp(b"HTTP/1.1 103 Early Hints", b"Link: </a>") + resp(b"HTTP/1.1 102 P") + resp(OK, b"Content-Length: 2", body=b"hi")),
    ("x-100-cl", "GET", resp(b"HTTP/1.1 100 Continue", b"Content-Length: 4", body=resp(OK, b"Content-Length: 2", body=b"hi"))),
    ("x-100-te", "GET", resp(b"HTTP/1.1 100 Continue", TE, body=resp(OK, b"Content-Length: 2", body=b"hi"))),
    ("x-1xx-http10", "GET", resp(b"HTTP/1.0 100 Continue") + resp(OK, b"Content-Length: 2", body=b"hi")),
    ("dev-x-101-unasked", "GET", resp(b"HTTP/1.1 101 Switching Protocols") + resp(OK, b"Content-Length: 2", body=b"hi")),
    # found while proving the model (theories/CurlRespDev.v)
    ("dev-te-chunked-then-identity", "GET", resp(OK, TE, b"Transfer-Encoding: identity", body=b"2\r\nhi\r\n0\r\n\r\nTAIL")),
    ("te-identity-then-chunked", "GET", resp(OK, b"Transfer-Encoding: identity", TE, body=b"2\r\nhi\r\n0\r\n\r\nTAIL")),
    ("dev-te-empty", "GET", resp(OK, b"Transfer-Encoding: ", b"Content-Length: 2", body=b"hiTAIL")),
    ("dev-te-x80", "GET", resp(OK, b"Transfer-Encoding: chunked\x80", body=b"2\r\nhi\r\n0\r\n\r\n")),
    ("dev-cl-5-overflow", "GET", resp(OK, b"Content-Length: 5", b"Content-Length: 99999999999999999999", body=b"helloTAIL")),
    ("dev-cl-overflow-5", "GET", resp(OK, b"Content-Length: 99999999999999999999", b"Content-Length: 5", body=b"helloTAIL")),
    ("dev-sl-h2-404-bare", "GET", resp(b"HTTP/2 404", b"Content-Length: 2", body=b"hi")),
    ("dev-trunc-404", "GET", b"HTTP/1.1 404 Not Found\r\nX: 1\r\n"),
    ("dev-trunc-100", "GET", b"HTTP/1.1 100 Continue\r\n"),
    ("trunc-100-pending", "GET", b"HTTP/1.1 100 Continue\r\nX: 1\r\n"),
    ("dev-trunc-nul", "GET", b"HTTP/1.1 200 OK\r\nX: \x00\r\n"),
    ("dev-conn-10-close-keep", "GET", resp(b"HTTP/1.0 200 OK", b"Connection: close", b"Connection: keep-alive", b"Content-Length: 2", body=b"hi")),
    ("dev-conn-10-keep-x", "GET", resp(b"HTTP/1.0 200 OK", b"Connection: keep-alive x", b"Content-Length: 2", body=b"hi")),
    ("dev-conn-11-comma-close", "GET", resp(OK, b"Connection: ,close", b"Content-Length: 2", body=b"hi")),
]

# Server-side deviations, as the client receives them.
SERVERS = [
    # nginx upstream witnesses (NgxResp.v): what nginx accepts from an
    # upstream, served to curl directly
    ("ngx-09", "GET", b"hello"),
    ("ngx-sp-code", "GET", resp(b"HTTP/1.1 2 00 OK", CL0)),
    ("ngx-bad-name", "GET", resp(OK, b"a@b: 1", CL0)),
    ("ngx-iis", "GET", resp(OK, OK, CL0)),
    ("ngx-1xx", "GET", resp(b"HTTP/1.1 100 Continue", b"Content-Length: 2", body=b"hi")),
    # NgxFwd.ngx_fwd_dev_1xx_split: nginx forwards an upstream 100 with its
    # body; the body is a response of its own, and the upstream's real
    # final response follows
    ("ngx-fwd-1xx-split", "GET",
     resp(b"HTTP/1.1 100 Continue", b"Server: nginx")
     + resp(OK, b"Content-Length:0")
     + resp(b"HTTP/1.1 404 Not Found", b"Content-Length: 5", body=b"after")),
    ("ngx-fwd-204-cl", "GET", resp(b"HTTP/1.1 204 No Content", b"Content-Length: 5") + AFTER),
    ("ngx-fwd-conn-opt", "GET", resp(OK, b"X-Secret: 1", CL0)),
    # HAProxy upstream witnesses (HapResp.v)
    ("hap-lead-crlf", "GET", CRLF + resp(OK, CL0)),
    ("hap-reason-ctl", "GET", resp(b"HTTP/1.1 200 O\x01K", CL0)),
    ("hap-v2", "GET", resp(b"HTTP/2.0 200 OK", CL0)),
    ("hap-600", "GET", resp(b"HTTP/1.1 600 X", CL0)),
    # HapFwd.hap_fwd_dev_version: an HTTP/1.0 chunked upstream, forwarded
    # with its version, chunked and keep-alive
    ("hap-fwd-v10-te", "GET", resp(b"HTTP/1.0 200 OK", b"transfer-encoding: chunked", b"connection: keep-alive",
                                   body=b"1\r\na\r\n0\r\n\r\n")),
]


# ---------------------------------------------------------------- generator

def gen_response(rng):
    code = rng.choice([b"200", b"200", b"204", b"304", b"404", b"100", b"103", b"101"])
    ver = rng.choice([b"HTTP/1.1", b"HTTP/1.1", b"HTTP/1.0"])
    reason = rng.choice([b"OK", b"", b"Some Reason"])
    lines = [ver + b" " + code + b" " + reason]
    body = b""
    kind = rng.choice(["cl", "cl", "te", "te", "close", "none"])
    data = bytes(rng.choice(b"abcxyz") for _ in range(rng.randint(0, 6)))
    extra = [b"Server: t", b"X-A: 1", b"Connection: keep-alive", b"Connection: close", b"Cache-Control: no-cache"]
    for _ in range(rng.randint(0, 2)):
        lines.append(rng.choice(extra))
    if kind == "cl":
        lines.append(b"Content-Length: %d" % len(data))
        body = data
    elif kind == "te":
        lines.append(TE)
        body = b""
        if data:
            body += b"%x\r\n" % len(data) + data + CRLF
        body += b"0\r\n"
        if rng.random() < 0.3:
            body += b"X-T: 1\r\n"
        body += CRLF
    elif kind == "close":
        body = data
    out = resp(*lines, body=body)
    if code[:1] == b"1" and code != b"101":
        out += resp(OK, b"Content-Length: 2", body=b"hi")
    if rng.random() < 0.3:
        out += AFTER
    return out


MUT_BYTES = [b" ", b"\t", b"\r", b"\n", b"\x00", b"\x0b", b":", b",", b";", b"0", b"1", b"a", b"\r\n", b"\x01", b"\xff"]


def mutate(x, rng):
    i = rng.randrange(len(x) + 1)
    op = rng.choice(["ins", "del", "rep"])
    if op == "ins" or i == len(x):
        return x[:i] + rng.choice(MUT_BYTES) + x[i:]
    if op == "del":
        return x[:i] + x[i + 1:]
    return x[:i] + rng.choice(MUT_BYTES) + x[i + 1:]


def gen_corpus(n, seed):
    rng = random.Random(seed)
    out = []
    for k in range(n):
        x = gen_response(rng)
        m = rng.choice(["GET"] * 6 + ["HEAD"])
        if k % 3:
            for _ in range(rng.randint(1, 2)):
                x = mutate(x, rng)
        out.append(("gen-%d" % k, m, x))
    return out


# Request probes: curl options whose request is parsed with [spec strict]
# and checked with [client_ok].  The first group is what curl writes from
# its own state; the second passes caller-supplied strings (custom method
# and header lines) that curl copies to the wire without checking.
BIG = os.path.join(tempfile.gettempdir(), "fvh-curl-upload.bin")
REQ_PROBES = [
    ("get", []),
    ("head", ["-I"]),
    ("post-form", ["-d", "a=1"]),
    ("post-empty", ["-d", ""]),
    ("put-small", ["-T", os.path.join(HERE, "curl.py")]),
    ("put-expect", ["-T", BIG]),
    ("post-chunked", ["-H", "Transfer-Encoding: chunked", "-d", "abc"]),
    ("options-star", ["-X", "OPTIONS", "--request-target", "*"]),
    ("delete", ["-X", "DELETE"]),
    ("range", ["-r", "0-1"]),
    ("compressed", ["--compressed"]),
    ("te-option", ["--tr-encoding"]),
    ("http10", ["--http1.0"]),
    ("user-hdr", ["-H", "X-A: 1", "-H", "Accept:"]),
    ("caller-hdr-crlf", ["-H", "X: a\r\nInjected: 1"]),
    ("caller-hdr-lf", ["-H", "X: a\nInjected: 1"]),
    ("caller-method-crlf", ["-X", "GET /x HTTP/1.1\r\nX:"]),
    ("caller-no-host", ["-H", "Host:"]),
    ("caller-two-hosts", ["-H", "Host: a", "-H", "Host: b"]),
    ("caller-te-in-get", ["-H", "Transfer-Encoding: chunked"]),
]


# ------------------------------------------------------------------- server

SAME = resp(b"HTTP/1.1 299 Same", b"Content-Length: 4", b"Connection: close", body=b"SAME")
NEWC = resp(b"HTTP/1.1 298 New", b"Content-Length: 4", b"Connection: close", body=b"NEWC")


class Server:
    """One listening socket; the path /<id>/<n> picks the payload."""

    def __init__(self):
        self.payloads = {}
        self.requests = {}
        self.lock = threading.Lock()
        self.sock = socket.socket()
        self.sock.setsockopt(socket.SOL_SOCKET, socket.SO_REUSEADDR, 1)
        self.sock.bind(("127.0.0.1", 0))
        self.sock.listen(256)
        self.port = self.sock.getsockname()[1]
        threading.Thread(target=self.loop, daemon=True).start()

    def loop(self):
        while True:
            c, _ = self.sock.accept()
            threading.Thread(target=self.handle, args=(c,), daemon=True).start()

    @staticmethod
    def read_request(c, buf):
        while b"\r\n\r\n" not in buf:
            try:
                d = c.recv(65536)
            except OSError:
                return None, buf
            if not d:
                return None, buf
            buf += d
        i = buf.index(b"\r\n\r\n") + 4
        head, buf = buf[:i], buf[i:]
        if re.search(rb"(?i)\r\nexpect:\s*100-continue", head):
            c.sendall(b"HTTP/1.1 100 Continue\r\n\r\n")
        if re.search(rb"(?i)\r\ntransfer-encoding:[^\r]*chunked", head):
            while not (buf.startswith(b"0\r\n\r\n") or b"\r\n0\r\n\r\n" in buf):
                d = c.recv(65536)
                if not d:
                    break
                buf += d
            j = buf.index(b"0\r\n\r\n") + 5 if buf.startswith(b"0\r\n\r\n") else buf.index(b"\r\n0\r\n\r\n") + 7
            return head + buf[:j], buf[j:]
        m = re.search(rb"\r\ncontent-length:\s*(\d+)", head, re.I)
        n = int(m.group(1)) if m else 0
        while len(buf) < n:
            d = c.recv(65536)
            if not d:
                break
            buf += d
        return head + buf[:n], buf[n:]

    def handle(self, c):
        c.settimeout(5)
        buf = b""
        first = True
        try:
            while True:
                req, buf = self.read_request(c, buf)
                if req is None:
                    break
                m = re.match(rb"[A-Z]+ /([^/ ]+)/(\d)", req)
                key = m.group(1).decode() if m else "?"
                with self.lock:
                    self.requests.setdefault(key, []).append(req)
                if m and m.group(2) == b"1" and first:
                    payload, eof = self.payloads[key]
                    c.sendall(payload)
                    first = False
                    if eof:
                        c.shutdown(socket.SHUT_WR)
                        break
                    continue
                c.sendall(NEWC if first else SAME)
                break
        except OSError:
            pass
        finally:
            time.sleep(0.05)
            c.close()


# --------------------------------------------------------------------- runs

W = "%{urlnum} %{http_code} %{exitcode} %{num_connects}\\n"


def run_curl(curl, port, key, method, two, tmo):
    with tempfile.TemporaryDirectory() as d:
        args = [curl, "-sS", "--http1.1", "--max-time", str(tmo), "-w", W, "-D", os.path.join(d, "h1"),
                "-o", os.path.join(d, "b1")]
        if method == "HEAD":
            args.append("-I")
        args.append("http://127.0.0.1:%d/%s/1" % (port, key))
        if two:
            args += ["--next", "--http1.1", "-sS", "--max-time", "3", "-w", W, "-o", os.path.join(d, "b2"),
                     "http://127.0.0.1:%d/%s/2" % (port, key)]
        p = subprocess.run(args, capture_output=True, timeout=30)
        rows = [l.split() for l in p.stdout.decode().splitlines() if l.strip()]
        hdr = open(os.path.join(d, "h1"), "rb").read() if os.path.exists(os.path.join(d, "h1")) else b""
        body = open(os.path.join(d, "b1"), "rb").read() if os.path.exists(os.path.join(d, "b1")) else b""
        b2 = open(os.path.join(d, "b2"), "rb").read() if os.path.exists(os.path.join(d, "b2")) else b""
    # interim statuses as written in the header dump; the final one as curl
    # reports it (%{http_code}), which is not always the one on the wire
    statuses = [int(m.group(1)) for m in re.finditer(rb"(?im)^http/[^ \t\r\n]*[ \t]+(\d{3})", hdr)]
    r1 = rows[0] if rows else ["0", "000", "-1", "0"]
    if statuses and int(r1[1]):
        statuses[-1] = int(r1[1])
    out = {"exit": int(r1[2]), "code": int(r1[1]), "statuses": statuses, "body": body,
           "err": p.stderr.decode(errors="replace").strip()}
    if two:
        r2 = rows[1] if len(rows) > 1 else ["1", "000", "-1", "0"]
        out["second"] = {"code": int(r2[1]), "exit": int(r2[2]), "body": b2}
    return out


class Spec:
    def __init__(self, exe):
        self.p = subprocess.Popen([exe, "curl"], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
        self.lock = threading.Lock()

    def ask(self, line):
        with self.lock:
            self.p.stdin.write(line.encode() + b"\n")
            self.p.stdin.flush()
            return json.loads(self.p.stdout.readline())

    def read(self, method, eof, x):
        r = self.ask("R %s 0 %d %s" % (method, 1 if eof else 0, base64.b64encode(x).decode()))
        for e in r["ex"]:
            e["body"] = base64.b64decode(e["body"])
        r["rest"] = base64.b64decode(r["rest"])
        return r

    def request(self, x):
        return self.ask("Q " + base64.b64encode(x).decode())


def verdict_eof(c, s, method):
    """Compare curl and the spec when the server closes after the bytes."""
    if s["stop"] == "reject":
        return "same" if c["exit"] != 0 else "curl-accepts"
    sts = [e["st"] for e in s["ex"]]
    final = s["ex"][-1]
    if c["exit"] != 0:
        return "curl-rejects"
    if c["statuses"] != sts:
        return "statuses"
    # with -I curl writes the header section to the output file
    if method != "HEAD" and c["body"] != final["body"]:
        return "body"
    return "same"


def verdict_keep(c, s, method):
    """Compare when the server keeps the connection open, and the second URL."""
    if s["stop"] == "wait":
        if c["exit"] == 28:
            first = "same"
        elif c["exit"] == 0:
            first = "curl-accepts"
        else:
            # curl rejects before the connection closes; allowed when no
            # extension of the bytes is a response (RAllowed), which the
            # caller checks with the eof reading
            first = "early-reject"
    else:
        first = verdict_eof(c, s, method)
    if first != "same":
        return first
    if s["stop"] in ("reject", "wait"):
        return "same"
    sec = c.get("second", {})
    want = 299 if (s["stop"] == "extra" and not s["rest"]) else 298
    if sec.get("code") == want:
        return "same"
    if sec.get("code") == 298:
        # a client may close a connection after any response (RFC 9112 §9.3)
        return "curl-closes"
    return "conn-reused"


# --------------------------------------------------------------------- triage

# Verdicts that are not differences: curl closes a connection the spec would
# keep open (always allowed).
ALLOWED = ("same", "curl-closes")

def has_line(x, pat):
    head = x.split(b"\r\n\r\n", 1)[0]
    return re.search(pat, head, re.M) is not None


def triage(name, method, x, mode, v, c, s):
    """Return the row of docs/curl-profile.md that explains a difference."""
    head = re.split(rb"\r?\n\r?\n", x, 1)[0]
    lines = re.split(rb"\r?\n", head)
    sl = lines[0] if lines else b""
    m = re.match(rb"HTTP/1\.[01][ \t](\d{3})(.*)", sl)
    fields = lines[1:]
    te = b",".join(re.findall(rb"(?im)^transfer-encoding:([^\r\n]*)", head))
    tail = re.split(rb"\r?\n\r?\n", x, 1)[1] if re.search(rb"\r?\n\r?\n", x) else b""
    if 101 in c["statuses"] and 101 in [e["st"] for e in s["ex"]] and s["ex"][-1]["st"] != 101:
        return "C9 an unrequested 101 is final, the rest is its body"
    if v == "curl-accepts" and mode == "eof":
        last = [mm.start() for mm in re.finditer(rb"(?:^|\n)HTTP/1\.[01][ \t]\d{3}", x)]
        if last and not re.search(rb"\n\r?\n", x[last[-1] + 1:]):
            return "C12 connection closed inside the header section: success"
    if v in ("curl-accepts", "statuses", "body"):
        if any(re.match(rb"HTTP/1\.[01][ \t]\d{3}[^ \t\r\n]", l) for l in re.split(rb"\n", x)):
            return "C4 status code not followed by whitespace"
        if re.match(rb"(?i)http/", sl) and not m and not re.match(rb"HTTP/1", sl):
            return "C10 an unparsable HTTP/ line becomes HTTP/1.0 200"
        if re.match(rb"HTTP/1\.[01][ \t]101", sl) or re.search(rb"(?m)^HTTP/1\.[01][ \t]101", x):
            return "C9 an unrequested 101 is final, the rest is its body"
        if m and m.group(2)[:1] not in (b"", b" ", b"\t", b"\r"):
            return "C4 status code not followed by whitespace"
        if m and re.search(rb"[\x00-\x08\x0a-\x1f\x7f]", m.group(2).rstrip(b"\r")):
            return "C6 names and reason not checked"
        if re.search(rb"(?im)^(content-length|transfer-encoding)[ \t]+:", head):
            return "C5 whitespace before the colon"
        for l in fields:
            if b":" in l and l[:1] not in (b" ", b"\t") and not re.match(rb"[!#$%&'*+.^_`|~0-9A-Za-z-]+:", l):
                return "C6 names and reason not checked"
            if re.match(rb"HTTP/", l):
                return "C6 names and reason not checked"
        if re.search(rb"(?im)^content-length:[ \t]*\d{19,}", head):
            return "C7 Content-Length overflow: read until close"
        if te:
            tls = re.findall(rb"(?im)^transfer-encoding:([^\r\n]*)", head)
            seen = False
            for t in tls:
                if seen and re.search(rb"(?i)identity", t):
                    return "C13 identity on a later Transfer-Encoding line than chunked: chunked"
                seen = seen or re.search(rb"(?i)chunked", t) is not None
            if any(not t.strip(b" \t,") for t in tls):
                return "C14 empty Transfer-Encoding: read until close"
            if re.search(rb"chunked[\x00-\x08\x0b-\x1f\x80-\xff]", te):
                return "C8 a coding name ends at any byte up to SP"
            return "C1/C2 chunk lines: size line read to LF, CR run after data"
    if v == "conn-reused":
        if te and re.search(rb"(?im)^content-length:", head):
            return "C3 Transfer-Encoding with Content-Length: connection kept"
        if te and re.match(rb"HTTP/1\.0", sl):
            return "C3 Transfer-Encoding in HTTP/1.0: connection kept"
        if te and s["rest"]:
            return "N1 bytes after a chunked body: discarded, connection kept"
        if re.search(rb"(?im)^connection:", head):
            return "C3 Connection field read differently: connection kept"
    if v == "curl-rejects":
        if any(re.search(rb"\r[^\n]", l) for l in re.split(rb"\n", x) if l.startswith(b"HTTP/")):
            return "L1 status line: one SP/HTAB, version 1.0/1.1, no leading bytes"
        if not m:
            return "L1 status line: one SP/HTAB, version 1.0/1.1, no leading bytes"
        if int(m.group(1)) < 100:
            return "L1 status line: one SP/HTAB, version 1.0/1.1, no leading bytes"
        if te:
            names = [t.strip().lower() for t in te.split(b",") if t.strip()]
            if any(n not in (b"chunked", b"identity") for n in names):
                return "L2 transfer codings other than chunked and identity"
            if re.search(rb"(?m)^[0-9a-fA-F]{18,}", tail):
                return "L3 chunk-size longer than 17 hex digits"
        if len(fields) > 0 and fields[0][:1] in (b" ", b"\t"):
            return "L4 first field line led by whitespace needs a colon"
        if te and re.search(rb"\n[ \t]", tail):
            return "G2 continuation line in the trailer section"
    if v == "curl-accepts" and te and re.search(rb"\n[ \t]", tail):
        return "G2 continuation line in the trailer section"
    return None


# ---------------------------------------------------------------------- main

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--curl", required=True)
    ap.add_argument("--spec", default=os.path.join(ROOT, "_build/default/garden/fvh_resp.exe"))
    ap.add_argument("--n", type=int, default=1500)
    ap.add_argument("--seed", type=int, default=7)
    ap.add_argument("-j", type=int, default=24)
    ap.add_argument("--out", default=os.path.join(HERE, "results", "curl"))
    a = ap.parse_args()

    corpus = [("curl", *t) for t in CURL] + [("servers", *t) for t in SERVERS] + \
             [("gen", *t) for t in gen_corpus(a.n, a.seed)]
    srv = Server()
    spec = Spec(a.spec)
    jobs = []
    for i, (cname, name, method, x) in enumerate(corpus):
        for mode in ("eof", "keep"):
            key = "%d%s" % (i, mode[0])
            srv.payloads[key] = (x, mode == "eof")
            jobs.append((key, cname, name, method, x, mode))

    def run(job):
        key, cname, name, method, x, mode = job
        c = run_curl(a.curl, srv.port, key, method, mode == "keep", 1.5)
        s = spec.read(method, mode == "eof", x)
        v = (verdict_eof if mode == "eof" else verdict_keep)(c, s, method)
        if v == "early-reject":
            v = "same" if spec.read(method, True, x)["stop"] == "reject" else "curl-rejects"
        t = None if v in ALLOWED else triage(name, method, x, mode, v, c, s)
        return dict(key=key, corpus=cname, name=name, method=method, x=x, mode=mode, c=c, s=s, v=v, t=t)

    with ThreadPoolExecutor(a.j) as ex:
        rows = list(ex.map(run, jobs))

    # request serialisation: every request of the response runs, then the probes
    reqs = []
    for key, rs in srv.requests.items():
        for r in rs:
            q = spec.request(r)
            reqs.append((key, r, q))
    with open(BIG, "wb") as f:
        f.write(b"x" * (2 * 1024 * 1024))
    probes = []
    for i, (name, opts) in enumerate(REQ_PROBES):
        key = "q%d" % i
        srv.payloads[key] = (resp(OK, CL0), True)
        args = [a.curl, "-sS", "--http1.1", "--max-time", "5", "-o", os.devnull] + opts + \
               ["http://127.0.0.1:%d/%s/1" % (srv.port, key)]
        subprocess.run(args, capture_output=True, timeout=30)
        time.sleep(0.05)
        r = (srv.requests.get(key) or [b""])[0]
        if not r and srv.requests.get("?"):
            r = srv.requests["?"].pop()  # a request line the path pattern does not match
        probes.append((name, opts, r, spec.request(r) if r else {"ok": "none"}))
    os.unlink(BIG)
    write_report(rows, reqs, probes, a.out)


def show(b, n=160):
    s = repr(bytes(b))[2:-1]
    return s if len(s) <= n else s[:n] + "…"


def write_report(rows, reqs, probes, out):
    os.makedirs(out, exist_ok=True)
    counts = {}
    for r in rows:
        counts.setdefault((r["corpus"], r["mode"]), {}).setdefault(r["v"], 0)
        counts[(r["corpus"], r["mode"])][r["v"]] += 1
    tri = {}
    for r in rows:
        if r["v"] not in ALLOWED:
            tri.setdefault(r["t"] or "UNEXPLAINED", []).append(r)
    bad_req = [(k, r, q) for k, r, q in reqs if q["ok"] != "accept" or not q["client_ok"]]
    # client_ok (via ser_ok) only covers HTTP/1.1 requests; curl sends
    # HTTP/1.0 after an HTTP/1.0 response on the same host (RFC 9110 §2.5)
    v10 = [t for t in bad_req if re.match(rb"[A-Z]+ \S+ HTTP/1\.0\r\n", t[1]) and t[2]["ok"] == "accept"]
    bad_req = [t for t in bad_req if t not in v10]
    L = ["# curl 8.24.0 against `rstream curl_rprofile`", "",
         "Generated by `diff/curl.py`. Each payload is served twice: `eof` (server closes after the bytes)",
         "and `keep` (connection left open, then a second URL on the same connection).", "",
         "## Counts", "", "| corpus | mode | same | differ by kind |", "| --- | --- | --- | --- |"]
    for (cn, mode), d in sorted(counts.items()):
        other = ", ".join("%s %d" % (k, n) for k, n in sorted(d.items()) if k != "same")
        L.append("| %s | %s | %d | %s |" % (cn, mode, d.get("same", 0), other or "–"))
    L += ["", "Payloads: %d; runs: %d; differences: %d; unexplained: %d." % (
        len(rows) // 2, len(rows), sum(1 for r in rows if r["v"] not in ALLOWED), len(tri.get("UNEXPLAINED", []))), ""]
    L += ["## Differences by triage row", ""]
    for t in sorted(tri, key=lambda k: (k == "UNEXPLAINED", k)):
        rs = tri[t]
        L += ["### %s (%d)" % (t, len(rs)), "", "| name | mode | kind | curl | spec | payload |",
              "| --- | --- | --- | --- | --- | --- |"]
        rs = sorted(rs, key=lambda r: (not r["name"].startswith(("dev", "lim")), r["corpus"] != "curl", r["key"]))
        for r in rs[:12]:
            c, s = r["c"], r["s"]
            cs = "exit %d, %s, body `%s`" % (c["exit"], c["statuses"], show(c["body"], 40))
            if "second" in c:
                cs += ", 2nd %d" % c["second"]["code"]
            ss = "%s %s" % (s["stop"], [e["st"] for e in s["ex"]])
            if s["ex"]:
                ss += ", body `%s`" % show(s["ex"][-1]["body"], 40)
            L.append("| %s | %s | %s | %s | %s | `%s` |" % (r["name"], r["mode"], r["v"], cs.replace("|", "\\|"),
                                                          ss.replace("|", "\\|"), show(r["x"]).replace("|", "\\|")))
        if len(rs) > 12:
            L.append("| … %d more | | | | | |" % (len(rs) - 12))
        L.append("")
    L += ["## Named witnesses", "", "| name | mode | verdict | triage |", "| --- | --- | --- | --- |"]
    for r in rows:
        if r["corpus"] in ("curl", "servers"):
            L.append("| %s | %s | %s | %s |" % (r["name"], r["mode"], r["v"], r["t"] or ""))
    L += ["", "## Requests curl sent", "",
          "During the response runs: %d requests; %d HTTP/1.0 requests (accepted by `spec strict`; `client_ok` covers "
          "HTTP/1.1 only); %d others not accepted by `spec strict` or failing `client_ok`." % (len(reqs), len(v10), len(bad_req)), ""]
    for k, r, q in bad_req[:20]:
        L.append("- `%s`: %s" % (show(r, 200), q))
    L += ["", "### Probes", "", "| probe | options | request | spec strict | client_ok |", "| --- | --- | --- | --- | --- |"]
    for name, opts, r, q in probes:
        shown = " ".join(show(o.replace(HERE, "diff").encode(), 60) for o in opts)
        L.append("| %s | `%s` | `%s` | %s | %s |" % (name, shown.replace("|", "\\|"), show(r, 140).replace("|", "\\|"),
                                                q.get("ok"), q.get("client_ok")))
    open(os.path.join(out, "report.md"), "w").write("\n".join(L) + "\n")
    print("\n".join(L[:20]))
    print("unexplained:", len(tri.get("UNEXPLAINED", [])))


if __name__ == "__main__":
    main()
