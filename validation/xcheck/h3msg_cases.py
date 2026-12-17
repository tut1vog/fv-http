#!/usr/bin/env python3
"""HTTP/3 request validity (RFC 9114 §4.2, §4.3) against H3Msg.h3_accept.

h2spec has no HTTP/3 suite.  RFC 9114 §4.2-§4.3 restate, for HTTP/3, the
field rules that h2spec's 8.1.2 group checks for HTTP/2 (RFC 9113 §8.2-
§8.3), and add the authority rule of §4.3.1.  The cases are h2spec's 8.1.2
field lists, each paired with the RFC 9114 sentence that makes it
malformed, plus the §4.3.1 authority cases.  QPACK and framing are out of
the picture: the field list goes to H3Msg.h3_accept directly.

  python3 validation/xcheck/h3msg_cases.py _build/default/validation/xcheck/xcheck.exe
"""
import subprocess
import sys

G = [(":method", "GET"), (":scheme", "https"), (":path", "/"), (":authority", "example.com")]
P = [(":method", "POST")] + G[1:]

# (id, RFC 9114 clause, fields, data, trailers, expected)
C = [
    ("get", "§4.3.1", G, None, [], "ACCEPT"),
    ("post-trailers", "§4.1", P + [("content-length", "4")], b"test", [("x-trailer", "ok")], "ACCEPT"),
    ("host-only", "§4.3.1: :authority or Host", G[:3] + [("host", "example.com")], None, [], "ACCEPT"),
    ("uppercase", "§4.2: \"Characters in field names MUST be converted to lowercase\"", G + [("X-TEST", "ok")], None, [], "H3_MESSAGE_ERROR"),
    ("connection", "§4.2: connection-specific fields", G + [("connection", "keep-alive")], None, [], "H3_MESSAGE_ERROR"),
    ("te", "§4.2: TE other than \"trailers\"", G + [("te", "trailers, deflate")], None, [], "H3_MESSAGE_ERROR"),
    ("unknown-pseudo", "§4.3: undefined pseudo-header", G + [(":test", "ok")], None, [], "H3_MESSAGE_ERROR"),
    ("status-in-req", "§4.3: response pseudo-header in a request", G + [(":status", "200")], None, [], "H3_MESSAGE_ERROR"),
    ("pseudo-trailer", "§4.3: pseudo-header in trailers", P, b"test", [(":method", "POST")], "H3_MESSAGE_ERROR"),
    ("pseudo-after", "§4.3: pseudo-header after a regular field", [("x-test", "ok")] + G, None, [], "H3_MESSAGE_ERROR"),
    ("empty-path", "§4.3.1: \":path ... MUST NOT be empty\" for http/https", G[:2] + [(":path", "")] + G[3:], None, [], "H3_MESSAGE_ERROR"),
    ("no-method", "§4.3.1: exactly one :method", G[1:], None, [], "H3_MESSAGE_ERROR"),
    ("no-scheme", "§4.3.1: exactly one :scheme", [G[0]] + G[2:], None, [], "H3_MESSAGE_ERROR"),
    ("no-path", "§4.3.1: exactly one :path", G[:2] + G[3:], None, [], "H3_MESSAGE_ERROR"),
    ("dup-method", "§4.3.1: duplicated :method", G + [(":method", "GET")], None, [], "H3_MESSAGE_ERROR"),
    ("dup-path", "§4.3.1: duplicated :path", G + [(":path", "/")], None, [], "H3_MESSAGE_ERROR"),
    ("cl-mismatch", "§4.1.2: content-length differs from DATA", P + [("content-length", "1")], b"test", [], "H3_MESSAGE_ERROR"),
    ("no-authority", "§4.3.1: https without :authority or Host", G[:3], None, [], "H3_MESSAGE_ERROR"),
    ("empty-authority", "§4.3.1: \"If these fields are present, they MUST NOT be empty\"", G[:3] + [(":authority", "")], None, [], "H3_MESSAGE_ERROR"),
    ("empty-host", "§4.3.1: empty Host", G[:3] + [("host", "")], None, [], "H3_MESSAGE_ERROR"),
]


def fl(fs):
    return ",".join("%s=%s" % (n.encode().hex(), v.encode().hex()) for n, v in fs) or "-"


def main():
    exe = sys.argv[1]
    lines = []
    for cid, cl, fs, d, tr, exp in C:
        for p in ("strict", "lenient"):
            lines.append("H3MSG %s %s %s %s" % (p, fl(fs), d.hex() if d else "-", fl(tr)))
    out = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True, check=True).stdout.splitlines()
    assert len(out) == 2 * len(C), (len(out), 2 * len(C))
    bad = 0
    for i, (cid, cl, fs, d, tr, exp) in enumerate(C):
        s, l = out[2 * i], out[2 * i + 1]
        ok = s == exp and l == exp
        bad += not ok
        if not ok:
            print("%s: %s\n  expect %s; strict %s, lenient %s" % (cid, cl, exp, s, l))
    print("%d cases, %d as expected under both profiles (%d runs: each case under strict and lenient)"
          % (len(C), len(C) - bad, 2 * len(C)))


if __name__ == "__main__":
    main()
