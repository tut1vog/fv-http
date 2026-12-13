#!/usr/bin/env python3
"""Check the Tomcat profile by testing: send each payload to a real Tomcat and
to fvh_server running [spec tomcat_profile], and compare the request streams.

Tomcat's profile (theories/TomcatProfile.v, docs/tomcat-profile.md) was read
from the source, not proved.  This script is the evidence that backs it: a
payload on which the two servers frame a different stream is either a
deviation the profile cannot express (listed in KNOWN, with the reason), a
limit (Tomcat rejects more), or a mistake in the profile.

Corpora:
  corpus    diff/payloads.py (the shared differential corpus)
  garden    validation/garden/data/payloads-7.json (HTTP Garden payloads)
  tomcat    the Tomcat witnesses below, one per deviation or limit
  gen       grammar-generated requests from validation/gen/gen.py and
            one-byte mutations of them, each followed by a second request

Usage: tomcat.py [--tomcat PORT] [--spec PORT,PORT,...] [--n N] [--seed S]
                 [--out DIR]
Start the targets first: the Tomcat echo server in diff/targets/tomcat and
`fvh_server PORT tomcat` (one per spec port; each serves one connection at a
time).
"""
import argparse, base64, json, os, queue, random, re, socket, sys, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(ROOT, "validation", "gen"))
from payloads import PAYLOADS  # noqa: E402

G2 = b"GET /2 HTTP/1.1\r\nHost: a\r\n\r\n"


def post(headers: bytes, body: bytes) -> bytes:
    return b"POST /1 HTTP/1.1\r\nHost: a\r\n" + headers + b"\r\n" + body + G2


TE = b"Transfer-Encoding: chunked\r\n"

# One payload per row of the deviation and limit tables in
# docs/tomcat-profile.md, plus controls for the profile's RFC choices and
# cases where both sides reject.  "dev-" and "lim-" name the payloads
# expected to differ.
TOMCAT = [
    # RFC choices (controls)
    ("bare-lf-request-line", b"GET /1 HTTP/1.1\nHost: a\r\n\r\n" + G2),
    ("bare-lf-fields", b"GET /1 HTTP/1.1\r\nHost: a\n\n" + G2),
    ("bare-lf-trailer", post(TE, b"0\r\nX: 1\n\r\n")),
    ("obs-fold-field", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: 1\r\n 2\r\n\r\n" + G2),
    ("obs-fold-trailer", post(TE, b"3\r\nabc\r\n0\r\nX: 1\r\n 2\r\n\r\n")),
    ("te-cl", post(TE + b"Content-Length: 3\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("cl-list", post(b"Content-Length: 3, 3\r\n", b"abc")),
    ("cl-dup-lines", post(b"Content-Length: 3\r\nContent-Length: 3\r\n", b"abc")),
    ("cl-leading-zeros", post(b"Content-Length: 003\r\n", b"abc")),
    ("te-http10", b"POST /1 HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n0\r\n\r\n"),
    ("te-gzip-chunked", post(b"Transfer-Encoding: gzip, chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-chunked-params", post(b"Transfer-Encoding: chunked;a=b\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-chunked-twice", post(b"Transfer-Encoding: chunked, chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("te-empty-element", post(b"Transfer-Encoding: , chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("bare-cr-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\rb\r\n\r\n" + G2),
    ("nul-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\x00b\r\n\r\n" + G2),
    ("vt-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\x0bb\r\n\r\n" + G2),
    ("obs-text-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\xffb\r\n\r\n" + G2),
    ("ws-before-colon", b"GET /1 HTTP/1.1\r\nHost: a\r\nX : 1\r\n\r\n" + G2),
    ("ws-first-line", b"GET /1 HTTP/1.1\r\n X: 1\r\nHost: a\r\n\r\n" + G2),
    ("userinfo", b"GET http://u@a/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("reqline-tabs", b"GET\t\t/1  HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("lim-reqline-vt", b"GET\x0b/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("chunk-ext", post(TE, b"3;a=b;c=\"d\"\r\nabc\r\n0\r\n\r\n")),
    ("connection-close-keepalive", b"GET /1 HTTP/1.1\r\nHost: a\r\nConnection: close\r\nConnection: keep-alive\r\n\r\n" + G2),
    ("http10-keep-alive-token", b"GET /1 HTTP/1.0\r\nConnection: x-keep-alive\r\n\r\n" + G2),
    # a lone CR before the method: the lenient request line (RFC 9112 §3)
    # also reads a bare CR as whitespace, so this one is inside the profile
    ("leading-cr-before-method", b"\rGET /1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    # deviations (Tomcat accepts, no profile accepts)
    ("dev-leading-bare-cr", b"\r\r\nGET /1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("dev-http09", b"GET /1\r\n" + G2),
    # target and Host checks.  Rejected by both: no "/" at the start, "*"
    # without OPTIONS, "[", a bad %-escape.  Limits (Tomcat rejects, the
    # profile accepts): "a:80" and "ftp://a/1" are absolute-URIs to the RFC,
    # but Catalina wants a path; Host "a_b" and "a%41" are reg-names.
    ("target-no-slash", b"GET a HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("asterisk-get", b"GET * HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("lim-authority-get", b"GET a:80 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("lim-other-scheme", b"GET ftp://a/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("target-brackets", b"GET /a[b] HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("pct-bad", b"GET /a%zz HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("lim-host-underscore", b"GET /1 HTTP/1.1\r\nHost: a_b\r\n\r\n" + G2),
    ("lim-host-pct", b"GET /1 HTTP/1.1\r\nHost: a%41\r\n\r\n" + G2),
    ("host-empty-port", b"GET /1 HTTP/1.1\r\nHost: a:\r\n\r\n" + G2),
    # limits (Tomcat rejects, the profile accepts), in the HTTP/1.1 parser
    ("lim-version-1.2", b"GET /1 HTTP/1.2\r\nHost: a\r\n\r\n" + G2),
    ("lim-version-1.9", b"GET /1 HTTP/1.9\r\nHost: a\r\n\r\n" + G2),
    ("lim-trailing-sp", b"GET /1 HTTP/1.1 \r\nHost: a\r\n\r\n" + G2),
    ("lim-absolute-host-mismatch", b"GET http://b/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("lim-chunk-9-digits", post(TE, b"000000003\r\nabc\r\n0\r\n\r\n")),
    ("lim-chunk-quoted-pair", post(TE, b"3;a=\"\\b\"\r\nabc\r\n0\r\n\r\n")),
    ("lim-chunk-ext-bws", post(TE, b"3 ;a\r\nabc\r\n0\r\n\r\n")),
    ("lim-expect-other", b"GET /1 HTTP/1.1\r\nHost: a\r\nExpect: foo\r\n\r\n" + G2),
    ("query-brackets", b"GET /a?b[c] HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("target-obs-text", b"GET /\xff HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("http09-not-get", b"POST /1\r\n" + G2),
]


def exchange(port: int, payload: bytes, quiet=0.5, total=5.0):
    """Send payload on a fresh connection; return (bytes read, closed by peer)."""
    for attempt in range(5):
        try:
            s = socket.create_connection(("127.0.0.1", port), timeout=total)
            break
        except ConnectionRefusedError:
            if attempt == 4:
                raise
            time.sleep(0.5)
    s.sendall(payload)
    s.settimeout(quiet)
    out, closed, start = b"", False, time.time()
    while time.time() - start < total:
        try:
            d = s.recv(65536)
        except socket.timeout:
            break
        except ConnectionResetError:
            closed = True
            break
        if not d:
            closed = True
            break
        out += d
    s.close()
    return out, closed


def parse(raw: bytes):
    """Split a response stream: returns (responses, http09_body).  A stream that
    does not start with a status line is an HTTP/0.9 response body."""
    if raw and not raw.startswith(b"HTTP/"):
        return [], raw
    res = []
    while raw.startswith(b"HTTP/"):
        head, sep, rest = raw.partition(b"\r\n\r\n")
        if not sep:
            break
        lines = head.split(b"\r\n")
        status = int(lines[0].split()[1])
        hdrs = {}
        for ln in lines[1:]:
            k, _, v = ln.partition(b":")
            hdrs[k.strip().lower()] = v.strip()
        if b"x-echo" in hdrs:
            # the Tomcat echo server: the JSON is in X-Echo, and a response to
            # HEAD has a Content-Length but no body
            echo = base64.b64decode(hdrs[b"x-echo"])
            if base64.b64decode(json.loads(echo)["method"]) == b"HEAD":
                res.append((status, echo))
                raw = rest
                continue
        if hdrs.get(b"transfer-encoding", b"").lower() == b"chunked":
            body = b""
            while True:
                size_line, _, rest = rest.partition(b"\r\n")
                n = int(size_line.split(b";")[0] or b"0", 16)
                if n == 0:
                    _, _, rest = rest.partition(b"\r\n")
                    break
                body, rest = body + rest[:n], rest[n + 2:]
        elif b"content-length" in hdrs:
            n = int(hdrs[b"content-length"])
            body, rest = rest[:n], rest[n:]
        else:
            body, rest = rest, b""
        res.append((status, body))
        raw = rest
    return res, None


ABS = re.compile(rb"^[hH][tT][tT][pP][sS]?://[^/?]*")


def norm_target(t: bytes) -> bytes:
    """Tomcat's getRequestURI() drops the scheme and authority of an
    absolute-form target, so compare the path (and query) only."""
    m = ABS.match(t)
    if m:
        rest = t[m.end():]
        return rest if rest.startswith(b"/") else b"/" + rest
    return t


def outcome(raw: bytes, closed: bool):
    """(requests, stop): requests as (method, target, version, body);
    stop is 'reject <status>', 'close', 'open' or 'http/0.9'."""
    resps, h09 = parse(raw)
    if h09 is not None:
        try:
            j = json.loads(h09)
            m, u = base64.b64decode(j["method"]), base64.b64decode(j["uri"])
            return [(m.decode("latin1"), u.decode("latin1"), "0.9", "")], "http/0.9"
        except ValueError:
            # Tomcat's 400 to an HTTP/0.9 request has no status line either
            return [], "reject (HTTP/0.9 error page)"
    reqs = []
    for status, body in resps:
        if status != 200:
            return reqs, f"reject {status}"
        try:
            j = json.loads(body)
        except ValueError:
            # OPTIONS * is answered by Tomcat itself, not by the servlet: the
            # request was accepted, but its fields are not echoed
            reqs.append(NO_ECHO)
            continue
        d = lambda k: base64.b64decode(j[k])
        ver = d("version").strip()
        if ver.startswith(b"HTTP/"):
            ver = ver[5:]
        reqs.append((d("method").decode("latin1"), norm_target(d("uri")).decode("latin1"),
                     ver.decode("latin1"), d("body").decode("latin1")))
    return reqs, ("close" if closed else "open")


NO_ECHO = ("?", "?", "?", "?")


def same(a, b):
    return a == b or a == NO_ECHO or b == NO_ECHO


def prefix(xs, ys):
    return len(xs) <= len(ys) and all(same(a, b) for a, b in zip(xs, ys))


def compare(t, s):
    """agree: same requests (stop kinds may differ only as reject vs reject);
    tomcat-stricter: Tomcat's requests are a proper prefix and Tomcat stopped;
    tomcat-wider: the spec's requests are a proper prefix and the spec stopped;
    differ: anything else (a framing disagreement)."""
    (tr, ts), (sr, ss) = t, s
    if len(tr) == len(sr) and prefix(tr, sr):
        same_stop = (ts == ss) or (ts.startswith("reject") and ss.startswith("reject"))
        return "agree" if same_stop else "stop-differs"
    if len(tr) < len(sr) and prefix(tr, sr):
        return "tomcat-stricter"
    if len(sr) < len(tr) and prefix(sr, tr):
        return "tomcat-wider"
    return "differ"


# ------------------------------------------------------------------ triage
# Every payload on which the streams differ should match one of these rules,
# each a row of the deviation or limit tables in docs/tomcat-profile.md.  A
# rule looks only at the bytes sent and at the two outcomes; anything no rule
# explains is reported as "unexplained" and needs a look.

def first_line(raw: bytes) -> bytes:
    return raw.lstrip(b"\r\n").split(b"\n", 1)[0].rstrip(b"\r")


def head_fields(raw: bytes):
    head = raw.lstrip(b"\r\n").split(b"\r\n\r\n", 1)[0]
    out = []
    for ln in head.split(b"\r\n")[1:]:
        n, sep, v = ln.partition(b":")
        if sep:
            out.append((n.lower(), v.strip(b" \t")))
    return out


def target_of(raw: bytes) -> bytes:
    parts = re.split(rb"[ \t]+", first_line(raw))
    return parts[1] if len(parts) > 1 else b""


def version_of(raw: bytes) -> bytes:
    parts = re.split(rb"[ \t]+", first_line(raw).rstrip(b" \t"))
    return parts[-1] if len(parts) > 2 else b""


def pct_decode(t: bytes):
    out, i = b"", 0
    while i < len(t):
        if t[i:i + 1] == b"%" and re.fullmatch(rb"[0-9A-Fa-f]{2}", t[i + 1:i + 3]):
            out += bytes([int(t[i + 1:i + 3], 16)])
            i += 3
        else:
            out += t[i:i + 1]
            i += 1
    return out


def catalina_uri_rejects(raw: bytes) -> bool:
    """CoyoteAdapter.postParseRequest: the path must start with '/', and its
    %-decoding must be valid UTF-8 without NUL, '/' or '\\' (default
    encodedSolidusHandling); "*" only with OPTIONS."""
    t = target_of(raw)
    m = first_line(raw).split(b" ")[0]
    if t == b"*":
        return m != b"OPTIONS"
    if ABS.match(t):
        t = norm_target(t)
    path = t.split(b"?", 1)[0]
    if not path.startswith(b"/"):
        return True
    d = pct_decode(path)
    if re.search(rb"%(00|2[fF]|5[cC])", path):
        return True
    try:
        d.decode("utf-8")
    except UnicodeDecodeError:
        return True
    return False


# an empty value is accepted, an empty host before a port is not
HOST_OK = re.compile(rb"^((\[[0-9A-Fa-f:.]+\]|[A-Za-z0-9.-]+)(:[0-9]*)?)?$")


def host_value(raw: bytes):
    """The host Tomcat validates: the Host field, or the authority of an
    absolute-form target when the version is not HTTP/1.1 (PR:822-830)."""
    t = target_of(raw)
    m = ABS.match(t)
    if m and version_of(raw) != b"HTTP/1.1":
        return m.group(0).split(b"://", 1)[1].rpartition(b"@")[2]
    hs = [v for n, v in head_fields(raw) if n == b"host"]
    return hs[0] if len(hs) == 1 else None


def chunk_lines(raw: bytes):
    i = raw.find(b"\r\n\r\n")
    if b"transfer-encoding" not in raw[:i].lower():
        return []
    return [ln for ln in raw[i + 4:].split(b"\r\n") if re.match(rb"^[0-9A-Fa-f]+[ \t;]", ln) or
            re.match(rb"^[0-9A-Fa-f]{9,}$", ln)]


T_REJ = lambda r: r["tomcat"][1].startswith("reject")
S_REJ = lambda r: r["spec"][1].startswith("reject")

TRIAGE = [
    # deviations: Tomcat accepts what no profile accepts
    ("dev: bare CR before the request line", lambda r, x:
        r["cls"] == "tomcat-wider" and re.match(rb"^[\r\n]*\r(?!\n)", x)),
    ("dev: HTTP/0.9 request line", lambda r, x: r["tomcat"][1] == "http/0.9"),
    ("dev: HTTP/1.0 absolute-form ignores an invalid Host", lambda r, x:
        r["cls"] == "tomcat-wider" and version_of(x) == b"HTTP/1.0" and ABS.match(target_of(x))),
    ("dev: OPTIONS * answered before its body is read", lambda r, x:
        target_of(x) == b"*" and [tuple(q) for q in r["tomcat"][0]] == [NO_ECHO] and r["tomcat"][1] == "close"),
    # limits: Tomcat rejects what the profile accepts
    ("lim: version other than HTTP/1.0, HTTP/1.1 (505)", lambda r, x:
        T_REJ(r) and r["tomcat"][1] == "reject 505"),
    ("lim: request line with trailing or VT/FF whitespace", lambda r, x:
        T_REJ(r) and (re.search(rb"[ \t]$", first_line(x)) or re.search(rb"[\x0b\x0c]", first_line(x)))),
    ("lim: Expect other than 100-continue (417)", lambda r, x: r["tomcat"][1] == "reject 417"),
    ("lim: Catalina rejects the URI (not a path, bad %-encoding)", lambda r, x:
        T_REJ(r) and catalina_uri_rejects(x)),
    ("lim: absolute-form authority differs from Host", lambda r, x:
        T_REJ(r) and ABS.match(target_of(x)) and version_of(x) == b"HTTP/1.1"),
    ("lim: Host value outside Tomcat's host grammar", lambda r, x:
        T_REJ(r) and host_value(x) is not None and not HOST_OK.match(host_value(x))),
    ("lim: chunk line with BWS, quoted-pair or 9+ digits", lambda r, x:
        T_REJ(r) and any(re.match(rb"^[0-9A-Fa-f]+[ \t]", ln) or b"\\" in ln or
                         re.match(rb"^[0-9A-Fa-f]{9,}", ln) for ln in chunk_lines(x))),
    ("lim: obs-fold right after the colon leaves a leading SP", lambda r, x:
        T_REJ(r) and re.search(rb"content-length:[ \t]*\r\n[ \t]", x.lower())),
    ("lim: number beyond Tomcat's long/int (spec waits for the bytes)", lambda r, x:
        T_REJ(r) and r["spec"][1] == "open" and re.search(rb"(content-length: *[0-9]{19,}|\r\n[0-9A-Fa-f]{9,}\r\n)", x.lower())),
]


def triage(r):
    if r["cls"] == "agree":
        return None
    x = r["raw"].encode("latin1")
    for label, pred in TRIAGE:
        if pred(r, x):
            return label
    return "unexplained"


def gen_corpus(n, seed):
    import gen as G
    rnd = random.Random(seed)
    out = []
    for i in range(n):
        kind = rnd.choice(["none", "none", "cl", "chunked"])
        x, hlen, exp = G.gen_request(rnd, kind)
        if exp["method"] == b"CONNECT":
            continue
        out.append((f"gen-{i}", x + G2))
        if kind == "none":
            for k in range(2):
                out.append((f"gen-{i}-head-mut{k}", G.mutate(rnd, x, 0, hlen) + G2))
        if kind == "chunked" and len(x) > hlen and exp["version"] != "1.0":
            for k in range(2):
                out.append((f"gen-{i}-chunk-mut{k}", G.mutate(rnd, x, hlen, len(x)) + G2))
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tomcat", type=int, default=8015)
    ap.add_argument("--spec", default="8016,8017,8018,8019,8020,8021,8022,8023")
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", default=os.path.join(ROOT, "diff", "results", "tomcat"))
    args = ap.parse_args()
    spec_ports = [int(p) for p in args.spec.split(",")]

    garden = [(f"garden-{d['name']}", bytes.fromhex(d["data_hex"]))
              for d in json.load(open(os.path.join(ROOT, "validation/garden/data/payloads-7.json")))]
    corpora = [("corpus", list(PAYLOADS)), ("garden", garden), ("tomcat", TOMCAT),
               ("gen", gen_corpus(args.n, args.seed))]
    jobs = [(c, name, p) for c, items in corpora for name, p in items]

    # fvh_server serves one connection at a time, so each worker holds its
    # own spec port for the whole exchange
    free = queue.Queue()
    for port in spec_ports:
        free.put(port)

    def run(job):
        c, name, p = job
        port = free.get()
        try:
            t = outcome(*exchange(args.tomcat, p, quiet=0.8))
            s = outcome(*exchange(port, p, quiet=1.0, total=10.0))
        finally:
            free.put(port)
        row = dict(corpus=c, payload=name, raw=p.decode("latin1"),
                   tomcat=[t[0], t[1]], spec=[s[0], s[1]], cls=compare(t, s))
        row["triage"] = triage(row)
        return row

    with ThreadPoolExecutor(len(spec_ports)) as ex:
        rows = list(ex.map(run, jobs))

    os.makedirs(args.out, exist_ok=True)
    with open(os.path.join(args.out, "results.json"), "w") as f:
        json.dump(rows, f, indent=1)
    counts = {}
    for r in rows:
        counts.setdefault(r["corpus"], {}).setdefault(r["cls"], 0)
        counts[r["corpus"]][r["cls"]] += 1
    for c, d in counts.items():
        print(c, d)
    tri = {}
    for r in rows:
        if r["triage"]:
            tri.setdefault(r["triage"], []).append(r)
    for k, v in sorted(tri.items()):
        print(f"{len(v):4d}  {k}")
    write_report(rows, counts, tri, os.path.join(args.out, "report.md"))


def show(st):
    reqs, stop = st
    return " | ".join(f"{m} {u} {v} body={b!r}" for m, u, v, b in reqs) + f" [{stop}]" if reqs else f"(none) [{stop}]"


def write_report(rows, counts, tri, path):
    L = ["# Tomcat 11.0.30 vs spec tomcat_profile", "",
         "Generated by `diff/tomcat.py`. Each payload is sent on its own connection to an embedded Tomcat "
         "(default HTTP/1.1 connector) and to `fvh_server tomcat`; the request streams are compared.", "",
         "| corpus | agree | stop-differs | tomcat-stricter | tomcat-wider | differ |",
         "| --- | --- | --- | --- | --- | --- |"]
    for c, d in counts.items():
        L.append(f"| {c} | " + " | ".join(str(d.get(k, 0)) for k in
                 ["agree", "stop-differs", "tomcat-stricter", "tomcat-wider", "differ"]) + " |")
    L += ["", "## Triage", "",
          "Each payload where the streams differ, by the rule that explains it (shortest payload shown; "
          "`unexplained` must stay empty).", "",
          "| rule | payloads | shortest |", "| --- | --- | --- |"]
    for k, v in sorted(tri.items()):
        w = min(v, key=lambda r: len(r["raw"]))
        L.append(f"| {k} | {len(v)} | {w['payload']} |")
    L += ["", "## Payloads where the streams differ", ""]
    for k, v in sorted(tri.items()):
        L += [f"### {k}", ""]
        for r in sorted(v, key=lambda r: len(r["raw"]))[:5]:
            L.append(f"- **{r['payload']}** ({r['cls']}): `{r['raw'].encode('latin1')!r}`")
            L.append(f"  - tomcat: {show(r['tomcat'])}")
            L.append(f"  - spec:   {show(r['spec'])}")
        if len(v) > 5:
            L.append(f"- … {len(v) - 5} more in results.json")
        L.append("")
    with open(path, "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
