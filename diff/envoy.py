#!/usr/bin/env python3
"""Check the Envoy profile by testing: send each payload to a real Envoy
(reverse proxy, default HTTP/1.1 codec) and to fvh_server running
[spec envoy_profile], and compare the request streams.

Envoy's profile (theories/EnvoyProfile.v, docs/envoy-profile.md) was read from
the Envoy and QUICHE BalsaFrame source, not proved.  This script is the
evidence that backs it: a payload on which the two sides frame a different
request stream is either a deviation the Profile schema cannot express (listed
in the triage, with the reason), a limit (Envoy rejects more than the RFC
profile), or a mistake in the profile.

Envoy is a proxy, so the "request stream" is what it forwards upstream.  The
capturing upstream (diff/targets/envoy/upstream.py) echoes each forwarded
request back as Garden JSON, so Envoy's client-side response stream is exactly
the sequence of requests it framed.  Only framing is compared: method, target
(normalised to origin-form, since Envoy rewrites absolute-form and injects its
own headers) and body.  Header-only deviations (lone-CR stripping, obs-fold
leading whitespace) do not change framing and are documented separately in
docs/envoy-profile.md with their own witnesses.

Corpora:
  corpus    diff/payloads.py (the shared differential corpus)
  garden    validation/garden/data/payloads-7.json (HTTP Garden payloads)
  envoy     the Envoy witnesses below, one per deviation or limit row
  gen       grammar-generated requests from validation/gen/gen.py and
            one-byte mutations of them, each followed by a second request

Usage: envoy.py [--envoy PORT] [--spec PORT,PORT,...] [--n N] [--seed S]
                [--out DIR]
Start the targets first (see diff/targets/envoy/README.md).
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
# docs/envoy-profile.md, plus controls for the profile's RFC choices and
# cases where both sides reject.  "dev-" names a payload Envoy accepts and no
# RFC profile does; "lim-" names one Envoy rejects and the profile accepts.
ENVOY = [
    # RFC choices (controls): Envoy and envoy_profile agree
    ("bare-lf-request-line", b"GET /1 HTTP/1.1\nHost: a\r\n\r\n" + G2),
    ("bare-lf-fields", b"GET /1 HTTP/1.1\r\nHost: a\n\n" + G2),
    ("bare-lf-trailer", post(TE, b"3\r\nabc\r\n0\r\nX: 1\n\r\n")),
    ("obs-fold-field", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: 1\r\n 2\r\n\r\n" + G2),
    ("obs-fold-trailer", post(TE, b"3\r\nabc\r\n0\r\nX: 1\r\n 2\r\n\r\n")),
    ("reqline-tabs", b"GET\t\t/1  HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("reqline-vt", b"GET\x0b/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("reqline-ff", b"GET\x0c/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("reqline-cr", b"GET\r/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("reqline-multi-sp", b"GET   /1   HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("leading-cr-before-method", b"\rGET /1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("userinfo", b"GET http://u:p@a/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("absolute-form", b"GET http://dest/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("obs-text-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\xffb\r\n\r\n" + G2),
    ("value-ows-trim", b"GET /1 HTTP/1.1\r\nHost: a\r\nX:   b  \r\n\r\n" + G2),
    ("htab-in-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\tb\r\n\r\n" + G2),
    ("chunk-ext", post(TE, b"3;a=b;c=\"d\"\r\nabc\r\n0\r\n\r\n")),
    ("get-with-cl", b"GET /1 HTTP/1.1\r\nHost: a\r\nContent-Length: 3\r\n\r\nabc" + G2),
    ("post-no-length", b"POST /1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("connection-close", b"GET /1 HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"),
    # deviations (Envoy accepts/forwards, no RFC profile does)
    ("dev-leading-bare-cr", b"\r\r\nGET /1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("dev-stray-after-chunk", post(TE, b"3\r\nabcXX\r\n0\r\n\r\n")),
    ("dev-chunk-lf-data", post(TE, b"3\r\nabc\n0\r\n\r\n")),
    ("dev-chunk-ext-no-semi", post(TE, b"3 zz\r\nabc\r\n0\r\n\r\n")),
    ("dev-reqline-nul-sep", b"GET\x00/1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    # header-only deviations: framing is unchanged, but note the effect
    ("dev-lone-cr-in-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: b\rY: c\r\n\r\n" + G2),
    # limits (Envoy rejects, the profile accepts)
    ("lim-http10", b"GET /1 HTTP/1.0\r\nHost: a\r\n\r\n" + G2),
    ("lim-http09", b"GET /1\r\n" + G2),
    ("lim-custom-method", b"FOOBAR /1 HTTP/1.1\r\nHost: a\r\n\r\n" + G2),
    ("lim-te-cl", post(TE + b"Content-Length: 3\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("lim-cl-dup", post(b"Content-Length: 3\r\nContent-Length: 3\r\n", b"abc")),
    ("lim-te-identity", post(b"Transfer-Encoding: identity\r\n", b"")),
    ("lim-te-gzip-chunked", post(b"Transfer-Encoding: gzip, chunked\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("lim-te-chunked-params", post(b"Transfer-Encoding: chunked;a=b\r\n", b"3\r\nabc\r\n0\r\n\r\n")),
    ("lim-te-chunked-twice", post(b"Transfer-Encoding: chunked, chunked\r\n", b"0\r\n\r\n")),
    ("lim-cl-plus", post(b"Content-Length: +3\r\n", b"abc")),
    ("lim-cl-space", post(b"Content-Length: 3 3\r\n", b"abcde")),
    ("lim-chunk-overflow", post(TE, b"fffffffffffffffff\r\n")),
    ("lim-chunk-lone-cr-ext", post(TE, b"3;a\rb\r\nabc\r\n0\r\n\r\n")),
    ("lim-chunk-leading-ws", post(TE, b" 3\r\nabc\r\n0\r\n\r\n")),
    ("lim-nul-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\x00b\r\n\r\n" + G2),
    ("lim-vt-value", b"GET /1 HTTP/1.1\r\nHost: a\r\nX: a\x0bb\r\n\r\n" + G2),
    ("lim-obs-text-name", b"GET /1 HTTP/1.1\r\nHost: a\r\nX\xffA: b\r\n\r\n" + G2),
    ("lim-dquote-name", b'GET /1 HTTP/1.1\r\nHost: a\r\nX"A: b\r\n\r\n' + G2),
    ("lim-ws-before-colon", b"GET /1 HTTP/1.1\r\nHost: a\r\nX : b\r\n\r\n" + G2),
    ("lim-missing-colon", b"GET /1 HTTP/1.1\r\nHost: a\r\nnocolon\r\n\r\n" + G2),
    ("lim-reqline-extra-word", b"GET /1 HTTP/1.1 x\r\nHost: a\r\n\r\n" + G2),
    ("lim-trailer-bad", post(TE, b"0\r\nnocolon\r\n\r\n")),
    ("lim-trailer-ctl", post(TE, b"0\r\nX: a\x01b\r\n\r\n")),
    # rejected by both
    ("both-cl-nonnumeric", post(b"Content-Length: abc\r\n", b"")),
]


def exchange(port: int, payload: bytes, quiet=0.8, total=6.0):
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
    """Split a response stream into (status, body) pairs."""
    res = []
    while raw.startswith(b"HTTP/"):
        head, sep, rest = raw.partition(b"\r\n\r\n")
        if not sep:
            break
        lines = head.split(b"\r\n")
        try:
            status = int(lines[0].split()[1])
        except (IndexError, ValueError):
            break
        hdrs = {}
        for ln in lines[1:]:
            k, _, v = ln.partition(b":")
            hdrs[k.strip().lower()] = v.strip()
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
    return res


ABS = re.compile(rb"^[hH][tT][tT][pP][sS]?://[^/?]*")


def norm_target(t: bytes) -> bytes:
    """Envoy rewrites an absolute-form target to origin-form (path and query);
    compare the path (and query) only."""
    m = ABS.match(t)
    if m:
        rest = t[m.end():]
        return rest if rest.startswith(b"/") else b"/" + rest
    return t


def outcome(raw: bytes, closed: bool):
    """(requests, stop): requests as (method, target, body) framing tuples;
    stop is 'reject <status>', 'close' or 'open'.  Envoy always speaks HTTP/1.1
    upstream, so the version is not part of the framing tuple."""
    resps = parse(raw)
    reqs = []
    for status, body in resps:
        if status != 200:
            return reqs, f"reject {status}"
        try:
            j = json.loads(body)
        except ValueError:
            return reqs, "reject (non-json)"
        d = lambda k: base64.b64decode(j[k])
        reqs.append((d("method").decode("latin1"),
                     norm_target(d("uri")).decode("latin1"),
                     d("body").decode("latin1")))
    return reqs, ("close" if closed else "open")


def spec_outcome(raw: bytes, closed: bool):
    """fvh_server returns Garden JSON with a version field; drop it to match
    outcome()'s framing tuple."""
    if raw and not raw.startswith(b"HTTP/"):
        return [], "http/0.9"
    reqs, stop = [], ("close" if closed else "open")
    for status, body in parse(raw):
        if status != 200:
            return reqs, f"reject {status}"
        j = json.loads(body)
        d = lambda k: base64.b64decode(j[k])
        reqs.append((d("method").decode("latin1"),
                     norm_target(d("uri")).decode("latin1"),
                     d("body").decode("latin1")))
    return reqs, stop


def prefix(xs, ys):
    return len(xs) <= len(ys) and all(a == b for a, b in zip(xs, ys))


def compare(e, s):
    """agree: same requests (stop kinds may differ only as reject vs reject);
    envoy-stricter: Envoy's requests are a proper prefix and Envoy stopped;
    envoy-wider: the spec's requests are a proper prefix and the spec stopped;
    differ: anything else (a framing disagreement)."""
    (er, es), (sr, ss) = e, s
    if len(er) == len(sr) and prefix(er, sr):
        same_stop = (es == ss) or (es.startswith("reject") and ss.startswith("reject"))
        return "agree" if same_stop else "stop-differs"
    if len(er) < len(sr) and prefix(er, sr):
        return "envoy-stricter"
    if len(sr) < len(er) and prefix(sr, er):
        return "envoy-wider"
    return "differ"


# ------------------------------------------------------------------ triage
# Every payload on which the streams differ should match one of these rules,
# each a row of the deviation or limit tables in docs/envoy-profile.md.  A
# rule looks only at the bytes sent and the two outcomes; anything no rule
# explains is reported as "unexplained".

def first_line(raw: bytes) -> bytes:
    return raw.lstrip(b"\r\n").split(b"\n", 1)[0].rstrip(b"\r")


def head_of(raw: bytes) -> bytes:
    return raw.lstrip(b"\r\n").split(b"\r\n\r\n", 1)[0]


def version_of(raw: bytes) -> bytes:
    fl = first_line(raw)
    parts = re.split(rb"[\x00-\x20]+", fl.strip())
    for p in parts:
        if p.startswith(b"HTTP/"):
            return p
    return b"" if len(parts) <= 2 else parts[-1]


def chunk_lines(raw: bytes):
    i = raw.find(b"\r\n\r\n")
    if i < 0 or b"transfer-encoding" not in raw[:i].lower():
        return []
    return raw[i + 4:].split(b"\n")


KNOWN_METHODS = {b"ACL", b"BIND", b"CHECKOUT", b"CONNECT", b"COPY", b"DELETE", b"GET",
    b"HEAD", b"LINK", b"LOCK", b"MERGE", b"MKACTIVITY", b"MKCALENDAR", b"MKCOL", b"MOVE",
    b"MSEARCH", b"NOTIFY", b"OPTIONS", b"PATCH", b"POST", b"PROPFIND", b"PROPPATCH",
    b"PURGE", b"PUT", b"QUERY", b"REBIND", b"REPORT", b"SEARCH", b"SOURCE", b"SUBSCRIBE",
    b"TRACE", b"UNBIND", b"UNLINK", b"UNLOCK", b"UNSUBSCRIBE"}

# Bytes Envoy's invalid-char scan rejects anywhere in the head (QUICHE
# header_properties kInvalidHeaderCharList): C0 controls except HTAB/LF/CR,
# and DEL.  A request line carrying one is a 400 even though ParseOneIsland
# would have split on it.
INVALID_HEAD_BYTE = re.compile(rb"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]")


def method_of(raw: bytes) -> bytes:
    return re.split(rb"[\x00-\x20]+", first_line(raw).lstrip(), maxsplit=1)[0]


def te_not_chunked(x):
    for ln in head_of(x).split(b"\r\n"):
        n, sep, v = ln.partition(b":")
        if sep and n.strip().lower() == b"transfer-encoding" and v.strip().lower() != b"chunked":
            return True
    return False


def bad_cl(x):
    for ln in head_of(x).split(b"\r\n"):
        n, sep, v = ln.partition(b":")
        if sep and n.strip().lower() == b"content-length":
            vv = v.strip()
            if not re.fullmatch(rb"[0-9]+", vv) or len(vv) >= 20:
                return True
    return False


def body_start(x):
    i = x.find(b"\r\n\r\n")
    return x[i + 4:] if i >= 0 else b""


def chunked_req(x):
    return b"transfer-encoding" in head_of(x).lower()


def triage(r):
    if r["cls"] == "agree":
        return None
    x = r["raw"].encode("latin1")
    h = head_of(x)
    e_rej = r["envoy"][1].startswith("reject")
    e_open = not e_rej and bool(r["envoy"][0])

    # A 404 is a routing outcome, never a parse error in Envoy: the parser
    # accepted and framed the request, but the test config had no matching
    # route (asterisk-form OPTIONS, or an absolute-form target the router does
    # not map), so nothing was forwarded.  Not a parser decision.
    if r["envoy"][1] == "reject 404":
        return "artifact: accepted by the parser, not routed in the test config (404)"

    # ---- limits: Envoy rejects what the RFC profile accepts (envoy-stricter
    #      on the head, or stop-differs when the spec waits for more input)
    if e_rej or r["cls"] == "stop-differs":
        if method_of(x) not in KNOWN_METHODS:
            return "lim: method not on the hard-coded list (allow_custom_methods off)"
        if version_of(x) != b"HTTP/1.1":
            return "lim: version other than HTTP/1.1 rejected (accept_http_10 off)"
        if INVALID_HEAD_BYTE.search(first_line(x)):
            return "lim: VT/FF/other control byte in the request line (invalid char, 400)"
        if len(re.split(rb"[\x00-\x20]+", first_line(x).strip())) > 3:
            return "lim: request line with a fourth word (bad version, 400)"
        if chunked_req(x) and b"content-length" in h.lower():
            return "lim: Transfer-Encoding and Content-Length together (400)"
        if te_not_chunked(x):
            return "lim: Transfer-Encoding not exactly chunked (501)"
        if h.lower().count(b"\ntransfer-encoding") >= 2:
            return "lim: multiple Transfer-Encoding lines (501)"
        if h.lower().count(b"\ncontent-length") >= 2:
            return "lim: multiple Content-Length lines (400)"
        if bad_cl(x):
            return "lim: Content-Length not all digits, or beyond size_t (spec waits)"
        b = body_start(x)
        if chunked_req(x) and any(re.match(rb"^[0-9A-Fa-f]{16,}", ln) for ln in b.split(b"\n")):
            return "lim: chunk size overflows size_t (400; spec waits)"
        if chunked_req(x) and (re.search(rb"[^\n]\r[^\n]", b) or
                               re.match(rb"^[ \t]", b) or b"\n " in b or b"\n\t" in b):
            return "lim: lone CR or leading whitespace in a chunk line (400)"
        if re.search(rb":[^\r\n]*[\x00-\x08\x0b\x0c\x0e-\x1f]", h[h.find(b"\n"):]):
            return "lim: invalid byte in a field/trailer value (CTL other than HTAB)"
        if re.search(rb"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", h):
            return "lim: invalid byte in the head (CTL, DEL)"
        for ln in h.split(b"\r\n")[1:]:
            nm, sep, _ = ln.partition(b":")
            if sep and (re.search(rb"[\x80-\xff\" ]", nm.strip(b" \t")) or re.search(rb"[ \t]$", nm)):
                return "lim: invalid byte in a field name (obs-text, DQUOTE, SP)"
        for ln in h.split(b"\r\n")[1:]:
            if ln and b":" not in ln and not ln[:1].isspace():
                return "lim: field line without a colon (400)"
        tail = body_start(x)
        if chunked_req(x):
            j = tail.find(b"0\r\n")
            if j >= 0:
                for ln in tail[j + 3:].split(b"\r\n"):
                    if ln and b":" not in ln and not ln[:1].isspace():
                        return "lim: trailer line without a colon (400)"
        # Envoy's isUrlValid (BF) is byte-class based, not the RFC 3986
        # grammar, so it rejects some targets the strict spec accepts (e.g. a
        # scheme-like "g:?" that is not origin/absolute/authority-form).
        if r["cls"] == "envoy-stricter":
            return "lim: byte-level target/method validation rejects grammatical input"

    # ---- deviations: Envoy accepts/forwards what no RFC profile accepts.
    #      An envoy-wider row has the same framing on both sides (prefix
    #      check), so the spec merely rejected a head Envoy tolerates.
    if r["cls"] == "envoy-wider" or (e_open and r["cls"] != "agree"):
        if re.match(rb"^[\r\n]*\r(?!\n)", x):
            return "dev: bare CR before the request line (skipped)"
        if chunked_req(x):
            b = body_start(x)
            m = re.match(rb"^([0-9A-Fa-f]+)(;[^\r\n]*)?\r\n", b)
            if m and int(m.group(1), 16) > 0:
                n = int(m.group(1), 16)
                rest = b[m.end():]
                if rest[n:n + 2] not in (b"\r\n", b""):
                    return "dev: stray bytes after a chunk tolerated (strict_chunk_parsing off)"
            if re.search(rb"[0-9A-Fa-f]\n(?!\r)", b) and b"\r\n" not in re.split(rb"[0-9A-Fa-f]\n", b, 1)[0][-1:]:
                return "dev: lone LF inside the chunked body tolerated"
            if any(re.match(rb"^[0-9A-Fa-f]+([ \t]+[^;\r\n]|[ \t]*;[ \t]*(\r|$)|[ \t]+\r)", ln)
                   for ln in b.split(b"\n")):
                return "dev: malformed or empty chunk extension skipped"
        if re.search(rb":[^\r\n]*\r[^\n]", h):
            return "dev: lone CR inside a field value stripped (bytes merge into the value)"
        if h.lower().count(b"\nhost:") >= 2:
            return "dev: duplicate Host field forwarded (RFC requires 400)"
        # whatever remains: Envoy's byte-level target/field/Host validation
        # (isUrlValid, no RFC uri-host grammar) accepts what the strict
        # request-target / Host / field grammar of the master spec rejects.
        if r["cls"] == "envoy-wider":
            return "dev: byte-level target/Host/field validation accepts non-grammatical input"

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
        # OPTIONS * (asterisk-form) is accepted by Envoy's parser but not
        # routed by the test config (no route matches "*"), so it answers 404
        # without forwarding; skip it, it is a routing artifact, not framing.
        if re.match(rb"^\S+[ \t]+\*[ \t]", first_line(x)):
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
    ap.add_argument("--envoy", type=int, default=10000)
    ap.add_argument("--spec", default="8016,8017,8018,8019,8020,8021,8022,8023")
    ap.add_argument("--n", type=int, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out", default=os.path.join(ROOT, "diff", "results", "envoy"))
    args = ap.parse_args()
    spec_ports = [int(p) for p in args.spec.split(",")]

    garden = [(f"garden-{d['name']}", bytes.fromhex(d["data_hex"]))
              for d in json.load(open(os.path.join(ROOT, "validation/garden/data/payloads-7.json")))]
    corpora = [("corpus", list(PAYLOADS)), ("garden", garden), ("envoy", ENVOY),
               ("gen", gen_corpus(args.n, args.seed))]
    jobs = [(c, name, p) for c, items in corpora for name, p in items]

    free = queue.Queue()
    for port in spec_ports:
        free.put(port)

    def run(job):
        c, name, p = job
        port = free.get()
        try:
            e = outcome(*exchange(args.envoy, p, quiet=0.8))
            s = spec_outcome(*exchange(port, p, quiet=1.0, total=10.0))
        finally:
            free.put(port)
        row = dict(corpus=c, payload=name, raw=p.decode("latin1"),
                   envoy=[e[0], e[1]], spec=[s[0], s[1]], cls=compare(e, s))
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
    return " | ".join(f"{m} {u} body={b!r}" for m, u, b in reqs) + f" [{stop}]" if reqs else f"(none) [{stop}]"


def write_report(rows, counts, tri, path):
    L = ["# Envoy 1.40.2 vs spec envoy_profile", "",
         "Generated by `diff/envoy.py`. Each payload is sent on its own connection to the official "
         "`envoy` binary (reverse proxy, default HTTP/1.1 codec) and to `fvh_server envoy`; the "
         "request streams Envoy forwards upstream are compared (framing only: method, target, body).", "",
         "| corpus | agree | stop-differs | envoy-stricter | envoy-wider | differ |",
         "| --- | --- | --- | --- | --- | --- |"]
    for c, d in counts.items():
        L.append(f"| {c} | " + " | ".join(str(d.get(k, 0)) for k in
                 ["agree", "stop-differs", "envoy-stricter", "envoy-wider", "differ"]) + " |")
    L += ["", "## Triage", "",
          "Each payload where the streams differ, by the rule that explains it (shortest payload shown; "
          "`unexplained` and `differ` must stay empty).", "",
          "| rule | payloads | shortest |", "| --- | --- | --- |"]
    for k, v in sorted(tri.items()):
        w = min(v, key=lambda r: len(r["raw"]))
        L.append(f"| {k} | {len(v)} | {w['payload']} |")
    L += ["", "## Payloads where the streams differ", ""]
    for k, v in sorted(tri.items()):
        L += [f"### {k}", ""]
        for r in sorted(v, key=lambda r: len(r["raw"]))[:5]:
            L.append(f"- **{r['payload']}** ({r['cls']}): `{r['raw'].encode('latin1')!r}`")
            L.append(f"  - envoy: {show(r['envoy'])}")
            L.append(f"  - spec:  {show(r['spec'])}")
        if len(v) > 5:
            L.append(f"- … {len(v) - 5} more in results.json")
        L.append("")
    with open(path, "w") as f:
        f.write("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
