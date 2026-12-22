#!/usr/bin/env python3
"""IV22, IV26: nginx's table of request header handlers, in three places.

implementations/nginx/pc-source/headers-in-table.tsv lists the rows of
ngx_http_headers_in[] (nginx 1.31.10, src/http/ngx_http_request.c): name,
field of ngx_http_headers_in_t, handler, preprocessor guard, line.

Always: the file is well formed, no name repeats, no two rows share a field
(the literal offset 0 aside), and the rows are, in order, those of
SpecHeadersIn.headers_in_table (model/SpecHeadersIn.v), which the theorems of
bridge/IVNgxHand.v are about.
With NGINX_SRC set, also against the tree: the sha256 of the source files the
file names, the rows of the array both ways, and that the array, the hash
built from it (cmcf->headers_in_hash) and the fields behind duplicate
detection are used only where the header of the .tsv says.  The last check
sees direct uses by name, not writes through another pointer.
usage: scripts/check-headers-in-table.py"""
import hashlib, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
NGX = os.path.join(ROOT, "implementations/nginx")
TSV = os.path.join(NGX, "pc-source/headers-in-table.tsv")
COQ = os.path.join(NGX, "model/SpecHeadersIn.v")
COLS = ["name", "field", "handler", "guard", "line"]
HANDLERS = {
    "ngx_http_process_host": "PHost",
    "ngx_http_process_connection": "PConnection",
    "ngx_http_process_proxy_connection": "PProxyConnection",
    "ngx_http_process_unique_header_line": "PUnique",
    "ngx_http_process_user_agent": "PUserAgent",
    "ngx_http_process_header_line": "PLine",
}
GUARDS = {
    "-": "Always",
    "(NGX_HTTP_GZIP || NGX_HTTP_HEADERS)": "GzipOrHeaders",
    "(NGX_HTTP_X_FORWARDED_FOR)": "XForwardedFor",
    "(NGX_HTTP_REALIP)": "Realip",
    "(NGX_HTTP_HEADERS)": "Headers",
    "(NGX_HTTP_DAV)": "Dav",
}
REQ_C = "src/http/ngx_http_request.c"
ROW = re.compile(r'\{\s*ngx_string\("([^"]+)"\),\s*(?:offsetof\(ngx_http_headers_in_t,\s*(\w+)\)|(0)),\s*(\w+)\s*\}')


def array(src):
    """The rows of the array, read from the C text; the whole text between
    the braces must be rows, #if/#endif lines and the null row."""
    lines = open(os.path.join(src, REQ_C)).read().split("\n")
    start = next(i for i, l in enumerate(lines) if l.startswith("ngx_http_header_t  ngx_http_headers_in[] = {"))
    end = next(i for i in range(start, len(lines)) if lines[i] == "};")
    out, guard, buf, at = [], "-", "", 0
    for i in range(start + 1, end):
        l = lines[i].strip()
        if l.startswith("#if "):
            if guard != "-":
                raise SystemExit(f"{REQ_C}:{i+1}: nested #if")
            guard = l[4:].strip()
        elif l == "#endif":
            guard = "-"
        elif l.startswith("#"):
            raise SystemExit(f"{REQ_C}:{i+1}: unexpected directive {l}")
        elif l:
            if not buf:
                at = i + 1
            buf += " " + l
            if re.search(r"\},?$", l):
                m = ROW.search(buf)
                if m:
                    out.append((m[1], m[2] or m[3], m[4], guard, str(at)))
                elif "ngx_null_string" not in buf or i != end - 1:
                    raise SystemExit(f"{REQ_C}:{at}: not a row: {buf.strip()}")
                buf = ""
    return out


def uses(src, pat):
    """Files of src/ with a match, and how many lines, HTTP/2, HTTP/3 and the
    embedded perl module (other entry points) aside."""
    out = {}
    for dp, _, fs in os.walk(os.path.join(src, "src")):
        for f in fs:
            p = os.path.relpath(os.path.join(dp, f), src)
            if p.startswith(("src/http/v2/", "src/http/v3/", "src/http/modules/perl/")) or not f.endswith((".c", ".h", ".xs")):
                continue
            n = sum(bool(re.search(pat, l)) for l in open(os.path.join(src, p), encoding="utf-8", errors="replace"))
            if n:
                out[p] = n
    return " ".join(f"{p}:{n}" for p, n in sorted(out.items()))


def main():
    err = []
    text = open(TSV).read().split("\n")
    sums = dict(reversed(m.groups()) for m in (re.match(r"# sha256 (\w{64}) (\S+)$", l) for l in text) if m)
    used = [re.match(r"# uses (\S+) = (.*)$", l).groups() for l in text if l.startswith("# uses ")]
    rows = [tuple(l.split("\t")) for l in text if l.strip() and not l.startswith("#")]
    if list(rows[0]) != COLS:
        sys.exit(f"{TSV}: header must be {COLS}")
    rows = rows[1:]
    for r in rows:
        if len(r) != len(COLS) or r[2] not in HANDLERS or r[3] not in GUARDS:
            sys.exit(f"{TSV}: malformed row {r}")
    names = [r[0].lower() for r in rows]
    fields = [r[1] for r in rows if r[1] != "0"]
    err += [f"name {n} repeats" for n in sorted(set(names)) if names.count(n) > 1]
    err += [f"two rows share the field {f}" for f in sorted(set(fields)) if fields.count(f) > 1]
    coq = re.findall(r'^  Row "([^"]*)" "([^"]*)" (\w+) (\w+)(?:;| \]\.)$', open(COQ).read(), re.M)
    want = [(r[0], r[1], HANDLERS[r[2]], GUARDS[r[3]]) for r in rows]
    if coq != want:
        err += [f"SpecHeadersIn.headers_in_table and the .tsv differ: {a} / {b}" for a, b in zip(coq, want) if a != b]
        err.append(f"SpecHeadersIn.headers_in_table has {len(coq)} rows, the .tsv {len(want)}")
    if REQ_C not in sums or not used:
        err.append("the .tsv must pin " + REQ_C + " and the uses")
    src = os.environ.get("NGINX_SRC")
    if src:
        for f, h in sums.items():
            if hashlib.sha256(open(os.path.join(src, f), "rb").read()).hexdigest() != h:
                err.append(f"{f}: not the sha256 the .tsv names")
        got = array(src)
        err += [f"in the source, not in the .tsv: {r}" for r in got if r not in rows]
        err += [f"in the .tsv, not in the source: {r}" for r in rows if r not in got]
        if not err and got != rows:
            err.append("the rows are not in the source's order")
        for pat, w in used:
            g = uses(src, pat)
            if g != w:
                err.append(f"uses of {pat}: {g}; the .tsv says {w}")
    for e in err:
        print("headers-in-table: " + e, file=sys.stderr)
    if err:
        return 1
    print(f"headers-in-table: {len(rows)} rows, equal to SpecHeadersIn.headers_in_table"
          + (" and to the source tree" if src else " (no NGINX_SRC: source not compared)"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
