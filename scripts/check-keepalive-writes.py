#!/usr/bin/env python3
"""IV11, IV12: the assignments behind nginx's keep-alive decision.

implementations/nginx/pc-source/keepalive-writes.tsv lists every assignment
in nginx 1.31.10's src/http to the request fields the decision reads or
writes: r->keepalive, r->headers_in.connection_type, r->method,
r->http_version, r->internal (receivers r and sr).

Without a source tree the table is checked against itself: sorted, no
duplicate, known classes, and the property docs/iv-v2.md uses:
only ngx_http_handler (class decide) assigns r->keepalive a value that is
not the literal 0; every other assignment to it is class clear.
With NGINX_SRC set the table is also compared with the tree, both ways
(file, line, function, text).  The comparison sees direct assignments only,
not writes through another pointer to the request or a whole-struct copy.
usage: scripts/check-keepalive-writes.py"""
import os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
TSV = os.path.join(ROOT, "implementations/nginx/pc-source/keepalive-writes.tsv")
COLS = ["file", "line", "function", "field", "value", "class", "note"]
CLASSES = {
    "init": "before the first parser call of the request",
    "parse": "the request-line parser",
    "header": "a header handler",
    "decide": "the keep-alive decision of ngx_http_handler",
    "clear": "r->keepalive = 0: an early close",
    "later": "after ngx_http_handler has decided (redirects, error pages, upstream), or another request object (sr)",
    "other-entry": "HTTP/2, HTTP/3: not the HTTP/1 connection modelled",
}
PAT = re.compile(r"\b(?:s?r)->(keepalive|headers_in\.connection_type|method|http_version|internal)\s*(?:[|&]?=)(?!=)\s*(.*?);")
FN = re.compile(r"^(\w+)\(")


def scan(src):
    out = []
    for dp, dns, fs in os.walk(os.path.join(src, "src", "http")):
        for f in sorted(fs):
            if not f.endswith(".c"):
                continue
            p = os.path.join(dp, f)
            fn = "-"
            for i, l in enumerate(open(p, encoding="utf-8", errors="replace"), 1):
                m = FN.match(l)
                if m:
                    fn = m[1]
                m = PAT.search(l)
                if m:
                    out.append((os.path.relpath(p, src), str(i), fn, m[1], m[2].strip()))
    return sorted(out, key=lambda r: (r[0], int(r[1])))


def main():
    err = []
    rows = [l.rstrip("\n").split("\t") for l in open(TSV) if l.strip() and not l.startswith("#")]
    if rows[0] != COLS:
        sys.exit(f"{TSV}: header must be {COLS}")
    rows = rows[1:]
    keys = [(r[0], int(r[1])) for r in rows]
    if keys != sorted(set(keys)):
        err.append("rows are not sorted by file and line, or repeat")
    for r in rows:
        at = f"{r[0]}:{r[1]}"
        if len(r) != len(COLS) or r[5] not in CLASSES:
            err.append(f"{at}: malformed row or unknown class")
            continue
        dec = r[0] == "src/http/ngx_http_core_module.c" and r[2] == "ngx_http_handler"
        if (r[5] == "decide") != dec:
            err.append(f"{at}: class decide is for ngx_http_handler's assignments, and only them")
        if r[3] == "keepalive" and not dec and (r[4] != "0" or r[5] != "clear"):
            err.append(f"{at}: an assignment to r->keepalive outside ngx_http_handler must be a clear")
        if r[5] == "clear" and (r[3], r[4]) != ("keepalive", "0"):
            err.append(f"{at}: class clear is for r->keepalive = 0")
    src = os.environ.get("NGINX_SRC")
    if src:
        got, want = {tuple(r[:5]) for r in rows}, set(scan(src))
        err += [f"{r[0]}:{r[1]}: in the source, not in the table: {r[3]} = {r[4]} ({r[2]})" for r in sorted(want - got)]
        err += [f"{r[0]}:{r[1]}: in the table, not in the source" for r in sorted(got - want)]
    for e in err:
        print("keepalive-writes: " + e, file=sys.stderr)
    if err:
        return 1
    n = sum(r[5] == "clear" for r in rows)
    print(f"keepalive-writes: {len(rows)} assignments, {n} early closes" + (", equal to the source tree" if src else " (no NGINX_SRC: table only)"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
