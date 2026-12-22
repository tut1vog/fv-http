#!/usr/bin/env python3
"""IV45: the C copy of ngx_http_process_host against nginx 1.31.10.

implementations/nginx/clight/ngx_http_process_host-proof/ngx_http_process_host.c
is written by hand, with three changes that its header lists: the calls of the
variadic ngx_log_error, two struct copies, `static`.  This script undoes
exactly these and compares the result, token by token, with the function in
nginx: without a source tree by the sha256 of the function's tokens (below),
with NGINX_SRC set with the function itself, whose hash is checked too.
The structs of the shim are not compared (docs/iv-v5.md).
usage: scripts/check-host-copy.py"""
import hashlib, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
COPY = os.path.join(ROOT, "implementations/nginx/clight/ngx_http_process_host-proof/ngx_http_process_host.c")
SRC = "src/http/ngx_http_request.c"
SHA = "8516a7e17ca74c95a1e254843a658ebdf4ae240f622182d7cb0f03e40d57ad92"
UNDO = [   # (text of the copy, text of nginx, how often)
    ("ngx_int_t\nngx_http_process_host(", "static ngx_int_t\nngx_http_process_host(", 1),
    ("ngx_log_error_vvvv(", "ngx_log_error(", 1),
    ("ngx_log_error0(", "ngx_log_error(", 1),
    ("host.len = h->value.len;\n    host.data = h->value.data;", "host = h->value;", 1),
    ("r->headers_in.server.len = host.len;\n    r->headers_in.server.data = host.data;", "r->headers_in.server = host;", 1),
]


def function(text, static):
    """The definition of the function, to the closing brace in column 0."""
    m = re.findall((r"static " if static else r"") + r"ngx_int_t\nngx_http_process_host\([^;{]*\)\n\{\n.*?\n\}\n", text, re.S)
    if len(m) != 1:
        sys.exit(f"check-host-copy: {len(m)} definitions of ngx_http_process_host")
    return m[0]


def tokens(c):
    if "/*" in c or "//" in c:
        sys.exit("check-host-copy: a comment inside the function")
    return re.findall(r'"(?:\\.|[^"\\])*"|\w+|->|==|\S', c)


def undo(c):
    for a, b, n in UNDO:
        if c.count(a) != n:
            sys.exit(f"check-host-copy: {a!r} occurs {c.count(a)} times in the copy, expected {n}")
        c = c.replace(a, b)
    return c


def digest(t):
    return hashlib.sha256("\n".join(t).encode()).hexdigest()


def main():
    got = tokens(undo(function(open(COPY, encoding="utf-8").read(), False)))
    if digest(got) != SHA:
        sys.exit(f"check-host-copy: the copy differs from nginx 1.31.10's function ({digest(got)})")
    src = os.environ.get("NGINX_SRC")
    if src:
        want = tokens(function(open(os.path.join(src, SRC), encoding="utf-8").read(), True))
        if want != got:
            i = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))
            sys.exit(f"check-host-copy: token {i}: copy {got[i:i+5]}, nginx {want[i:i+5]}")
    print(f"check-host-copy: {len(got)} tokens equal to nginx 1.31.10's ngx_http_process_host" + ("" if src else " (by hash; no NGINX_SRC)"))


if __name__ == "__main__":
    main()
