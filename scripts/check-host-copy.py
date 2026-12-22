#!/usr/bin/env python3
"""IV45, IV55, IV56: the C copies of three header handlers against nginx 1.31.10.

The copies (implementations/nginx/clight/, UNITS below) are written by hand,
with the changes that each file's header lists: the calls of the variadic
ngx_log_error, struct copies, an empty `default:`, `static`.  This script
undoes exactly these and compares the result, token by token, with the
function in nginx: without a source tree by the sha256 of the function's
tokens (below), with NGINX_SRC set with the function itself, whose hash is
checked too.  Comments and `#if 0` blocks are dropped on both sides.
The structs of the shims are not compared (docs/iv-v5.md, docs/iv-v6.md).
usage: scripts/check-host-copy.py"""
import hashlib, os, re, sys

ROOT = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
CLIGHT = os.path.join(ROOT, "implementations/nginx/clight")
SRC = "src/http/ngx_http_request.c"
STATIC = lambda f: (f"ngx_int_t\n{f}(", f"static ngx_int_t\n{f}(", 1)
UA, PX = "ngx_http_process_user_agent", "ngx_http_process_proxy_connection"
HANDLERS = ["ngx_http_process_connection-proof/ngx_http_header_handlers.c",
            "ngx_http_process_unique_header_line-proof/ngx_http_header_handlers.c"]
# function: (copies, sha256 of the tokens in nginx, [(text of the copy, text of nginx, how often)])
UNITS = {
    "ngx_http_process_host": (
        ["ngx_http_process_host-proof/ngx_http_process_host.c"],
        "8516a7e17ca74c95a1e254843a658ebdf4ae240f622182d7cb0f03e40d57ad92",
        [STATIC("ngx_http_process_host"),
         ("ngx_log_error_vvvv(", "ngx_log_error(", 1),
         ("ngx_log_error0(", "ngx_log_error(", 1),
         ("host.len = h->value.len;\n    host.data = h->value.data;", "host = h->value;", 1),
         ("r->headers_in.server.len = host.len;\n    r->headers_in.server.data = host.data;", "r->headers_in.server = host;", 1)]),
    UA: (HANDLERS, "f0594883162d602328aa25308b247a38586c915eea3716fb73d3ac020740ab8f", [STATIC(UA), ("            default:            \n                break;\n", "", 1)]),
    PX: (HANDLERS, "664d14e93aa2084c3e9e17efb6363c82963c679a2a85efb088bf302258ade93c", [STATIC(PX), ("ngx_log_error0(", "ngx_log_error(", 1)]),
}


def function(text, name, static):
    """The definition of the function, to the closing brace in column 0."""
    m = re.findall((r"static " if static else r"") + r"ngx_int_t\n" + name + r"\([^;{]*\)\n\{\n.*?\n\}\n", text, re.S)
    if len(m) != 1:
        sys.exit(f"check-host-copy: {len(m)} definitions of {name}")
    c = re.sub(r"^#if 0\n.*?^#endif\n", "", m[0], flags=re.S | re.M)
    return re.sub(r"/\*.*?\*/", "", c, flags=re.S)


def tokens(c):
    if "/*" in c or "//" in c or "#" in c:
        sys.exit("check-host-copy: a comment or a directive inside the function")
    return re.findall(r'"(?:\\.|[^"\\])*"|\w+|->|==|\S', c)


def undo(c, changes):
    for a, b, n in changes:
        if c.count(a) != n:
            sys.exit(f"check-host-copy: {a!r} occurs {c.count(a)} times in the copy, expected {n}")
        c = c.replace(a, b)
    return c


def digest(t):
    return hashlib.sha256("\n".join(t).encode()).hexdigest()


def main():
    src = os.environ.get("NGINX_SRC")
    for name, (copies, sha, changes) in UNITS.items():
        for f in copies:
            got = tokens(undo(function(open(os.path.join(CLIGHT, f), encoding="utf-8").read(), name, False), changes))
            if digest(got) != sha:
                sys.exit(f"check-host-copy: {f}: the copy differs from nginx 1.31.10's {name} ({digest(got)})")
        if src:
            want = tokens(function(open(os.path.join(src, SRC), encoding="utf-8").read(), name, True))
            if want != got:
                i = next((i for i, (a, b) in enumerate(zip(got, want)) if a != b), min(len(got), len(want)))
                sys.exit(f"check-host-copy: {name}, token {i}: copy {got[i:i+5]}, nginx {want[i:i+5]}")
        print(f"check-host-copy: {len(got)} tokens equal to nginx 1.31.10's {name}" + ("" if src else " (by hash; no NGINX_SRC)"))


if __name__ == "__main__":
    main()
