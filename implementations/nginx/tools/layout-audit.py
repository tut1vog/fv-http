#!/usr/bin/env python3
"""UL01/UL04: the struct shims of every nginx proof unit, against each other
and against nginx 1.31.10's own declarations.

For each struct some unit's shim declares, lists per unit the fields it
declares, and checks them against the real declaration in the nginx source
tree ($NGINX_SRC, tools/nginx-src.sh): every shim field must be a field of the
real struct, and the shim's fields must appear in the real order (the shim is
a subsequence of nginx's struct).  It also reports, per struct, whether all
units agree (one definition) and which pairs of units disagree.

This reads C declarations with regular expressions (comments, #if blocks and
bit-field widths dropped); it is an audit table, not a layout proof: offsets,
sizes and alignment of a shim are CompCert's (UL03), and a shim leaves out
fields, so its offsets are not nginx's.
Columns defined_in (the unit's own C, or a shared header in clight/_shared)
and final_shim (the unit's fields against the final shared shim
clight/_shared/ngx_http_shim.h: the same, an in-order subset, or not a subset)
track the migration to one layout (UL10).
usage: NGINX_SRC=... tools/layout-audit.py [--tsv OUT] [--check]"""
import glob, os, re, sys

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
MACROS = {"NGX_HTTP_LC_HEADER_LEN": "32"}


def read_c(path):
    """The file's text with each `#include "x.h"` replaced by x.h, looked up
    next to the file and in clight/_shared (the shared shims, UL02)."""
    s = open(path).read()
    def sub(m):
        for d in (os.path.dirname(path), os.path.join(ROOT, "clight", "_shared")):
            p = os.path.join(d, m.group(1))
            if os.path.exists(p):
                return read_c(p)
        return m.group(0)
    return re.sub(r'^\s*#\s*include\s+"([^"]+)"', sub, s, flags=re.M)
REAL_FILES = ["src/http/ngx_http_request.h", "src/core/ngx_buf.h", "src/core/ngx_connection.h",
              "src/event/ngx_event.h", "src/core/ngx_string.h", "src/core/ngx_log.h",
              "src/http/ngx_http_core_module.h", "src/core/ngx_list.h", "src/core/ngx_hash.h",
              "src/http/ngx_http_upstream.h", "src/core/ngx_module.h", "src/core/ngx_palloc.h",
              "src/http/ngx_http_parse.c", "src/http/ngx_http.h", "src/core/ngx_array.h",
              "src/http/ngx_http_variables.h", "src/http/ngx_http_request_body.c"]


def clean(s):
    s = re.sub(r"/\*.*?\*/", "", s, flags=re.S)
    s = re.sub(r"//[^\n]*", "", s)
    s = re.sub(r"^\s*#.*$", "", s, flags=re.M)
    for k, v in MACROS.items():
        s = s.replace(k, v)
    return s


def fields_of(body):
    out = []
    depth = 0
    buf = ""
    for ch in body:
        if ch == "{": depth += 1
        if ch == "}": depth -= 1
        if ch == ";" and depth == 0:
            decl = " ".join(buf.split()); buf = ""
            decl = re.sub(r"\{.*\}", "", decl)
            decl = re.sub(r":\s*\d+$", "", decl)
            for part in decl.split(","):
                m = re.search(r"\(\s*\*\s*(\w+)\s*\)", part) or re.search(r"(\w+)\s*(\[[^\]]*\])?\s*$", part)
                if m: out.append(m.group(1))
        else:
            buf += ch
    return out


def structs(text):
    s = clean(text)
    out = {}
    for m in re.finditer(r"(typedef\s+)?struct\s*(\w*)\s*\{", s):
        i = m.end(); depth = 1
        while depth and i < len(s):
            depth += {"{": 1, "}": -1}.get(s[i], 0); i += 1
        body = s[m.end(): i - 1]
        tail = re.match(r"\s*(\w*)\s*;", s[i:])
        name = m.group(2) or (tail.group(1) if tail and m.group(1) else "")
        if not name:
            continue
        if name.endswith("_t"):
            name = name[:-2] + "_s"
        out.setdefault(name, fields_of(body))
        if m.group(1) and tail and tail.group(1):
            out.setdefault(tail.group(1)[:-2] + "_s", out[name])
    return out


INCLUDED = {}
TARGET = structs(read_c(os.path.join(ROOT, "clight", "_shared", "ngx_http_shim.h")))


def unit_shims():
    res = {}
    for d in sorted(glob.glob(os.path.join(ROOT, "clight", "*"))):
        u = os.path.basename(d)
        if u == "_shared":
            continue
        st, inc = {}, set()
        for f in sorted(glob.glob(os.path.join(d, "*.c")) + glob.glob(os.path.join(d, "extract.sh"))):
            own = structs(open(f).read())
            for k, v in structs(read_c(f)).items():
                st[k] = v
                if k not in own:
                    inc.add(k)
        res[u] = st
        INCLUDED[u] = inc
    return res


def is_subseq(a, b):
    it = iter(b)
    return all(x in it for x in a)


src = os.environ.get("NGINX_SRC")
real = {}
if src:
    for f in REAL_FILES:
        p = os.path.join(src, f)
        if os.path.exists(p):
            for k, v in structs(open(p).read()).items():
                real.setdefault(k, v)
shims = unit_shims()
names = sorted({n for st in shims.values() for n in st})
rows, bad = [], 0
for n in names:
    users = {u: st[n] for u, st in shims.items() if n in st}
    defs = {tuple(v) for v in users.values()}
    agree = "one" if len(defs) == 1 else f"{len(defs)} definitions"
    r = real.get(n)
    for u, fl in users.items():
        if r is None:
            rel = "no nginx struct" if src else "unchecked"
        else:
            missing = [x for x in fl if x not in r]
            rel = ("not in nginx: " + ",".join(missing)) if missing else ("nginx order" if is_subseq(fl, r) else "order differs from nginx")
        if "--check" in sys.argv and r is not None and rel != "nginx order":
            bad += 1
        tg = TARGET.get(n)
        src_ = "shared" if n in INCLUDED.get(u, ()) else "own"
        tgt = "no target" if tg is None else ("target" if fl == tg else ("subset" if is_subseq(fl, tg) else "not a subset"))
        rows.append((n, u, len(fl), agree, rel, src_, tgt, ",".join(fl)))
for n in names:
    print(f"{n}:")
    for row in rows:
        if row[0] == n:
            print(f"  {row[1]}: {row[2]} fields, {row[3]}, {row[4]}, {row[5]}, {row[6]}")
if "--tsv" in sys.argv:
    out = sys.argv[sys.argv.index("--tsv") + 1]
    with open(out, "w") as f:
        f.write("struct\tunit\tfields\tunits_agree\tnginx\tdefined_in\tfinal_shim\tfield_list\n")
        for row in rows:
            f.write("\t".join(map(str, row)) + "\n")
sys.exit(1 if bad else 0)
