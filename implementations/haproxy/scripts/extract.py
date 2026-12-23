#!/usr/bin/env python3
"""Extract, byte for byte, the HAProxy v3.5.0 definitions verified here.

Usage: extract.py HAPROXY_SRC_DIR > c/hap_chunk.c
       extract.py HAPROXY_SRC_DIR clen > c/hap_clen.c

Each definition is copied verbatim from the upstream file, from its first
line up to the first following line that is exactly "}" or "};".  The
upstream files are pinned by sha256; the script fails if any differs.
"""
import hashlib, sys, os

PIN = {
    "include/haproxy/h1.h":     None,
    "include/haproxy/buf.h":    None,
    "include/haproxy/intops.h": None,
    "src/http.c":               None,
    "src/h1_htx.c":             None,
}
PINS_FILE = os.path.join(os.path.dirname(__file__), "upstream.sha256")

# (file, first line of the definition)
DEFS = [
    ("src/http.c", "const unsigned char http_char_classes[256] = {"),
    ("include/haproxy/intops.h", "static inline int hex2i(int c)"),
    ("include/haproxy/buf.h", "static inline char *b_orig(const struct buffer *b)"),
    ("include/haproxy/buf.h", "static inline char *b_wrap(const struct buffer *b)"),
    ("include/haproxy/buf.h", "static inline size_t b_data(const struct buffer *b)"),
    ("include/haproxy/buf.h", "static inline size_t __b_peek_ofs(const struct buffer *b, size_t ofs)"),
    ("include/haproxy/buf.h", "static inline char *__b_peek(const struct buffer *b, size_t ofs)"),
    ("include/haproxy/buf.h", "static inline size_t b_peek_ofs(const struct buffer *b, size_t ofs)"),
    ("include/haproxy/buf.h", "static inline char *b_peek(const struct buffer *b, size_t ofs)"),
    ("include/haproxy/h1.h", "static inline int h1_skip_chunk_crlf(const struct buffer *buf, int start, int stop)"),
    ("include/haproxy/h1.h", "static forceinline ssize_t h1_parse_chunk_ext(const char *end, ssize_t ridx)"),
    ("include/haproxy/h1.h", "static inline int h1_parse_chunk_size(struct buffer *buf, int start, int stop, uint64_t *res)"),
    ("src/h1_htx.c", "static size_t h1_parse_chunk(struct h1m *h1m, struct htx **dsthtx,"),
    ("src/h1_htx.c", "static size_t h1_parse_msg_chunks(struct h1m *h1m, struct htx **dsthtx,"),
    ("src/h1_htx.c", "size_t h1_parse_msg_data(struct h1m *h1m, struct htx **dsthtx,"),
]

# Mode "clen": the Content-Length parser and the table it reads.
DEFS_CLEN = [
    ("src/http.c", "const unsigned char http_char_classes[256] = {"),
    ("src/http.c", "int http_parse_cont_len_header(struct ist *value, unsigned long long *body_len,"),
]

def main(src, mode="chunk"):
    global DEFS
    here = os.path.dirname(__file__)
    if mode == "clen":
        DEFS = DEFS_CLEN
        PRELUDE = open(os.path.join(here, "prelude_clen.h")).read()
    else:
        PRELUDE = open(os.path.join(here, "prelude.h")).read()
    pins = dict(l.split()[::-1] for l in open(PINS_FILE) if l.strip())
    for f, h in pins.items():
        d = hashlib.sha256(open(os.path.join(src, f), "rb").read()).hexdigest()
        if d != h:
            sys.exit(f"sha256 mismatch for {f}: {d}")
    out = [PRELUDE]
    for f, first in DEFS:
        lines = open(os.path.join(src, f)).read().split("\n")
        idx = [i for i, l in enumerate(lines) if l == first]
        if len(idx) != 1:
            sys.exit(f"{f}: {first!r} found {len(idx)} times")
        i = idx[0]
        j = i
        while lines[j] not in ("}", "};"):
            j += 1
        out.append(f"/* {f}:{i+1}-{j+1}, verbatim */")
        out.append("\n".join(lines[i:j+1]))
        out.append("")
    if mode != "clen":
        out.append(open(os.path.join(here, "epilogue.h")).read())
    sys.stdout.write("\n".join(out))

if __name__ == "__main__":
    main(*sys.argv[1:3])
