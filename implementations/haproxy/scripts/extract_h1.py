#!/usr/bin/env python3
"""Extract, byte for byte, the HAProxy v3.5.0 code of h1_headers_to_hdr_list
and of every function it calls, for the Clight-level proof (theories/H1/).

Usage: extract_h1.py HAPROXY_SRC_DIR > c/hap_h1.c

Each item is copied verbatim from the upstream file: a definition from its
first line up to the first following line that is exactly "}" or "};"
(kind "def"), or a macro from its first line up to the first line that does
not end with a backslash (kind "macro").  The upstream files are pinned by
sha256 (upstream_h1.sha256); the script fails if any differs.  Only
scripts/prelude_h1.h is hand-written.
"""
import hashlib, sys, os

PINS_FILE = os.path.join(os.path.dirname(__file__), "upstream_h1.sha256")

# (file, first line, kind)
ITEMS = [
    # types and constants
    ("include/import/ist.h", "struct ist {", "def"),
    ("include/haproxy/h1.h", "enum h1m_state {", "def"),
    ("include/haproxy/h1.h", "#define H1_MF_NONE              0x00000000", "lines:21"),
    ("include/haproxy/h1.h", "#define H1_MF_RESTART_MASK    (H1_MF_RESP|H1_MF_TOLOWER|H1_MF_NO_PHDR|H1_MF_HDRS_ONLY| \\", "macro"),
    ("include/haproxy/h1.h", "struct h1m {", "def"),
    ("include/haproxy/http-t.h", "#define HTTP_FLG_CTL  0x01", "lines:8"),
    ("include/haproxy/http-t.h", "#define HTTP_IS_CTL(x)       (http_char_classes[(uint8_t)(x)] & HTTP_FLG_CTL)", "lines:8"),
    ("include/haproxy/http-t.h", "enum http_meth_t {", "def"),
    ("include/haproxy/h1.h", "union h1_sl {                          /* useful start line pointers, relative to ->sol */", "def"),
    ("include/haproxy/http-hdr-t.h", "struct http_hdr {", "def"),
    ("include/haproxy/http-t.h", "enum http_uri_parser_state {", "def"),
    ("include/haproxy/http-t.h", "enum http_uri_parser_format {", "def"),
    ("include/haproxy/http-t.h", "struct http_uri_parser {", "def"),
    ("include/haproxy/http-t.h", "#define HTTP_HRD_NONE                       0x00000000", "lines:21"),
    ("include/haproxy/http-t.h", "#define HTTP_HRD_UNTRUSTED_DEFAULT             (HTTP_HRD_REJ_LCASE_METHOD    | \\", "macro"),
    ("include/haproxy/http-t.h", "struct http_hdng_chk {", "def"),
    ("include/haproxy/http-t.h", "enum http_violation_idx {", "def"),
    ("include/import/ist.h", "#define IST(str) { .ptr = str \"\", .len = (sizeof str \"\") - 1 }", "macro"),
    ("include/import/ist.h", "#define _IST_LC {                                       \\", "macro"),
    ("include/import/ist.h", "const unsigned char ist_lc[256] __attribute__((weak)) = _IST_LC;", "line"),
    # tables and globals
    ("src/http.c", "const unsigned char http_char_classes[256] = {", "def"),
    ("src/http.c", "const struct ist http_known_methods[HTTP_METH_OTHER] = {", "def"),
    ("src/h1.c", "int h1_do_not_close_on_insecure_t_e = 0;", "line"),
    ("PRELUDE", "prelude_h1_mid.h", "prelude"),
    # ist.h
    ("include/import/ist.h", "static inline struct ist ist2(const void *ptr, size_t len)", "def"),
    ("include/import/ist.h", "static inline int isttest(const struct ist ist)", "def"),
    ("include/import/ist.h", "static inline char *istptr(const struct ist ist)", "def"),
    ("include/import/ist.h", "static inline size_t istlen(const struct ist ist)", "def"),
    ("include/import/ist.h", "static inline char *istend(const struct ist ist)", "def"),
    ("include/import/ist.h", "static inline struct ist istnext(const struct ist ist)", "def"),
    ("include/import/ist.h", "static inline struct ist isttrim(const struct ist ist, size_t size)", "def"),
    ("include/import/ist.h", "static inline int isteq(const struct ist ist1, const struct ist ist2)", "def"),
    ("include/import/ist.h", "static inline int isteqi(const struct ist ist1, const struct ist ist2)", "def"),
    ("include/import/ist.h", "static inline ssize_t istcat(struct ist *dst, const struct ist src, size_t count)", "def"),
    ("include/import/ist.h", "static inline struct ist istfind(const struct ist ist, char chr)", "def"),
    # http-hdr.h, http.h
    ("include/haproxy/http-hdr.h", "static inline void http_set_hdr(struct http_hdr *hdr, const struct ist n, const struct ist v)", "def"),
    ("include/haproxy/http-hdr.h", "static inline int http_del_hdr(struct http_hdr *hdr, const struct ist n)", "def"),
    ("include/haproxy/http.h", "static inline struct http_uri_parser http_uri_parser_init(const struct ist uri)", "def"),
    ("include/haproxy/http.h", "static inline int http_authority_has_forbidden_char(const struct ist ist)", "def"),
    # http.c
    ("src/http.c", "enum http_meth_t find_http_meth(const char *str, const int len)", "def"),
    ("src/http.c", "struct ist http_get_host_port(const struct ist host)", "def"),
    ("src/http.c", "int http_is_default_port(const struct ist schm, const struct ist port)", "def"),
    ("src/http.c", "struct ist http_parse_scheme(struct http_uri_parser *parser)", "def"),
    ("src/http.c", "struct ist http_parse_authority(struct http_uri_parser *parser, int no_userinfo)", "def"),
    ("src/http.c", "int http_parse_cont_len_header(struct ist *value, unsigned long long *body_len,", "def"),
    ("src/http.c", "char *http_find_hdr_value_end(char *s, const char *e)", "def"),
    # h1.c
    ("src/h1.c", "int h1_parse_xfer_enc_header(struct h1m *h1m, struct ist value)", "def"),
    ("src/h1.c", "static int h1_validate_connect_authority(struct ist scheme, struct ist authority, struct ist *host_hdr)", "def"),
    ("src/h1.c", "static int h1_validate_mismatch_authority(struct ist scheme, struct ist authority, struct ist host_hdr)", "def"),
    ("src/h1.c", "void h1_parse_connection_header(struct h1m *h1m, struct ist *value)", "def"),
    ("src/h1.c", "void h1_parse_upgrade_header(struct h1m *h1m, struct ist *value)", "def"),
    ("src/h1.c", "#define EXPECT_LF_HERE(ptr, bad, state, where)                  \\", "macro"),
    ("src/h1.c", "#define EAT_AND_JUMP_OR_RETURN(ptr, end, more, stop, state, where)        \\", "macro"),
    ("src/h1.c", "int h1_headers_to_hdr_list(char *start, const char *stop,", "def"),
]

def main(src):
    here = os.path.dirname(__file__)
    pins = dict(l.split()[::-1] for l in open(PINS_FILE) if l.strip())
    for f, h in pins.items():
        d = hashlib.sha256(open(os.path.join(src, f), "rb").read()).hexdigest()
        if d != h:
            sys.exit(f"sha256 mismatch for {f}: {d}")
    out = [open(os.path.join(here, "prelude_h1.h")).read()]
    for f, first, kind in ITEMS:
        if kind == "prelude":
            out.append(open(os.path.join(here, first)).read())
            continue
        if f not in pins:
            sys.exit(f"{f} is not pinned")
        lines = open(os.path.join(src, f), encoding="latin-1").read().split("\n")
        idx = [i for i, l in enumerate(lines) if l == first]
        if len(idx) != 1:
            sys.exit(f"{f}: {first!r} found {len(idx)} times")
        i = j = idx[0]
        if kind == "def":
            while lines[j] not in ("}", "};") and not lines[j].startswith("} __attribute__"):
                j += 1
        elif kind == "macro":
            while lines[j].endswith("\\"):
                j += 1
        elif kind == "line":
            pass
        elif kind.startswith("lines:"):
            j = i + int(kind[6:]) - 1
        out.append(f"/* {f}:{i+1}-{j+1}, verbatim */")
        out.append("\n".join(lines[i:j+1]))
        out.append("")
    out.append(open(os.path.join(here, "epilogue_h1.h")).read())
    sys.stdout.buffer.write("\n".join(out).encode("latin-1"))

if __name__ == "__main__":
    main(sys.argv[1])
