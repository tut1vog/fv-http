#!/bin/sh
# Differential test of the restructured ngx_http_parse_request_line
# (c/ngx_http_parse_request_line.c, verified in theories/Verif_request_line*.v)
# against the verbatim original from the nginx tarball, which keeps the real
# bitfields (complex_uri:1 ... http_major:16), the seven `goto done` and
# `switch (p - m)`.  The original is compiled twice: with the byte-wise
# ngx_str3_cmp ... ngx_str9cmp macros (the default without
# NGX_HAVE_NONALIGNED, e.g. arm64) and with the uint32_t ones
# (-DNGX_HAVE_LITTLE_ENDIAN=1 -DNGX_HAVE_NONALIGNED=1, the x86 build).
# usage: scripts/request_line_difftest.sh [iterations] [seed]   (default 1000000)
#        scripts/request_line_difftest.sh overread   (the uint32_t variant's
#            read past b->last under ASan; expected to abort)
# REQUEST_LINE_C=<file> tests another restructured file (to show that a
# planted difference is caught).  REQUEST_LINE_ARCH=x86_64 builds and runs
# the test for that architecture (macOS with Rosetta).
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.31.10}
SRC=vendor/nginx-$V/src/http/ngx_http_parse.c
NEW=${REQUEST_LINE_C:-c/ngx_http_parse_request_line.c}
ARCH=${REQUEST_LINE_ARCH:+-arch $REQUEST_LINE_ARCH}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
{
# the shim of the verified file, with the bitfields restored
sed -n '/^typedef unsigned long   size_t;/,/^} ngx_http_request_t;/p' c/ngx_http_parse_request_line.c |
    sed -e 's/^    unsigned                          \([a-z_]*\); *\/\* :1 in nginx \*\/$/    unsigned                          \1:1;/' \
        -e 's/^    unsigned short                    \(http_m[a-z]*\); .*$/    unsigned                          \1:16;/'
# the table, both sets of macros and the function, verbatim
awk '/^static uint32_t  usual\[\] = \{/ { on = 1 } on { print } on && /^ngx_http_parse_request_line\(/ { fn = 1 } fn && /^}/ { exit }' "$SRC"
echo '#define FN ngx_http_parse_request_line'
cat tests/request_line_wrap.c
} > "$W/orig.c"
test "$(grep -c ':1;$' "$W/orig.c")" = 4
test "$(grep -c ':16;$' "$W/orig.c")" = 2
test "$(grep -c 'goto done;' "$W/orig.c")" = 7
grep -q 'switch (p - m) {' "$W/orig.c"
grep -q 'NGX_HAVE_LITTLE_ENDIAN && NGX_HAVE_NONALIGNED' "$W/orig.c"
{
cat "$NEW"
echo '#define FN ngx_http_parse_request_line'
cat tests/request_line_wrap.c
} > "$W/new.c"
# all define ngx_http_parse_request_line: make it static to its file
sed -i.bak 's/^ngx_int_t$/static ngx_int_t/' "$W/orig.c" "$W/new.c"
CFLAGS="-O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w $ARCH"
cc $CFLAGS -DWRAP=orig_wrap -c -o "$W/orig.o" "$W/orig.c"
# the uint32_t loads are unaligned by design: no alignment check for this one
cc $CFLAGS -fno-sanitize=alignment -DNGX_HAVE_LITTLE_ENDIAN=1 -DNGX_HAVE_NONALIGNED=1 \
   -DWRAP=orig32_wrap -c -o "$W/orig32.o" "$W/orig.c"
cc $CFLAGS -DWRAP=new_wrap -c -o "$W/new.o" "$W/new.c"
cc $CFLAGS -o "$W/diff" tests/request_line_diff.c "$W/orig.o" "$W/orig32.o" "$W/new.o"
"$W/diff" "${1:-1000000}" "${2:-1}"
