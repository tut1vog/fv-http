#!/bin/sh
# Differential test of the restructured ngx_http_parse_header_line
# (c/ngx_http_parse_header_line.c, verified in theories/Verif_header.v)
# against the verbatim original from the nginx tarball, which keeps the real
# `unsigned invalid_header:1` bitfield and the two `goto`s.
# usage: scripts/parse_header_difftest.sh [iterations]   (default 100000)
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.30.6}
SRC=vendor/nginx-$V/src/http/ngx_http_parse.c
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
{
# the shim of the verified file, with the bitfield restored
sed -n '/^typedef unsigned long   size_t;/,/^} ngx_http_request_t;/p' c/ngx_http_parse_header_line.c |
    sed 's/^    unsigned              invalid_header;.*$/    unsigned              invalid_header:1;/'
awk '{ prev = cur; cur = $0 } /^ngx_http_parse_header_line\(/ { print prev; on = 1 } on { print } on && /^}/ { exit }' "$SRC"
echo '#define FN ngx_http_parse_header_line'
echo '#define WRAP orig_wrap'
cat tests/parse_header_wrap.c
} > "$W/orig.c"
grep -q 'invalid_header:1' "$W/orig.c"
{
cat c/ngx_http_parse_header_line.c
echo '#define FN ngx_http_parse_header_line'
echo '#define WRAP new_wrap'
cat tests/parse_header_wrap.c
} > "$W/new.c"
# both define ngx_http_parse_header_line: make them static to their file
sed -i.bak 's/^ngx_int_t$/static ngx_int_t/' "$W/orig.c" "$W/new.c"
cc -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w -c -o "$W/orig.o" "$W/orig.c"
cc -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w -c -o "$W/new.o" "$W/new.c"
cc -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w \
   -o "$W/diff" tests/parse_header_diff.c "$W/orig.o" "$W/new.o"
"$W/diff" "${1:-100000}"
