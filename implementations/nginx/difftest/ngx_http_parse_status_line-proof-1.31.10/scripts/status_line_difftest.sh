#!/bin/sh
# Differential test of the restructured ngx_http_parse_status_line
# (c/ngx_http_parse_status_line.c, verified in theories/Verif_status_line.v)
# against the verbatim original from the nginx tarball, which keeps the real
# `unsigned http_minor:16; unsigned http_major:16;` bitfields and the three
# `goto done`.  The shim has status->line_start (nginx 1.31.0 and later):
# the original must be from 1.31.0-1.31.10.
# usage: scripts/status_line_difftest.sh [iterations] [seed]   (default 1000000)
# STATUS_LINE_C=<file> tests another restructured file (to show that a
# planted difference is caught).
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.31.10}
SRC=vendor/nginx-$V/src/http/ngx_http_parse.c
NEW=${STATUS_LINE_C:-c/ngx_http_parse_status_line.c}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
{
# the shim of the verified file, with the bitfields restored
sed -n '/^typedef unsigned long   size_t;/,/^} ngx_http_status_t;/p' c/ngx_http_parse_status_line.c |
    sed -e 's/^    unsigned short        http_minor;.*$/    unsigned              http_minor:16;/' \
        -e 's/^    unsigned short        http_major;.*$/    unsigned              http_major:16;/'
awk '{ prev = cur; cur = $0 } /^ngx_http_parse_status_line\(/ { print prev; on = 1 } on { print } on && /^}/ { exit }' "$SRC"
echo '#define FN ngx_http_parse_status_line'
echo '#define WRAP orig_wrap'
cat tests/status_line_wrap.c
} > "$W/orig.c"
grep -q 'http_minor:16' "$W/orig.c"
grep -q 'http_major:16' "$W/orig.c"
test "$(grep -c 'goto done;' "$W/orig.c")" = 3
grep -q 'status->line_start = p;' "$W/orig.c"
{
cat "$NEW"
echo '#define FN ngx_http_parse_status_line'
echo '#define WRAP new_wrap'
cat tests/status_line_wrap.c
} > "$W/new.c"
# both define ngx_http_parse_status_line: make them static to their file
sed -i.bak 's/^ngx_int_t$/static ngx_int_t/' "$W/orig.c" "$W/new.c"
for f in orig new; do
    cc -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w -c -o "$W/$f.o" "$W/$f.c"
done
cc -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w \
   -o "$W/diff" tests/status_line_diff.c "$W/orig.o" "$W/new.o"
"$W/diff" "${1:-1000000}" "${2:-1}"
