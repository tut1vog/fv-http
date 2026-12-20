#!/bin/sh
# Differential test of the restructured ngx_http_parse_chunked
# (c/ngx_http_parse_chunked.c, verified in theories/Verif_chunked.v) against
# the verbatim original from the nginx tarball, with its `goto`s.
# usage: scripts/parse_chunked_difftest.sh [iterations] [seed]   (default 100000)
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.30.6}
SRC=vendor/nginx-$V/src/http/ngx_http_parse.c
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
# the shim of the verified file: the shared ngx_http_shim.h (UL08;
# $NGX_HTTP_SHIM), then the copy's own macros up to CR
SHIM=${NGX_HTTP_SHIM:-c/ngx_http_shim.h}
{
cat "$SHIM"
sed -n '/^#include "ngx_http_shim.h"$/,/^#define CR /p' c/ngx_http_parse_chunked.c | sed 1d
# the debug log call is empty without --with-debug
echo '#define ngx_log_debug2(...)'
awk '{ prev = cur; cur = $0 } /^ngx_http_parse_chunked\(/ { print prev; on = 1 } on { print } on && /^}/ { exit }' "$SRC"
echo '#define FN ngx_http_parse_chunked'
echo '#define WRAP orig_wrap'
cat tests/parse_chunked_wrap.c
} > "$W/orig.c"
grep -q 'goto data;' "$W/orig.c"
{
cat "$SHIM"
grep -v '^#include "ngx_http_shim.h"$' c/ngx_http_parse_chunked.c
echo '#define FN ngx_http_parse_chunked'
echo '#define WRAP new_wrap'
cat tests/parse_chunked_wrap.c
} > "$W/new.c"
sed -i.bak 's/^ngx_int_t$/static ngx_int_t/' "$W/orig.c" "$W/new.c"
for f in orig new; do
    cc -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w -c -o "$W/$f.o" "$W/$f.c"
done
cc -O1 -fsanitize=address,undefined -fno-sanitize-recover=all -w \
   -o "$W/diff" tests/parse_chunked_diff.c "$W/orig.o" "$W/new.o"
"$W/diff" "${1:-100000}" "${2:-1}"
