#!/bin/sh
# Differential test of the hand-written ngx_http_alloc_large_header_buffer
# (c/ngx_http_alloc_large_header_buffer.c, verified in
# theories/Verif_alloc_large*.v) against the verbatim original cut from the
# nginx tarball (src/http/ngx_http_request.c), under ASan and UBSan.
#  1. Text: the original function with its five logging statements removed
#     and `static` dropped is the function of the copy, line for line
#     (blank lines aside).
#  2. Run time: tests/alloc_large_diff.c drives both over random states (see
#     its header) and compares everything they change.
# Both are compiled over the shim of the copy; the original's logging macros
# are defined as in a build without --with-debug (ngx_log_debugN empty) and
# ngx_log_error as a no-op.
# ASan does not run on the macOS host: on macOS the script re-runs itself in
# the Linux container (scripts/linux.sh; run scripts/check.sh --prepare first
# so that vendor/ is unpacked).
# usage: scripts/alloc_large_difftest.sh [iterations] [seed]   (default 1000000 1)
# ALLOC_LARGE_C=<file> tests another copy (to show that a planted difference
# is caught; step 1 is then skipped).
set -eu
cd "$(dirname "$0")/.."
if [ "$(uname)" = Darwin ]; then
    exec sh scripts/linux.sh env ${ALLOC_LARGE_C:+ALLOC_LARGE_C=$ALLOC_LARGE_C} \
        sh scripts/alloc_large_difftest.sh "$@"
fi
V=${NGX_VERSION:-1.31.10}
SRC=vendor/nginx-$V/src/http/ngx_http_request.c
NEW=${ALLOC_LARGE_C:-c/ngx_http_alloc_large_header_buffer.c}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
# the original function, verbatim
awk '/^ngx_http_alloc_large_header_buffer\(ngx_http_request_t \*r,$/ { print prev; on = 1 }
     on { print } on && /^}/ { exit } { prev = $0 }' "$SRC" > "$W/orig_fn.c"
test "$(head -1 "$W/orig_fn.c")" = "static ngx_int_t"
test "$(grep -c 'ngx_log_' "$W/orig_fn.c")" = 5
# 1. the copy's function is the original without logging and `static`
if [ -z "${ALLOC_LARGE_C:-}" ]; then
    awk 'NR == 1 { sub(/^static /, "") }
         /^ *ngx_log_/ { skip = 1 } skip { if ($0 ~ /\);$/) skip = 0; next } { print }' \
        "$W/orig_fn.c" | grep -v '^ *$' > "$W/orig_strip.c"
    awk '/^ngx_http_alloc_large_header_buffer\(ngx_http_request_t \*r,$/ { print prev; on = 1 }
         on { print } on && /^}/ { exit } { prev = $0 }' "$NEW" | grep -v '^ *$' > "$W/new_fn.c"
    diff "$W/orig_strip.c" "$W/new_fn.c"
    echo "text: the copy is the original without its 5 logging statements and static"
fi
# the shim of the copy: the shared ngx_http_shim.h (UL07; $NGX_HTTP_SHIM),
# then the copy's own declarations up to the function
SHIM=${NGX_HTTP_SHIM:-c/ngx_http_shim.h}
{ cat "$SHIM"
  sed -n '/^#include "ngx_http_shim.h"$/,/^ngx_int_t$/p' "$NEW" | sed -e '1d' -e '$d'
} > "$W/shim.h"
{
cat "$W/shim.h"
cat <<'EOF'
#define NGX_LOG_ALERT            2
#define NGX_LOG_DEBUG_HTTP       0x100
#define ngx_log_debug0(level, log, err, fmt)
#define ngx_log_debug1(level, log, err, fmt, arg1)
#define ngx_log_debug2(level, log, err, fmt, arg1, arg2)
#define ngx_log_error(level, log, ...)  ((void) 0)
EOF
sed 's/^static ngx_int_t$/static ngx_int_t/' "$W/orig_fn.c"
echo 'ngx_int_t orig_entry(ngx_http_request_t *r, ngx_uint_t rl)'
echo '{ return ngx_http_alloc_large_header_buffer(r, rl); }'
} > "$W/orig.c"
{
cat "$SHIM"
grep -v '^#include "ngx_http_shim.h"$' "$NEW"
echo 'ngx_int_t new_entry(ngx_http_request_t *r, ngx_uint_t rl)'
echo '{ return ngx_http_alloc_large_header_buffer(r, rl); }'
} > "$W/new.c"
CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-sanitize=nonnull-attribute -w"
cc $CFLAGS -c -o "$W/orig.o" "$W/orig.c"
cc $CFLAGS -Dngx_http_alloc_large_header_buffer=new_alloc_large -c -o "$W/new.o" "$W/new.c"
cc $CFLAGS -I"$W" -o "$W/diff" tests/alloc_large_diff.c "$W/orig.o" "$W/new.o"
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0} "$W/diff" "${1:-1000000}" "${2:-1}"
