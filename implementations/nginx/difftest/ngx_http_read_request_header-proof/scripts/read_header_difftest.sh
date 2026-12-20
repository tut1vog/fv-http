#!/bin/sh
# Differential test of the copy of ngx_http_read_request_header verified in
# theories/Verif_read_header.v (c/ngx_http_read_request_header.c) against the
# verbatim original from the nginx tarball, under ASan and UBSan.
#   1. Text: the function in the copy is lines 1599-1653 of
#      src/http/ngx_http_request.c, byte for byte, but for `static` and the
#      two string literals, which the copy names (ngx_rrh_fmt_closed,
#      ngx_rrh_action: note 6 of the copy); the check maps the names back.
#   2. The original is compiled after the copy's shim (the shared
#      ngx_http_shim.h, $NGX_HTTP_SHIM, then the copy's declarations) with the real
#      bitfields restored (rev->ready:1 and rev->timer_set:1 among the other
#      one-bit flags of ngx_event_t, c->error:1 among log_error:3, timedout:1,
#      destroyed:1) and the variadic ngx_log_error_core; the copy as it is.
#      Both are linked with the stubs of tests/read_header_wrap.c and run by
#      tests/read_header_diff.c over a grid of scenarios.
# Runs on Linux (ASan hangs on macOS 27): scripts/linux.sh scripts/read_header_difftest.sh
# usage: scripts/read_header_difftest.sh [seed]
# READ_HEADER_C=<file> tests another copy (to show that a planted difference
# is caught; the text check is then skipped).
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.31.10}
SRC=vendor/nginx-$V/src/http/ngx_http_request.c
COPY=c/ngx_http_read_request_header.c
SHIM=${NGX_HTTP_SHIM:-c/ngx_http_shim.h}
NEW=${READ_HEADER_C:-$COPY}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
fn() { awk '/^ngx_http_read_request_header\(ngx_http_request_t \*r\)$/ { on = 1; print prev } on { print } on && /^}/ { exit } { prev = $0 }' "$1"; }
fn "$SRC" > "$W/orig_fn.c"
fn "$COPY" > "$W/copy_fn.c"
test "$(head -1 "$W/orig_fn.c")" = "static ssize_t"
test "$(head -1 "$W/copy_fn.c")" = "ssize_t"
if [ -z "${READ_HEADER_C:-}" ]; then
    tail -n +2 "$W/orig_fn.c" > "$W/a"; tail -n +2 "$W/copy_fn.c" |
        sed -e 's/^                      ngx_rrh_fmt_closed);$/                      "client prematurely closed connection");/' \
            -e 's/^        c->log->action = ngx_rrh_action;$/        c->log->action = "reading client request headers";/' > "$W/b"
    cmp "$W/a" "$W/b"
    echo "text: the function of $COPY is that of nginx-$V, but for static and the two named strings"
fi
{
sed -e 's/^    unsigned         ready; .*$/    unsigned         write:1; unsigned accept:1; unsigned instance:1; unsigned active:1; unsigned disabled:1; unsigned ready:1; unsigned oneshot:1; unsigned complete:1; unsigned eof:1; unsigned error:1;/' \
    -e 's/^    unsigned         timedout; .*$/    unsigned         timedout:1;/' \
    -e 's/^    unsigned         timer_set; .*$/    unsigned         timer_set:1; unsigned delayed:1;/' \
    -e 's/^    unsigned            timedout; .*$/    unsigned            log_error:3; unsigned timedout:1;/' \
    -e 's/^    unsigned            error; .*$/    unsigned            error:1; unsigned destroyed:1;/' "$SHIM"
sed -n '/^#include "ngx_http_shim.h"$/,/^    if ((log)->log_level >= level) ngx_log_error_core(level, log, __VA_ARGS__)$/p' "$COPY" |
    sed -e '1d' -e 's/^    const char \*fmt);$/    const char *fmt, ...);/'
cat "$W/orig_fn.c"
cat tests/read_header_wrap.c
} > "$W/orig.c"
test "$(grep -c 'ready:1;' "$W/orig.c")" = 1
test "$(grep -c 'timer_set:1;' "$W/orig.c")" = 1
test "$(grep -c ' error:1; unsigned destroyed:1;' "$W/orig.c")" = 1
grep -q 'const char \*fmt, \.\.\.);' "$W/orig.c"
{ cat "$SHIM"; grep -v '^#include "ngx_http_shim.h"$' "$NEW"; cat tests/read_header_wrap.c; } > "$W/new.c"
ren() {
    echo "-Dngx_http_read_request_header=$1_rrh -Dngx_event_add_timer=$1_add_timer \
-Dngx_handle_read_event=$1_hre -Dngx_http_close_request=$1_close \
-Dngx_http_finalize_request=$1_finalize -Dngx_log_error_core=$1_log \
-Dngx_http_core_module=$1_core_module -DWRAP=$1_wrap"
}
CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -fno-sanitize=nonnull-attribute -w -Itests"
cc $CFLAGS -DORIG $(ren orig) -c -o "$W/orig.o" "$W/orig.c"
cc $CFLAGS $(ren new) -c -o "$W/new.o" "$W/new.c"
cc $CFLAGS -o "$W/diff" tests/read_header_diff.c "$W/orig.o" "$W/new.o"
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0} "$W/diff" "${1:-1}"
