#!/bin/sh
# Differential test of the copies verified in theories/
# (c/ngx_http_header_handlers.c: ngx_http_process_header_line,
# _unique_header_line, _connection, _proxy_connection, _user_agent; linked
# with the verified c/ngx_string_strn.c: ngx_strstrn, ngx_strcasestrn)
# against the verbatim originals from the nginx tarball, with the real
# bitfields and the variadic ngx_log_error macro
# (tests/header_handlers_orig.h), linked with the verbatim ngx_strstrn,
# ngx_strcasestrn.  Both use the verbatim ngx_strncasecmp and run through
# tests/header_handlers_wrap.c (the request built from a state, finalize and
# log stubs that record) and are compared by tests/header_handlers_diff.c,
# under ASan and UBSan; it then replays the counterexample of
# ngx_http_process_connection on the originals.
# Runs on Linux (ASan hangs on macOS 27):
#   scripts/linux.sh scripts/header_handlers_difftest.sh
# usage: scripts/header_handlers_difftest.sh [random-cases] [seed]
# NOSAN=1 builds without sanitizers.
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.31.10}
SRC=vendor/nginx-$V/src
[ -d "$SRC" ] || tar -xzf "vendor/nginx-$V.tar.gz" -C vendor
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
fn() { awk -v f="$2" '{ prev = cur; cur = $0 } $0 ~ "^" f "\\(" { print prev; on = 1 } on { print } on && /^}/ { exit }' "$1"; }
# the bodies of c/ngx_string_strn.c are those of the release, byte for byte
for f in ngx_strstrn ngx_strcasestrn; do
    fn "$SRC/core/ngx_string.c" $f > "$W/a"; fn c/ngx_string_strn.c $f > "$W/b"
    [ -s "$W/a" ] && cmp -s "$W/a" "$W/b" || { echo "$f differs from the release"; exit 1; }
done
echo "ngx_strstrn, ngx_strcasestrn: byte for byte the release's"
{
echo '#define ORIG 1'
echo '#define WRAP_RUN orig_wrap_run'
cat tests/header_handlers_orig.h
fn "$SRC/core/ngx_string.c" ngx_strncasecmp
fn "$SRC/core/ngx_string.c" ngx_strstrn
fn "$SRC/core/ngx_string.c" ngx_strcasestrn
for f in ngx_http_process_header_line ngx_http_process_unique_header_line \
    ngx_http_process_connection ngx_http_process_proxy_connection \
    ngx_http_process_user_agent
do fn "$SRC/http/ngx_http_request.c" $f; done
cat tests/header_handlers_wrap.c
} > "$W/orig.c"
grep -q 'unsigned                          msie:1;' "$W/orig.c"
grep -q '^static ngx_int_t$' "$W/orig.c"
[ "$(grep -c '^ngx_http_process_' "$W/orig.c")" = 5 ]
{
echo '#define WRAP_RUN new_wrap_run'
cat c/ngx_http_header_handlers.c
echo '#include <stddef.h>'
cat tests/header_handlers_wrap.c
} > "$W/new.c"
{
cat c/ngx_string_strn.c
echo '#include <string.h>'
fn "$SRC/core/ngx_string.c" ngx_strncasecmp
} > "$W/strn.c"
if [ -n "${NOSAN:-}" ]; then
    CFLAGS="-O1 -g -w"
else
    CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -w"
fi
ren() {
    for f in ngx_http_process_header_line ngx_http_process_unique_header_line \
        ngx_http_process_connection ngx_http_process_proxy_connection \
        ngx_http_process_user_agent ngx_http_finalize_request \
        ngx_log_error_core ngx_log_error0 ngx_log_error_vvvv \
        ngx_strstrn ngx_strcasestrn ngx_strncasecmp offs cur logs logv idx
    do printf ' -D%s=%s_%s' "$f" "$1" "$f"; done
}
cc $CFLAGS -Itests $(ren orig) -c -o "$W/orig.o" "$W/orig.c"
cc $CFLAGS -Itests $(ren new) -c -o "$W/new.o" "$W/new.c"
cc $CFLAGS -Itests $(ren new) -c -o "$W/strn.o" "$W/strn.c"
cc $CFLAGS -Itests -o "$W/diff" tests/header_handlers_diff.c "$W/orig.o" "$W/new.o" "$W/strn.o"
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0} "$W/diff" "${1:-1000000}" "${2:-1}"
