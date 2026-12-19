#!/bin/sh
# Differential test of the copy of ngx_http_process_request_headers verified
# in theories/ (c/ngx_http_process_request_headers.c, linked with the
# verified copy c/ngx_http_parse_header_line.c) against the verbatim
# original from the nginx tarball, linked with the verbatim
# ngx_http_parse_header_line, with the real bitfields and the macros
# ngx_log_error (variadic), ngx_log_debugN, ngx_http_get_module_*_conf and
# ngx_memcpy (tests/process_request_headers_orig.h).  Both run through the
# stubs of tests/process_request_headers_wrap.c (a model of
# ngx_http_alloc_large_header_buffer, a chunked ngx_http_read_request_header,
# recording ngx_list_push, ngx_pnalloc, ngx_strlow, ngx_hash_find over the
# known headers and their handlers, finalize/close that poison *r) and are
# compared by tests/process_request_headers_diff.c, under ASan and UBSan.
# Runs on Linux (ASan hangs on macOS 27):
#   scripts/linux.sh scripts/process_request_headers_difftest.sh
# usage: scripts/process_request_headers_difftest.sh [random-cases] [seed]
# NOSAN=1 builds without sanitizers (for a quick run on macOS).
# PROCESS_REQUEST_HEADERS_C=<file> tests another copy.
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.31.10}
SRC=vendor/nginx-$V/src/http
NEW=${PROCESS_REQUEST_HEADERS_C:-c/ngx_http_process_request_headers.c}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
fn() { awk -v f="$2" '{ prev = cur; cur = $0 } $0 ~ "^" f "\\(" { print prev; on = 1 } on { print } on && /^}/ { exit }' "$1"; }
{
echo '#define ORIG 1'
echo '#define WRAP_RUN orig_wrap_run'
cat tests/process_request_headers_orig.h
fn "$SRC/ngx_http_parse.c" ngx_http_parse_header_line
fn "$SRC/ngx_http_request.c" ngx_http_process_request_headers
cat tests/process_request_headers_wrap.c
} > "$W/orig.c"
grep -q '^static void$' "$W/orig.c"
grep -q 'unsigned invalid_header:1;' "$W/orig.c"
grep -q 'ngx_log_error(NGX_LOG_INFO, c->log, NGX_ETIMEDOUT, "client timed out");' "$W/orig.c"
{
echo '#define WRAP_RUN new_wrap_run'
cat "$NEW"
cat tests/process_request_headers_wrap.c
} > "$W/new.c"
if [ -n "${NOSAN:-}" ]; then
    CFLAGS="-O1 -g -w"
else
    CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -w"
fi
ren() {
    for f in ngx_http_alloc_large_header_buffer ngx_http_read_request_header \
        ngx_list_push ngx_pnalloc ngx_strlow ngx_hash_find \
        ngx_http_process_request_header ngx_http_process_request \
        ngx_http_run_posted_requests ngx_http_finalize_request \
        ngx_http_close_request ngx_log_error_core ngx_log_error0 \
        ngx_log_error_s ngx_log_error_sx ngx_http_core_module \
        ngx_http_process_request_headers ngx_http_parse_header_line \
        ngx_fmt_timed_out ngx_fmt_too_large ngx_fmt_too_long ngx_fmt_invalid \
        ngx_fmt_too_many ngx_fmt_invalid_x
    do printf ' -D%s=%s_%s' "$f" "$1" "$f"; done
}
cc $CFLAGS -Itests $(ren orig) -c -o "$W/orig.o" "$W/orig.c"
cc $CFLAGS -Itests $(ren new) -c -o "$W/new.o" "$W/new.c"
cc $CFLAGS -Itests $(ren new) -c -o "$W/ph.o" c/ngx_http_parse_header_line.c
cc $CFLAGS -Itests -o "$W/diff" tests/process_request_headers_diff.c "$W/orig.o" "$W/new.o" "$W/ph.o"
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0} "$W/diff" "${1:-200000}" "${2:-1}"
