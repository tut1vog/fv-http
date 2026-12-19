#!/bin/sh
# Differential test of the hand-written copy c/ngx_http_process_request_line.c
# (verified in theories/, over an LP64 shim without bitfields) against the
# verbatim original, src/http/ngx_http_request.c:1114-1277 of the 1.31.10
# tarball, compiled over the real nginx headers (ngx_auto_config.h from
# ./configure in the container: the real structs and bitfields).  Both run
# in one program under ASan and UBSan, in the Linux container of
# scripts/linux.sh; see tests/process_line_diff.c and tests/process_line_side.c.
#
# It first checks that the copy's text is the original's but for the two
# changes its header names (static dropped; the struct assignment split).
#
# usage: scripts/process_line_difftest.sh [fuzz-iterations] [seed]
#        (default 5000 1; PL_TRACE=1 prints every original trace)
# PROCESS_LINE_C=<file> (inside the container) tests another copy, without the
# text check: scripts/linux.sh sh -c 'sed ... c/ngx_http_process_request_line.c
# > /tmp/m.c && PROCESS_LINE_C=/tmp/m.c sh scripts/process_line_difftest.sh --inner'
# shows that a planted difference is caught.
set -eu
cd "$(dirname "$0")/.."
if [ "${1:-}" != --inner ]; then
    exec scripts/linux.sh sh scripts/process_line_difftest.sh --inner "$@"
fi
shift
sh scripts/check.sh --prepare
V=${NGX_VERSION:-1.31.10}
N=vendor/nginx-$V
REQ=$N/src/http/ngx_http_request.c
COPY=${PROCESS_LINE_C:-c/ngx_http_process_request_line.c}
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

# 1. the copy's text against the tarball
# (line 1277 is the blank line after the closing brace)
test -z "$(sed -n 1277p "$REQ")"
sed -n 1114,1276p "$REQ" > "$W/fn.orig"
test "$(sed -n 1p "$W/fn.orig")" = "static void"
test "$(sed -n 2p "$W/fn.orig")" = "ngx_http_process_request_line(ngx_event_t *rev)"
test "$(sed -n '$p' "$W/fn.orig")" = "}"
sed -e '1s/^static void$/void/' \
    -e 's/^\( *\)r->headers_in.server = host;$/\1r->headers_in.server.len = host.len;\n\1r->headers_in.server.data = host.data;/' \
    "$W/fn.orig" > "$W/fn.expect"
awk '/^void$/ { hold = $0; next } hold != "" && /^ngx_http_process_request_line\(/ { on = 1; print hold } { hold = "" } on { print } on && /^}/ { exit }' \
    "$COPY" > "$W/fn.copy"
if [ -n "${PROCESS_LINE_C:-}" ]; then
    echo "text: not checked (PROCESS_LINE_C=$COPY)"
else
cmp "$W/fn.expect" "$W/fn.copy"
sed -n 65,78p "$REQ" > "$W/tab.orig"
awk '/^static char \*ngx_http_client_errors\[\] = \{/ { on = 1 } on { print } on && /^};/ { exit }' "$COPY" > "$W/tab.copy"
cmp "$W/tab.orig" "$W/tab.copy"
echo "text: the copy is the original but for the two documented changes"
fi

# 2. the real headers
(cd "$N" && ./configure >"$W/configure.log" 2>&1) || { tail -20 "$W/configure.log"; exit 1; }
INC="-I$N/src/core -I$N/src/event -I$N/src/event/modules -I$N/src/event/quic -I$N/src/os/unix -I$N/src/http -I$N/src/http/modules -I$N/objs"

# 3. the sources
NAMES="ngx_http_process_request_line ngx_http_read_request_header ngx_http_parse_request_line
ngx_http_alloc_large_header_buffer ngx_http_process_request_uri ngx_http_validate_host
ngx_http_set_virtual_server ngx_http_process_request ngx_http_process_request_headers
ngx_http_finalize_request ngx_http_close_request ngx_http_run_posted_requests ngx_log_error_core"
for s in orig new; do
    for n in $NAMES; do echo "#define $n ${s}_$n"; done > "$W/rename_$s.h"
done
echo "#define ngx_list_init new_ngx_list_init" >> "$W/rename_new.h"

PARSE=$N/src/http/ngx_http_parse.c
awk '/^static uint32_t  usual\[\] = \{/ { on = 1 } on { print } on && /^ngx_http_parse_request_line\(/ { fn = 1 } fn && /^}/ { exit }' \
    "$PARSE" > "$W/parse.c"
grep -q 'NGX_HAVE_LITTLE_ENDIAN && NGX_HAVE_NONALIGNED' "$W/parse.c"
test "$(tail -1 "$W/parse.c")" = "}"

{
echo '#include "rename_orig.h"'
echo '#include <ngx_config.h>'
echo '#include <ngx_core.h>'
echo '#include <ngx_http.h>'
echo '#define ngx_list_init orig_list_init'
echo 'static ngx_int_t ngx_list_init(ngx_list_t *list, ngx_pool_t *pool, ngx_uint_t n, size_t size);'
sed -n 15,19p "$REQ"                      # the static prototypes of ngx_http_request.c
sed -n 65,78p "$REQ"                      # ngx_http_client_errors
echo '/* both sides use the byte-wise ngx_str*cmp macros (aarch64 has no'
echo '   NGX_HAVE_NONALIGNED; the uint32_t variant is request_line_difftest.sh'"'"'s) */'
echo '#undef NGX_HAVE_NONALIGNED'
echo '#undef ngx_http_parse_request_line'
echo '#define ngx_http_parse_request_line orig_parse_real'
cat "$W/parse.c"
echo '#undef ngx_http_parse_request_line'
echo '#define ngx_http_parse_request_line orig_ngx_http_parse_request_line'
cat "$W/fn.orig"
echo '#define SIDE orig_'
echo '#define LOG_VARIADIC 1'
echo '#include "process_line_side.c"'
} > "$W/orig.c"

{
echo '#include "rename_new.h"'
case $COPY in /*) echo "#include \"$COPY\"";; *) echo "#include \"$PWD/$COPY\"";; esac
echo 'typedef unsigned int uint32_t;'
sed -n '/^#define LF /,/^#define NGX_HTTP_CONNECT /p' c/ngx_http_parse_request_line.c
echo '#undef ngx_http_parse_request_line'
echo '#define ngx_http_parse_request_line new_parse_real'
cat "$W/parse.c"
echo '#undef ngx_http_parse_request_line'
echo '#define ngx_http_parse_request_line new_ngx_http_parse_request_line'
echo '#define SIDE new_'
echo '#include "process_line_side.c"'
} > "$W/new.c"

{
echo '#include <ngx_config.h>'
echo '#include <ngx_core.h>'
echo '#include <ngx_http.h>'
awk '/^void$/ { hold = $0; next } hold != "" && /^ngx_strlow\(/ { on = 1; print hold } { hold = "" } on { print } on && /^}/ { exit }' \
    "$N/src/core/ngx_string.c"
awk '/^ngx_int_t$/ { hold = $0; next } hold != "" && /^ngx_http_validate_host\(/ { on = 1; print hold } { hold = "" } on { print } on && /^}/ { exit }' \
    "$REQ"
echo '#include "process_line_host.c"'
} > "$W/host.c"
grep -q '^ngx_http_validate_host(ngx_str_t \*host, in_port_t \*portp, ngx_pool_t \*pool,$' "$W/host.c"
grep -q '^ngx_strlow(u_char \*dst, u_char \*src, size_t n)$' "$W/host.c"

# 4. build and run
CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -Werror=implicit-function-declaration -w -I$W -Itests"
cc $CFLAGS $INC -c -o "$W/orig.o" "$W/orig.c"
cc $CFLAGS $INC -c -o "$W/host.o" "$W/host.c"
cc $CFLAGS -c -o "$W/new.o" "$W/new.c"
cc $CFLAGS -o "$W/diff" tests/process_line_diff.c "$W/orig.o" "$W/new.o" "$W/host.o"
echo "built: orig over the real headers of $V ($(grep -c ':1;' $N/src/http/ngx_http_request.h) one-bit fields in ngx_http_request.h), copy over its shim"
"$W/diff" "${1:-5000}" "${2:-1}"
