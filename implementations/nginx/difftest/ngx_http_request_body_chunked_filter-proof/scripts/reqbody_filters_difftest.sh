#!/bin/sh
# Differential test of the request body filters as verified
# (c/ngx_http_request_body_filters.c) against the verbatim functions of the
# release in NGX_VERSION (default 1.31.10), cut from the tarball's
# src/http/ngx_http_request_body.c:
#   ngx_http_discard_request_body_filter, ngx_http_request_body_filter,
#   ngx_http_request_body_length_filter, ngx_http_request_body_chunked_filter.
# The originals are compiled with the shim of the verified file and their own
# definitions: the log macros empty, `static` dropped, and
# ngx_http_read_client_request_body a function of their translation unit (its
# address is their buffer tag).  Both sides call the same callees
# (tests/reqbody_filters_diff.c): the verbatim ngx_http_parse_chunked of the
# release (src/http/ngx_http_parse.c, compiled with the same shim), models of
# ngx_pcalloc, ngx_chain_get_free_buf, ngx_chain_update_chains (the code of
# src/core/ngx_buf.c over the shim) and of the next filter, with scripted
# allocation failures, results and consumption.  See tests/reqbody_filters_diff.c
# for what is compared.
# Sanitizers: SAN (default ASan+UBSan on Linux, UBSan only on macOS, where ASan
# hangs); scripts/linux.sh scripts/reqbody_filters_difftest.sh runs it in the
# Linux container with ASan.
# HARNESS: another program to link instead of tests/reqbody_filters_diff.c
# (scripts/reqbody_filters_repro.sh), run with the arguments.
# usage: [FV_SED=sed-expr] scripts/reqbody_filters_difftest.sh [iterations] [seed]
set -eu
cd "$(dirname "$0")/.."
W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT
if [ -z "${SAN:-}" ]; then
    case $(uname) in
        Darwin) SAN="-fsanitize=undefined -fno-sanitize-recover=all" ;;
        *)      SAN="-fsanitize=address,undefined -fno-sanitize-recover=all" ;;
    esac
fi
CFLAGS="$SAN -g -O1 -w"
export ASAN_OPTIONS="${ASAN_OPTIONS:-detect_leaks=0}"

V=${NGX_VERSION:-1.31.10}
tar -xzf vendor/nginx-$V.tar.gz -C "$W" nginx-$V/src/http/ngx_http_request_body.c \
    nginx-$V/src/http/ngx_http_parse.c
SRC=$W/nginx-$V/src/http/ngx_http_request_body.c
PSRC=$W/nginx-$V/src/http/ngx_http_parse.c

# fn FILE NAME: from the line before "^NAME(" to the first closing brace
fn() { awk -v f="^$2\\\\(" '
  { prev = cur; cur = $0 }
  $0 ~ f { print prev; on = 1 }
  on { print }
  on && /^}/ { exit }' "$1"; }

for f in ngx_http_discard_request_body_filter ngx_http_request_body_filter \
         ngx_http_request_body_length_filter ngx_http_request_body_chunked_filter; do
    fn "$SRC" $f > "$W/$f.c"
    [ "$(sed -n 1p "$W/$f.c")" = 'static ngx_int_t' ] || { echo "cut failed: $f"; exit 1; }
done
for l in 'b->pos += (size_t) rb->chunked->size;' 'rb->received += cl->buf->pos - p;' \
         'ngx_memmove(b->last, cl->buf->pos, rb->chunked->size);' \
         'if (rb->received / 8 > r->headers_in.content_length_n + 1048576) {' \
         'cl->buf->pos += (size_t) rb->rest;'; do
    cat "$W"/ngx_http_*filter.c | grep -qF -- "$l" || { echo "not in the cut functions: $l"; exit 1; }
done
fn "$PSRC" ngx_http_parse_chunked > "$W/parse.c"
[ "$(sed -n 1p "$W/parse.c")" = 'ngx_int_t' ]

# the shim of the verified file: the shared ngx_http_shim.h (UL08;
# $NGX_HTTP_SHIM: typedefs, structs), then the copy's own macros, globals and
# prototypes up to the first function
SHIM=${NGX_HTTP_SHIM:-c/ngx_http_shim.h}
{ cat "$SHIM"
  awk '/^ngx_int_t$/ { exit } { print }' c/ngx_http_request_body_filters.c |
    grep -v '^#include "ngx_http_shim.h"$'
} > "$W/shim.h"
grep -q '^ngx_int_t ngx_http_request_body_chunked_filter(ngx_http_request_t \*r,$' "$W/shim.h"
grep -q '^struct ngx_buf_s {' "$W/shim.h"

LOGS='#define ngx_log_debug0(...)
#define ngx_log_debug2(...)
#define ngx_log_debug7(...)
#define ngx_log_error(...)'

{
cat "$W/shim.h"
echo "$LOGS"
echo 'ngx_int_t ngx_http_read_client_request_body(ngx_http_request_t *r, void *h) { return 0; }'
for f in ngx_http_discard_request_body_filter ngx_http_request_body_filter \
         ngx_http_request_body_length_filter ngx_http_request_body_chunked_filter; do
    sed '1s/^static ngx_int_t$/ngx_int_t/' "$W/$f.c"
    echo
done
echo 'void *side_tag(void) { return (void *) &ngx_http_read_client_request_body; }'
} > "$W/orig.c"

{
cat "$SHIM"
grep -v '^#include "ngx_http_shim.h"$' c/ngx_http_request_body_filters.c
echo 'void *side_tag(void) { return (void *) &ngx_http_rb_tag; }'
} > "$W/fv.c"
# FV_SED: a sed expression applied to the verified side (to plant a bug)
if [ -n "${FV_SED:-}" ]; then sed -i.bak "$FV_SED" "$W/fv.c"; cmp -s "$W/fv.c" "$W/fv.c.bak" && exit 3; fi

{
cat "$W/shim.h"
echo "$LOGS"
echo '#define LF     (u_char) 10'
echo '#define CR     (u_char) 13'
echo '#define NGX_MAX_OFF_T_VALUE  9223372036854775807L'
cat "$W/parse.c"
} > "$W/parse_unit.c"

[ -n "${HARNESS:-}" ] || echo "function text, original (<) vs verified (>), expected to differ only by the listed changes:"
for f in ngx_http_discard_request_body_filter ngx_http_request_body_filter \
         ngx_http_request_body_length_filter ngx_http_request_body_chunked_filter; do
    fn "$W/fv.c" $f > "$W/fv_$f.c"
    [ -n "${HARNESS:-}" ] || diff "$W/$f.c" "$W/fv_$f.c" || true
done

for s in orig fv; do
    # shellcheck disable=SC2086
    cc $CFLAGS -Dngx_http_discard_request_body_filter=${s}_discard \
       -Dngx_http_request_body_filter=${s}_rbf \
       -Dngx_http_request_body_length_filter=${s}_length \
       -Dngx_http_request_body_chunked_filter=${s}_chunked \
       -Dngx_http_core_module=${s}_core_module \
       -Dngx_http_top_request_body_filter=${s}_top \
       -Dngx_http_rb_tag=${s}_rb_tag \
       -Dngx_http_read_client_request_body=${s}_rcrb \
       -Dside_tag=${s}_tag -c -o "$W/$s.o" "$W/$s.c"
done
# shellcheck disable=SC2086
cc $CFLAGS -Dngx_http_core_module=pc_core_module -Dngx_http_top_request_body_filter=pc_top \
   -Dngx_http_rb_tag=pc_rb_tag -c -o "$W/parse.o" "$W/parse_unit.c"
# shellcheck disable=SC2086
cc $CFLAGS -I "$W" -Dngx_http_core_module=h_core_module -Dngx_http_top_request_body_filter=h_top \
   -Dngx_http_rb_tag=h_rb_tag -o "$W/diff" "${HARNESS:-tests/reqbody_filters_diff.c}" \
   "$W/orig.o" "$W/fv.o" "$W/parse.o"
if [ -n "${HARNESS:-}" ]; then "$W/diff" "$@"; else "$W/diff" "${1:-100000}" "${2:-1}"; fi
