#!/bin/sh
# Shows that the differential test of ngx_http_alloc_large_header_buffer
# (scripts/alloc_large_difftest.sh) catches planted differences: each mutant
# is the verified copy with one line changed by sed, tested in place of the
# copy against the original.  The script fails if a pattern no longer matches
# or a mutant is not caught.
# The two "-eq" mutants compare a pointer already relocated with one not yet
# relocated; they differ from the original only when the buffer taken starts
# at the address where the header bytes end (the harness forces that case).
# "other-parser" writes a request-line pointer while moving a header line.
# usage: scripts/alloc_large_mutants.sh [iterations] [seed]   (default 200000 1)
set -eu
cd "$(dirname "$0")/.."
if [ "$(uname)" = Darwin ]; then
    exec sh scripts/linux.sh sh scripts/alloc_large_mutants.sh "$@"
fi
C=c/ngx_http_alloc_large_header_buffer.c
M=$(mktemp -d)
trap 'rm -rf "$M"' EXIT
mutant() {
    sed "$2" "$C" > "$M/m.c"
    if cmp -s "$C" "$M/m.c"; then echo "mutant $1: the pattern did not match"; exit 1; fi
    if ALLOC_LARGE_C="$M/m.c" sh scripts/alloc_large_difftest.sh "${ITER}" "${SEED}" \
           > "$M/out" 2>&1; then
        echo "mutant $1: NOT caught"; exit 1
    fi
    if ! grep -q '^DIFFERENCE\|ERROR: AddressSanitizer\|runtime error' "$M/out"; then
        cat "$M/out"; exit 1
    fi
    echo "mutant $1: caught: $(grep -m1 '^DIFFERENCE\|ERROR: AddressSanitizer\|runtime error' "$M/out")"
}
ITER=${1:-200000}
SEED=${2:-1}
mutant host-end-eq    's/if (r->host_end) {/if (r->host_end \&\& r->host_end != r->host_start) {/'
mutant schema-end-eq  's/if (r->schema_end) {/if (r->schema_end \&\& r->schema_end != r->schema_start) {/'
mutant too-long-gt    's/^\( *\)>= cscf->large_client_header_buffers.size)/\1> cscf->large_client_header_buffers.size)/'
mutant fit-ge         's/pos - old > b->end - b->start/pos - old >= b->end - b->start/'
mutant limit-le       's/hc->nbusy < cscf->large_client_header_buffers.num/hc->nbusy <= cscf->large_client_header_buffers.num/'
mutant no-uri-ext     's/r->uri_ext = new + (r->uri_ext - old);/;/'
mutant last-at-start  's/b->last = new + (r->header_in->pos - old);/b->last = new;/'
mutant crlf-no-last   's/r->header_in->last = r->header_in->start;/;/'
mutant free-not-moved 's/hc->free = cl->next;/;/'
mutant copy-short     's/ngx_memcpy(new, old, r->header_in->pos - old);/ngx_memcpy(new, old, r->header_in->pos - old - (r->header_in->pos != old));/'
mutant other-parser   's/^        r->header_name_start = new;$/        r->header_name_start = new; r->uri_ext = NULL;/'
echo "alloc_large_mutants: 11 mutants, all caught ($ITER iterations each, seed $SEED)"
