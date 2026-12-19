/* Differential test: verbatim nginx ngx_http_parse_chunked (orig_wrap, built
 * by scripts/parse_chunked_difftest.sh from the tarball) against
 * c/ngx_http_parse_chunked.c (new_wrap), which Verif_chunked.v verifies.
 *
 * Two kinds of runs, both under ASan and UBSan:
 *  - streams: a random chunked body (valid chunks with sizes, extensions,
 *    trailers, mixed with corruptions: bad bytes, bare LF, huge sizes,
 *    leading zeros) fed in random pieces the way nginx feeds it: parse; on
 *    NGX_OK consume min(size, available) data bytes and lower ctx->size; on
 *    NGX_AGAIN append more; stop on NGX_DONE / NGX_ERROR;
 *  - single calls from a random saved state (0..12, also 13..15) and a
 *    random size in [0, NGX_MAX_OFF_T_VALUE].
 * After every call the return value, b->pos, ctx->state, ctx->size and
 * ctx->length (preset to a sentinel) are compared.  Each buffer is its own
 * malloc block of exactly the bytes given (ASan catches reads past last). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

long orig_wrap(unsigned char *, unsigned long, unsigned long, unsigned long *, long *, long *, unsigned long);
long new_wrap(unsigned char *, unsigned long, unsigned long, unsigned long *, long *, long *, unsigned long);

static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

#define MAXOFF 0x7fffffffffffffffL

static long calls, nok, ndone, nerr, nagain;

/* one call on a private copy of buf[0..n), both versions */
static long both(const unsigned char *src, unsigned long pos, unsigned long n,
                 unsigned long *state, long *size, long *length, unsigned long kt)
{
    unsigned char *b1 = malloc(n ? n : 1), *b2 = malloc(n ? n : 1);
    unsigned long s1 = *state, s2 = *state;
    long z1 = *size, z2 = *size, l1 = *length, l2 = *length, r1, r2;

    memcpy(b1, src, n); memcpy(b2, src, n);
    r1 = orig_wrap(b1, pos, n, &s1, &z1, &l1, kt);
    r2 = new_wrap(b2, pos, n, &s2, &z2, &l2, kt);
    calls++;
    if (r1 != r2 || s1 != s2 || z1 != z2 || l1 != l2 || memcmp(b1, src, n) || memcmp(b2, src, n)) {
        printf("MISMATCH after %ld calls: pos %lu n %lu state %lu size %ld kt %lu: "
               "rc/pos %ld/%ld state %lu/%lu size %ld/%ld length %ld/%ld\n",
               calls, pos, n, *state, *size, kt, r1, r2, s1, s2, z1, z2, l1, l2);
        exit(1);
    }
    free(b1); free(b2);
    *state = s1; *size = z1; *length = l1;
    switch ((r1 % 16) - 8) { case 0: nok++; break; case -4: ndone++; break; case -1: nerr++; break; default: nagain++; }
    return r1;
}

static size_t put(unsigned char *b, size_t L, const char *s) { size_t n = strlen(s); memcpy(b + L, s, n); return L + n; }

static size_t gen_body(unsigned char *b, size_t cap)
{
    size_t L = 0;
    int chunks = rnd() % 5;
    char tmp[64];
    for (int c = 0; c <= chunks && L + 200 < cap; c++) {
        long sz = c == chunks ? 0 : (long) (rnd() % 40);
        int r = rnd() % 32;
        if (r == 0) L = put(b, L, "0000000");                       /* leading zeros */
        if (r == 1) { sprintf(tmp, "%lx", (unsigned long) rnd()); L = put(b, L, tmp); }  /* huge */
        else if (r == 2) L = put(b, L, "7ffffffffffffff");
        else if (r == 3) L = put(b, L, "800000000000000");
        else { sprintf(tmp, rnd() % 2 ? "%lx" : "%lX", sz); L = put(b, L, tmp); }
        switch (rnd() % 6) { case 0: L = put(b, L, ";a=b"); break; case 1: L = put(b, L, " "); break;
                             case 2: L = put(b, L, "\t;x"); break; default: break; }
        L = put(b, L, rnd() % 16 ? "\r\n" : (rnd() % 2 ? "\n" : "\r"));
        if (sz) {
            for (long i = 0; i < sz; i++) b[L++] = rnd();
            L = put(b, L, rnd() % 16 ? "\r\n" : "x\n");
        } else {
            int t = rnd() % 3;
            while (t--) L = put(b, L, rnd() % 8 ? "X-T: v\r\n" : "X\n");
            L = put(b, L, "\r\n");
        }
        if (rnd() % 32 == 0) b[L++] = rnd();                         /* garbage */
    }
    return L;
}

int main(int argc, char **argv)
{
    long iters = argc > 1 ? atol(argv[1]) : 100000;
    static unsigned char body[8192];
    if (argc > 2) rs ^= (unsigned long long) atol(argv[2]) * 0x9e3779b97f4a7c15ULL;

    for (long it = 0; it < iters; it++) {
        if (it % 2 == 0) {                                   /* stream */
            size_t L = gen_body(body, sizeof body), have = 0, pos = 0;
            unsigned long state = 0, kt = rnd() % 4 == 0 ? (rnd() % 2 ? 1 : 1UL << 40) : 0;
            long size = 0, length = -12345;
            if (L == 0) continue;
            for (int guard = 0; guard < 10000; guard++) {
                if (have < L && (pos == have || rnd() % 2)) {     /* more input */
                    have += 1 + rnd() % 16; if (have > L) have = L;
                }
                long r = both(body, pos, have, &state, &size, &length, kt);
                long rc = (r % 16) - 8;
                pos = r / 16;
                if (rc == -4 || rc == -1) break;
                if (rc == 0) {                                    /* consume data */
                    long avail = (long) (have - pos), take = avail < size ? avail : size;
                    if (rnd() % 4 == 0 && take > 1) take = 1 + rnd() % take;
                    pos += take; size -= take;
                }
                if (rc == -2 && have == L) break;
            }
        } else {                                             /* random state */
            size_t n = 1 + rnd() % 24, pos = rnd() % (n + 1);
            static const char alpha[] = "0123456789abcdefABCDEFgG\r\n;; \t\x00\xff";
            for (size_t i = 0; i < n; i++) body[i] = rnd() % 4 ? alpha[rnd() % (sizeof alpha - 1)] : rnd();
            unsigned long state = rnd() % 16 == 0 ? 13 + rnd() % 3 : rnd() % 13;
            long size;
            switch (rnd() % 5) {
            case 0: size = 0; break;
            case 1: size = rnd() % 64; break;
            case 2: size = MAXOFF - rnd() % 20; break;
            case 3: size = 0x07ffffffffffffffL + (long) (rnd() % 3) - 1; break;
            default: size = (long) (rnd() >> 1); break;
            }
            long length = -12345;
            if (pos == n) pos = 0;
            both(body, pos, n, &state, &size, &length, rnd() % 2);
        }
    }
    printf("%ld calls (%ld OK, %ld AGAIN, %ld DONE, %ld ERROR), no difference\n",
           calls, nok, nagain, ndone, nerr);
    return 0;
}
