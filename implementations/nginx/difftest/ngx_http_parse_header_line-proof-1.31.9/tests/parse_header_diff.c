/* Differential test: verbatim nginx ngx_http_parse_header_line (orig_wrap,
 * built by scripts/parse_header_difftest.sh from the tarball, with the real
 * `invalid_header:1` bitfield) against c/ngx_http_parse_header_line.c
 * (new_wrap), which Verif_header.v verifies.  Header blocks are random over
 * an alphabet that hits every branch, fed in random chunks the way nginx
 * feeds a growing buffer: parse, and on NGX_AGAIN extend b->last and call
 * again with the saved state.  Every return value and every field of the
 * state is compared after every call. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct gstate {
    unsigned long  state, hash, idx;
    unsigned char  lc[32];
    long           hns, hne, hs, he, pos;
    unsigned       inv;
};

long orig_wrap(const unsigned char *, unsigned long, struct gstate *, int, unsigned long);
long new_wrap(const unsigned char *, unsigned long, struct gstate *, int, unsigned long);

static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static const char *pieces[] = {
    "a", "Z", "x", "-", "_", "0", "9", ":", " ", "\r", "\n", "\r\n", "/", "@", ".",
    "HTTP", "HTTP/1.1 200 OK", "Host", "Content-Type", "\x7f", "\x80", "\xff", "\t",
    "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa", "v", "=", "\"",
};

static int same(const struct gstate *a, const struct gstate *b)
{
    return a->state == b->state && a->hash == b->hash && a->idx == b->idx
        && memcmp(a->lc, b->lc, 32) == 0 && a->hns == b->hns && a->hne == b->hne
        && a->hs == b->hs && a->he == b->he && a->pos == b->pos && a->inv == b->inv;
}

int main(int argc, char **argv)
{
    long iters = argc > 1 ? atol(argv[1]) : 100000, calls = 0, ok = 0, done = 0, inval = 0;
    unsigned char *buf = malloc(4096);

    for (long it = 0; it < iters; it++) {
        size_t len = 0;
        int npieces = 1 + rnd() % 24;
        for (int j = 0; j < npieces; j++) {
            if (rnd() % 16 == 0) { buf[len++] = 0; continue; }       /* NUL */
            const char *pc = pieces[rnd() % (sizeof pieces / sizeof *pieces)];
            size_t pl = strlen(pc);
            memcpy(buf + len, pc, pl); len += pl;
        }
        int up = rnd() % 2;
        unsigned long au = rnd() % 3 == 0 ? 0 : (rnd() % 2 ? 1 : 1UL << 40);

        struct gstate g;
        memset(&g, 0, sizeof g);
        for (int j = 0; j < 32; j++) g.lc[j] = rnd();
        g.hns = g.hne = g.hs = g.he = -1;
        g.inv = rnd() % 2;
        g.hash = rnd();

        size_t last = 1 + rnd() % len;          /* data received so far */
        for (int step = 0; step < 200; step++) {
            struct gstate go = g, gn = g;
            long ro = orig_wrap(buf, last, &go, up, au);
            long rn = new_wrap(buf, last, &gn, up, au);
            calls++;
            if (ro != rn || !same(&go, &gn)) {
                printf("MISMATCH it=%ld step=%d rc %ld/%ld\n", it, step, ro, rn);
                return 1;
            }
            g = go;
            if (ro == 0) ok++;
            if (ro == 1) { done++; break; }
            if (ro == 14) { inval++; break; }
            if (ro == -2) {                       /* NGX_AGAIN: more data arrives */
                if (last == len) break;
                last += 1 + rnd() % (len - last);
            }
        }
    }
    printf("%ld calls, %ld NGX_OK, %ld HEADER_DONE, %ld INVALID: no difference\n",
           calls, ok, done, inval);
    return 0;
}
