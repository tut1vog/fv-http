/* Differential test: verbatim nginx ngx_http_parse_status_line (orig_wrap,
 * built by scripts/status_line_difftest.sh from the tarball, with the real
 * 16-bit bitfields http_minor / http_major and the three `goto done`)
 * against c/ngx_http_parse_status_line.c (new_wrap), which
 * Verif_status_line.v verifies.
 *
 * Two kinds of runs, both under ASan and UBSan:
 *  - streams: a random status line (valid ones, and ones with a mutated
 *    prefix, long or zero version numbers, spaces between the digits of the
 *    code, 1..5 digits, missing reason phrase, NUL / CR / stray bytes, bare
 *    LF, missing line end), followed by header bytes, fed the way nginx
 *    feeds it: one buffer that grows by random pieces, a call after each
 *    piece, state kept across NGX_AGAIN.  In one run out of four the calls
 *    go on after NGX_OK / NGX_ERROR without resetting anything, as a caller
 *    with the bug of CVE-2026-42946 would;
 *  - single calls from a random saved state (0..12), random 16-bit version
 *    numbers, random code and count (0..3, near 2^64, anything),
 *    line_start and end NULL or in the buffer, and a position that keeps
 *    p - 2 and p - 1 in the buffer.
 * After every call the return value, b->pos, r->state, r->http_major,
 * r->http_minor and all six fields of *status are compared.  Each call
 * gets its own malloc block of exactly the bytes available (ASan catches
 * reads past last). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NOPTR (-0x7fffffffffffffffL - 1)
struct gstate {
    unsigned long  state, version, code, count;
    unsigned       major, minor;
    long           line_start, start, end, pos;
};

long orig_wrap(const unsigned char *, unsigned long, struct gstate *);
long new_wrap(const unsigned char *, unsigned long, struct gstate *);

static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static long calls, nok, nerr, nagain;

/* one call on a private copy of src[0..n), both versions */
static long both(const unsigned char *src, unsigned long n, struct gstate *g)
{
    unsigned char *b1 = malloc(n ? n : 1), *b2 = malloc(n ? n : 1);
    struct gstate g1 = *g, g2 = *g;
    long r1, r2;

    memcpy(b1, src, n); memcpy(b2, src, n);
    r1 = orig_wrap(b1, n, &g1);
    r2 = new_wrap(b2, n, &g2);
    calls++;
    if (r1 != r2 || g1.state != g2.state || g1.version != g2.version || g1.code != g2.code
        || g1.count != g2.count || g1.major != g2.major || g1.minor != g2.minor
        || g1.line_start != g2.line_start || g1.start != g2.start || g1.end != g2.end || g1.pos != g2.pos
        || memcmp(b1, src, n) || memcmp(b2, src, n))
    {
        printf("MISMATCH after %ld calls: n %lu pos %ld state %lu: rc %ld/%ld pos %ld/%ld "
               "state %lu/%lu major %u/%u minor %u/%u version %lu/%lu code %lu/%lu "
               "count %lu/%lu line_start %ld/%ld start %ld/%ld end %ld/%ld\n",
               calls, n, g->pos, g->state, r1, r2, g1.pos, g2.pos, g1.state, g2.state,
               g1.major, g2.major, g1.minor, g2.minor, g1.version, g2.version,
               g1.code, g2.code, g1.count, g2.count, g1.line_start, g2.line_start, g1.start, g2.start, g1.end, g2.end);
        exit(1);
    }
    free(b1); free(b2);
    *g = g1;
    if (r1 == 0) nok++; else if (r1 == -1) nerr++; else nagain++;
    return r1;
}

static size_t put(unsigned char *b, size_t L, const char *s) { size_t n = strlen(s); memcpy(b + L, s, n); return L + n; }
static size_t digits(unsigned char *b, size_t L, int n, int nonzero_first)
{
    for (int i = 0; i < n; i++) b[L++] = '0' + (i == 0 && nonzero_first ? 1 + rnd() % 9 : rnd() % 10);
    return L;
}
static size_t spaces(unsigned char *b, size_t L)
{
    switch (rnd() % 16) {
    case 0: return L;
    case 1: return put(b, L, "  ");
    case 2: return put(b, L, "   ");
    case 3: return put(b, L, "\t");
    default: return put(b, L, " ");
    }
}

static size_t gen_line(unsigned char *b)
{
    static const char *pre[] = { "HTTP", "HTTPS/", "http/", "H", "", "HTTP/ ", "HTP/", "XHTTP/", "HTTP//" };
    size_t L = 0;
    int r;

    if (rnd() % 12) L = put(b, L, "HTTP/"); else L = put(b, L, pre[rnd() % 9]);

    r = rnd() % 16;                                  /* major */
    if (r == 0) L = put(b, L, "0");
    else if (r == 1) L = digits(b, L, 2 + rnd() % 3, rnd() % 4);
    else if (r == 2) L = put(b, L, "999");
    else if (r == 3) { /* none */ }
    else L = put(b, L, rnd() % 4 ? "1" : "2");
    if (rnd() % 16) L = put(b, L, "."); else if (rnd() % 2) L = put(b, L, ",");
    r = rnd() % 16;                                  /* minor */
    if (r == 0) L = digits(b, L, 2 + rnd() % 3, 0);
    else if (r == 1) L = put(b, L, "999");
    else if (r == 2) { /* none */ }
    else L = put(b, L, rnd() % 2 ? "1" : "0");
    L = spaces(b, L);

    r = rnd() % 16;                                  /* code */
    if (r == 0) L = digits(b, L, 1 + rnd() % 5, 0);
    else if (r == 1) { L = digits(b, L, 1, 0); L = spaces(b, L); L = digits(b, L, 1, 0); L = spaces(b, L); L = digits(b, L, 1, 0); }
    else if (r == 2) { L = digits(b, L, 2, 0); L = spaces(b, L); L = digits(b, L, 1 + rnd() % 2, 0); }
    else if (r == 3) L = put(b, L, rnd() % 2 ? "000" : "999");
    else L = digits(b, L, 3, 1);

    switch (rnd() % 12) {                            /* after the code */
    case 0: break;
    case 1: L = put(b, L, ".1 "); break;
    case 2: L = put(b, L, "\t"); break;
    case 3: L = put(b, L, "x"); break;
    case 4: L = put(b, L, "."); break;
    default: L = put(b, L, " "); break;
    }
    for (int i = rnd() % 12; i > 0; i--) {           /* reason phrase */
        int c = rnd() % 32;
        b[L++] = c == 0 ? 0 : c == 1 ? '\r' : c == 2 ? rnd() : "OK Not Found"[rnd() % 12];
    }
    switch (rnd() % 12) {                            /* end of line */
    case 0: L = put(b, L, "\n"); break;
    case 1: L = put(b, L, "\r"); break;
    case 2: L = put(b, L, "\rX\n"); break;
    case 3: break;
    default: L = put(b, L, "\r\n"); break;
    }
    if (rnd() % 2) L = put(b, L, "Server: x\r\n\r\nbody");
    return L;
}

int main(int argc, char **argv)
{
    long iters = argc > 1 ? atol(argv[1]) : 1000000;
    static unsigned char line[256];
    if (argc > 2) rs ^= (unsigned long long) atol(argv[2]) * 0x9e3779b97f4a7c15ULL;

    for (long it = 0; it < iters; it++) {
        struct gstate g;
        if (it % 2 == 0) {                                   /* stream */
            size_t L = gen_line(line), have = 0;
            int sloppy = rnd() % 4 == 0;
            g.state = 0; g.version = 0xdeadbeef; g.code = 0; g.count = 0;
            g.major = rnd() % 4 ? 1 : rnd() & 0xffff; g.minor = rnd() % 4 ? 1 : rnd() & 0xffff;
            g.line_start = NOPTR; g.start = NOPTR; g.end = NOPTR; g.pos = 0;
            if (L == 0) continue;
            for (int guard = 0; guard < 1000; guard++) {
                long rc;
                if (have < L && ((size_t) g.pos == have || rnd() % 2)) {     /* more input */
                    have += rnd() % 8 ? 1 + rnd() % 6 : L; if (have > L) have = L;
                }
                rc = both(line, have, &g);
                if (rc != -2 && !sloppy) break;
                if ((size_t) g.pos >= L || (rc == -2 && have == L)) break;
                if (rc == -1) g.pos += (size_t) g.pos < have;     /* sloppy: skip a byte, go on */
                /* p - 2 / p - 1 must stay in the buffer in the states that form them */
                if ((g.state == 9 && g.pos < 2) || (g.state == 12 && g.pos < 1)) break;
            }
        } else {                                             /* random state */
            size_t n = 1 + rnd() % 24;
            static const char alpha[] = "0123456789HTP/.. \r\n\rO\x00\xff";
            for (size_t i = 0; i < n; i++) line[i] = rnd() % 5 ? alpha[rnd() % (sizeof alpha - 1)] : rnd();
            g.state = rnd() % 13;
            g.version = rnd();
            g.major = rnd() % 3 ? rnd() % 120 : rnd() & 0xffff;
            g.minor = rnd() % 3 ? rnd() % 120 : rnd() & 0xffff;
            switch (rnd() % 4) {
            case 0: g.code = 0; g.count = 0; break;
            case 1: g.code = rnd() % 100; g.count = rnd() % 4; break;
            case 2: g.code = ~0UL - rnd() % 100; g.count = ~0UL - rnd() % 3; break;
            default: g.code = rnd(); g.count = rnd() % 2 ? rnd() : 2; break;
            }
            g.line_start = rnd() % 2 ? NOPTR : (long) (rnd() % (n + 1));
            g.start = rnd() % 2 ? NOPTR : (long) (rnd() % (n + 1));
            g.end = rnd() % 2 ? NOPTR : (long) (rnd() % (n + 1));
            g.pos = rnd() % n;
            if (g.state == 9 && g.pos < 2) g.pos = 2 < n ? 2 : n;
            if (g.state == 12 && g.pos < 1) g.pos = 1 < n ? 1 : n;
            if (g.state == 8 && g.pos < 1) g.pos = 1 < n ? 1 : n;
            both(line, n, &g);
        }
    }
    printf("%ld calls (%ld OK, %ld AGAIN, %ld ERROR), no difference\n", calls, nok, nagain, nerr);
    return 0;
}
