/* Differential test: verbatim nginx ngx_http_parse_request_line, built by
 * scripts/request_line_difftest.sh from the tarball with the real bitfields,
 * the seven `goto done` and `switch (p - m)`, in both variants of the
 * ngx_str3_cmp ... ngx_str9cmp macros (orig_wrap: byte-wise; orig32_wrap:
 * uint32_t loads, the x86 variant), against c/ngx_http_parse_request_line.c
 * (new_wrap), which Verif_request_line.v verifies.
 *
 * Two kinds of runs, all under ASan and UBSan:
 *  - streams: a random request line (all methods, near misses, unknown and
 *    invalid ones; origin, absolute and authority form; dots, slashes, %,
 *    +, #, ?, control and high bytes in the URI; versions 0.9 to 2.0 with
 *    one to four minor digits; CR LF, LF, CR, nothing), fed the way nginx
 *    feeds it: one buffer that grows by random pieces, a call after each
 *    piece, state kept across NGX_AGAIN;
 *  - single calls from a random saved state (0..26) and random fields, with
 *    the pointers the function reads where its contract wants them
 *    (SpecRequestLine.safe).
 * After every call the return value, b->pos and every field of *r are
 * compared between the three versions.  Each call gets its own malloc block
 * of exactly the bytes available, so ASan catches a read past b->last.
 *
 * One exception, which is findings/ngx_http_parse_request_line-cex-method-overread: for a
 * six-letter method that starts with "DELE" or "UNLO", the uint32_t variant
 * loads m[4..7], and m[7] is the byte after the space that ends the method.
 * When that space is the last byte of the buffer, the load reads one byte
 * past b->last.  The harness gives orig32_wrap one byte more in exactly this
 * case and counts the cases.  `request_line_diff overread` runs that call
 * without the extra byte (ASan aborts; the script checks that it does). */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define NOPTR (-0x7fffffffffffffffL - 1)
struct gstate {
    unsigned long  state, method, version, hplen;
    unsigned       major, minor, cx, qu, pl, em;
    long           rs, me, ss, se, hs, he, us, ue, ux, as, re, hp, pos;
};

long orig_wrap(const unsigned char *, unsigned long, struct gstate *);
long orig32_wrap(const unsigned char *, unsigned long, struct gstate *);
long new_wrap(const unsigned char *, unsigned long, struct gstate *);

static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

static long calls, nok, nagain, nerr[14], nover;

static int same(const struct gstate *a, const struct gstate *b)
{
    return a->state == b->state && a->method == b->method && a->version == b->version
        && a->hplen == b->hplen && a->major == b->major && a->minor == b->minor
        && a->cx == b->cx && a->qu == b->qu && a->pl == b->pl && a->em == b->em
        && a->rs == b->rs && a->me == b->me && a->ss == b->ss && a->se == b->se
        && a->hs == b->hs && a->he == b->he && a->us == b->us && a->ue == b->ue
        && a->ux == b->ux && a->as == b->as && a->re == b->re && a->hp == b->hp
        && a->pos == b->pos;
}

static void show(const char *name, long rc, const struct gstate *g)
{
    printf("  %-6s rc %ld pos %ld state %lu method %lu version %lu major %u minor %u flags %u%u%u%u\n"
           "         rs %ld me %ld ss %ld se %ld hs %ld he %ld us %ld ue %ld ux %ld as %ld re %ld hp %ld\n",
           name, rc, g->pos, g->state, g->method, g->version, g->major, g->minor,
           g->cx, g->qu, g->pl, g->em, g->rs, g->me, g->ss, g->se, g->hs, g->he,
           g->us, g->ue, g->ux, g->as, g->re, g->hp);
}

/* one call on private copies of src[0..n), all three versions */
static long both(const unsigned char *src, unsigned long n, struct gstate *g)
{
    unsigned char *b1 = malloc(n ? n : 1), *b2 = malloc(n ? n : 1), *b3;
    struct gstate g1 = *g, g2 = *g, g3 = *g;
    long r1, r2, r3;
    int over;

    memcpy(b1, src, n); memcpy(b2, src, n);
    r2 = new_wrap(b2, n, &g2);
    r1 = orig_wrap(b1, n, &g1);
    /* the known read past b->last of the uint32_t variant (see above):
     * this call saw the space after a six-letter method at the last byte */
    over = n >= 7 && g2.me == (long) n - 2 && g2.rs == (long) n - 7 && g->pos <= (long) n - 1
           && src[n - 1] == ' '
           && (memcmp(src + n - 7, "DELE", 4) == 0 || memcmp(src + n - 7, "UNLO", 4) == 0);
    nover += over;
    b3 = malloc((n ? n : 1) + over);
    memcpy(b3, src, n);
    r3 = orig32_wrap(b3, n, &g3);
    calls++;
    if (r1 != r2 || r3 != r2 || !same(&g1, &g2) || !same(&g3, &g2)
        || memcmp(b1, src, n) || memcmp(b2, src, n) || memcmp(b3, src, n))
    {
        printf("MISMATCH after %ld calls: n %lu\n", calls, n);
        show("before", 0, g);
        show("orig", r1, &g1); show("orig32", r3, &g3); show("new", r2, &g2);
        printf("  bytes:");
        for (unsigned long i = 0; i < n; i++) printf(" %02x", src[i]);
        printf("\n");
        exit(1);
    }
    free(b1); free(b2); free(b3);
    *g = g2;
    if (r2 == 0) nok++; else if (r2 == -2) nagain++; else if (r2 >= 10 && r2 <= 13) nerr[r2]++;
    else { printf("unexpected rc %ld\n", r2); exit(1); }
    return r2;
}

static size_t put(unsigned char *b, size_t L, const char *s) { size_t n = strlen(s); memcpy(b + L, s, n); return L + n; }

static const char *methods[] = { "GET", "PUT", "POST", "COPY", "MOVE", "LOCK", "HEAD", "MKCOL", "PATCH",
    "TRACE", "DELETE", "UNLOCK", "OPTIONS", "CONNECT", "PROPFIND", "PROPPATCH" };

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

static size_t gen_method(unsigned char *b, size_t L)
{
    size_t s = L, n;
    switch (rnd() % 16) {
    case 0: case 1:                                  /* a near miss */
        L = put(b, L, methods[rnd() % 16]); n = L - s;
        switch (rnd() % 4) {
        case 0: b[s + rnd() % n] = 'A' + rnd() % 26; break;
        case 1: L--; break;
        case 2: b[L++] = 'A' + rnd() % 26; break;
        default: b[s + rnd() % n] ^= 0x20; break;
        }
        return L;
    case 2:                                          /* any method characters */
        for (n = 1 + rnd() % 10; n > 0; n--) b[L++] = "ABCDEFGHIJKLMNOPQRSTUVWXYZ_-"[rnd() % 28];
        return L;
    case 3: return put(b, L, rnd() % 2 ? "get" : "Get");
    case 4:                                          /* six letters, first four of DELETE / UNLOCK */
        L = put(b, L, rnd() % 2 ? "DELE" : "UNLO");
        b[L++] = 'A' + rnd() % 26; b[L++] = 'A' + rnd() % 26;
        return L;
    case 5:                                          /* any bytes */
        for (n = rnd() % 6; n > 0; n--) b[L++] = rnd();
        return L;
    case 6: return put(b, L, "CONNECT");
    default: return put(b, L, methods[rnd() % 16]);
    }
}

static size_t gen_path(unsigned char *b, size_t L, int n)
{
    static const char *seg[] = { "/", "/", "a", "bc", ".", "..", "/.", "/..", "//", "%", "%2e", "%2F",
        "+", "#", "?", "?x=1", ".html", "index", "\\", "~", "\x80", "\xff", "\x7f", "\x01", "*", ":",
        ";", "@", "\"", "<", "a.b.c", "/./", "/../" };
    while (n-- > 0) {
        if (rnd() % 24 == 0) b[L++] = rnd();
        else L = put(b, L, seg[rnd() % (sizeof seg / sizeof seg[0])]);
    }
    return L;
}

static size_t gen_host(unsigned char *b, size_t L)
{
    static const char *host[] = { "host", "example.com", "a..b", "A-b.C", "", ".", "ho_st", "[::1]",
        "[v1.x!$&'()*+,;=~_-]", "[", "[]", "[a]b", "1.2.3.4", "a%20b", "x@y" };
    static const char *port[] = { "", "", ":80", ":", ":443", ":99999", ":8a", ":0080" };
    L = put(b, L, host[rnd() % (sizeof host / sizeof host[0])]);
    return put(b, L, port[rnd() % 8]);
}

/* a well-formed request line (most of them are accepted) */
static size_t gen_clean(unsigned char *b)
{
    static const char *seg[] = { "a", "bc", "index", ".html", "a.b", "+", "x-y_z", "%41", "~u", "1" };
    static const char *host[] = { "host", "example.com", "A-b.C", "[::1]", "1.2.3.4", "h" };
    static const char *ver[] = { "HTTP/1.1", "HTTP/1.1", "HTTP/1.0", "HTTP/1.9", "HTTP/1.999", "HTTP/1.01" };
    size_t L = 0;
    int n, r = rnd() % 16;

    L = put(b, L, r == 0 ? "CONNECT" : r == 1 ? "M-SEARCH" : methods[rnd() % 16]);
    L = put(b, L, rnd() % 8 ? " " : "   ");
    if (r == 0) {                                         /* authority form */
        L = put(b, L, host[rnd() % 6]);
        L = put(b, L, rnd() % 2 ? ":443" : ":8080");
    } else {
        if (rnd() % 4 == 0) {                             /* absolute form */
            L = put(b, L, rnd() % 2 ? "http://" : "https://");
            L = put(b, L, host[rnd() % 6]);
            if (rnd() % 2) L = put(b, L, rnd() % 2 ? ":80" : ":");
        } else {
            b[L++] = '/';
        }
        if (b[L - 1] == '/' || rnd() % 2) {
            if (b[L - 1] != '/') b[L++] = '/';
            for (n = rnd() % 5; n > 0; n--) {
                L = put(b, L, seg[rnd() % 10]);
                if (rnd() % 2) b[L++] = '/';
            }
        }
        if (rnd() % 4 == 0) L = put(b, L, rnd() % 2 ? "?a=b&c=d" : "?x#y");
    }
    if (rnd() % 8 || r == 0) { L = put(b, L, " "); L = put(b, L, ver[rnd() % 6]); }
    if (rnd() % 8 == 0) L = put(b, L, "  ");
    L = put(b, L, rnd() % 4 ? "\r\n" : "\n");
    if (rnd() % 2) L = put(b, L, "Host: x\r\n\r\n");
    return L;
}

static size_t gen_line(unsigned char *b)
{
    static const char *scheme[] = { "http", "https", "HTTP", "h2+x.-", "1http", "h", "ws" };
    static const char *sep[] = { "://", "://", "://", "://", ":/", ":", "//", ":///" };
    static const char *ver[] = { "HTTP/1.1", "HTTP/1.1", "HTTP/1.1", "HTTP/1.0", "HTTP/1.9", "HTTP/1.999",
        "HTTP/1.1000", "HTTP/2.0", "HTTP/0.9", "HTTP/10.1", "HTTP/1.", "HTTP/1", "HTTX/1.1", "http/1.1",
        "HTTP/1.01", "HTTP/1.1 ", "HTTP/1.1  x", "HTTP/01.1", "HTTP/1..1", "HTTP/", "HTT", "H" };
    size_t L = 0;
    int r;

    if (rnd() % 8 == 0)
        for (r = rnd() % 5; r > 0; r--) b[L++] = rnd() % 2 ? '\r' : '\n';
    L = gen_method(b, L);
    L = spaces(b, L);

    switch (rnd() % 8) {                                  /* request target */
    case 0: case 1: case 2: case 3:
        if (rnd() % 16) b[L++] = '/';
        L = gen_path(b, L, rnd() % 8);
        break;
    case 4: case 5:
        L = put(b, L, scheme[rnd() % 7]);
        L = put(b, L, sep[rnd() % 8]);
        L = gen_host(b, L);
        switch (rnd() % 4) {
        case 0: break;
        case 1: L = put(b, L, "?a=b"); break;
        default: b[L++] = '/'; L = gen_path(b, L, rnd() % 6); break;
        }
        break;
    case 6:
        L = gen_host(b, L);
        if (rnd() % 8 == 0) L = gen_path(b, L, 1);
        break;
    default:
        for (r = rnd() % 6; r > 0; r--) b[L++] = rnd();
        break;
    }

    r = rnd() % 16;                                       /* version */
    if (r == 0) { /* HTTP/0.9 */ }
    else if (r == 1) L = spaces(b, L);
    else { L = spaces(b, L); L = put(b, L, ver[rnd() % (sizeof ver / sizeof ver[0])]); }
    if (rnd() % 12 == 0) L = spaces(b, L);

    switch (rnd() % 12) {                                 /* end of line */
    case 0: L = put(b, L, "\n"); break;
    case 1: L = put(b, L, "\r"); break;
    case 2: L = put(b, L, "\rX\n"); break;
    case 3: break;
    default: L = put(b, L, "\r\n"); break;
    }
    if (rnd() % 2) L = put(b, L, "Host: x\r\n\r\n");
    return L;
}

static long anyptr(size_t n) { return rnd() % 3 ? NOPTR : (long) (rnd() % (n + 1)); }

int main(int argc, char **argv)
{
    long iters;
    static unsigned char line[512];

    if (argc > 1 && strcmp(argv[1], "overread") == 0) {
        /* findings/ngx_http_parse_request_line-cex-method-overread at unit level: the buffer
         * ends with the space after a six-letter method; the uint32_t
         * variant loads m[4..7].  ASan aborts here. */
        static const char req[] = "DELETE ";
        unsigned char *b = malloc(7);
        struct gstate g;
        memset(&g, 0, sizeof g);
        g.method = 1;
        g.rs = g.me = g.ss = g.se = g.hs = g.he = g.us = g.ue = g.ux = g.as = g.re = g.hp = NOPTR;
        memcpy(b, req, 7);
        printf("byte-wise variant: rc %ld\n", orig_wrap(b, 7, &g));
        fflush(stdout);
        memset(&g, 0, sizeof g);
        g.method = 1;
        g.rs = g.me = g.ss = g.se = g.hs = g.he = g.us = g.ue = g.ux = g.as = g.re = g.hp = NOPTR;
        printf("uint32_t variant: rc %ld (no ASan report)\n", orig32_wrap(b, 7, &g));
        return 0;
    }

    iters = argc > 1 ? atol(argv[1]) : 1000000;
    if (argc > 2) rs ^= (unsigned long long) atol(argv[2]) * 0x9e3779b97f4a7c15ULL;

    for (long it = 0; it < iters; it++) {
        struct gstate g;
        if (it % 2 == 0) {                                   /* stream */
            size_t L = rnd() % 3 ? gen_line(line) : gen_clean(line), have = 0;
            memset(&g, 0, sizeof g);
            g.state = 0; g.method = 1; g.version = 0xdeadbeef; g.hplen = 77;
            g.major = rnd() % 8 ? 0 : rnd() & 0xffff; g.minor = rnd() % 8 ? 0 : rnd() & 0xffff;
            g.rs = g.me = g.ss = g.se = g.hs = g.he = g.us = g.ue = g.ux = g.as = g.re = g.hp = NOPTR;
            g.pos = 0;
            if (L == 0) continue;
            for (int guard = 0; guard < 1000; guard++) {
                long rc;
                if (have < L && ((size_t) g.pos == have || rnd() % 2)) {     /* more input */
                    have += rnd() % 8 ? 1 + rnd() % 6 : L; if (have > L) have = L;
                }
                rc = both(line, have, &g);
                if (rc != -2) break;
                if (have == L) break;
            }
        } else {                                             /* random state */
            size_t n = 1 + rnd() % 24;
            static const char alpha[] = "GETPOSDLUNCK /.:[]?#%+-_19HTP/\r\n ax\x00\xff";
            for (size_t i = 0; i < n; i++) line[i] = rnd() % 6 ? alpha[rnd() % (sizeof alpha - 1)] : rnd();
            if (rnd() % 4 == 0) {                            /* a method at the start */
                size_t m = gen_method(line, 0);
                if (m < n) line[m] = ' ';
            }
            memset(&g, 0, sizeof g);
            g.state = rnd() % 27;
            g.version = rnd(); g.hplen = rnd();
            g.method = rnd() % 4 == 0 ? 0x10000 : rnd() % 4 == 0 ? rnd() : 1UL << (rnd() % 17);
            g.major = rnd() % 3 ? rnd() % 3 : rnd() % 2 ? 6550 + rnd() % 8 : rnd() & 0xffff;
            g.minor = rnd() % 3 ? rnd() % 120 : rnd() & 0xffff;
            g.cx = rnd() % 2; g.qu = rnd() % 2; g.pl = rnd() % 2; g.em = rnd() % 2;
            g.rs = anyptr(n); g.me = anyptr(n); g.ss = anyptr(n); g.se = anyptr(n); g.hs = anyptr(n);
            g.he = anyptr(n); g.us = anyptr(n); g.ue = anyptr(n); g.ux = anyptr(n); g.as = anyptr(n);
            g.re = anyptr(n); g.hp = anyptr(n);
            g.pos = rnd() % (n + 1);
            /* SpecRequestLine.safe */
            if (g.state == 1) {                              /* sw_method: request_start before pos */
                if (g.pos == 0) g.pos = 1;
                g.rs = rnd() % g.pos;
                if (rnd() % 2) g.rs = 0;
            }
            if (g.state >= 4 && g.state <= 12 && g.method != 0x10000) {   /* schema_end before pos */
                if (g.pos == 0) g.pos = 1;
                g.se = rnd() % g.pos;
            }
            if (g.state == 26 && g.pos == 0) g.pos = 1;      /* sw_almost_done: p - 1 */
            both(line, n, &g);
        }
    }
    printf("%ld calls (%ld OK, %ld AGAIN, %ld/%ld/%ld/%ld rc 10/11/12/13), no difference; "
           "%ld calls where the uint32_t variant reads one byte past last\n",
           calls, nok, nagain, nerr[10], nerr[11], nerr[12], nerr[13], nover);
    return 0;
}
