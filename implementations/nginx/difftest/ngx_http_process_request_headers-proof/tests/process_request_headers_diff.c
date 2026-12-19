/* Driver of scripts/process_request_headers_difftest.sh: runs the verbatim
 * original ngx_http_process_request_headers (with the real
 * ngx_http_parse_header_line) and the verified copy (with the verified
 * copy of the parser) on the same scenarios, through the stubs of
 * tests/process_request_headers_wrap.c, and compares the traces: every call
 * of a callee with its arguments and result, the bytes each log line
 * prints, the request's fields when it ends or waits, the headers stored.
 * usage: diff [random-cases] [seed] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdarg.h>
#include <stdint.h>
#include "process_request_headers_io.h"

#if defined(__has_feature)
#  if __has_feature(address_sanitizer)
#    define ASAN 1
#  endif
#endif
#if defined(__SANITIZE_ADDRESS__)
#  define ASAN 1
#endif
#ifdef ASAN
void __asan_poison_memory_region(void const volatile *addr, size_t size);
void __asan_unpoison_memory_region(void const volatile *addr, size_t size);
#else
#define __asan_poison_memory_region(a, n) ((void) 0)
#define __asan_unpoison_memory_region(a, n) ((void) 0)
#endif

/* ---- arena ---- */
#define ARENA (8u << 20)
static unsigned char *arena;
static size_t top;

static void
arena_reset(void)
{
    __asan_unpoison_memory_region(arena, ARENA);
    memset(arena, 0, ARENA);
    __asan_poison_memory_region(arena, ARENA);
    top = 64;
}

void *
arena_alloc(size_t n)
{
    void *p;
    top = (top + 15) & ~(size_t) 15;
    if (top + n + 32 > ARENA) { fprintf(stderr, "arena full\n"); exit(2); }
    p = arena + top;
    __asan_unpoison_memory_region(p, n);
    top += n + 32;                       /* 32-byte poisoned red zone */
    return p;
}

void arena_poison(void *p, size_t n) { __asan_poison_memory_region(p, n); }

long
arena_off(const void *p)
{
    if (p == NULL) return -1;
    return (long) ((intptr_t) p - (intptr_t) arena);   /* may be anything for a stale pointer */
}

/* ---- trace ---- */
static char *tb;
static size_t tlen, tcap;

void
tr(const char *fmt, ...)
{
    va_list ap;
    int n;
    for (;;) {
        va_start(ap, fmt);
        n = vsnprintf(tb + tlen, tcap - tlen, fmt, ap);
        va_end(ap);
        if ((size_t) n < tcap - tlen) { tlen += n; return; }
        tcap = tcap * 2 + n + 1024;
        tb = realloc(tb, tcap);
    }
}

void
tr_bytes(const unsigned char *p, size_t n)
{
    size_t i;
    for (i = 0; i < n; i++) {
        if (p[i] >= 0x21 && p[i] < 0x7f && p[i] != '\\') tr("%c", p[i]);
        else tr("\\%02x", p[i]);
    }
}

/* ---- Finding 1 ---- */
long f1_before, f1_other_buf, f1_after, f1_calls, f1_scen;
static int f1_hit;
void f1_note(int kind)
{
    if (kind == 0) f1_before++; else if (kind == 1) f1_other_buf++; else f1_after++;
    f1_hit |= 1 << kind;
}

/* ---- runs ---- */
static char *otr, *ntr;
static long ncase, nfail;
static char f1_example[3][4096];

static void
show(const struct scen *s, FILE *f)
{
    int i;
    fprintf(f, "client=%zu large=%zux%d max=%ld ign=%ld und=%ld fail alloc=%d push=%d pn=%d h=%d prh=%d tmo=%d eof=%d host_switch=%d\n  in=\"",
            s->client_size, s->large_size, s->large_num, s->max_headers, s->ignore_invalid,
            s->underscores, s->alloc_fail_at, s->push_fail_at, s->pnalloc_fail_at,
            s->handler_fail_at, s->prh_fail, s->timeout_at, s->eof, s->host_switch);
    for (i = 0; i < (int) s->len; i++) {
        unsigned char c = s->in[i];
        if (c == '\r') fputs("\\r", f); else if (c == '\n') fputs("\\n", f);
        else if (c >= 0x20 && c < 0x7f && c != '\\' && c != '"') fputc(c, f);
        else fprintf(f, "\\x%02x", c);
    }
    fprintf(f, "\"\n  cuts=");
    for (i = 0; i < s->ncuts; i++) fprintf(f, "%zu%s", s->cuts[i], i + 1 < s->ncuts ? "," : "");
    fprintf(f, "\n");
}

static void
run(const struct scen *s)
{
    int k;
    ncase++;
    arena_reset(); tlen = 0; f1_hit = 0;
    orig_wrap_run(s);
    otr = realloc(otr, tlen + 1); memcpy(otr, tb, tlen); otr[tlen] = 0;
    for (k = 0; k < 3; k++)
        if ((f1_hit >> k & 1) && !f1_example[k][0]) {
            FILE *f = fmemopen(f1_example[k], sizeof(f1_example[k]) - 1, "w");
            show(s, f); fclose(f);
        }
    if (f1_hit) f1_scen++;
    arena_reset(); tlen = 0;
    {   /* the stub notes Finding 1 in both runs: count the original's */
        long b2 = f1_before, o2 = f1_other_buf, a2 = f1_after, c2 = f1_calls;
        new_wrap_run(s);
        f1_before = b2; f1_other_buf = o2; f1_after = a2; f1_calls = c2;
    }
    if (tlen != strlen(otr) || memcmp(otr, tb, tlen) != 0) {
        nfail++;
        if (nfail <= 3) {
            fprintf(stderr, "DIVERGENCE\n"); show(s, stderr);
            tb[tlen] = 0;
            fprintf(stderr, "--- original\n%s--- copy\n%.*s", otr, (int) tlen, tb);
        }
    }
}

static int verbose_case;
static void
run_show(const struct scen *s)
{
    run(s);
    if (verbose_case) { show(s, stdout); printf("%s", otr); }
}

/* ---- scenarios ---- */
static struct scen base(const unsigned char *in, size_t len)
{
    struct scen s;
    memset(&s, 0, sizeof s);
    s.in = in; s.len = len;
    s.client_size = 1024; s.large_size = 8192; s.large_num = 4;
    s.max_headers = 1000; s.ignore_invalid = 1; s.underscores = 0;
    return s;
}

static size_t cutbuf[1 << 16];

static void
one(struct scen s)
{
    size_t c1 = s.len;
    s.cuts = &c1; s.ncuts = 1;
    run(&s);
}

/* every split in two, and byte by byte */
static void
splits(struct scen s)
{
    size_t i, c[2];
    one(s);
    for (i = 1; i < s.len; i++) {
        c[0] = i; c[1] = s.len;
        s.cuts = c; s.ncuts = 2; run(&s);
    }
    if (s.len <= sizeof cutbuf / sizeof cutbuf[0]) {
        for (i = 0; i < s.len; i++) cutbuf[i] = i + 1;
        s.cuts = cutbuf; s.ncuts = (int) s.len; run(&s);
    }
}

/* every combination of the configuration and callee behaviours */
static void
grid(const char *txt)
{
    const unsigned char *in = (const unsigned char *) txt;
    size_t len = strlen(txt);
    struct scen s = base(in, len);
    long ign, und;
    int f, client;
    static const size_t clients[] = { 1024, 17, 18, 20, 24, 32, 40, 64 };
    static const size_t larges[] = { 8192, 8, 16, 24, 32, 64 };
    for (ign = 0; ign < 2; ign++) for (und = 0; und < 2; und++) {
        s = base(in, len); s.ignore_invalid = ign; s.underscores = und;
        splits(s);
        s.eof = 1; one(s); s.eof = 0;
        for (f = 1; f <= 6; f++) {
            struct scen t = s;
            t.push_fail_at = f; one(t); t = s;
            t.pnalloc_fail_at = f; one(t); t = s;
            t.handler_fail_at = f; one(t); t = s;
            t.max_headers = f - 1; one(t); t = s;
            t.timeout_at = f; t.cuts = NULL; splits(t);
        }
        s.prh_fail = 1; one(s); s.prh_fail = 0;
        s.host_switch = 1; splits(s); s.host_switch = 0;
        for (client = 0; client < 8; client++) {
            int l, n;
            for (l = 0; l < 6; l++) for (n = 0; n <= 3; n++) {
                struct scen t = s;
                t.client_size = clients[client]; t.large_size = larges[l]; t.large_num = n;
                one(t);
                t.alloc_fail_at = 1; one(t); t.alloc_fail_at = 2; one(t);
                t.alloc_fail_at = 0;
                if (len < 200) splits(t);
            }
        }
    }
}

static const char *fixed[] = {
    "\r\n",
    "\n",
    "Host: example.com\r\n\r\n",
    "Host: a\r\nUser-Agent: x y \r\nAccept: */*\r\n\r\n",
    "host: a\nX-Foo:   bar  \n\n",
    "Content-Length: 5\r\nTransfer-Encoding: chunked\r\nCookie: a=b\r\nCookie: c=d\r\n\r\n",
    "A: b\r\nXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXXX: v\r\n\r\n",
    "a.b: c\r\n\r\n",
    "X_Y: z\r\nHo_st: q\r\n\r\n",
    "Bad Name: x\r\nok: y\r\n\r\n",
    "@: x\r\n\r\n",
    ": empty name\r\n\r\n",
    "NoColon\r\n\r\n",
    "Host: a\rb\r\n\r\n",
    "Host: a\x00b\r\n\r\n",
    "Na\x00me: v\r\n\r\n",
    "Host\r\n\r\n",
    "Host:\r\n\r\n",
    "Host:  \r\n\r\n",
    "X: a\r\n \r\n\r\n",
    "\r\r\n",
    "HTTP/1.1 200 OK\r\n\r\n",
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijk: long-name-over-32\r\nabcdefghijklmnopqrstuvwxyz0123456: v\r\n\r\n",
    "A: 1\r\nB: 2\r\nC: 3\r\nD: 4\r\nE: 5\r\nF: 6\r\nG: 7\r\n\r\n",
    "Host: a\r\nHost: b\r\n\r\n",
    "UPPER-CASE: V\r\nMiXeD-cAsE: v\r\n\r\n",
    "X-Long-Value: 0123456789012345678901234567890123456789012345678901234567890123456789\r\n\r\n",
    "A:b\r\nC :d\r\n\r\n",
    "\x80\x81: high\r\n\r\n",
    "Host: a\r\nX\x7fY: del\r\n\r\n",
};

/* random header blocks from a small alphabet that hits every parser state */
static unsigned long long rs;
static unsigned rnd(void) { rs = rs * 6364136223846793005ULL + 1442695040888963407ULL; return (unsigned) (rs >> 33); }

static void
random_cases(long n)
{
    static const char alpha[] = "aZ-_:  \t\r\n\n.\x00\x80Hh/";
    static const char *names[] = { "Host", "content-length", "User-Agent", "X-a", "x_y", "a.b", "COOKIE", "Connection", "" };
    unsigned char in[600];
    size_t cuts[600];
    long i;
    for (i = 0; i < n; i++) {
        size_t len = 0, k;
        struct scen s;
        int lines = rnd() % 8, l;
        for (l = 0; l < lines && len < 500; l++) {
            const char *nm = names[rnd() % 9];
            size_t vl = rnd() % 40;
            if (rnd() % 4 == 0) { size_t m = rnd() % 60; while (m-- && len < 500) in[len++] = alpha[rnd() % (sizeof alpha - 1)]; }
            else {
                memcpy(in + len, nm, strlen(nm)); len += strlen(nm);
                if (rnd() % 3 == 0) { size_t m = rnd() % 50; while (m-- && len < 500) in[len++] = 'n'; }
                in[len++] = ':';
                while (vl-- && len < 520) in[len++] = rnd() % 10 ? 'v' : alpha[rnd() % (sizeof alpha - 1)];
                if (rnd() % 2) in[len++] = '\r';
                in[len++] = '\n';
            }
        }
        if (rnd() % 4) { if (rnd() % 2) in[len++] = '\r'; in[len++] = '\n'; }
        s = base(in, len);
        s.ignore_invalid = rnd() % 2; s.underscores = rnd() % 2;
        s.client_size = 17 + rnd() % 80;
        s.large_size = 4 + rnd() % 100; s.large_num = rnd() % 5;
        if (rnd() % 8 == 0) s.alloc_fail_at = 1 + rnd() % 3;
        if (rnd() % 8 == 0) s.push_fail_at = 1 + rnd() % 4;
        if (rnd() % 8 == 0) s.pnalloc_fail_at = 1 + rnd() % 4;
        if (rnd() % 8 == 0) s.handler_fail_at = 1 + rnd() % 3;
        if (rnd() % 16 == 0) s.timeout_at = 1 + rnd() % 4;
        if (rnd() % 8 == 0) s.max_headers = rnd() % 5;
        s.prh_fail = rnd() % 4 == 0; s.eof = rnd() % 4 == 0; s.host_switch = rnd() % 3 == 0;
        k = 0;
        { size_t at = 0; while (at < len) { at += 1 + rnd() % (rnd() % 2 ? 3 : 40); if (at > len) at = len; cuts[k++] = at; } }
        s.cuts = cuts; s.ncuts = (int) k;
        if (len == 0) { s.ncuts = 0; }
        run(&s);
    }
}

int
main(int argc, char **argv)
{
    long nrand = argc > 1 ? atol(argv[1]) : 200000;
    size_t i;
    arena = malloc(ARENA);
    tcap = 1 << 20; tb = malloc(tcap);
    rs = argc > 2 ? strtoull(argv[2], NULL, 0) : 1;

    for (i = 0; i < sizeof fixed / sizeof fixed[0]; i++) grid(fixed[i]);
    printf("grid: %ld cases, %ld divergences\n", ncase, nfail);
    random_cases(nrand);
    printf("total: %ld cases (%ld random, seed %llu), %ld divergences\n",
           ncase, nrand, argc > 2 ? strtoull(argv[2], NULL, 0) : 1ULL, nfail);

    printf("\nFinding 1: alloc(r, 0) with r->state != 0: %ld calls; stale pointers: "
           "%ld before header_name_start in the same buffer, %ld in another buffer, %ld past pos; "
           "%ld runs\n", f1_calls, f1_before, f1_other_buf, f1_after, f1_scen);
    if (f1_example[0][0]) printf("  first run with a pointer before header_name_start:\n  %s", f1_example[0]);
    if (f1_example[1][0]) printf("  first run with a pointer in another buffer:\n  %s", f1_example[1]);
    if (f1_example[2][0]) printf("  first run with a pointer past pos:\n  %s", f1_example[2]);

    /* Finding 1, the minimal input; Finding 2: the trace of the original */
    {
        static const char f1in[] = "A: b\r\nXXXXXXXXXX";
        struct scen s = base((const unsigned char *) f1in, strlen(f1in));
        size_t c = s.len;
        s.cuts = &c; s.ncuts = 1; s.client_size = 32; s.large_size = 64;
        printf("\nFinding 1, client_header_buffer_size 32, bytes after the request line \"A: b\\r\\nXXXXXXXXXX\":\n");
        run(&s);
        printf("%s", otr);
    }
    {
        static const char f2in[] = "a.b: c\r\n\r\n";
        struct scen s = base((const unsigned char *) f2in, strlen(f2in));
        size_t c = s.len;
        unsigned long k = 0; const char *p;
        s.cuts = &c; s.ncuts = 1; s.ignore_invalid = 0;
        printf("\nFinding 2, ignore_invalid_headers off, \"a.b: c\\r\\n\\r\\n\":\n");
        run(&s);
        printf("%s", otr);
        for (p = "a.b"; *p; p++) k = k * 31 + (unsigned char) *p;
        printf("ngx_hash_key_lc(\"a.b\") = %lu; ", k);
        k = 0; for (p = "ab"; *p; p++) k = k * 31 + (unsigned char) *p;
        printf("ngx_hash_key_lc(\"ab\") = %lu\n", k);
    }
    {
        /* Observation 3: the buffer fills exactly at the end of a line and
         * no large buffer is left: the 494 log prints from the stale
         * header_name_start, the previous (already stored) line. */
        static const char o3in[] = "A: b\r\nC: ddddd\r\nE: f\r\n\r\n";
        struct scen s = base((const unsigned char *) o3in, strlen(o3in));
        size_t c = s.len;
        s.cuts = &c; s.ncuts = 1; s.client_size = 32; s.large_num = 0;
        printf("\nObservation 3, client_header_buffer_size 32, no large buffer, "
               "\"A: b\\r\\nC: ddddd\\r\\nE: f\\r\\n\\r\\n\":\n");
        run(&s);
        printf("%s", otr);
    }
    {
        /* Observation 4: the parser skips only SP around a value, so a
         * value keeps the HTAB before and after it. */
        static const char o4in[] = "A:\tb\t\r\n\r\n";
        struct scen s = base((const unsigned char *) o4in, strlen(o4in));
        size_t c = s.len;
        s.cuts = &c; s.ncuts = 1;
        printf("\nObservation 4, \"A:\\tb\\t\\r\\n\\r\\n\":\n");
        run(&s);
        printf("%s", otr);
    }
    printf("\n%ld cases, %ld divergences\n", ncase, nfail);
    return nfail != 0;
}
