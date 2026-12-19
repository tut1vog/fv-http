/* Differential test of the header handlers (scripts/header_handlers_difftest.sh):
 * random request states and lines, run through the verbatim originals and
 * through the verified copies, compared field by field.  Then the
 * counterexample of ngx_http_process_connection on the originals: a line
 * "Connection: close", then "Connection: keep-alive", leaves KEEP_ALIVE.
 * usage: diff [cases] [seed] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "header_handlers_io.h"

static unsigned long long rs;
static unsigned rnd(unsigned n)
{
    rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17;
    return (unsigned) ((rs >> 11) % n);
}

static const char *frag[] = {
    "MSIE ", "MSIE 6.0", "MSIE 5.5", "MSIE 4.01", "MSIE 7.0", "MSIE 6", "MSIE 6.",
    "; SV1", "SV1", "SV", "Opera", "Gecko/", "Gecko", "Chrome/", "Safari/",
    "Mac OS X", "Konqueror", "close", "CLOSE", "Close", "keep-alive", "Keep-Alive",
    "KEEP-ALIVE", "clos", "keep-aliv", "unclosed", ", ", ",", " ", "\t", "x", "6",
    ".", "4", "5", "M", "Mozilla/5.0 (", ")", "\xc3\xa9", "\x80", "\xff"
};

static void gen_str(char *b, unsigned long *len, size_t cap, int value)
{
    size_t n = 0;
    int parts = (int) rnd(value ? 8 : 3);
    b[0] = 0;
    while (parts-- > 0) {
        const char *f;
        if (value) {
            f = frag[rnd(sizeof frag / sizeof frag[0])];
        } else {
            static const char *keys[] = { "User-Agent", "Connection", "Host", "X", "Cookie" };
            f = keys[rnd(5)];
        }
        if (n + strlen(f) + 1 > cap) break;
        memcpy(b + n, f, strlen(f)); n += strlen(f);
    }
    b[n] = 0;
    *len = n;
}

static void gen(struct io_state *s, int *h, int *f, int *fn)
{
    int order[IO_NE], i, j, t, nl;
    memset(s, 0, sizeof *s);
    for (i = 0; i < IO_NF; i++) s->field[i] = -1;
    for (i = 0; i < IO_NE; i++) {
        s->el[i].hash = rnd(1000);
        gen_str(s->el[i].key, &s->el[i].klen, sizeof s->el[i].key, 0);
        gen_str(s->el[i].value, &s->el[i].vlen, sizeof s->el[i].value, 1);
        s->el[i].next = (int) rnd(IO_NE + 1) - 1;     /* garbage, but in range */
        order[i] = i;
    }
    for (i = IO_NE - 1; i > 0; i--) { j = (int) rnd(i + 1); t = order[i]; order[i] = order[j]; order[j] = t; }
    *h = order[0];
    *fn = (int) rnd(5);
    /* lists: the elements order[1..] in chains on a few fields */
    *f = (int) rnd(IO_NF);
    nl = 1;
    for (i = 1; i < IO_NE; ) {
        int fld = (nl == 1 && rnd(2)) ? *f : (int) rnd(IO_NF);
        int len = 1 + (int) rnd(3);
        if (s->field[fld] >= 0 || rnd(4) == 0) { nl++; i++; continue; }
        s->field[fld] = order[i];
        for (j = 1; j < len && i + 1 < IO_NE; j++, i++) s->el[order[i]].next = order[i + 1];
        s->el[order[i]].next = -1;
        i++; nl++;
    }
    s->connection_type = rnd(3);
    s->msie = rnd(2); s->msie6 = rnd(2); s->opera = rnd(2); s->gecko = rnd(2);
    s->chrome = rnd(2); s->safari = rnd(2); s->konqueror = rnd(2);
    { static const unsigned long hv[] = { 9, 1000, 1001, 1999, 2000, 3000 }; s->http_version = hv[rnd(6)]; }
    s->log_level = rnd(2) ? 7 : 6;
    s->finalized = -1;
}

static void dump(const char *w, const struct io_state *s, long rc)
{
    int i;
    printf("%s rc=%ld ct=%u msie=%u msie6=%u opera=%u gecko=%u chrome=%u safari=%u konq=%u fin=%ld\n  fields:",
        w, rc, s->connection_type, s->msie, s->msie6, s->opera, s->gecko, s->chrome,
        s->safari, s->konqueror, s->finalized);
    for (i = 0; i < IO_NF; i++) printf(" %d", s->field[i]);
    printf("\n  next:");
    for (i = 0; i < IO_NE; i++) printf(" %d", s->el[i].next);
    printf("\n  log: %s\n", s->log);
}

int main(int argc, char **argv)
{
    long n = argc > 1 ? atol(argv[1]) : 200000, k, diffs = 0, cnt[5] = {0};
    static struct io_state a, b, s0;
    int h, f, fn;
    long ra, rb;

    rs = 0x9e3779b97f4a7c15ULL ^ (unsigned long long) (argc > 2 ? atol(argv[2]) : 1);
    for (k = 0; k < n; k++) {
        gen(&s0, &h, &f, &fn);
        a = s0; b = s0;
        ra = orig_wrap_run(fn, &a, h, f);
        rb = new_wrap_run(fn, &b, h, f);
        cnt[fn]++;
        if (ra != rb || memcmp(&a, &b, sizeof a) != 0) {
            if (diffs++ < 5) {
                printf("DIFF case %ld fn=%d h=%d f=%d value=[%s]\n", k, fn, h, f, s0.el[h].value);
                dump("orig", &a, ra); dump("new ", &b, rb);
            }
        }
    }
    printf("%ld cases (header_line %ld, unique %ld, connection %ld, proxy_connection %ld, user_agent %ld), %ld differences\n",
        n, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], diffs);

    /* the counterexample, on the originals */
    {
        int i;
        memset(&a, 0, sizeof a);
        for (i = 0; i < IO_NF; i++) a.field[i] = -1;
        for (i = 0; i < IO_NE; i++) a.el[i].next = -1;
        strcpy(a.el[0].key, "Connection"); a.el[0].klen = 10;
        strcpy(a.el[0].value, "close"); a.el[0].vlen = 5;
        strcpy(a.el[1].key, "Connection"); a.el[1].klen = 10;
        strcpy(a.el[1].value, "keep-alive"); a.el[1].vlen = 10;
        a.http_version = 1001; a.log_level = 7; a.finalized = -1;
        ra = orig_wrap_run(2, &a, 0, 1);
        printf("counterexample: after \"Connection: close\": rc=%ld connection_type=%u\n", ra, a.connection_type);
        rb = orig_wrap_run(2, &a, 1, 1);
        printf("counterexample: after \"Connection: keep-alive\": rc=%ld connection_type=%u (1 = CLOSE, 2 = KEEP_ALIVE)\n",
            rb, a.connection_type);
        if (ra != 0 || rb != 0 || a.connection_type != 2) { printf("counterexample NOT reproduced\n"); return 2; }
        printf("counterexample reproduced\n");
    }
    return diffs ? 1 : 0;
}
