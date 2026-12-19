/* Differential test of ngx_http_read_request_header: the copy verified in
 * theories/Verif_read_header.v (c/ngx_http_read_request_header.c, plain
 * unsigned flags, ngx_log_error_core without `...`) against the verbatim
 * original from the release (real bitfields with their neighbours, variadic
 * ngx_log_error_core), both linked with the stubs of tests/read_header_wrap.c
 * and run under ASan and UBSan by scripts/read_header_difftest.sh.
 *
 * Every scenario of a grid is run through both: buffer sizes 0, 1, 2, 3, 5,
 * 8 and 16, every pos <= last <= end, random bytes, c->error, rev->ready,
 * rev->timer_set in {0, 1}, log levels 0, 6, 7, 8, and, when recv is called,
 * every result it may give (NGX_AGAIN, NGX_ERROR, 0, 1 .. size), the
 * rev->ready and rev->timer_set it leaves, and ngx_handle_read_event
 * returning NGX_OK or NGX_ERROR.  Both must give the same result, calls with
 * the same arguments, the same state handed to finalize/close and the same
 * state on return.  The original is also checked against the properties of
 * the ideal (nginx/ngx_http_read_request_header-ideal).
 * usage: read_header_diff [seed] */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "read_header_io.h"

long orig_wrap(const struct rh_in *in, struct rh_out *out);
long new_wrap(const struct rh_in *in, struct rh_out *out);

static long nscen, ndiff, nbad, nout[8];

static void bad(const struct rh_in *in, const char *what)
{
    if (nbad++ < 20)
        fprintf(stderr, "ideal violated (%s): cap %ld pos %ld last %ld rdy %u ts %u recv %ld\n",
                what, in->cap, in->pos, in->last, in->rdy, in->ts, in->recv_n);
}

#define CHECK(c, what) do { if (!(c)) { bad(in, what); return; } } while (0)

/* The properties of the ideal, on the original. */
static void ideal(const struct rh_in *in, const struct rh_out *o)
{
    const struct rh_call *k = o->calls;
    long i, n, size = in->cap - in->last;
    int j = 0;

    CHECK(o->neighbors_ok, "neighbouring bitfields");
    /* post-result */
    CHECK(o->ret == -2 || o->ret == -1 || o->ret > 0, "post-result");
    if (o->ret > 0) CHECK(!o->freed && o->ret == o->last - o->pos, "post-result count");

    if (in->pos < in->last) {           /* post-pending */
        CHECK(o->ret == in->last - in->pos && o->ncalls == 0 && !o->freed
              && o->pos == in->pos && o->last == in->last && o->err == in->err
              && o->rdy == in->rdy && o->ts == in->ts && o->act == 0
              && memcmp(o->cts, in->cts, in->cap) == 0, "post-pending");
        nout[0]++;
        return;
    }
    unsigned ts = in->ts;
    if (in->rdy) {                      /* post-read: recv called first */
        CHECK(o->ncalls >= 1 && k[0].kind == K_RECV && k[0].a == in->last && k[0].b == size,
              "post-read call");
        n = in->recv_n;
        j = 1;
        ts = in->recv_ts;
        if (n > 0) {
            CHECK(o->ret == n && o->ncalls == 1 && !o->freed && o->last == in->last + n
                  && o->last <= in->cap && o->pos == in->pos
                  && memcmp(o->cts, in->cts, in->last) == 0, "post-read");
            for (i = 0; i < n; i++)
                CHECK(o->cts[in->last + i] == (unsigned char) (in->recv_fill + i), "post-read bytes");
            nout[1]++;
            return;
        }
        if (n == 0 || n == -1) {        /* post-closed */
            if (n == 0 && in->lvl >= 7) {
                CHECK(o->ncalls > j && k[j].kind == K_LOG && k[j].a == 7 && k[j].b == 3 && k[j].c == 0,
                      "post-closed log");
                j++;
            }
            CHECK(o->ncalls == j + 1 && k[j].kind == K_FINALIZE && k[j].a == 1 && k[j].b == 400
                  && k[j].s_err == 1 && k[j].s_act == 1 && k[j].s_pos == in->pos
                  && k[j].s_last == in->last && k[j].s_start == 0 && k[j].s_end == in->cap
                  && memcmp(k[j].s_cts, in->cts, in->last) == 0
                  && o->freed && o->ret == -1, "post-closed");
            nout[n == 0 ? 2 : 3]++;
            return;
        }
    }
    /* post-again */
    if (ts == 0) {
        CHECK(o->ncalls > j && k[j].kind == K_TIMER && k[j].a == 1 && k[j].b == (long) in->tmo,
              "post-again timer");
        j++;
    }
    CHECK(o->ncalls > j && k[j].kind == K_HRE && k[j].a == 1 && k[j].b == 0, "post-again event");
    j++;
    if (in->hre_rc == 0) {
        CHECK(o->ret == -2 && o->ncalls == j && !o->freed && o->ts == 1
              && o->pos == in->pos && o->last == in->last
              && memcmp(o->cts, in->cts, in->last) == 0, "post-again");
        nout[4]++;
    } else {
        CHECK(o->ret == -1 && o->ncalls == j + 1 && k[j].kind == K_CLOSE && k[j].b == 500
              && k[j].s_ts == 1 && k[j].s_pos == in->pos && k[j].s_last == in->last
              && memcmp(k[j].s_cts, in->cts, in->last) == 0 && o->freed, "post-again close");
        nout[5]++;
    }
}

static void run(const struct rh_in *in)
{
    struct rh_out a, b;
    memset(&a, 0, sizeof a);
    memset(&b, 0, sizeof b);
    orig_wrap(in, &a);
    new_wrap(in, &b);
    b.neighbors_ok = a.neighbors_ok;    /* only the original has neighbours */
    nscen++;
    if (memcmp(&a, &b, sizeof a) != 0) {
        if (ndiff++ < 20)
            fprintf(stderr, "differ: cap %ld pos %ld last %ld rdy %u ts %u recv %ld: %ld vs %ld\n",
                    in->cap, in->pos, in->last, in->rdy, in->ts, in->recv_n, a.ret, b.ret);
    }
    ideal(in, &a);
}

int main(int argc, char **argv)
{
    static const long caps[] = { 0, 1, 2, 3, 5, 8, 16 };
    static const unsigned long lvls[] = { 0, 6, 7, 8 };
    struct rh_in in;
    unsigned ci, li;
    long i, n;

    srand(argc > 1 ? atoi(argv[1]) : 1);
    memset(&in, 0, sizeof in);
    in.tmo = 60000;
    for (ci = 0; ci < sizeof caps / sizeof caps[0]; ci++)
    for (in.pos = 0; in.pos <= caps[ci]; in.pos++)
    for (in.last = in.pos; in.last <= caps[ci]; in.last++)
    for (in.err = 0; in.err <= 1; in.err++)
    for (in.rdy = 0; in.rdy <= 1; in.rdy++)
    for (in.ts = 0; in.ts <= 1; in.ts++)
    for (li = 0; li < 4; li++)
    for (n = -2; n <= caps[ci] - in.last; n++)
    for (in.recv_rdy = 0; in.recv_rdy <= 1; in.recv_rdy++)
    for (in.recv_ts = 0; in.recv_ts <= 1; in.recv_ts++)
    for (in.hre_rc = -1; in.hre_rc <= 0; in.hre_rc++) {
        in.cap = caps[ci];
        in.lvl = lvls[li];
        in.recv_n = n;
        for (i = 0; i < in.cap; i++) in.cts[i] = (unsigned char) rand();
        in.recv_fill = (unsigned char) rand();
        run(&in);
    }
    printf("%ld scenarios, %ld differ, %ld violate the ideal\n", nscen, ndiff, nbad);
    printf("pending %ld, read %ld, closed-0 %ld, closed-error %ld, again %ld, again-close %ld\n",
           nout[0], nout[1], nout[2], nout[3], nout[4], nout[5]);
    return ndiff || nbad;
}
