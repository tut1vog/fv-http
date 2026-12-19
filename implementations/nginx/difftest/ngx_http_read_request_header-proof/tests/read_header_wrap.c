/* Appended (by scripts/read_header_difftest.sh) to each version of
 * ngx_http_read_request_header, after its shim.  WRAP names the wrapper; the
 * script renames the function, the callees and ngx_http_core_module per
 * build.  ORIG is defined for the original (real bitfields, variadic
 * ngx_log_error_core).  The request and everything it owns are on the heap;
 * ngx_http_finalize_request and ngx_http_close_request free them, so that
 * ASan reports any use after either. */
#include "read_header_io.h"

void *malloc(unsigned long);
void free(void *);
int strcmp(const char *, const char *);
void abort(void);

ngx_module_t  ngx_http_core_module;

static const struct rh_in  *I;
static struct rh_out       *O;
static ngx_http_request_t  *R;
static ngx_connection_t    *C;
static ngx_event_t         *E;
static ngx_log_t           *L;
static ngx_buf_t           *B;
static u_char              *M;
static char                 initial_act[] = "initial";

static int act_code(const char *a)
{
    if (a == initial_act) return 0;
    if (strcmp(a, "reading client request headers") == 0) return 1;
    return 2;
}

static void check_neighbors(void)
{
#ifdef ORIG
    if (!(E->write && E->accept && E->instance && E->active && E->disabled
          && E->oneshot && E->complete && E->eof && E->error && E->timedout
          && E->delayed && C->log_error == 5 && C->timedout && C->destroyed))
    {
        O->neighbors_ok = 0;
    }
#endif
}

static struct rh_call *rec(int kind, long a, long b, long c)
{
    struct rh_call *k;
    if (O->ncalls == RH_MAXCALLS) abort();
    k = &O->calls[O->ncalls++];
    k->kind = kind; k->a = a; k->b = b; k->c = c;
    check_neighbors();
    return k;
}

static void snap_and_free(struct rh_call *k)
{
    long i;
    k->s_err = C->error; k->s_rdy = E->ready; k->s_ts = E->timer_set;
    k->s_act = act_code(L->action);
    k->s_pos = B->pos - M; k->s_last = B->last - M;
    k->s_start = B->start - M; k->s_end = B->end - M;
    for (i = 0; i < I->cap; i++) k->s_cts[i] = M[i];
    free(M); free(B); free(L); free(E); free(C); free(R);
    O->freed = 1;
}

static ssize_t recv_stub(ngx_connection_t *c, u_char *buf, size_t size)
{
    size_t i;
    rec(K_RECV, (long) (buf - M), (long) size, I->recv_n);
    if (c != C) abort();
    for (i = 0; i < size; i++) buf[i] = (u_char) (I->recv_fill + i);
    E->ready = I->recv_rdy;
    E->timer_set = I->recv_ts;
    return I->recv_n;
}

void ngx_event_add_timer(ngx_event_t *ev, ngx_msec_t timer)
{
    rec(K_TIMER, ev == E, (long) timer, 0);
    ev->timer_set = 1;
}

ngx_int_t ngx_handle_read_event(ngx_event_t *rev, ngx_uint_t flags)
{
    rec(K_HRE, rev == E, (long) flags, I->hre_rc);
    return I->hre_rc;
}

void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc)
{
    snap_and_free(rec(K_CLOSE, r == R, rc, 0));
}

void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc)
{
    snap_and_free(rec(K_FINALIZE, r == R, rc, 0));
}

#ifdef ORIG
void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ...)
#else
void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt)
#endif
{
    rec(K_LOG, (long) level, (log == L) | (strcmp(fmt, "client prematurely closed connection") == 0) << 1,
        err);
}

long WRAP(const struct rh_in *in, struct rh_out *out)
{
    void                      **sc;
    ngx_http_core_srv_conf_t   *cscf;
    long                        i;

    I = in; O = out;
    O->neighbors_ok = 1;
    M = malloc((unsigned long) in->cap);
    for (i = 0; i < in->cap; i++) M[i] = in->cts[i];
    B = malloc(sizeof(ngx_buf_t));
    B->pos = M + in->pos; B->last = M + in->last; B->start = M; B->end = M + in->cap;
    E = malloc(sizeof(ngx_event_t));
#ifdef ORIG
    E->write = E->accept = E->instance = E->active = E->disabled = 1;
    E->oneshot = E->complete = E->eof = E->error = E->timedout = E->delayed = 1;
#endif
    E->ready = in->rdy; E->timer_set = in->ts;
    L = malloc(sizeof(ngx_log_t));
    L->log_level = in->lvl; L->action = initial_act;
    C = malloc(sizeof(ngx_connection_t));
#ifdef ORIG
    C->log_error = 5; C->timedout = 1; C->destroyed = 1;
#endif
    C->read = E; C->recv = recv_stub; C->log = L; C->error = in->err;
    cscf = malloc(sizeof(ngx_http_core_srv_conf_t));
    cscf->client_header_timeout = in->tmo;
    sc = malloc(3 * sizeof(void *));
    sc[0] = sc[2] = (void *) initial_act;
    sc[1] = cscf;
    ngx_http_core_module.ctx_index = 1;
    R = malloc(sizeof(ngx_http_request_t));
    R->connection = C; R->srv_conf = sc; R->header_in = B;

    O->ret = ngx_http_read_request_header(R);

    if (!O->freed) {
        check_neighbors();
        O->err = C->error; O->rdy = E->ready; O->ts = E->timer_set;
        O->act = act_code(L->action);
        O->pos = B->pos - M; O->last = B->last - M;
        O->start = B->start - M; O->end = B->end - M;
        for (i = 0; i < in->cap; i++) O->cts[i] = M[i];
        free(M); free(B); free(L); free(E); free(C); free(R);
    }
    free(sc); free(cscf);
    return O->ret;
}
