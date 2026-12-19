/* The plain records exchanged between tests/read_header_diff.c and each
 * build of tests/read_header_wrap.c (scripts/read_header_difftest.sh). */
#define RH_MAXCAP    24
#define RH_MAXCALLS  8

struct rh_in {
    long           cap, pos, last;          /* offsets from start */
    unsigned char  cts[RH_MAXCAP];
    unsigned       err, rdy, ts;            /* c->error, rev->ready, rev->timer_set */
    unsigned long  lvl, tmo;                /* log level, client_header_timeout */
    long           recv_n;                  /* what c->recv returns */
    unsigned       recv_rdy, recv_ts;       /* what it leaves in rev */
    unsigned char  recv_fill;               /* it writes fill, fill+1, ... over [buf, buf+size) */
    long           hre_rc;                  /* what ngx_handle_read_event returns */
};

enum { K_RECV = 1, K_TIMER, K_HRE, K_LOG, K_FINALIZE, K_CLOSE };

struct rh_call {
    int            kind;
    long           a, b, c;                 /* see the stubs */
    /* the state handed to finalize/close */
    unsigned       s_err, s_rdy, s_ts;
    int            s_act;
    long           s_pos, s_last, s_start, s_end;
    unsigned char  s_cts[RH_MAXCAP];
};

struct rh_out {
    long           ret;
    int            ncalls;
    struct rh_call calls[RH_MAXCALLS];
    int            freed;                   /* finalize/close freed the request */
    int            neighbors_ok;            /* neighbouring bitfields untouched */
    /* the state on return when not freed */
    unsigned       err, rdy, ts;
    int            act;                     /* 0 initial, 1 "reading client request headers", 2 other */
    long           pos, last, start, end;
    unsigned char  cts[RH_MAXCAP];
};
