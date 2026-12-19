/* Differential test of the request body filters: the verbatim functions of
 * the release (side 0, "orig") against c/ngx_http_request_body_filters.c
 * (side 1, "fv"), both compiled with the shim of the verified file, run by
 * scripts/reqbody_filters_difftest.sh.
 *
 * Each case is one request: a random chunked or Content-Length body (chunk
 * extensions, trailers, leading zeros, chunks of 1-8, 9-128 and more bytes,
 * huge chunk sizes, corrupted framing, pipelined bytes after the body),
 * split into input buffers; a random configuration (client_max_body_size,
 * large_client_header_buffers), request_body_no_buffering, rb->received;
 * a script of allocation failures (ngx_pcalloc, ngx_chain_get_free_buf) and
 * of the next filter's results and consumption (pos = last).  The case is
 * built twice, in separate memory (each input buffer its own heap block), and fed to each side as nginx does: the
 * discard filter buffer by buffer until content_length_n is 0, or the
 * request body filter (directly the length or chunked filter in some cases)
 * with one-link chains (sometimes NULL or two links) until rb->rest is 0.
 *
 * Both sides call the same callees: the verbatim ngx_http_parse_chunked of
 * the release, models of ngx_pcalloc, ngx_chain_get_free_buf and
 * ngx_chain_update_chains (the code of src/core/ngx_buf.c over the shim) and
 * of the next filter.  Compared after every call: the return value; every
 * callee call in order with its outcome (the next filter's buffers: start,
 * pos, last, end as (input buffer, offset), flags, tag as the side's own tag
 * or not, and the bytes in [pos, last) at the time of the call);
 * content_length_n, lingering_close, rb->rest, rb->received, the parser
 * state, the lengths of rb->free and rb->busy, every input buffer's pos and
 * all its bytes.
 *
 * usage: reqbody_filters_diff [iterations] [seed] */
#include "shim.h"

void *calloc(size_t, size_t);
void *malloc(size_t);
void free(void *);
void *memcpy(void *, const void *, size_t);
int memcmp(const void *, const void *, size_t);
int printf(const char *, ...);
void exit(int);
unsigned long strtoul(const char *, char **, int);

/* per side */
ngx_int_t orig_discard(ngx_http_request_t *, ngx_buf_t *);
ngx_int_t fv_discard(ngx_http_request_t *, ngx_buf_t *);
ngx_int_t orig_rbf(ngx_http_request_t *, ngx_chain_t *);
ngx_int_t fv_rbf(ngx_http_request_t *, ngx_chain_t *);
ngx_int_t orig_length(ngx_http_request_t *, ngx_chain_t *);
ngx_int_t fv_length(ngx_http_request_t *, ngx_chain_t *);
ngx_int_t orig_chunked(ngx_http_request_t *, ngx_chain_t *);
ngx_int_t fv_chunked(ngx_http_request_t *, ngx_chain_t *);
extern ngx_module_t orig_core_module, fv_core_module;
extern ngx_http_request_body_filter_pt orig_top, fv_top;
void *orig_tag(void), *fv_tag(void);

#define MAXREG   24
#define MAXBODY  6000
#define ARENA    (1 << 20)
#define MAXEV    (1 << 15)
#define MAXSNAP  (1 << 15)
#define CTX      3

struct ngx_pool_s { int dummy; };

typedef struct {
    u_char              *arena;
    size_t               ap;
    u_char              *reg[MAXREG];
    long                 reglen[MAXREG];
    ngx_buf_t           *rbuf[MAXREG];
    int                  nreg;
    ngx_pool_t           pool;
    ngx_http_request_t   r;
    void                *srv[CTX + 1], *loc[CTX + 1];
    ngx_http_core_srv_conf_t  cscf;
    ngx_http_core_loc_conf_t  clcf;
    void                *tag;
    long                 ev[MAXEV];
    long                 nev;
    long                 snap[MAXSNAP];
    long                 nsnap;
    long                 nalloc, nfilter;
} world_t;

static world_t   W[2];
static world_t  *cur;
static unsigned long long case_seed;
static long      failat;          /* allocation attempt that fails, or -1 */

static unsigned long long mix(unsigned long long x)
{
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static unsigned long long h3(unsigned long long a, unsigned long long b, unsigned long long c)
{
    return mix(mix(mix(case_seed ^ a) ^ b) ^ c);
}

static unsigned long long rs;
static unsigned long rnd(unsigned long n) { rs = mix(rs); return n ? (unsigned long) (rs % n) : 0; }

static void ev(long a) { if (cur->nev < MAXEV) cur->ev[cur->nev++] = a; }
static void sn(long a) { if (cur->nsnap < MAXSNAP) cur->snap[cur->nsnap++] = a; }

static void *aalloc(size_t n)
{
    void *p;
    n = (n + 15) & ~(size_t) 15;
    if (cur->ap + n > ARENA) { printf("arena exhausted\n"); exit(2); }
    p = cur->arena + cur->ap;
    cur->ap += n;
    return p;
}

static long norm(void *p)
{
    int i;
    unsigned long u = (unsigned long) p;
    if (p == NULL) return -1;
    for (i = 0; i < cur->nreg; i++) {
        unsigned long b = (unsigned long) cur->reg[i];
        if (u >= b && u <= b + (unsigned long) cur->reglen[i]) return i * 1000000L + (long) (u - b);
    }
    return -2;
}

static long bhash(u_char *p, long n)
{
    unsigned long long x = 1469598103934665603ULL;
    long i;
    for (i = 0; i < n; i++) x = (x ^ p[i]) * 1099511628211ULL;
    return (long) (x >> 1) ^ n;
}

static int alloc_fails(void)
{
    long k = cur->nalloc++;
    return k == failat;
}

/* ---- callees ---- */

void *ngx_pcalloc(ngx_pool_t *pool, size_t size)
{
    u_char *p;
    size_t i;
    int f = alloc_fails();
    ev(1); ev((long) size); ev(!f);
    if (f) return NULL;
    p = aalloc(size);
    for (i = 0; i < size; i++) p[i] = 0;
    return p;
}

ngx_chain_t *ngx_chain_get_free_buf(ngx_pool_t *p, ngx_chain_t **free)
{
    ngx_chain_t *cl;
    if (*free) {
        cl = *free;
        *free = cl->next;
        cl->next = NULL;
        ev(2); ev(1);
        return cl;
    }
    if (alloc_fails()) { ev(2); ev(0); return NULL; }
    cl = aalloc(sizeof(ngx_chain_t));
    cl->buf = aalloc(sizeof(ngx_buf_t));
    {   /* ngx_calloc_buf */
        u_char *q = (u_char *) cl->buf; size_t i;
        for (i = 0; i < sizeof(ngx_buf_t); i++) q[i] = 0;
    }
    cl->next = NULL;
    ev(2); ev(2);
    return cl;
}

/* src/core/ngx_buf.c, over the shim: ngx_buf_size(b) is last - pos for a
 * temporary buffer and 0 for the others (no file buffers here). */
void ngx_chain_update_chains(ngx_pool_t *p, ngx_chain_t **free, ngx_chain_t **busy,
    ngx_chain_t **out, ngx_buf_tag_t tag)
{
    ngx_chain_t *cl;
    long nb = 0, nf = 0;

    if (*out) {
        if (*busy == NULL) {
            *busy = *out;
        } else {
            for (cl = *busy; cl->next; cl = cl->next) { /* void */ }
            cl->next = *out;
        }
        *out = NULL;
    }

    while (*busy) {
        cl = *busy;
        if (cl->buf->tag != tag) {
            *busy = cl->next;
            continue;                       /* ngx_free_chain(p, cl): dropped */
        }
        if (cl->buf->temporary && cl->buf->last - cl->buf->pos != 0) {
            break;
        }
        cl->buf->pos = cl->buf->start;
        cl->buf->last = cl->buf->start;
        *busy = cl->next;
        cl->next = *free;
        *free = cl;
    }
    for (cl = *busy; cl; cl = cl->next) nb++;
    for (cl = *free; cl; cl = cl->next) nf++;
    ev(3); ev(nb); ev(nf);
}

static ngx_int_t next_filter(ngx_http_request_t *r, ngx_chain_t *in)
{
    ngx_chain_t *cl;
    long n = 0, k = cur->nfilter++;
    unsigned long long x;
    ev(4);
    for (cl = in; cl; cl = cl->next) {
        ngx_buf_t *b = cl->buf;
        n++;
        ev(5); ev(norm(b->start)); ev(norm(b->pos)); ev(norm(b->last)); ev(norm(b->end));
        ev(b->temporary); ev(b->flush); ev(b->last_buf);
        ev(b->tag == cur->tag ? 1 : b->tag == NULL ? 0 : 2);
        if (b->pos && b->last && b->last >= b->pos) ev(bhash(b->pos, b->last - b->pos));
        else ev(-7);
        /* scripted consumption, as a filter that writes the data out */
        if (h3(k, n, 77) % 3 == 0) b->pos = b->last;
    }
    ev(n);
    x = h3(k, 0, 99) % 24;
    if (x == 0) { ev(413); return 413; }
    if (x == 1) { ev(500); return 500; }
    ev(0);
    return 0;
}

/* ---- the case ---- */

typedef struct {
    int        mode;            /* 0 discard, 1 request body filter, 2 length, 3 chunked */
    int        chunked;
    u_char     body[MAXBODY];
    long       blen;
    int        nbuf;
    long       cut[MAXREG + 1];    /* buffer i is body[cut[i] .. cut[i+1]) */
    int        pre[MAXREG], slack[MAXREG], links[MAXREG];
    long       cln, received, cmbs, lchb;
    int        nobuf, more;
} desc_t;

static desc_t D;

static void put(const char *s) { while (*s && D.blen < MAXBODY - 1) D.body[D.blen++] = (u_char) *s++; }
static void putc_(int c) { if (D.blen < MAXBODY - 1) D.body[D.blen++] = (u_char) c; }

static void puthex(unsigned long long v)
{
    static const char *lo = "0123456789abcdef", *up = "0123456789ABCDEF";
    char t[40]; int n = 0, i, z;
    z = rnd(4) == 0 ? (int) rnd(20) : (int) rnd(2);
    for (i = 0; i < z; i++) putc_('0');
    do { t[n++] = (rnd(2) ? lo : up)[v & 15]; v >>= 4; } while (v);
    while (n) putc_(t[--n]);
}

static void gen_chunked(void)
{
    int nch = (int) rnd(9), i, j;
    for (i = 0; i < nch && D.blen < MAXBODY - 800; i++) {
        long sz;
        unsigned long c = rnd(16);
        if (c == 0) {   /* huge sizes */
            put(rnd(2) ? "7fffffffffffffff" : rnd(2) ? "800000000000000" : "7ffffffffffffff");
            put("\r\n");
            for (j = 0; j < (int) rnd(40); j++) putc_('d');
            continue;
        }
        sz = c < 6 ? 1 + (long) rnd(8) : c < 12 ? 9 + (long) rnd(120) : 129 + (long) rnd(500);
        puthex((unsigned long long) sz);
        if (rnd(4) == 0) put(rnd(2) ? ";a=b" : " ;ext");
        if (rnd(8) == 0) for (j = 0; j < (int) rnd(300); j++) putc_('e');
        put("\r\n");
        for (j = 0; j < sz; j++) putc_('A' + (int) rnd(26));
        put("\r\n");
    }
    puthex(0);
    if (rnd(4) == 0) put(";last");
    put("\r\n");
    for (i = 0; i < (int) rnd(3); i++) put("X-Trailer: v\r\n");
    put("\r\n");
    for (i = 0; i < (int) rnd(20); i++) putc_('p');          /* pipelined */
    if (rnd(8) == 0 && D.blen > 0) D.body[rnd((unsigned long) D.blen)] = (u_char) rnd(256);
}

static void gen(unsigned long long seed)
{
    long i;
    rs = seed;
    case_seed = seed;
    D.blen = 0;
    D.mode = (int) rnd(4);
    D.chunked = D.mode == 3 ? 1 : D.mode == 2 ? 0 : (int) rnd(2);
    if (D.chunked) {
        gen_chunked();
    } else {
        long n = (long) rnd(rnd(4) ? 400 : MAXBODY - 1);
        for (i = 0; i < n; i++) putc_('a' + (int) rnd(26));
    }
    D.cln = D.chunked ? -1 : rnd(3) == 0 ? D.blen : (long) rnd((unsigned long) D.blen * 2 + 2);
    if (D.mode == 0 && !D.chunked && D.cln == 0) D.cln = 1;
    /* near the overhead bound: received / 8 > content_length_n + 1048576 */
    D.received = rnd(4) ? 0 : rnd(2) ? (long) rnd(1000) : 8 * 1048576L - 4000 + (long) rnd(8000);
    D.cmbs = rnd(3) == 0 ? 0 : rnd(2) ? (long) rnd(3000) + 1 : 1L << 40;
    { static const long l[] = { 1, 8, 1024, 8192 }; D.lchb = l[rnd(4)]; }
    D.nobuf = (int) rnd(2);
    D.more = rnd(10) == 0;
    /* buffers */
    D.nbuf = 0;
    D.cut[0] = 0;
    {
        long p = 0;
        while (p < D.blen && D.nbuf < MAXREG - 2) {
            long len = rnd(3) == 0 ? 1 + (long) rnd(8) : 1 + (long) rnd(700);
            if (p + len > D.blen || D.nbuf == MAXREG - 3) len = D.blen - p;
            p += len;
            D.nbuf++;
            D.cut[D.nbuf] = p;
        }
        if (D.nbuf == 0) { D.nbuf = 1; D.cut[1] = 0; }
    }
    for (i = 0; i < D.nbuf; i++) {
        D.pre[i] = rnd(3) ? 0 : (int) rnd(5);
        D.slack[i] = (int) rnd(4);
        D.links[i] = rnd(12) == 0 ? 0 : rnd(10) == 0 ? 2 : 1;      /* NULL, two links */
    }
    failat = rnd(3) == 0 ? (long) rnd(8) : -1;
}

static ngx_buf_t *region(int i)
{
    long n = D.cut[i + 1] - D.cut[i];
    world_t *w = cur;
    /* its own heap block, so that ASan sees accesses outside it */
    u_char *m = malloc((size_t) (D.pre[i] + n + D.slack[i] + 1));
    ngx_buf_t *b = aalloc(sizeof(ngx_buf_t));
    long k;
    for (k = 0; k < D.pre[i]; k++) m[k] = 'q';
    memcpy(m + D.pre[i], D.body + D.cut[i], (size_t) n);
    for (k = 0; k < D.slack[i]; k++) m[D.pre[i] + n + k] = 's';
    b->start = m;
    b->pos = m + D.pre[i];
    b->last = m + D.pre[i] + n;
    b->end = m + D.pre[i] + n + D.slack[i];
    b->tag = NULL;
    b->temporary = 1;
    b->flush = 0;
    b->last_buf = 0;
    w->reg[w->nreg] = m;
    w->reglen[w->nreg] = D.pre[i] + n + D.slack[i];
    w->rbuf[w->nreg] = b;
    w->nreg++;
    return b;
}

static void snapshot(long rc)
{
    ngx_http_request_body_t *rb = cur->r.request_body;
    ngx_chain_t *cl;
    long n;
    int i;
    sn(rc);
    sn(cur->r.headers_in.content_length_n);
    sn(cur->r.lingering_close);
    sn(rb != NULL);
    if (rb) {
        sn(rb->rest); sn(rb->received);
        n = 0; for (cl = rb->free; cl; cl = cl->next) n++; sn(n);
        n = 0; for (cl = rb->busy; cl; cl = cl->next) n++; sn(n);
        sn(rb->chunked != NULL);
        if (rb->chunked) { sn((long) rb->chunked->state); sn(rb->chunked->size); sn(rb->chunked->length); }
    }
    for (i = 0; i < cur->nreg; i++) {
        sn(norm(cur->rbuf[i]->pos));
        sn(bhash(cur->reg[i], cur->reglen[i]));
    }
}

static long stats[8];

static void run(int side)
{
    world_t *w = &W[side];
    ngx_int_t (*disc)(ngx_http_request_t *, ngx_buf_t *) = side ? fv_discard : orig_discard;
    ngx_int_t (*f)(ngx_http_request_t *, ngx_chain_t *);
    ngx_http_request_body_t *rb;
    int i;
    long rc = 0;

    cur = w;
    for (i = 0; i < w->nreg; i++) free(w->reg[i]);
    w->ap = 0; w->nreg = 0; w->nev = 0; w->nsnap = 0; w->nalloc = 0; w->nfilter = 0;
    w->tag = side ? fv_tag() : orig_tag();
    (side ? &fv_core_module : &orig_core_module)->ctx_index = CTX;
    if (side) fv_top = next_filter; else orig_top = next_filter;
    f = D.mode == 2 ? (side ? fv_length : orig_length)
      : D.mode == 3 ? (side ? fv_chunked : orig_chunked)
      : (side ? fv_rbf : orig_rbf);

    w->cscf.large_client_header_buffers.num = 4;
    w->cscf.large_client_header_buffers.size = (size_t) D.lchb;
    w->clcf.client_max_body_size = D.cmbs;
    for (i = 0; i <= CTX; i++) { w->srv[i] = NULL; w->loc[i] = NULL; }
    w->srv[CTX] = &w->cscf;
    w->loc[CTX] = &w->clcf;
    w->r.srv_conf = w->srv;
    w->r.loc_conf = w->loc;
    w->r.pool = &w->pool;
    w->r.headers_in.content_length_n = D.cln;
    w->r.headers_in.chunked = (unsigned) D.chunked;
    w->r.request_body_no_buffering = (unsigned) D.nobuf;
    w->r.lingering_close = 0;
    w->r.request_body = NULL;

    if (D.mode == 0) {
        for (i = 0; i < D.nbuf; i++) {
            ngx_buf_t *b = region(i);
            rc = disc(&w->r, b);
            snapshot(rc);
            if (rc != NGX_OK) break;
            if (w->r.headers_in.content_length_n == 0 && !D.more) break;
        }
    } else {
        rb = aalloc(sizeof(*rb));
        rb->rest = -1;
        rb->received = D.received;
        rb->free = NULL;
        rb->busy = NULL;
        rb->chunked = NULL;
        w->r.request_body = rb;
        for (i = 0; i < D.nbuf; i++) {
            ngx_chain_t *in = NULL, *l2;
            if (D.links[i]) {
                in = aalloc(sizeof(ngx_chain_t));
                in->buf = region(i);
                in->next = NULL;
                if (D.links[i] == 2 && i + 1 < D.nbuf) {
                    i++;
                    l2 = aalloc(sizeof(ngx_chain_t));
                    l2->buf = region(i);
                    l2->next = NULL;
                    in->next = l2;
                }
            }
            rc = f(&w->r, in);
            snapshot(rc);
            if (rc != NGX_OK) break;
            if (rb->rest == 0 && !D.more) break;
        }
    }
    if (side == 0) stats[rc == 0 ? 0 : rc == 400 ? 1 : rc == 413 ? 2 : rc == 500 ? 3 : 4]++;
}

int main(int argc, char **argv)
{
    unsigned long n = argc > 1 ? strtoul(argv[1], NULL, 10) : 100000;
    unsigned long long seed = argc > 2 ? strtoul(argv[2], NULL, 10) : 1;
    unsigned long it;
    long j;

    W[0].arena = malloc(ARENA);
    W[1].arena = malloc(ARENA);
    for (it = 0; it < n; it++) {
        unsigned long long cs = mix(seed * 1000003ULL + it);
        for (j = 0; j < (long) W[0].ap; j++) W[0].arena[j] = 0xa5;
        for (j = 0; j < (long) W[1].ap; j++) W[1].arena[j] = 0xa5;
        gen(cs);
        run(0);
        gen(cs);
        run(1);
        if (W[0].nev != W[1].nev || memcmp(W[0].ev, W[1].ev, sizeof(long) * (size_t) W[0].nev)) {
            printf("MISMATCH (callee trace) in case %lu (seed %llu), mode %d\n", it, cs, D.mode);
            for (j = 0; j < W[0].nev || j < W[1].nev; j++)
                if (j >= W[0].nev || j >= W[1].nev || W[0].ev[j] != W[1].ev[j]) {
                    printf("  first difference at %ld: orig %ld fv %ld\n", j,
                           j < W[0].nev ? W[0].ev[j] : -999, j < W[1].nev ? W[1].ev[j] : -999);
                    break;
                }
            return 1;
        }
        if (W[0].nsnap != W[1].nsnap || memcmp(W[0].snap, W[1].snap, sizeof(long) * (size_t) W[0].nsnap)) {
            printf("MISMATCH (state) in case %lu (seed %llu), mode %d\n", it, cs, D.mode);
            return 1;
        }
    }
    printf("%lu cases, no difference (final rc of orig: OK %ld, 400 %ld, 413 %ld, 500 %ld, other %ld)\n",
           n, stats[0], stats[1], stats[2], stats[3], stats[4]);
    return 0;
}
