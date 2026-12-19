/* Differential test of ngx_http_alloc_large_header_buffer: the hand-written
 * copy (c/ngx_http_alloc_large_header_buffer.c, verified) against the
 * verbatim original from nginx-1.31.10 (cut by
 * scripts/alloc_large_difftest.sh), both compiled over the same shim with
 * ASan and UBSan.
 *
 * Each iteration builds a random state: a header buffer of P bytes (its own
 * heap object, so that ASan sees any access outside it), r->state,
 * request_line, the sixteen parser pointers (NULL or anywhere in
 * [start, start + P], the start of the line at O when r->state != 0; half
 * of the pointers of the parser that request_line does not name point into
 * another object instead; so do, on half of the calls that cannot relocate,
 * that is with r->state == 0, pos - old >= size, a first free buffer
 * shorter than the line, or no free buffer and nbusy >= num, half of the
 * pointers of the parser it names, except the start of the line when
 * r->state != 0), the configuration (num, size), hc->busy / hc->nbusy and
 * a free list of 0-2 links whose buffers have random sizes, and scripted
 * outcomes of the two allocators.  The state is built twice, identically; one copy is given to
 * each version, and everything the function may change is compared:
 * the return value, *r, *r->header_in, hc, the links and buffers of the free
 * list and the new ones, the bytes of every buffer, and the calls of the
 * allocators.  Every object of a run is placed at a fixed offset of its own
 * arena, the gaps between objects poisoned for ASan (so that an access
 * outside an object is still reported), and pointers are compared as
 * offsets in the arena: equal offsets mean the same object and place.
 * Boundary cases are forced on a share of the iterations: pos - old equal to
 * size and to size - 1, a free buffer shorter than the line (and exactly as
 * long), a non-empty free list, nbusy == num, failing allocators, and the
 * buffer taken (from hc->free, or a new one) starting at the very address
 * where the header bytes end.  In the last case half of the request lines
 * have schema_start and host_start at old, and schema_end and host_end at
 * pos: once schema_start (host_start) is relocated to new, it is the same
 * address as the schema_end (host_end) not yet relocated.  Only there does
 * a version that compares a relocated pointer with one not yet relocated
 * differ (elsewhere the two point into different objects and are never
 * equal).
 *
 * usage: alloc_large_diff [iterations] [seed] */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <sanitizer/asan_interface.h>

#include "shim.h"

ngx_int_t orig_entry(ngx_http_request_t *r, ngx_uint_t request_line);
ngx_int_t new_entry(ngx_http_request_t *r, ngx_uint_t request_line);

ngx_module_t  ngx_http_core_module;

/* ---- deterministic random numbers ---- */
static uint64_t rng;
static uint32_t rnd(void) {
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return (uint32_t) (rng >> 11);
}
static int rint_(int lo, int hi) { return lo + (int) (rnd() % (uint32_t) (hi - lo + 1)); }

/* ---- the arena of one run ---- */
#define ARENA 8192
/* fixed places: header bytes, header buf, 2 free bytes, 2 free bufs,
 * 2 free links, busy link, new bytes, new buf, new link */
/* (after the header bytes there is room for a buffer that follows them) */
enum { A_HB = 64, A_HBUF = 640, A_FB0 = 896, A_FB1 = 1216, A_FBUF0 = 1536, A_FBUF1 = 1792,
       A_FL0 = 2048, A_FL1 = 2176, A_BUSY = 2304, A_NB = 2432, A_NBUF = 2752, A_NL = 3008,
       A_ELSE = 3200 };
#define ELSE_LEN 64          /* an object the other parser's pointers may point into */
typedef struct {
    unsigned char *arena;
    int fail_temp, fail_link;
    int nb_off;                      /* where a new buffer's bytes go */
    int ncalls_temp, ncalls_link; size_t temp_size;
    ngx_buf_t *new_buf; ngx_chain_t *new_link;
} run_t;
static run_t *cur;

static void *place(run_t *R, int off, size_t len) {
    ASAN_UNPOISON_MEMORY_REGION(R->arena + off, len ? len : 1);
    if (len == 0) ASAN_POISON_MEMORY_REGION(R->arena + off, 1);
    return R->arena + off;
}

/* a pointer as an offset in the arena (NULL: -1; elsewhere: -2) */
static long pname(run_t *R, const void *p) {
    uintptr_t u = (uintptr_t) p, a = (uintptr_t) R->arena;
    if (p == NULL) return -1;
    if (u + 4096 >= a && u <= a + ARENA + 4096) return (long) (u - a);
    return -2;
}

/* ---- the allocators (the same stubs for both versions) ---- */
ngx_buf_t *ngx_create_temp_buf(ngx_pool_t *pool, size_t size) {
    ngx_buf_t *b; (void) pool;
    cur->ncalls_temp++; cur->temp_size = size;
    if (cur->fail_temp) return NULL;
    b = place(cur, A_NBUF, sizeof(ngx_buf_t));
    memset(b, 0, sizeof(ngx_buf_t));
    b->start = place(cur, cur->nb_off, size);
    memset(b->start, 0xA5, size);
    b->pos = b->start; b->last = b->start; b->end = b->last + size;
    b->temporary = 1;
    cur->new_buf = b;
    return b;
}
ngx_chain_t *ngx_alloc_chain_link(ngx_pool_t *pool) {
    ngx_chain_t *cl; (void) pool;
    cur->ncalls_link++;
    if (cur->fail_link) return NULL;
    cl = place(cur, A_NL, sizeof(ngx_chain_t));
    memset(cl, 0x5A, sizeof(ngx_chain_t));
    cur->new_link = cl;
    return cl;
}

/* ---- the random state, as plain numbers ---- */
typedef struct {
    int P, O, st, rl, num, size, nbusy;
    int field[16];            /* -1 NULL; offset in [0, P]; or 1000 + offset in the
                                 other object */
    int unread;               /* fields of the parser that was run point into the
                                 other object (the call does not relocate) */
    unsigned char bytes[256];
    int nfree; int flen[2]; unsigned char fbytes[2][256];
    int fail_temp, fail_link;
    int adj;                  /* the header bytes are followed at once by:
                                 1 the first free buffer, 2 the new buffer */
} spec_t;

/* old is request_start (9) or header_name_start (1) */
static void gen(spec_t *s, int boundary) {
    int i, k, L;
    memset(s, 0, sizeof(*s));
    s->P = rint_(1, 255);
    for (i = 0; i < s->P; i++) s->bytes[i] = (unsigned char) rnd();
    s->rl = (rnd() % 2) ? (int) (rnd() % 3 + 1) : 0;
    s->st = (rnd() % 4 == 0) ? 0 : rint_(1, 26);
    s->O = rint_(0, s->P);
    for (i = 0; i < 16; i++) s->field[i] = (rnd() % 3 == 0) ? -1 : rint_(0, s->P);
    if (rnd() % 2) {   /* fields in [old, pos], as the request-line parser leaves them */
        for (i = 0; i < 16; i++) if (s->field[i] >= 0) s->field[i] = rint_(s->O, s->P);
    }
    if (s->st != 0) s->field[s->rl ? 9 : 1] = s->O;
    for (i = 0; i < 16; i++) {       /* the other parser's fields are not read */
        int mine = s->rl ? (i == 0 || i >= 5) : (i >= 1 && i <= 4);
        if (!mine && rnd() % 2) s->field[i] = 1000 + rint_(0, ELSE_LEN);
    }
    L = s->P - s->O;
    s->size = rint_(1, 256);
    s->num = rint_(0, 4);
    s->nbusy = rint_(0, 5);
    s->nfree = rint_(0, 2);
    for (k = 0; k < s->nfree; k++) {
        s->flen[k] = rint_(0, 256);
        for (i = 0; i < s->flen[k]; i++) s->fbytes[k][i] = (unsigned char) rnd();
    }
    s->fail_temp = (rnd() % 8 == 0);
    s->fail_link = (rnd() % 8 == 0);
    switch (boundary) {
    case 1: s->size = L > 0 ? L : 1; break;               /* pos - old == size */
    case 2: s->size = L + 1; break;                        /* pos - old == size - 1 */
    case 3: s->nfree = 1; s->flen[0] = L > 0 ? L - 1 : 0; /* b smaller than the line */
            if (s->size <= L) s->size = L + 1; break;
    case 4: s->nfree = 1; s->flen[0] = L;                  /* b exactly as long */
            if (s->size <= L) s->size = L + 1; break;
    case 5: s->nfree = 0; s->num = s->nbusy; break;        /* nbusy == num */
    case 6: s->nfree = 0; s->num = s->nbusy + 1;           /* one more allowed */
            if (s->size <= L) s->size = L + 1; break;
    case 7: s->nfree = 0; s->num = 5; s->nbusy = 0;
            s->fail_temp = 0; s->fail_link = 1;
            if (s->size <= L) s->size = L + 1; break;
    case 8: case 9:                                        /* b->start == pos */
            s->adj = boundary - 7;
            if (s->size <= L) s->size = L + 1;
            if (boundary == 8) { s->nfree = 1; s->flen[0] = rint_(L, 256); }
            else { s->nfree = 0; s->num = s->nbusy + 1; s->fail_temp = 0; s->fail_link = 0; }
            if (s->rl && s->st != 0 && rnd() % 2) {
                s->field[12] = s->field[14] = s->O;
                s->field[13] = s->field[15] = s->P;
            }
            break;
    default: break;
    }
    /* The fields of the parser that was run are read only when the function
     * relocates them: r->state != 0, pos - old < size, and a buffer to take
     * that holds the line (the first free buffer, or a new one when there is
     * none and nbusy < num).  Elsewhere they may hold anything: the start of
     * the line is still old when r->state != 0 (it is subtracted from pos),
     * and is loaded and not used when r->state == 0. */
    L = s->P - s->O;
    if ((s->st == 0 || L >= s->size || (s->nfree && s->flen[0] < L)
         || (!s->nfree && s->nbusy >= s->num)) && rnd() % 2) {
        for (i = 0; i < 16; i++) {
            int mine = s->rl ? (i == 0 || i >= 5) : (i >= 1 && i <= 4);
            if (mine && !(s->st != 0 && i == (s->rl ? 9 : 1)) && rnd() % 2) {
                s->field[i] = 1000 + rint_(0, ELSE_LEN);
                s->unread = 1;
            }
        }
    }
}

/* ---- building and running one copy ---- */
typedef struct {
    run_t R;
    ngx_http_request_t r; ngx_buf_t *hb; u_char *hbytes;
    ngx_http_connection_t hc; ngx_connection_t conn; ngx_http_core_srv_conf_t cscf;
    void *srv_conf[3];
    ngx_chain_t *busy_dummy;
    ngx_chain_t *fl[2]; ngx_buf_t *fb[2]; u_char *fbytes[2];
} world_t;

static u_char **fieldp(ngx_http_request_t *r, int i) {
    switch (i) {
    case 0: return &r->http_protocol.data;   case 1: return &r->header_name_start;
    case 2: return &r->header_name_end;      case 3: return &r->header_start;
    case 4: return &r->header_end;           case 5: return &r->uri_start;
    case 6: return &r->uri_end;              case 7: return &r->uri_ext;
    case 8: return &r->args_start;           case 9: return &r->request_start;
    case 10: return &r->request_end;         case 11: return &r->method_end;
    case 12: return &r->schema_start;        case 13: return &r->schema_end;
    case 14: return &r->host_start;          default: return &r->host_end;
    }
}

static void build(world_t *w, const spec_t *s, int busy_set) {
    int i, k;
    u_char *else_;
    memset(w, 0, sizeof(*w));
    w->R.arena = malloc(ARENA);
    memset(w->R.arena, 0xEE, ARENA);
    ASAN_POISON_MEMORY_REGION(w->R.arena, ARENA);
    w->hbytes = place(&w->R, A_HB, (size_t) s->P);
    memcpy(w->hbytes, s->bytes, (size_t) s->P);
    w->hb = place(&w->R, A_HBUF, sizeof(ngx_buf_t));
    memset(w->hb, 0x3C, sizeof(ngx_buf_t));
    w->hb->start = w->hbytes; w->hb->pos = w->hbytes + s->P;
    w->hb->last = w->hbytes + s->P; w->hb->end = w->hbytes + s->P;
    for (k = 0; k < s->nfree; k++) {
        w->fbytes[k] = place(&w->R, (k == 0 && s->adj == 1) ? A_HB + s->P
                                    : k ? A_FB1 : A_FB0, (size_t) s->flen[k]);
        memcpy(w->fbytes[k], s->fbytes[k], (size_t) s->flen[k]);
        w->fb[k] = place(&w->R, k ? A_FBUF1 : A_FBUF0, sizeof(ngx_buf_t));
        memset(w->fb[k], 0x6B, sizeof(ngx_buf_t));
        w->fb[k]->start = w->fbytes[k]; w->fb[k]->end = w->fbytes[k] + s->flen[k];
        w->fb[k]->pos = w->fbytes[k]; w->fb[k]->last = w->fbytes[k];
        w->fl[k] = place(&w->R, k ? A_FL1 : A_FL0, sizeof(ngx_chain_t));
        w->fl[k]->buf = w->fb[k];
    }
    for (k = 0; k < s->nfree; k++) w->fl[k]->next = (k + 1 < s->nfree) ? w->fl[k + 1] : NULL;
    w->busy_dummy = place(&w->R, A_BUSY, sizeof(ngx_chain_t));
    memset(w->busy_dummy, 0, sizeof(ngx_chain_t));
    w->hc.busy = busy_set ? w->busy_dummy : NULL;
    w->hc.nbusy = s->nbusy;
    w->hc.free = s->nfree ? w->fl[0] : NULL;
    w->cscf.large_client_header_buffers.num = s->num;
    w->cscf.large_client_header_buffers.size = (size_t) s->size;
    w->srv_conf[0] = NULL; w->srv_conf[1] = &w->cscf; w->srv_conf[2] = NULL;
    w->r.connection = &w->conn; w->conn.pool = (ngx_pool_t *) &w->conn;
    w->r.srv_conf = w->srv_conf;
    w->r.header_in = w->hb;
    w->r.http_protocol.len = 77;
    w->r.http_connection = &w->hc;
    w->r.state = (ngx_uint_t) s->st;
    else_ = place(&w->R, A_ELSE, ELSE_LEN);
    for (i = 0; i < 16; i++)
        *fieldp(&w->r, i) = s->field[i] < 0 ? NULL
                          : s->field[i] >= 1000 ? else_ + (s->field[i] - 1000)
                          : w->hbytes + s->field[i];
    w->R.fail_temp = s->fail_temp; w->R.fail_link = s->fail_link;
    w->R.nb_off = s->adj == 2 ? A_HB + s->P : A_NB;
}

/* everything observable, as numbers (pointers as arena offsets) */
typedef struct {
    long ret; long f[16]; long hin; long plen; unsigned long st;
    long hbpos, hblast, hbstart, hbend;
    long busy; long nbusy; long free_;
    long lbuf[2], lnext[2];            /* the free links */
    long bpos[2], blast[2];            /* the free buffers */
    unsigned char fbytes[2][256];
    int ncalls_temp, ncalls_link; long temp_size;
    long nbpos, nblast, nbstart, nbend, nlbuf, nlnext; int has_new, has_link;
    unsigned char nbytes[256];
    unsigned char hbytes[256];
} obs_t;

static void observe(world_t *w, const spec_t *s, long ret, obs_t *o) {
    int i, k;
    run_t *R = &w->R;
    memset(o, 0, sizeof(*o));
    o->ret = ret;
    for (i = 0; i < 16; i++) o->f[i] = pname(R, *fieldp(&w->r, i));
    o->hin = pname(R, w->r.header_in);
    o->plen = (long) w->r.http_protocol.len; o->st = w->r.state;
    o->hbpos = pname(R, w->hb->pos); o->hblast = pname(R, w->hb->last);
    o->hbstart = pname(R, w->hb->start); o->hbend = pname(R, w->hb->end);
    o->busy = pname(R, w->hc.busy); o->nbusy = (long) w->hc.nbusy;
    o->free_ = pname(R, w->hc.free);
    for (k = 0; k < s->nfree; k++) {
        o->lbuf[k] = pname(R, w->fl[k]->buf); o->lnext[k] = pname(R, w->fl[k]->next);
        o->bpos[k] = pname(R, w->fb[k]->pos); o->blast[k] = pname(R, w->fb[k]->last);
        memcpy(o->fbytes[k], w->fbytes[k], (size_t) s->flen[k]);
    }
    o->ncalls_temp = R->ncalls_temp; o->ncalls_link = R->ncalls_link;
    o->temp_size = (long) R->temp_size;
    if (R->new_buf) {
        ngx_buf_t *b = R->new_buf;
        o->has_new = 1;
        o->nbpos = pname(R, b->pos); o->nblast = pname(R, b->last);
        o->nbstart = pname(R, b->start); o->nbend = pname(R, b->end);
        memcpy(o->nbytes, b->start, (size_t) (b->end - b->start));
    }
    if (R->new_link) {
        o->has_link = 1;
        o->nlbuf = pname(R, R->new_link->buf);
        o->nlnext = pname(R, R->new_link->next);
    }
    memcpy(o->hbytes, w->hbytes, (size_t) s->P);
}

static void release(world_t *w) {
    ASAN_UNPOISON_MEMORY_REGION(w->R.arena, ARENA);
    free(w->R.arena);
}

/* which path the call took, for the counts */
static int path(const spec_t *s, const obs_t *o) {
    if (s->rl && s->st == 0) return 0;                          /* crlf */
    if (s->st != 0 && s->P - s->O >= s->size) return 1;         /* too long */
    if (s->nfree) return o->ret == -1 ? 3 : (s->st == 0 ? 2 : 4); /* free: zero/err/copy */
    if (s->nbusy >= s->num) return 5;                           /* limit */
    if (o->ncalls_link == 0) return 6;                          /* temp buf fails */
    if (o->ret == -1) return 7;                                 /* link fails */
    return s->st == 0 ? 8 : 9;                                  /* new: zero/copy */
}

static const char *pnames[] = { "crlf", "too-long", "free/state-0", "free/too-large-to-copy",
    "free/copy", "limit", "alloc-fails", "link-fails", "new/state-0", "new/copy" };

int main(int argc, char **argv) {
    long n = argc > 1 ? atol(argv[1]) : 1000000, it;
    uint64_t seed = argc > 2 ? (uint64_t) atoll(argv[2]) : 1;
    long counts[10] = {0}, bcounts[10] = {0}, nested_viol = 0, below_old = 0, adj_eq = 0;
    long elsewhere = 0, unread[10] = {0};
    spec_t s; static world_t w1, w2; static obs_t o1, o2;
    int i;
    ngx_http_core_module.ctx_index = 1;
    rng = seed * 0x9E3779B97F4A7C15ULL + 1;
    for (it = 0; it < n; it++) {
        int boundary = (it % 4 == 0) ? (int) (it / 4 % 10) : 0;
        uint32_t keep;
        long r1, r2;
        gen(&s, boundary);
        bcounts[boundary]++;
        keep = rnd() % 2;
        build(&w1, &s, (int) keep); build(&w2, &s, (int) keep);
        cur = &w1.R; r1 = (long) orig_entry(&w1.r, (ngx_uint_t) s.rl);
        cur = &w2.R; r2 = (long) new_entry(&w2.r, (ngx_uint_t) s.rl);
        observe(&w1, &s, r1, &o1);
        observe(&w2, &s, r2, &o2);
        if (memcmp(&o1, &o2, sizeof(obs_t)) != 0) {
            fprintf(stderr, "DIFFERENCE at iteration %ld (seed %llu): ret %ld vs %ld\n",
                    it, (unsigned long long) seed, r1, r2);
            for (i = 0; i < 16; i++)
                if (o1.f[i] != o2.f[i])
                    fprintf(stderr, "  field %d: %ld vs %ld\n", i, o1.f[i], o2.f[i]);
            return 1;
        }
        counts[path(&s, &o1)]++;
        if (s.unread) unread[path(&s, &o1)]++;
        if (s.rl && s.st && o1.ret == 0
            && ((s.field[13] >= 0 && s.field[12] < 0) || (s.field[15] >= 0 && s.field[14] < 0)))
            nested_viol++;
        if (s.st && o1.ret == 0) {
            int lo = 0;
            for (i = 0; i < 16; i++) if (s.field[i] >= 0 && s.field[i] < s.O) lo = 1;
            below_old += lo;
        }
        {
            int e = 0;
            for (i = 0; i < 16; i++) {
                int mine = s.rl ? (i == 0 || i >= 5) : (i >= 1 && i <= 4);
                if (!mine && s.field[i] >= 1000) e = 1;
            }
            elsewhere += e;
        }
        if (s.adj && s.rl && s.st && o1.ret == 0 && s.O < s.P
            && ((s.field[12] == s.O && s.field[13] == s.P)
                || (s.field[14] == s.O && s.field[15] == s.P)))
            adj_eq++;
        release(&w1); release(&w2);
    }
    printf("alloc_large_diff: %ld iterations, seed %llu, no difference\n", n,
           (unsigned long long) seed);
    for (i = 0; i < 10; i++) printf("  path %-24s %ld\n", pnames[i], counts[i]);
    printf("  forced: none %ld, pos-old==size %ld, pos-old==size-1 %ld, free<line %ld,"
           " free==line %ld, nbusy==num %ld, nbusy==num-1 %ld, link-fails %ld,"
           " free buffer at pos %ld, new buffer at pos %ld\n",
           bcounts[0], bcounts[1], bcounts[2], bcounts[3], bcounts[4], bcounts[5], bcounts[6],
           bcounts[7], bcounts[8], bcounts[9]);
    printf("  copies with schema_end/host_end set and schema_start/host_start NULL: %ld\n",
           nested_viol);
    printf("  copies with a field before old: %ld\n", below_old);
    printf("  calls with a pointer of the other parser outside the header buffer: %ld\n",
           elsewhere);
    printf("  calls with a pointer of the parser that was run outside the header buffer:");
    for (i = 0; i < 10; i++) if (unread[i]) printf(" %s %ld", pnames[i], unread[i]);
    printf("\n");
    if (unread[4] || unread[9]) { fprintf(stderr, "harness: such a call copied\n"); return 1; }
    printf("  copies to a buffer at pos with schema_end/host_end at pos and"
           " schema_start/host_start at old: %ld\n", adj_eq);
    return 0;
}
