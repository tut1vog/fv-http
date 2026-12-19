/* Harness of ngx_http_process_request_headers: the callees, as recording
 * stubs, and a run (the read events of one connection).  Included after the
 * original (with ORIG defined) and after the verified copy; the driver is
 * tests/process_request_headers_diff.c.  Every call and its result go to the
 * trace; pointers are printed as offsets in the run's arena, which is the
 * same memory for both runs. */
#include <stdarg.h>
#include <string.h>
#include <stdint.h>
#include "process_request_headers_io.h"

ngx_module_t  ngx_http_core_module = { 3 };

#ifndef ORIG
/* what the copy's proof-only shims ngx_fv_lowcase / ngx_fv_http name (the
 * parser unit's table and literal, which C does not export); never called */
u_char      lowcase[256];
const char  __stringlit_1[5] = "HTTP";
#endif

static const struct scen *S;
static ngx_http_request_t *R;
static ngx_connection_t *C;
static ngx_event_t *REV;
static struct { ngx_uint_t log_level; } LOGS = { 8 };   /* logs everything */
#define LOG (*(ngx_log_t *) &LOGS)
static ngx_http_core_srv_conf_t CSCF[2];
static ngx_http_core_main_conf_t CMCF;
static void *SRV[2][4], *MAIN[4];
static int gone, nalloc, nbusy, npush, npnalloc, nhandler, ncut, nevent, chunk_open;
static size_t sent;
#define MAXH 4096
static ngx_table_elt_t *H[MAXH];
static int nh;

static long off(const void *p) { return arena_off(p); }

static void
snapshot(const char *why)
{
    ngx_buf_t *b = R->header_in;
    tr("%s: state=%lu hash=%lu li=%lu inv=%u hns=%ld hne=%ld hs=%ld he=%ld"
       " rl=%ld count=%lu ling=%u hst=%u srv=%d buf=%ld pos=%ld last=%ld end=%ld\n",
       why, (unsigned long) R->state, (unsigned long) R->header_hash,
       (unsigned long) R->lowcase_index, (unsigned) R->invalid_header,
       off(R->header_name_start), off(R->header_name_end), off(R->header_start),
       off(R->header_end), (long) R->request_length,
       (unsigned long) R->headers_in.count, (unsigned) R->lingering_close,
       (unsigned) R->http_state, R->srv_conf == SRV[1], off(b->start), off(b->pos),
       off(b->last), off(b->end));
    tr("lowcase_header=");
    tr_bytes(R->lowcase_header, NGX_HTTP_LC_HEADER_LEN);
    tr("\n");
}

static void
end_request(const char *what, ngx_int_t rc)
{
    tr("%s %ld\n", what, (long) rc);
    if (gone) { tr("BUG: request used after it ended\n"); return; }
    snapshot("final");
    gone = 1;
    arena_poison(R, 1024);       /* the function must not touch *r now */
}

void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc)
{ end_request("finalize", rc); }
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc)
{ end_request("close", rc); }

void ngx_http_run_posted_requests(ngx_connection_t *c)
{ tr("run_posted c=%d\n", c == C); }

ngx_int_t
ngx_http_process_request_header(ngx_http_request_t *r)
{
    tr("process_request_header\n");
    if (S->prh_fail) { end_request("finalize", NGX_HTTP_BAD_REQUEST); return NGX_ERROR; }
    return NGX_OK;
}

void ngx_http_process_request(ngx_http_request_t *r)
{ end_request("process_request", 0); }

#ifdef ORIG
void
ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    tr("log %lu %d \"%s\"", (unsigned long) level, err, fmt);
    if (strstr(fmt, "%*s")) {
        size_t len = va_arg(ap, size_t);
        u_char *s = va_arg(ap, u_char *);
        tr(" len=%zu at=%ld [", len, off(s));
        tr_bytes(s, len);
        tr("]");
        if (strstr(fmt, "%02xd")) tr(" x=%d", va_arg(ap, int));
    }
    tr("\n");
    va_end(ap);
}
#else
void ngx_log_error0(ngx_uint_t level, ngx_log_t *log, ngx_err_t err, const char *fmt)
{ tr("log %lu %d \"%s\"\n", (unsigned long) level, err, fmt); }
void ngx_log_error_s(ngx_uint_t level, ngx_log_t *log, ngx_err_t err, const char *fmt,
    size_t len, u_char *s)
{
    tr("log %lu %d \"%s\" len=%zu at=%ld [", (unsigned long) level, err, fmt, len, off(s));
    tr_bytes(s, len);
    tr("]\n");
}
void ngx_log_error_sx(ngx_uint_t level, ngx_log_t *log, ngx_err_t err, const char *fmt,
    size_t len, u_char *s, int x)
{
    tr("log %lu %d \"%s\" len=%zu at=%ld [", (unsigned long) level, err, fmt, len, off(s));
    tr_bytes(s, len);
    tr("] x=%d\n", x);
}
#endif

/* A model of ngx_http_alloc_large_header_buffer(r, 0), nginx-1.31.10
 * ngx_http_request.c:1657-1821 (hc->free empty), with the relocation done
 * on integers so that the stub has no UB of its own; it notes the inputs of
 * Finding 1 first. */
static u_char *
reloc(u_char *p, u_char *old, u_char *new)
{ return (u_char *) ((uintptr_t) new + ((uintptr_t) p - (uintptr_t) old)); }

ngx_int_t
ngx_http_alloc_large_header_buffer(ngx_http_request_t *r, ngx_uint_t request_line)
{
    ngx_buf_t *ob = r->header_in, *b;
    u_char *old = r->header_name_start, *new;
    u_char *ps[3];
    int i;

    tr("alloc state=%lu", (unsigned long) r->state);
    if (r->state != 0) {
        ps[0] = r->header_name_end; ps[1] = r->header_start; ps[2] = r->header_end;
        f1_calls++;
        for (i = 0; i < 3; i++) {
            if (ps[i] == NULL) continue;
            if ((uintptr_t) ps[i] < (uintptr_t) ob->start || (uintptr_t) ps[i] > (uintptr_t) ob->end)
                f1_note(1);
            else if ((uintptr_t) ps[i] < (uintptr_t) old) f1_note(0);
            else if ((uintptr_t) ps[i] > (uintptr_t) ob->pos) f1_note(2);
        }
        if ((size_t) ((uintptr_t) ob->pos - (uintptr_t) old) >= S->large_size) {
            tr(" -> DECLINED (line too long)\n");
            return NGX_DECLINED;
        }
    }
    if (nbusy >= S->large_num) { tr(" -> DECLINED (no buffer)\n"); return NGX_DECLINED; }
    if (++nalloc == S->alloc_fail_at) { tr(" -> ERROR\n"); return NGX_ERROR; }
    b = arena_alloc(sizeof(ngx_buf_t) < 64 ? 64 : sizeof(ngx_buf_t));
    memset(b, 0, sizeof(*b));
    b->start = arena_alloc(S->large_size);
    b->pos = b->last = b->start;
    b->end = b->start + S->large_size;
    nbusy++;
    if (r->state == 0) {
        r->header_in = b;
        tr(" -> OK buf=%ld\n", off(b->start));
        return NGX_OK;
    }
    new = b->start;
    memcpy(new, old, ob->pos - old);
    b->pos = new + (ob->pos - old);
    b->last = new + (ob->pos - old);
    r->header_name_start = new;
    if (r->header_name_end) r->header_name_end = reloc(r->header_name_end, old, new);
    if (r->header_start) r->header_start = reloc(r->header_start, old, new);
    if (r->header_end) r->header_end = reloc(r->header_end, old, new);
    r->header_in = b;
    tr(" -> OK buf=%ld copied=%ld\n", off(b->start), (long) (b->pos - new));
    return NGX_OK;
}

/* ngx_http_read_request_header with c->recv delivering the scenario's
 * chunks: one chunk per read event (then NGX_AGAIN), possibly over several
 * calls when the buffer is short; after the last chunk, NGX_AGAIN, or end
 * of file (finalize 400, NGX_ERROR) if the scenario says so. */
ssize_t
ngx_http_read_request_header(ngx_http_request_t *r)
{
    ngx_buf_t *b = r->header_in;
    ssize_t n = b->last - b->pos;
    size_t avail, room;

    if (n > 0) { tr("read buffered %ld\n", (long) n); return n; }
    if (ncut < S->ncuts && chunk_open) {
        avail = S->cuts[ncut] - sent;
        room = b->end - b->last;
        n = avail < room ? avail : room;
        if (n > 0) {
            memcpy(b->last, S->in + sent, n);
            sent += n;
            if (sent == S->cuts[ncut]) { ncut++; chunk_open = 0; }
            b->last += n;
            tr("read %ld [", (long) n); tr_bytes(b->last - n, n); tr("]\n");
            return n;
        }
    }
    if (ncut >= S->ncuts && S->eof) {
        tr("read eof\nlog \"client prematurely closed connection\"\n");
        end_request("finalize", NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }
    tr("read again\n");
    return NGX_AGAIN;
}

void *
ngx_list_push(ngx_list_t *list)
{
    void *p;
    tr("list_push ok=%d", list == &R->headers_in.headers);
    if (++npush == S->push_fail_at || nh == MAXH) { tr(" -> NULL\n"); return NULL; }
    p = arena_alloc(64);
    H[nh++] = p;
    tr(" -> %ld\n", off(p));
    return p;
}

void *
ngx_pnalloc(ngx_pool_t *pool, size_t size)
{
    void *p;
    tr("pnalloc %zu", size);
    if (++npnalloc == S->pnalloc_fail_at) { tr(" -> NULL\n"); return NULL; }
    p = arena_alloc(size);
    tr(" -> %ld\n", off(p));
    return p;
}

#ifdef ORIG
u_char *
#else
void                                     /* as the copy declares it */
#endif
ngx_strlow(u_char *dst, u_char *src, size_t n)
{
    tr("strlow %ld %ld %zu\n", off(dst), off(src), n);
    while (n) {
        *dst = (*src >= 'A' && *src <= 'Z') ? (*src | 0x20) : *src;
        dst++; src++; n--;
    }
#ifdef ORIG
    return dst;
#endif
}

/* The known headers, and ngx_hash_find over a 7-bucket table built by
 * ngx_hash_init: the bucket of key, then the name compared. */
static ngx_int_t handler(ngx_http_request_t *r, ngx_table_elt_t *h, ngx_uint_t offset);
static ngx_http_header_t KH[] = {
    { { 4, (u_char *) "host" }, 1, handler },
    { { 14, (u_char *) "content-length" }, 2, handler },
    { { 10, (u_char *) "user-agent" }, 3, handler },
    { { 10, (u_char *) "connection" }, 4, handler },
    { { 17, (u_char *) "transfer-encoding" }, 5, handler },
    { { 6, (u_char *) "cookie" }, 6, handler },
};

static ngx_uint_t
key_of(const u_char *s, size_t n)
{ ngx_uint_t k = 0; while (n--) k = k * 31 + *s++; return k; }

void *
ngx_hash_find(ngx_hash_t *hash, ngx_uint_t key, u_char *name, size_t len)
{
    size_t i;
    tr("hash_find ok=%d key=%lu [", hash == &CMCF.headers_in_hash, (unsigned long) key);
    tr_bytes(name, len);
    for (i = 0; i < sizeof(KH) / sizeof(KH[0]); i++) {
        if (key_of(KH[i].name.data, KH[i].name.len) % 7 == key % 7
            && KH[i].name.len == len && memcmp(KH[i].name.data, name, len) == 0)
        {
            tr("] -> %s\n", KH[i].name.data);
            return &KH[i];
        }
    }
    tr("] -> NULL\n");
    return NULL;
}

static ngx_int_t
handler(ngx_http_request_t *r, ngx_table_elt_t *h, ngx_uint_t offset)
{
    tr("handler %lu r=%d h=%ld\n", (unsigned long) offset, r == R, off(h));
    if (++nhandler == S->handler_fail_at) {
        end_request("finalize", NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }
    if (offset == 1 && S->host_switch) r->srv_conf = SRV[1];
    h->next = NULL;
    return NGX_OK;
}

static const char reqline[] = "GET / HTTP/1.1\r\n";

void
WRAP_RUN(const struct scen *s)
{
    ngx_buf_t *b;
    int i;

    S = s; gone = nalloc = nbusy = npush = npnalloc = nhandler = ncut = nevent = 0;
    nh = 0; sent = 0;
    R = arena_alloc(1024);
    memset(R, 0, sizeof(*R));
    arena_poison((char *) R + sizeof(*R), 1024 - sizeof(*R));
    /* fixed sizes: the same addresses in both runs */
    C = arena_alloc(256); memset(C, 0, sizeof(*C));
    REV = arena_alloc(256); memset(REV, 0, sizeof(*REV));
    b = arena_alloc(64); memset(b, 0, sizeof(*b));
    b->start = arena_alloc(s->client_size);
    b->end = b->start + s->client_size;
    memcpy(b->start, reqline, 16);
    b->pos = b->last = b->start + 16;
    REV->data = C; C->data = R; C->log = &LOG;
#ifdef ORIG
    REV->log = &LOG; C->read = REV; R->connection = C;
#endif
    for (i = 0; i < 2; i++) {
        CSCF[i].max_headers = s->max_headers;
        CSCF[i].ignore_invalid_headers = i ? !s->ignore_invalid : s->ignore_invalid;
        CSCF[i].underscores_in_headers = i ? !s->underscores : s->underscores;
        SRV[i][3] = &CSCF[i];
    }
    MAIN[3] = &CMCF;
    R->main_conf = MAIN; R->srv_conf = SRV[0];
    R->header_in = b;
    R->request_length = 16;
    R->pool = (ngx_pool_t *) &LOG;
    /* the first chunk came with the request line */
    chunk_open = 1;
    if (s->ncuts > 0 && s->cuts[0] <= s->client_size - 16) {
        memcpy(b->last, s->in, s->cuts[0]);
        b->last += s->cuts[0];
        sent = s->cuts[0]; ncut = 1; chunk_open = 0;
    }
    for (;;) {
        nevent++;
        REV->timedout = (nevent == s->timeout_at);
        tr("event %d\n", nevent);
        ngx_http_process_request_headers(REV);
        if (gone) break;
        if (C->timedout) { tr("BUG: timedout without close\n"); break; }
        if (ncut >= s->ncuts && !s->eof) { snapshot("waiting"); break; }
        chunk_open = 1;
        if (nevent > 100000) { tr("BUG: no progress\n"); break; }
    }
    tr("timedout=%u\n", (unsigned) C->timedout);
    for (i = 0; i < nh; i++) {
        ngx_table_elt_t *h = H[i];
        tr("h%d hash=%lu key=%zu@%ld value=%zu@%ld lk=%ld next=%ld\n", i,
           (unsigned long) h->hash, h->key.len, off(h->key.data), h->value.len,
           off(h->value.data), off(h->lowcase_key), off(h->next));
        if (h->key.data) {
            tr(" key="); tr_bytes(h->key.data, h->key.len + 1);
            tr(" value="); tr_bytes(h->value.data, h->value.len + 1);
            if (h->lowcase_key) { tr(" lk="); tr_bytes(h->lowcase_key, h->key.len); }
            tr(" key_lc_hash_ok=%d", h->lowcase_key
               && key_of(h->lowcase_key, h->key.len) == h->hash);
            tr("\n");
        }
    }
}
