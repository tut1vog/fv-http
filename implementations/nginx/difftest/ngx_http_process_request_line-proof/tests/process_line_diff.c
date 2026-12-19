/* Differential test of ngx_http_process_request_line: the verbatim 1.31.10
 * original over the real nginx headers (orig_run) against the hand-written
 * copy c/ngx_http_process_request_line.c over its shim (new_run), built by
 * scripts/process_line_difftest.sh under ASan and UBSan.  See
 * tests/process_line_side.c for the callees.
 *
 * Each scenario (a byte stream, how the reads deliver it, the buffer size,
 * and the scripted results of the callees) runs on both sides; each side
 * writes a trace: every callee call with its arguments and, at each call
 * and at the end, request_line, method_name, http_protocol, schema,
 * request_length, headers_in.server, port, headers_in.headers, rev->handler,
 * c->log->action, the header buffer, c->timedout and c->error.  Pointers are
 * printed as block number + offset (the two sides allocate the same blocks
 * in the same order), strings with their bytes.  The traces must be equal.
 *
 * usage: process_line_diff [fuzz-iterations] [seed]   (default 5000 1) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "process_line_scen.h"

/* ---------- blocks and traces ---------- */

#define MAXBLK 4096
static int cur;                                     /* 0 orig, 1 new */
static struct { unsigned char *p; unsigned long n; } blk[2][MAXBLK];
static int nblk[2];
static char *tr[2];
static size_t trlen[2], trcap[2];
static const struct scen *cur_sc;

static void out(const char *s, size_t n)
{
    if (trlen[cur] + n + 1 > trcap[cur]) {
        trcap[cur] = (trlen[cur] + n + 1) * 2;
        tr[cur] = realloc(tr[cur], trcap[cur]);
    }
    memcpy(tr[cur] + trlen[cur], s, n);
    trlen[cur] += n;
    tr[cur][trlen[cur]] = 0;
}

static void outf(const char *fmt, long a, long b)
{
    char  buf[128];
    int   n = snprintf(buf, sizeof buf, fmt, a, b);
    out(buf, n);
}

static void outs(const char *s) { out(s, strlen(s)); }

static void esc(const unsigned char *p, unsigned long n)
{
    char  b[8];
    out("\"", 1);
    for (unsigned long i = 0; i < n; i++) {
        if (p[i] >= 0x20 && p[i] < 0x7f && p[i] != '"' && p[i] != '\\') out((const char *) p + i, 1);
        else { snprintf(b, sizeof b, "\\x%02x", p[i]); outs(b); }
    }
    out("\"", 1);
}

void *h_alloc(unsigned long size)
{
    unsigned char *p = malloc(size ? size : 1);
    if (nblk[cur] == MAXBLK) { printf("too many blocks\n"); exit(2); }
    memset(p, 0xa5, size ? size : 1);
    blk[cur][nblk[cur]].p = p;
    blk[cur][nblk[cur]].n = size;
    nblk[cur]++;
    return p;
}

void h_zero(void *p, unsigned long n) { memset(p, 0, n); }
void h_copy(void *d, const void *s, unsigned long n) { if (n) memmove(d, s, n); }

void *h_pool_alloc(void *pool, unsigned long size)
{
    (void) pool;
    t_begin("pnalloc");
    t_num("size", (long) size);
    if (cur_sc->pnalloc_fail) { t_text("result", "NULL"); return NULL; }
    return h_alloc(size);
}

static int findblk(const void *p, long *off)
{
    const unsigned char *q = p;
    for (int i = 0; i < nblk[cur]; i++)
        if (q >= blk[cur][i].p && q < blk[cur][i].p + blk[cur][i].n) { *off = q - blk[cur][i].p; return i; }
    for (int i = 0; i < nblk[cur]; i++)
        if (q == blk[cur][i].p + blk[cur][i].n) { *off = blk[cur][i].n; return i; }
    return -1;
}

static void ptr(const void *p)
{
    long  off;
    int   i;
    if (p == NULL) { outs("NULL"); return; }
    i = findblk(p, &off);
    if (i < 0) outs("ext"); else outf("B%ld+%ld", i, off);
}

void t_begin(const char *event) { outs("\n"); outs(event); }
void t_num(const char *k, long v) { outs(" "); outs(k); outf("=%ld", v, 0); }
void t_ptr(const char *k, const void *p) { outs(" "); outs(k); outs("="); ptr(p); }
void t_text(const char *k, const char *v) { outs(" "); outs(k); outs("="); outs(v); }

void t_cstr(const char *k, const char *s)
{
    outs(" "); outs(k); outs("=");
    if (s == NULL) outs("NULL"); else esc((const unsigned char *) s, strlen(s));
}

void t_str(const char *k, unsigned long len, const void *data)
{
    long  off;
    int   i;
    outs(" "); outs(k); outs("=");
    ptr(data);
    outf("/%ld", (long) len, 0);
    if (data == NULL || len == 0) return;
    i = findblk(data, &off);
    if (i >= 0 && off + len <= blk[cur][i].n) { outs(":"); esc(data, len); }
    else outs(":<outside its block>");
}

static void reset(int side)
{
    for (int i = 0; i < nblk[side]; i++) free(blk[side][i].p);
    nblk[side] = 0;
    trlen[side] = 0;
    if (tr[side]) tr[side][0] = 0;
}

/* ---------- random ---------- */

static unsigned long long rs = 88172645463325252ULL;
static unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }

/* ---------- scenarios ---------- */

static long nrun, nmis, nshown;
static const char *cover_keys[] = {
    "\nparse -> rc=0 ", "\nparse -> rc=10 ", "\nparse -> rc=11 ", "\nparse -> rc=12 ", "\nparse -> rc=13 ",
    "\nfinalize_request r=r rc=400 ", "\nfinalize_request r=r rc=414 ", "\nfinalize_request r=r rc=505 ",
    "\nclose_request r=r rc=408 ", "\nclose_request r=r rc=500 ",
    "\nprocess_request r=r", "\nprocess_request_headers ",
    "\nread -> AGAIN", "\nread -> ERROR", "\nread -> unread",
    "\nalloc -> OK (rewind)", "\nalloc -> OK (moved)", "\nalloc -> DECLINED", "\nalloc -> ERROR",
    "\nalloc -> ERROR (too large",
    "\nprocess_request_uri -> rc=-1", "\nprocess_request_uri -> rc=-5",
    "\nvalidate_host host=", "\nvalidate_host -> rc=0 ", "\nvalidate_host -> rc=-5 ", "\nvalidate_host -> rc=-1 ",
    "\npnalloc", "\nset_virtual_server -> rc=-1", "\nset_virtual_server -> rc=-5",
    "\nset_virtual_server r=r host=&r->headers_in.server", "\nset_virtual_server r=r host=local",
    "\nlist_init -> OK", "\nlist_init -> ERROR", "\nlog_error_core", "\ninvoke n=1 rev->timedout=0",
    " schema=B", " server=B", " port=8080 ", " http_protocol=B",
};
#define NCOVER (sizeof cover_keys / sizeof cover_keys[0])
static long cover[NCOVER];

static void show_scen(const struct scen *s)
{
    char  b[8];
    printf("  bytes (%lu): \"", s->nbytes);
    for (unsigned long i = 0; i < s->nbytes; i++) {
        unsigned char c = s->bytes[i];
        if (c >= 0x20 && c < 0x7f && c != '"' && c != '\\') putchar(c);
        else { snprintf(b, sizeof b, "\\x%02x", c); fputs(b, stdout); }
    }
    printf("\"\n  reads:");
    for (int i = 0; i < s->nreads; i++) {
        if (s->reads[i].kind == RD_AGAIN) printf(" AGAIN");
        else if (s->reads[i].kind == RD_ERROR) printf(" ERROR");
        else printf(" [%ld,+%ld)", s->reads[i].off, s->reads[i].len);
    }
    printf("\n  prefill %d, bufsize %lu, allocs:", s->prefill, s->bufsize);
    for (int i = 0; i < s->nalloc; i++)
        printf(" %s", s->allocs[i].kind == AL_MOVE ? "MOVE" : s->allocs[i].kind == AL_DECLINED ? "DECLINED" : "ERROR"),
        s->allocs[i].kind == AL_MOVE ? printf("(%lu)", s->allocs[i].size) : 0;
    printf("\n  timedout_at %d, uri:", s->timedout_at);
    for (int i = 0; i < s->nuri; i++) printf(" %ld", s->uri[i]);
    printf(", host %s", s->host_real ? "real" : "scripted:");
    if (!s->host_real)
        for (int i = 0; i < s->nhost; i++)
            printf(" {rc %ld newlen %ld port %ld lower %d}", s->host[i].rc, s->host[i].newlen, s->host[i].port, s->host[i].lower);
    printf(", pnalloc_fail %d, vs:", s->pnalloc_fail);
    for (int i = 0; i < s->nvs; i++) printf(" %ld", s->vs[i]);
    printf(", list_rc %ld, log_level %lu\n", s->list_rc, s->log_level);
}

static void run(const struct scen *s, const char *label)
{
    cur_sc = s;
    reset(0); reset(1);
    cur = 0; orig_run(s);
    cur = 1; new_run(s);
    nrun++;
    for (size_t k = 0; k < NCOVER; k++)
        for (const char *p = tr[0]; (p = strstr(p, cover_keys[k])) != NULL; p++) cover[k]++;
    if (trlen[0] != trlen[1] || memcmp(tr[0], tr[1], trlen[0]) != 0) {
        nmis++;
        if (nshown++ < 5) {
            size_t i = 0, ls = 0;
            while (i < trlen[0] && i < trlen[1] && tr[0][i] == tr[1][i]) { if (tr[0][i] == '\n') ls = i; i++; }
            printf("MISMATCH (%s):\n", label);
            show_scen(s);
            printf("  common trace up to the difference ends with:%.*s\n", (int) (ls > 600 ? 600 : ls),
                   tr[0] + (ls > 600 ? ls - 600 : 0));
            printf("  orig:%.400s\n  new: %.400s\n", tr[0] + ls, tr[1] + ls);
        }
    }
    if (getenv("PL_TRACE")) printf("=== %s\n%s\n", label, tr[0]);
}

static void base(struct scen *s, const unsigned char *b, unsigned long n)
{
    memset(s, 0, sizeof *s);
    s->bytes = b;
    s->nbytes = n;
    s->bufsize = 1024;
    s->timedout_at = -1;
    s->host_real = 1;
    s->log_level = 7;
}

static void rd(struct scen *s, int kind, long off, long len)
{
    if (s->nreads == SC_MAXRD) return;
    s->reads[s->nreads].kind = kind;
    s->reads[s->nreads].off = off;
    s->reads[s->nreads].len = len;
    s->nreads++;
}

/* the whole stream in pieces of [1, maxpiece], AGAIN between pieces with
 * probability again/8 */
static void pieces(struct scen *s, long maxpiece, int again)
{
    long  off = 0, n;
    while (off < (long) s->nbytes && s->nreads < SC_MAXRD - 2) {
        n = 1 + rnd() % maxpiece;
        if (off + n > (long) s->nbytes) n = s->nbytes - off;
        rd(s, RD_DATA, off, n);
        off += n;
        if (off < (long) s->nbytes && (long) (rnd() % 8) < again) rd(s, RD_AGAIN, 0, 0);
    }
    if (off < (long) s->nbytes) rd(s, RD_DATA, off, s->nbytes - off);
}

static void al(struct scen *s, int kind, unsigned long size)
{
    s->allocs[s->nalloc].kind = kind;
    s->allocs[s->nalloc].size = size;
    s->nalloc++;
}

static void hs(struct scen *s, long rc, long newlen, long port, int lower)
{
    s->host_real = 0;
    s->host[s->nhost].rc = rc;
    s->host[s->nhost].newlen = newlen;
    s->host[s->nhost].port = port;
    s->host[s->nhost].lower = lower;
    s->nhost++;
}

#define NPRESET 28

/* preset p applied to the stream b[0..n) */
static void preset(struct scen *s, int p, const unsigned char *b, unsigned long n)
{
    unsigned long half = n / 2 ? n / 2 : 1;

    base(s, b, n);
    switch (p) {
    case 0: rd(s, RD_DATA, 0, n); break;                                   /* one read */
    case 1: for (unsigned long i = 0; i < n; i++) { rd(s, RD_DATA, i, 1); rd(s, RD_AGAIN, 0, 0); } break;
    case 2: for (unsigned long i = 0; i < n; i++) rd(s, RD_DATA, i, 1); break;  /* no AGAIN between */
    case 3: rd(s, RD_AGAIN, 0, 0); rd(s, RD_DATA, 0, n); break;            /* AGAIN at the start */
    case 4: rd(s, RD_ERROR, 0, 0); break;                                  /* ERROR at the start */
    case 5: rd(s, RD_DATA, 0, half); rd(s, RD_ERROR, 0, 0); break;         /* ERROR mid-line */
    case 6: s->timedout_at = 0; rd(s, RD_DATA, 0, n); break;               /* timed out */
    case 7: rd(s, RD_DATA, 0, half); rd(s, RD_AGAIN, 0, 0); s->timedout_at = 1;
            rd(s, RD_DATA, half, n - half); break;
    case 8: s->bufsize = half; pieces(s, 7, 2); al(s, AL_MOVE, 4096); break; /* too long: moved */
    case 9: s->bufsize = half; pieces(s, 7, 2); al(s, AL_DECLINED, 0); break;
    case 10: s->bufsize = half; pieces(s, 7, 2); al(s, AL_ERROR, 0); break;
    case 11: s->bufsize = (n + 2) / 3; pieces(s, 5, 3);                    /* moved twice */
             al(s, AL_MOVE, (n + 2) / 3 + 2); al(s, AL_MOVE, 4096); break;
    case 12: s->bufsize = half; pieces(s, 7, 2); al(s, AL_MOVE, 1); break; /* new buffer too small */
    case 13: rd(s, RD_DATA, 0, n); s->nuri = 1; s->uri[0] = -1; break;     /* process_request_uri */
    case 14: rd(s, RD_DATA, 0, n); s->nuri = 1; s->uri[0] = -5; break;
    case 15: rd(s, RD_DATA, 0, n); hs(s, 0, 3, 8080, 1); break;            /* scripted host */
    case 16: rd(s, RD_DATA, 0, n); hs(s, -5, 0, 0, 0); break;
    case 17: rd(s, RD_DATA, 0, n); hs(s, -1, 0, 0, 0); break;
    case 18: rd(s, RD_DATA, 0, n); s->pnalloc_fail = 1; break;             /* real host, pnalloc fails */
    case 19: rd(s, RD_DATA, 0, n); s->nvs = 1; s->vs[0] = -1; break;        /* set_virtual_server */
    case 20: rd(s, RD_DATA, 0, n); s->nvs = 2; s->vs[0] = 0; s->vs[1] = -1; break;
    case 21: rd(s, RD_DATA, 0, n); s->nvs = 2; s->vs[0] = -5; s->vs[1] = -5; break;
    case 22: rd(s, RD_DATA, 0, n); s->list_rc = -1; break;                 /* ngx_list_init fails */
    case 23: rd(s, RD_DATA, 0, n); s->log_level = 6; break;                /* info not logged */
    case 24: rd(s, RD_DATA, 0, n); hs(s, 0, -1, 0, 0); s->nvs = 1; s->vs[0] = -1; break;
    case 25: s->bufsize = 4; pieces(s, 3, 4); al(s, AL_MOVE, 4096); break;  /* tiny buffer */
    case 26: s->prefill = 1; rd(s, RD_DATA, 0, n); break;                  /* data already read */
    case 27: s->prefill = 1; s->bufsize = half; pieces(s, 7, 2); al(s, AL_MOVE, 4096); break;
    }
}

static const char *directed[] = {
    "GET / HTTP/1.1\r\n",
    "GET /a/b.html?x=1&y=2 HTTP/1.0\r\n",
    "POST /submit HTTP/1.1\n",
    "HEAD / HTTP/1.0\r\n",
    "GET http://example.com/ HTTP/1.1\r\n",
    "GET http://example.com:8080/path?q HTTP/1.1\r\n",
    "GET https://example.com HTTP/1.1\r\n",
    "GET http://[::1]/ HTTP/1.1\r\n",
    "GET http://[2001:db8::7]:443/x HTTP/1.0\r\n",
    "GET http://Example.COM./ HTTP/1.1\r\n",
    "GET http://a..b/ HTTP/1.1\r\n",
    "GET http://a:99999/ HTTP/1.1\r\n",
    "CONNECT example.com:443 HTTP/1.1\r\n",
    "GET /\r\n",
    "GET /index.html\n",
    "GET http://example.com/\r\n",
    "GET http://EXAMPLE.com:81/x\n",
    "GET http://[::1]:8000/\r\n",
    "GET http://example.com/ HTTP/0.9\r\n",
    "POST /\r\n",
    "get / HTTP/1.1\r\n",
    "GET /\x01 HTTP/1.1\r\n",
    "GET / XTTP/1.1\r\n",
    "GET / HTTP/2.0\r\n",
    "GET / HTTP/1.1000\r\n",
    "GET / HTTP/1.1x\r\n",
    "\r\n\r\n\r\n\r\nGET / HTTP/1.1\r\n",
    "\r\n\r\n\r\n\r\n\r\n\r\n",
    "GET / HTTP/1.1",
    "GET /a/very/long/path/that/goes/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on"
        "/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on"
        "/and/on/and/on/and/on/and/on/and/on/and/on/index.html?with=args&and=more HTTP/1.1\r\n",
    "GET http://long-host-name.example.com:8080/a/very/long/path/that/goes/on/and/on/and/on"
        "/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on/and/on HTTP/1.1\r\n",
    "GET / HTTP/1.1\r\nHost: x\r\n\r\n",
};
#define NDIRECTED (sizeof directed / sizeof directed[0])

/* ---------- fuzz ---------- */

static size_t put(unsigned char *b, size_t L, const char *s) { size_t n = strlen(s); memcpy(b + L, s, n); return L + n; }
#define PICK(a) a[rnd() % (sizeof a / sizeof a[0])]

static size_t gen_line(unsigned char *b)
{
    static const char *meth[] = { "GET", "GET", "GET", "HEAD", "POST", "PUT", "DELETE", "OPTIONS", "CONNECT",
        "PATCH", "TRACE", "PROPFIND", "get", "GE", "GETX", "M-SEARCH", "" };
    static const char *sp[] = { " ", " ", " ", "  ", "\t", "" };
    static const char *scheme[] = { "http://", "http://", "https://", "HTTP://", "h:/", "ws://", "http:" };
    static const char *host[] = { "example.com", "h", "Example.COM", "a..b", "a.", ".", "1.2.3.4", "[::1]",
        "[2001:db8::1]", "[v1.x]", "[", "[]", "ho_st", "a%20b", "x-y.z", "" };
    static const char *port[] = { "", "", "", ":80", ":8080", ":", ":99999", ":65535", ":0080", ":8a" };
    static const char *seg[] = { "/", "/", "a", "bc", ".", "..", "%", "%2e", "+", "#", "?", "?x=1", ".html",
        "\\", "~", "\x80", "\x7f", "\x01", "*", ":", ";", "@", "/./", "/../" };
    static const char *ver[] = { " HTTP/1.1", " HTTP/1.1", " HTTP/1.1", " HTTP/1.0", " HTTP/1.0", " HTTP/0.9",
        " HTTP/2.0", " HTTP/1.1000", " HTTP/1.", " HTTX/1.1", " http/1.1", " HTTP/10.1", " HTTP/1.99", "", "" };
    static const char *eol[] = { "\r\n", "\r\n", "\r\n", "\n", "\r", "\rX\n", "" };
    size_t L = 0;
    int    n;

    if (rnd() % 8 == 0) for (n = rnd() % 6; n > 0; n--) L = put(b, L, rnd() % 2 ? "\r\n" : "\n");
    L = put(b, L, PICK(meth));
    L = put(b, L, PICK(sp));
    switch (rnd() % 6) {
    case 0: case 1: case 2:
        b[L++] = '/';
        break;
    case 3: case 4:
        L = put(b, L, PICK(scheme)); L = put(b, L, PICK(host)); L = put(b, L, PICK(port));
        if (rnd() % 3) b[L++] = '/';
        break;
    default:
        L = put(b, L, PICK(host)); L = put(b, L, PICK(port));
        break;
    }
    for (n = rnd() % (rnd() % 8 ? 6 : 60); n > 0; n--) L = put(b, L, PICK(seg));
    L = put(b, L, PICK(ver));
    L = put(b, L, PICK(eol));
    if (rnd() % 4 == 0) L = put(b, L, "Host: x\r\n\r\n");
    for (n = rnd() % 4 == 0 ? 1 + rnd() % 3 : 0; n > 0 && L > 0; n--) b[rnd() % L] = rnd();   /* mutate */
    return L;
}

static void fuzz_config(struct scen *s, const unsigned char *b, unsigned long n)
{
    base(s, b, n);
    switch (rnd() % 4) {
    case 0: s->bufsize = n + rnd() % 64 + 1; break;
    case 1: s->bufsize = 1024; break;
    default: s->bufsize = 1 + rnd() % (n + 1); break;
    }
    if (rnd() % 6 == 0) rd(s, RD_AGAIN, 0, 0);
    else if (rnd() % 3 == 0) s->prefill = 1;
    pieces(s, rnd() % 3 ? 1 + rnd() % (n + 1) : 1 + rnd() % 4, rnd() % 6);
    if (rnd() % 10 == 0) {                                  /* an ERROR somewhere */
        int at = rnd() % (s->nreads + 1);
        s->nreads = at;
        rd(s, RD_ERROR, 0, 0);
    }
    for (int i = 0, k = rnd() % (SC_MAXAL + 1); i < k; i++) {
        int r = rnd() % 8;
        al(s, r < 5 ? AL_MOVE : r < 7 ? AL_DECLINED : AL_ERROR,
           rnd() % 8 == 0 ? 1 + rnd() % 8 : s->bufsize + 1 + rnd() % (2 * n + 8));
    }
    if (rnd() % 12 == 0) s->timedout_at = rnd() % 4;
    if (rnd() % 8 == 0) { s->nuri = 1; s->uri[0] = rnd() % 2 ? -1 : -5; }
    if (rnd() % 4 == 0) {
        static const long hrc[] = { 0, 0, 0, -5, -1 };
        hs(s, PICK(hrc), rnd() % 3 ? -1 : (long) (rnd() % 6), rnd() % 70000 & 0xffff, rnd() % 2);
    }
    if (rnd() % 10 == 0) s->pnalloc_fail = 1;
    if (rnd() % 6 == 0) {
        static const long vrc[] = { 0, -1, -5, 1 };
        s->nvs = 2; s->vs[0] = PICK(vrc); s->vs[1] = PICK(vrc);
    }
    if (rnd() % 10 == 0) s->list_rc = -1;
    s->log_level = rnd() % 4 ? 7 : rnd() % 9;
}

int main(int argc, char **argv)
{
    long          iters = argc > 1 ? atol(argv[1]) : 5000;
    long          ndir;
    static struct scen  s;
    static unsigned char line[4096];
    char          label[64];

    if (argc > 2) rs ^= (unsigned long long) atol(argv[2]) * 0x9e3779b97f4a7c15ULL;
    setvbuf(stdout, NULL, _IOLBF, 0);

    for (size_t d = 0; d < NDIRECTED; d++)
        for (int p = 0; p < NPRESET; p++) {
            const unsigned char *b = (const unsigned char *) directed[d];
            preset(&s, p, b, strlen(directed[d]));
            snprintf(label, sizeof label, "directed %zu preset %d", d, p);
            run(&s, label);
        }
    ndir = nrun;

    for (long it = 0; it < iters; it++) {
        size_t L = gen_line(line);
        if (L == 0) { it--; continue; }
        fuzz_config(&s, line, L);
        snprintf(label, sizeof label, "fuzz %ld", it);
        run(&s, label);
    }

    printf("coverage (events in the original's traces):\n");
    int missing = 0;
    for (size_t k = 0; k < NCOVER; k++) {
        const char *key = cover_keys[k];
        printf("  %8ld  %s\n", cover[k], key[0] == '\n' ? key + 1 : key);
        if (cover[k] == 0) missing++;
    }
    printf("%ld scenarios (%ld directed: %zu lines x %d presets; %ld fuzzed), %ld mismatches, "
           "%d coverage keys never hit\n", nrun, ndir, NDIRECTED, NPRESET, nrun - ndir, nmis, missing);
    return nmis || missing ? 1 : 0;
}
