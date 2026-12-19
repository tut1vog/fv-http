/* Appended (by scripts/parse_header_difftest.sh) to each of the two versions
 * of ngx_http_parse_header_line, after their shims.  FN names the function,
 * WRAP the wrapper.  Copies a plain state record in and out of ngx_http_request_t,
 * with pointers as offsets into the buffer (-1: NULL). */
#ifndef NULL
#define NULL ((void *) 0)
#endif
struct gstate {
    unsigned long  state, hash, idx;
    unsigned char  lc[32];
    long           hns, hne, hs, he, pos;
    unsigned       inv;
};

static u_char *off2p(const u_char *buf, long o) { return o < 0 ? NULL : (u_char *) buf + o; }
static long p2off(const u_char *buf, const u_char *p) { return p == NULL ? -1 : p - buf; }

long WRAP(const u_char *buf, unsigned long n, struct gstate *g, int up, unsigned long au)
{
    ngx_http_request_t  r;
    ngx_buf_t           b;
    long                rc;
    int                 j;

    r.upstream = up ? (ngx_http_upstream_t *) &r : NULL;
    r.invalid_header = g->inv;
    r.state = g->state;
    r.header_hash = g->hash;
    r.lowcase_index = g->idx;
    for (j = 0; j < 32; j++) r.lowcase_header[j] = g->lc[j];
    r.header_name_start = off2p(buf, g->hns);
    r.header_name_end = off2p(buf, g->hne);
    r.header_start = off2p(buf, g->hs);
    r.header_end = off2p(buf, g->he);
    b.pos = (u_char *) buf + g->pos;
    b.last = (u_char *) buf + n;

    rc = FN(&r, &b, au);

    g->inv = r.invalid_header;
    g->state = r.state;
    g->hash = r.header_hash;
    g->idx = r.lowcase_index;
    for (j = 0; j < 32; j++) g->lc[j] = r.lowcase_header[j];
    g->hns = p2off(buf, r.header_name_start);
    g->hne = p2off(buf, r.header_name_end);
    g->hs = p2off(buf, r.header_start);
    g->he = p2off(buf, r.header_end);
    g->pos = b.pos - buf;
    return rc;
}
