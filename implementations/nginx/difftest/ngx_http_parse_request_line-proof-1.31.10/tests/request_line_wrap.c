/* Appended (by scripts/request_line_difftest.sh) to each version of
 * ngx_http_parse_request_line, after its shim.  FN names the function, WRAP
 * the wrapper.  Copies a plain state record in and out of
 * ngx_http_request_t, with pointers as offsets into the buffer (NOPTR:
 * NULL). */
#define NOPTR (-0x7fffffffffffffffL - 1)
struct gstate {
    unsigned long  state, method, version, hplen;
    unsigned       major, minor, cx, qu, pl, em;
    long           rs, me, ss, se, hs, he, us, ue, ux, as, re, hp, pos;
};

static u_char *off2p(const u_char *buf, long o) { return o == NOPTR ? NULL : (u_char *) buf + o; }
static long p2off(const u_char *buf, const u_char *p) { return p == NULL ? NOPTR : p - buf; }

long WRAP(const u_char *buf, unsigned long n, struct gstate *g)
{
    ngx_http_request_t  r;
    ngx_buf_t           b;
    long                rc;

    r.method = g->method;
    r.http_version = g->version;
    r.http_protocol.len = g->hplen;
    r.http_protocol.data = off2p(buf, g->hp);
    r.complex_uri = g->cx;
    r.quoted_uri = g->qu;
    r.plus_in_uri = g->pl;
    r.empty_path_in_uri = g->em;
    r.state = g->state;
    r.uri_start = off2p(buf, g->us);
    r.uri_end = off2p(buf, g->ue);
    r.uri_ext = off2p(buf, g->ux);
    r.args_start = off2p(buf, g->as);
    r.request_start = off2p(buf, g->rs);
    r.request_end = off2p(buf, g->re);
    r.method_end = off2p(buf, g->me);
    r.schema_start = off2p(buf, g->ss);
    r.schema_end = off2p(buf, g->se);
    r.host_start = off2p(buf, g->hs);
    r.host_end = off2p(buf, g->he);
    r.http_minor = g->minor;
    r.http_major = g->major;
    b.pos = (u_char *) buf + g->pos;
    b.last = (u_char *) buf + n;

    rc = FN(&r, &b);

    g->method = r.method;
    g->version = r.http_version;
    g->hplen = r.http_protocol.len;
    g->hp = p2off(buf, r.http_protocol.data);
    g->cx = r.complex_uri;
    g->qu = r.quoted_uri;
    g->pl = r.plus_in_uri;
    g->em = r.empty_path_in_uri;
    g->state = r.state;
    g->us = p2off(buf, r.uri_start);
    g->ue = p2off(buf, r.uri_end);
    g->ux = p2off(buf, r.uri_ext);
    g->as = p2off(buf, r.args_start);
    g->rs = p2off(buf, r.request_start);
    g->re = p2off(buf, r.request_end);
    g->me = p2off(buf, r.method_end);
    g->ss = p2off(buf, r.schema_start);
    g->se = p2off(buf, r.schema_end);
    g->hs = p2off(buf, r.host_start);
    g->he = p2off(buf, r.host_end);
    g->minor = r.http_minor;
    g->major = r.http_major;
    g->pos = b.pos - buf;
    return rc;
}
