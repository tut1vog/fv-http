/* Appended (by scripts/status_line_difftest.sh) to each of the two versions
 * of ngx_http_parse_status_line, after their shims.  FN names the function,
 * WRAP the wrapper.  Copies a plain state record in and out of
 * ngx_http_request_t and ngx_http_status_t, with pointers as offsets into
 * the buffer (NOPTR: NULL). */
#define NOPTR (-0x7fffffffffffffffL - 1)
struct gstate {
    unsigned long  state, version, code, count;
    unsigned       major, minor;
    long           line_start, start, end, pos;
};

static u_char *off2p(const u_char *buf, long o) { return o == NOPTR ? NULL : (u_char *) buf + o; }
static long p2off(const u_char *buf, const u_char *p) { return p == NULL ? NOPTR : p - buf; }

long WRAP(const u_char *buf, unsigned long n, struct gstate *g)
{
    ngx_http_request_t  r;
    ngx_buf_t           b;
    ngx_http_status_t   st;
    long                rc;

    r.state = g->state;
    r.http_major = g->major;
    r.http_minor = g->minor;
    st.http_version = g->version;
    st.code = g->code;
    st.count = g->count;
    st.line_start = off2p(buf, g->line_start);
    st.start = off2p(buf, g->start);
    st.end = off2p(buf, g->end);
    b.pos = (u_char *) buf + g->pos;
    b.last = (u_char *) buf + n;

    rc = FN(&r, &b, &st);

    g->state = r.state;
    g->major = r.http_major;
    g->minor = r.http_minor;
    g->version = st.http_version;
    g->code = st.code;
    g->count = st.count;
    g->line_start = p2off(buf, st.line_start);
    g->start = p2off(buf, st.start);
    g->end = p2off(buf, st.end);
    g->pos = b.pos - buf;
    return rc;
}
