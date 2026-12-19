/* One side of the differential test of ngx_http_process_request_line.
 * Appended (by scripts/process_line_difftest.sh) to a translation unit that
 * already holds, under the side's struct definitions:
 *   - ngx_http_process_request_line itself (the verbatim original over the
 *     real nginx headers, or c/ngx_http_process_request_line.c over its shim);
 *   - the verbatim 1.31.10 ngx_http_parse_request_line, renamed SIDE##parse_real.
 * SIDE is orig_ or new_; every callee name is #defined to SIDE<name> before
 * the headers, so the two sides link into one program.  LOG_VARIADIC is set
 * where ngx_log_error_core has its real `...`.
 *
 * Callees (all record their call, arguments and a snapshot of the request):
 *   ngx_http_read_request_header       model of the real one: returns the
 *       unread bytes if any (the first data may be in the buffer before
 *       the first call, as ngx_http_wait_request_handler leaves it); else
 *       the next scripted read: AGAIN, ERROR (the
 *       real one's c->error = 1, action, finalize(400) first) or data
 *       appended at last (at most end - last; the rest stays for the next read).
 *   ngx_http_parse_request_line        the real 1.31.10 parser.
 *   ngx_http_alloc_large_header_buffer model of the real one: state 0 rewinds
 *       the buffer; else scripted MOVE (new buffer, copy request_start..pos,
 *       relocate the pointers exactly as the real one; ERROR if too small),
 *       DECLINED or ERROR.
 *   ngx_http_validate_host             the real 1.31.10 one, or scripted.
 *   ngx_http_process_request_uri, ngx_http_set_virtual_server,
 *   ngx_list_init                       scripted return (list_init fills the
 *       list as the real inline one does).
 *   the rest                            record only. */
#include "process_line_scen.h"

#define CAT_(a, b) a##b
#define CAT(a, b) CAT_(a, b)
#define S(x) CAT(SIDE, x)

static ngx_http_request_t   pl_r;
static ngx_connection_t     pl_c;
static ngx_event_t          pl_rev;
static ngx_log_t            pl_log;
static char                 pl_pool[64];
static const struct scen   *sc;
static int                  rd_i, al_i, uri_i, vs_i, host_i, terminal;
static long                 rd_done;          /* bytes of reads[rd_i] already delivered */

static void str(const char *k, ngx_str_t *s) { t_str(k, s->len, s->data); }

static void snap(void)
{
    ngx_http_request_t  *r = &pl_r;
    ngx_list_t          *l = &r->headers_in.headers;

    str("request_line", &r->request_line);
    str("method_name", &r->method_name);
    str("http_protocol", &r->http_protocol);
    str("schema", &r->schema);
    t_num("request_length", (long) r->request_length);
    str("server", &r->headers_in.server);
    t_num("port", r->port);
    t_text("headers.last", l->last == NULL ? "NULL" : l->last == &l->part ? "&part" : "?");
    t_ptr("headers.elts", l->part.elts);
    t_num("headers.nelts", (long) l->part.nelts);
    t_ptr("headers.next", l->part.next);
    t_num("headers.size", (long) l->size);
    t_num("headers.nalloc", (long) l->nalloc);
    t_text("headers.pool", l->pool == NULL ? "NULL" : l->pool == r->pool ? "r->pool" : "?");
    t_text("rev->handler", pl_rev.handler == NULL ? "NULL"
           : pl_rev.handler == ngx_http_process_request_line ? "process_request_line"
           : pl_rev.handler == ngx_http_process_request_headers ? "process_request_headers" : "?");
    t_cstr("action", pl_c.log->action);
    t_ptr("header_in", r->header_in);
    t_ptr("pos", r->header_in->pos);
    t_ptr("last", r->header_in->last);
    t_ptr("start", r->header_in->start);
    t_ptr("end", r->header_in->end);
    t_num("c->timedout", pl_c.timedout);
    t_num("c->error", pl_c.error);
}

static void call(const char *name, ngx_http_request_t *r)
{
    t_begin(name);
    t_text("r", r == &pl_r ? "r" : "?");
}


/* the data of reads[rd_i], at most end - last bytes, appended at last */
static long
deliver(ngx_buf_t *b)
{
    long  n, avail;

    avail = b->end - b->last;
    n = sc->reads[rd_i].len - rd_done;
    if (n > avail) n = avail;
    h_copy(b->last, sc->bytes + sc->reads[rd_i].off + rd_done, n);
    rd_done += n;
    if (rd_done == sc->reads[rd_i].len) { rd_i++; rd_done = 0; }
    b->last += n;
    return n;
}


ssize_t
ngx_http_read_request_header(ngx_http_request_t *r)
{
    ssize_t  n;

    call("read_request_header", r);
    snap();

    n = r->header_in->last - r->header_in->pos;

    if (n > 0) {
        t_begin("read -> unread"); t_num("n", n);
        return n;
    }

    if (rd_i >= sc->nreads || sc->reads[rd_i].kind == RD_AGAIN) {
        if (rd_i < sc->nreads) rd_i++;
        t_begin("read -> AGAIN");
        return NGX_AGAIN;
    }

    if (sc->reads[rd_i].kind == RD_ERROR) {
        rd_i++;
        t_begin("read -> ERROR");
        pl_c.error = 1;
        pl_c.log->action = "reading client request headers";
        ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }

    n = deliver(r->header_in);
    t_begin("read -> data"); t_num("n", n);
    return n;
}


ngx_int_t
ngx_http_parse_request_line(ngx_http_request_t *r, ngx_buf_t *b)
{
    ngx_int_t  rc;

    call("parse_request_line", r);
    t_text("b", b == r->header_in ? "r->header_in" : "?");
    t_ptr("pos", b->pos);
    t_num("state", (long) r->state);

    rc = S(parse_real)(r, b);

    t_begin("parse ->");
    t_num("rc", rc);
    t_ptr("pos", b->pos);
    t_num("state", (long) r->state);
    t_ptr("request_start", r->request_start);
    t_ptr("request_end", r->request_end);
    t_ptr("method_end", r->method_end);
    t_ptr("schema_start", r->schema_start);
    t_ptr("schema_end", r->schema_end);
    t_ptr("host_start", r->host_start);
    t_ptr("host_end", r->host_end);
    t_ptr("http_protocol.data", r->http_protocol.data);
    t_num("http_version", (long) r->http_version);
    return rc;
}


ngx_int_t
ngx_http_alloc_large_header_buffer(ngx_http_request_t *r,
    ngx_uint_t request_line)
{
    u_char     *old, *new;
    ngx_buf_t  *b;
    int         kind;

    call("alloc_large_header_buffer", r);
    t_num("request_line", (long) request_line);
    t_num("state", (long) r->state);
    snap();

    if (request_line && r->state == 0) {
        r->header_in->pos = r->header_in->start;
        r->header_in->last = r->header_in->start;
        t_begin("alloc -> OK (rewind)");
        return NGX_OK;
    }

    kind = al_i < sc->nalloc ? sc->allocs[al_i].kind : AL_DECLINED;

    if (kind == AL_DECLINED) {
        al_i++;
        t_begin("alloc -> DECLINED");
        return NGX_DECLINED;
    }

    if (kind == AL_ERROR) {
        al_i++;
        t_begin("alloc -> ERROR");
        return NGX_ERROR;
    }

    old = r->request_start;
    b = h_alloc(sizeof(ngx_buf_t));
    h_zero(b, sizeof(ngx_buf_t));
    b->start = h_alloc(sc->allocs[al_i].size);
    b->pos = b->start;
    b->last = b->start;
    b->end = b->start + sc->allocs[al_i].size;
    al_i++;

    if (r->header_in->pos - old > b->end - b->start) {
        t_begin("alloc -> ERROR (too large header to copy)");
        return NGX_ERROR;
    }

    new = b->start;

    h_copy(new, old, r->header_in->pos - old);

    b->pos = new + (r->header_in->pos - old);
    b->last = new + (r->header_in->pos - old);

    r->request_start = new;

    if (r->request_end) {
        r->request_end = new + (r->request_end - old);
    }

    if (r->method_end) {
        r->method_end = new + (r->method_end - old);
    }

    if (r->uri_start) {
        r->uri_start = new + (r->uri_start - old);
    }

    if (r->uri_end) {
        r->uri_end = new + (r->uri_end - old);
    }

    if (r->schema_start) {
        r->schema_start = new + (r->schema_start - old);
        if (r->schema_end) {
            r->schema_end = new + (r->schema_end - old);
        }
    }

    if (r->host_start) {
        r->host_start = new + (r->host_start - old);
        if (r->host_end) {
            r->host_end = new + (r->host_end - old);
        }
    }

    if (r->uri_ext) {
        r->uri_ext = new + (r->uri_ext - old);
    }

    if (r->args_start) {
        r->args_start = new + (r->args_start - old);
    }

    if (r->http_protocol.data) {
        r->http_protocol.data = new + (r->http_protocol.data - old);
    }

    r->header_in = b;

    t_begin("alloc -> OK (moved)");
    return NGX_OK;
}


ngx_int_t
ngx_http_process_request_uri(ngx_http_request_t *r)
{
    long  rc = uri_i < sc->nuri ? sc->uri[uri_i] : NGX_OK;

    uri_i++;
    call("process_request_uri", r);
    snap();
    t_begin("process_request_uri ->"); t_num("rc", rc);
    return rc;
}


ngx_int_t
ngx_http_validate_host(ngx_str_t *host, in_port_t *port, ngx_pool_t *pool,
    ngx_uint_t alloc)
{
    long    rc;
    u_char *d;
    long    i, len;

    t_begin("validate_host");
    str("host", host);
    t_text("pool", pool == pl_r.pool ? "r->pool" : "?");
    t_num("alloc", (long) alloc);
    t_num("port_nonnull", port != NULL);
    snap();

    if (sc->host_real) {
        rc = real_validate_host(host, (unsigned short *) port, pool, alloc);

    } else {
        struct sc_host  h = { NGX_OK, -1, 0, 0 };
        if (host_i < sc->nhost) h = sc->host[host_i];
        host_i++;
        rc = h.rc;
        if (rc == NGX_OK) {
            len = h.newlen >= 0 && (size_t) h.newlen < host->len ? h.newlen : (long) host->len;
            if (h.lower) {
                d = h_alloc(len);
                for (i = 0; i < len; i++) {
                    d[i] = host->data[i] >= 'A' && host->data[i] <= 'Z' ? host->data[i] | 0x20 : host->data[i];
                }
                host->data = d;
            }
            host->len = len;
            *port = (in_port_t) h.port;
        }
    }

    t_begin("validate_host ->");
    t_num("rc", rc);
    str("host", host);
    if (rc == NGX_OK) t_num("port", *port);
    return rc;
}


ngx_int_t
ngx_http_set_virtual_server(ngx_http_request_t *r, ngx_str_t *host)
{
    long  rc = vs_i < sc->nvs ? sc->vs[vs_i] : NGX_OK;

    vs_i++;
    call("set_virtual_server", r);
    t_text("host", host == &r->headers_in.server ? "&r->headers_in.server" : "local");
    str("*host", host);
    snap();
    t_begin("set_virtual_server ->"); t_num("rc", rc);
    return rc;
}


ngx_int_t
ngx_list_init(ngx_list_t *list, ngx_pool_t *pool, ngx_uint_t n, size_t size)
{
    t_begin("list_init");
    t_text("list", list == &pl_r.headers_in.headers ? "&r->headers_in.headers" : "?");
    t_text("pool", pool == pl_r.pool ? "r->pool" : "?");
    t_num("n", (long) n);
    t_num("size", (long) size);
    snap();

    if (sc->list_rc != NGX_OK) {
        list->part.elts = NULL;
        t_begin("list_init -> ERROR");
        return NGX_ERROR;
    }

    list->part.elts = h_alloc(n * size);
    list->part.nelts = 0;
    list->part.next = NULL;
    list->last = &list->part;
    list->size = size;
    list->nalloc = n;
    list->pool = pool;

    t_begin("list_init -> OK");
    return NGX_OK;
}


void
ngx_http_process_request(ngx_http_request_t *r)
{
    call("process_request", r);
    snap();
    terminal = 1;
}


void
ngx_http_process_request_headers(ngx_event_t *rev)
{
    t_begin("process_request_headers");
    t_text("rev", rev == &pl_rev ? "rev" : "?");
    snap();
    terminal = 1;
}


void
ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc)
{
    call("finalize_request", r);
    t_num("rc", rc);
    snap();
    terminal = 1;
}


void
ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc)
{
    call("close_request", r);
    t_num("rc", rc);
    snap();
    terminal = 1;
}


void
ngx_http_run_posted_requests(ngx_connection_t *c)
{
    t_begin("run_posted_requests");
    t_text("c", c == &pl_c ? "c" : "?");
    snap();
}


#ifdef LOG_VARIADIC
void
ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ...)
#else
void
ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt)
#endif
{
    t_begin("log_error_core");
    t_num("level", (long) level);
    t_text("log", log == pl_c.log ? "c->log" : "?");
    t_num("err", err);
    t_cstr("fmt", fmt);
}


void
S(run)(const struct scen *s)
{
    ngx_buf_t  *b;
    int         inv;

    sc = s;
    rd_i = al_i = uri_i = vs_i = host_i = terminal = 0;
    rd_done = 0;
    h_zero(&pl_r, sizeof pl_r);
    h_zero(&pl_c, sizeof pl_c);
    h_zero(&pl_rev, sizeof pl_rev);
    h_zero(&pl_log, sizeof pl_log);

    b = h_alloc(sizeof(ngx_buf_t));
    h_zero(b, sizeof(ngx_buf_t));
    b->start = h_alloc(s->bufsize);
    b->pos = b->start;
    b->last = b->start;
    b->end = b->start + s->bufsize;

    pl_r.connection = &pl_c;
    pl_r.pool = (ngx_pool_t *) pl_pool;
    pl_r.header_in = b;
    pl_c.data = &pl_r;
    pl_c.read = &pl_rev;
    pl_c.log = &pl_log;
    pl_log.log_level = s->log_level;
    pl_log.action = "reading client request line";
    pl_rev.data = &pl_c;
    pl_rev.ready = 1;
    pl_rev.handler = ngx_http_process_request_line;

    /* ngx_http_wait_request_handler has read the first data into the buffer */
    if (s->prefill && s->nreads > 0 && s->reads[0].kind == RD_DATA) {
        t_begin("prefill");
        t_num("n", deliver(b));
    }

    for (inv = 0; inv < 4096 && !terminal; inv++) {
        if (inv > 0 && rd_i >= s->nreads && inv > s->timedout_at) {
            break;
        }
        if (inv == s->timedout_at) {
            pl_rev.timedout = 1;
        }
        t_begin("invoke");
        t_num("n", inv);
        t_num("rev->timedout", pl_rev.timedout);
        if (pl_rev.handler != ngx_http_process_request_line) {
            break;
        }
        ngx_http_process_request_line(&pl_rev);
    }

    t_begin("end");
    snap();
}
