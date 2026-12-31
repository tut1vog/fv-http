/* Link against nginx 1.31.10, replacing the socket with a two-byte writer. */
#define main nginx_original_main
#include "src/core/nginx.c"
#undef main
#include "src/http/modules/ngx_http_proxy_module.c"
#include <assert.h>
#ifdef NDEBUG
#error Build this experiment with assertions enabled
#endif

typedef struct {
    ngx_log_t log;
    ngx_http_log_ctx_t ctx;
    ngx_event_t ev;
    ngx_connection_t c;
    ngx_http_connection_t hc;
    ngx_buf_t header;
    ngx_http_request_t *r;
    u_char input[4];
} fixture;

static fixture a, b;
static u_char wire[4];
static int foreign;

static ngx_chain_t *short_write(ngx_connection_t *c, ngx_chain_t *in, off_t limit) {
    assert(c == &a.c && c->data == a.r && a.r->main == a.r);
    assert(!limit && in && !in->next && c->sent <= 2);
    u_char *base = c->sent && foreign ? b.input : a.input;
    assert(in->buf->pos == base + c->sent && in->buf->last == base + 4);
    printf("request=A source=%c offset=%lld\n", base == a.input ? 'A' : 'B',
           (long long)c->sent);
    memcpy(wire + c->sent, in->buf->pos, 2);
    c->sent += 2;
    return ngx_chain_update_sent(in, 2);
}

static void prepare(fixture *f, ngx_http_conf_ctx_t *conf) {
    f->log.data = &f->ctx;
    f->hc.conf_ctx = conf;
    f->c.write = &f->ev;
    f->c.log = &f->log;
    f->c.send_chain = short_write;
    f->c.data = &f->hc;
    f->c.buffer = &f->header;
    f->c.data = f->r = ngx_http_create_request(&f->c);
    assert(f->r && f->r->main == f->r && f->ctx.request == f->r);
    assert(ngx_http_upstream_create(f->r) == NGX_OK);
    f->r->limit_rate_set = 1;
    ngx_http_upstream_t *u = f->r->upstream;
    memcpy(f->input, "ABCD", 4);
    u->buffer.start = u->buffer.pos = u->buffer.last = f->input;
    u->buffer.end = f->input + 4;
    u->length = 4;
    u->output.tag = &ngx_http_proxy_module;
    u->input_filter_ctx = f->r;
    assert(ngx_http_proxy_non_buffered_copy_filter(u->input_filter_ctx, 4) == NGX_OK);
}

int main(int argc, char **argv) {
    int inject = argc == 2 && !strcmp(argv[1], "inject");
    foreign = argc == 2 && !strcmp(argv[1], "foreign");
    assert(argc == 1 || inject || foreign);
    ngx_http_core_loc_conf_t loc = {0};
    ngx_http_core_srv_conf_t srv = {0};
    ngx_http_core_main_conf_t main_conf = {0};
    ngx_log_t error_log = {0};
    void *l[] = { &loc }, *s[] = { &srv }, *m[] = { &main_conf };
    ngx_http_conf_ctx_t conf = { .main_conf = m, .srv_conf = s, .loc_conf = l };
    ngx_time_init();
    ngx_http_max_module = 1;
    ngx_http_core_module.ctx_index = 0;
    loc.error_log = &error_log;
    srv.request_pool_size = 8192;
    main_conf.variables.nelts = 1;
    prepare(&a, &conf);
    prepare(&b, &conf);
    ngx_http_request_t *r = a.r;
    ngx_http_upstream_t *u = r->upstream;
    assert(r != b.r && u != b.r->upstream && u->output.tag == b.r->upstream->output.tag);
    assert(ngx_http_write_filter(r, u->out_bufs) == NGX_AGAIN);
    ngx_chain_update_chains(r->pool, &u->free_bufs, &u->busy_bufs, &u->out_bufs, u->output.tag);
    assert(!u->out_bufs && r->out && u->busy_bufs && r->out != u->busy_bufs);
    assert(r->out->buf == u->busy_bufs->buf);
    printf("sent=2 busy=1 pending_offset=%td\n", r->out->buf->pos - a.input);
    /* Negative controls only. Neither mutation is performed by nginx here. */
    if (inject) memcpy(a.input + 2, "XY", 2);
    if (foreign) {
        ngx_buf_t *other = b.r->upstream->out_bufs->buf;
        r->out->buf->pos = other->pos + 2;
        r->out->buf->last = other->last;
    }
    assert(ngx_http_write_filter(r, NULL) == NGX_OK);
    ngx_chain_update_chains(r->pool, &u->free_bufs, &u->busy_bufs, &u->out_bufs, u->output.tag);
    assert(a.c.sent == 4 && !r->out && !u->busy_bufs);
    assert(!memcmp(wire, inject ? "ABXY" : "ABCD", 4));
    printf("new_input=0 sent=4 busy=0 wire=%.4s\n", wire);
    ngx_destroy_pool(a.r->pool);
    ngx_destroy_pool(b.r->pool);
    return 0;
}
