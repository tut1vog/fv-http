/* HAND-WRITTEN (not generated): the request body filters of nginx-1.31.10
 * src/http/ngx_http_request_body.c (byte-identical in 1.31.9):
 *   ngx_http_discard_request_body_filter   (:847-937)
 *   ngx_http_request_body_filter           (:991-1000)
 *   ngx_http_request_body_length_filter    (:1003-1087)
 *   ngx_http_request_body_chunked_filter   (:1090-1285)
 * restructured for VST.
 *
 * Differences from the original, and nothing else:
 *   1. The log calls are dropped: ngx_log_debug0 (twice) and ngx_log_debug7
 *      (empty without --with-debug), and ngx_log_error (four times; it only
 *      logs, the statements after it are kept).
 *   2. The buffer tag `(ngx_buf_tag_t) &ngx_http_read_client_request_body`
 *      (a function address, only stored into b->tag and passed to
 *      ngx_chain_update_chains, which compares it for equality) is
 *      NGX_HTTP_RB_TAG, the address of the global ngx_http_rb_tag of this
 *      file, which no other object shares.
 *   3. `static` dropped.
 * scripts/reqbody_filters_difftest.sh compares the four functions with the
 * verbatim originals.
 *
 * Shim (LP64, as in ngx_config.h, ngx_core.h, ngx_buf.h, ngx_string.h,
 * ngx_module.h, ngx_http_request.h, ngx_http_core_module.h,
 * ngx_http_config.h):
 *   - every struct keeps only the fields the functions read or write, in
 *     the real order and with the real types; struct tags added where the
 *     real struct is anonymous;
 *   - the 1-bit bitfields (ngx_buf_t temporary, flush, last_buf;
 *     headers_in.chunked; ngx_http_request_t request_body_no_buffering,
 *     lingering_close) are plain `unsigned` (VST rejects bitfields).  The
 *     functions test them for zero, store 0 or 1 into them, or copy one
 *     into another;
 *   - ngx_memzero, ngx_memmove, ngx_max, ngx_http_get_module_srv_conf and
 *     ngx_http_get_module_loc_conf are the real macros; memset and memmove
 *     are libc's;
 *   - ngx_http_top_request_body_filter is defined here (in nginx it is
 *     defined in ngx_http.c and declared extern in ngx_http.h);
 *   - declared, not defined (specified, not verified): ngx_pcalloc,
 *     ngx_chain_get_free_buf, ngx_chain_update_chains (src/core),
 *     ngx_http_parse_chunked (src/http/ngx_http_parse.c, proved
 *     separately). */
typedef unsigned long   size_t;
typedef long            off_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_AGAIN      -2
#define NGX_DONE       -4

#define NGX_HTTP_BAD_REQUEST                400
#define NGX_HTTP_REQUEST_ENTITY_TOO_LARGE   413
#define NGX_HTTP_INTERNAL_SERVER_ERROR      500

typedef void *                              ngx_buf_tag_t;
typedef struct ngx_buf_s                    ngx_buf_t;
typedef struct ngx_chain_s                  ngx_chain_t;
typedef struct ngx_pool_s                   ngx_pool_t;
typedef struct ngx_module_s                 ngx_module_t;
typedef struct ngx_http_request_s           ngx_http_request_t;

struct ngx_buf_s {
    u_char          *pos;
    u_char          *last;
    u_char          *start;
    u_char          *end;
    ngx_buf_tag_t    tag;
    unsigned         temporary;       /* :1 in nginx */
    unsigned         flush;           /* :1 */
    unsigned         last_buf;        /* :1 */
};

struct ngx_chain_s {
    ngx_buf_t    *buf;
    ngx_chain_t  *next;
};

struct ngx_module_s {
    ngx_uint_t    ctx_index;
};

typedef struct ngx_bufs_s {
    ngx_int_t    num;
    size_t       size;
} ngx_bufs_t;

typedef struct ngx_http_chunked_s {
    ngx_uint_t           state;
    off_t                size;
    off_t                length;
} ngx_http_chunked_t;

typedef struct ngx_http_request_body_s {
    off_t                             rest;
    off_t                             received;
    ngx_chain_t                      *free;
    ngx_chain_t                      *busy;
    ngx_http_chunked_t               *chunked;
} ngx_http_request_body_t;

typedef struct ngx_http_headers_in_s {
    off_t                             content_length_n;
    unsigned                          chunked;     /* :1 */
} ngx_http_headers_in_t;

struct ngx_http_request_s {
    void                            **srv_conf;
    void                            **loc_conf;
    ngx_pool_t                       *pool;
    ngx_http_headers_in_t             headers_in;
    ngx_http_request_body_t          *request_body;
    unsigned                          request_body_no_buffering;  /* :1 */
    unsigned                          lingering_close;            /* :1 */
};

typedef struct ngx_http_core_srv_conf_s {
    ngx_bufs_t                  large_client_header_buffers;
} ngx_http_core_srv_conf_t;

typedef struct ngx_http_core_loc_conf_s {
    off_t         client_max_body_size;    /* client_max_body_size */
} ngx_http_core_loc_conf_t;

typedef ngx_int_t (*ngx_http_request_body_filter_pt)
    (ngx_http_request_t *r, ngx_chain_t *chain);

#define ngx_max(val1, val2)  ((val1 < val2) ? (val2) : (val1))
#define ngx_memzero(buf, n)       (void) memset(buf, 0, n)
#define ngx_memmove(dst, src, n)  (void) memmove(dst, src, n)
#define ngx_http_get_module_srv_conf(r, module)  (r)->srv_conf[module.ctx_index]
#define ngx_http_get_module_loc_conf(r, module)  (r)->loc_conf[module.ctx_index]

void *memset(void *s, int c, size_t n);
void *memmove(void *dst, const void *src, size_t n);

ngx_module_t  ngx_http_core_module;

ngx_http_request_body_filter_pt   ngx_http_top_request_body_filter;

char  ngx_http_rb_tag;

#define NGX_HTTP_RB_TAG  ((ngx_buf_tag_t) &ngx_http_rb_tag)

void *ngx_pcalloc(ngx_pool_t *pool, size_t size);
ngx_chain_t *ngx_chain_get_free_buf(ngx_pool_t *p, ngx_chain_t **free);
void ngx_chain_update_chains(ngx_pool_t *p, ngx_chain_t **free,
    ngx_chain_t **busy, ngx_chain_t **out, ngx_buf_tag_t tag);
ngx_int_t ngx_http_parse_chunked(ngx_http_request_t *r, ngx_buf_t *b,
    ngx_http_chunked_t *ctx, ngx_uint_t keep_trailers);

ngx_int_t ngx_http_request_body_length_filter(ngx_http_request_t *r,
    ngx_chain_t *in);
ngx_int_t ngx_http_request_body_chunked_filter(ngx_http_request_t *r,
    ngx_chain_t *in);


ngx_int_t
ngx_http_discard_request_body_filter(ngx_http_request_t *r, ngx_buf_t *b)
{
    size_t                     size;
    ngx_int_t                  rc;
    ngx_http_request_body_t   *rb;
    ngx_http_core_srv_conf_t  *cscf;

    if (r->headers_in.chunked) {

        rb = r->request_body;

        if (rb == NULL) {

            rb = ngx_pcalloc(r->pool, sizeof(ngx_http_request_body_t));
            if (rb == NULL) {
                return NGX_HTTP_INTERNAL_SERVER_ERROR;
            }

            rb->chunked = ngx_pcalloc(r->pool, sizeof(ngx_http_chunked_t));
            if (rb->chunked == NULL) {
                return NGX_HTTP_INTERNAL_SERVER_ERROR;
            }

            r->request_body = rb;
        }

        for ( ;; ) {

            rc = ngx_http_parse_chunked(r, b, rb->chunked, 0);

            if (rc == NGX_OK) {

                /* a chunk has been parsed successfully */

                size = b->last - b->pos;

                if ((off_t) size > rb->chunked->size) {
                    b->pos += (size_t) rb->chunked->size;
                    rb->chunked->size = 0;

                } else {
                    rb->chunked->size -= size;
                    b->pos = b->last;
                }

                continue;
            }

            if (rc == NGX_DONE) {

                /* a whole response has been parsed successfully */

                r->headers_in.content_length_n = 0;
                break;
            }

            if (rc == NGX_AGAIN) {

                /* set amount of data we want to see next time */

                cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);

                r->headers_in.content_length_n = ngx_max(rb->chunked->length,
                               (off_t) cscf->large_client_header_buffers.size);
                break;
            }

            /* invalid */

            return NGX_HTTP_BAD_REQUEST;
        }

    } else {
        size = b->last - b->pos;

        if ((off_t) size > r->headers_in.content_length_n) {
            b->pos += (size_t) r->headers_in.content_length_n;
            r->headers_in.content_length_n = 0;

        } else {
            b->pos = b->last;
            r->headers_in.content_length_n -= size;
        }
    }

    return NGX_OK;
}


ngx_int_t
ngx_http_request_body_filter(ngx_http_request_t *r, ngx_chain_t *in)
{
    if (r->headers_in.chunked) {
        return ngx_http_request_body_chunked_filter(r, in);

    } else {
        return ngx_http_request_body_length_filter(r, in);
    }
}


ngx_int_t
ngx_http_request_body_length_filter(ngx_http_request_t *r, ngx_chain_t *in)
{
    size_t                     size;
    ngx_int_t                  rc;
    ngx_buf_t                 *b;
    ngx_chain_t               *cl, *tl, *out, **ll;
    ngx_http_request_body_t   *rb;

    rb = r->request_body;

    out = NULL;
    ll = &out;

    if (rb->rest == -1) {
        rb->rest = r->headers_in.content_length_n;

        if (rb->rest == 0) {

            tl = ngx_chain_get_free_buf(r->pool, &rb->free);
            if (tl == NULL) {
                return NGX_HTTP_INTERNAL_SERVER_ERROR;
            }

            b = tl->buf;

            ngx_memzero(b, sizeof(ngx_buf_t));

            b->last_buf = 1;

            *ll = tl;
            ll = &tl->next;
        }
    }

    for (cl = in; cl; cl = cl->next) {

        if (rb->rest == 0) {
            break;
        }

        tl = ngx_chain_get_free_buf(r->pool, &rb->free);
        if (tl == NULL) {
            return NGX_HTTP_INTERNAL_SERVER_ERROR;
        }

        b = tl->buf;

        ngx_memzero(b, sizeof(ngx_buf_t));

        b->temporary = 1;
        b->tag = NGX_HTTP_RB_TAG;
        b->start = cl->buf->pos;
        b->pos = cl->buf->pos;
        b->last = cl->buf->last;
        b->end = cl->buf->end;
        b->flush = r->request_body_no_buffering;

        size = cl->buf->last - cl->buf->pos;

        if ((off_t) size < rb->rest) {
            cl->buf->pos = cl->buf->last;
            rb->rest -= size;

        } else {
            cl->buf->pos += (size_t) rb->rest;
            rb->rest = 0;
            b->last = cl->buf->pos;
            b->last_buf = 1;
        }

        *ll = tl;
        ll = &tl->next;
    }

    rc = ngx_http_top_request_body_filter(r, out);

    ngx_chain_update_chains(r->pool, &rb->free, &rb->busy, &out,
                            NGX_HTTP_RB_TAG);

    return rc;
}


ngx_int_t
ngx_http_request_body_chunked_filter(ngx_http_request_t *r, ngx_chain_t *in)
{
    size_t                     size;
    u_char                    *p;
    ngx_int_t                  rc;
    ngx_buf_t                 *b;
    ngx_chain_t               *cl, *out, *tl, **ll;
    ngx_http_request_body_t   *rb;
    ngx_http_core_loc_conf_t  *clcf;
    ngx_http_core_srv_conf_t  *cscf;

    rb = r->request_body;

    out = NULL;
    ll = &out;

    if (rb->rest == -1) {

        rb->chunked = ngx_pcalloc(r->pool, sizeof(ngx_http_chunked_t));
        if (rb->chunked == NULL) {
            return NGX_HTTP_INTERNAL_SERVER_ERROR;
        }

        cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);

        r->headers_in.content_length_n = 0;
        rb->rest = cscf->large_client_header_buffers.size;
    }

    for (cl = in; cl; cl = cl->next) {

        b = NULL;
        p = cl->buf->pos;

        for ( ;; ) {

            rc = ngx_http_parse_chunked(r, cl->buf, rb->chunked, 0);

            if (rc == NGX_OK) {

                /* a chunk has been parsed successfully */

                clcf = ngx_http_get_module_loc_conf(r, ngx_http_core_module);

                if (clcf->client_max_body_size
                    && clcf->client_max_body_size
                       - r->headers_in.content_length_n < rb->chunked->size)
                {
                    r->lingering_close = 1;

                    return NGX_HTTP_REQUEST_ENTITY_TOO_LARGE;
                }

                if (b
                    && rb->chunked->size <= 128
                    && cl->buf->last - cl->buf->pos >= rb->chunked->size)
                {
                    r->headers_in.content_length_n += rb->chunked->size;

                    if (rb->chunked->size < 8) {

                        while (rb->chunked->size) {
                            *b->last++ = *cl->buf->pos++;
                            rb->chunked->size--;
                        }

                    } else {
                        ngx_memmove(b->last, cl->buf->pos, rb->chunked->size);
                        b->last += rb->chunked->size;
                        cl->buf->pos += rb->chunked->size;
                        rb->chunked->size = 0;
                    }

                    continue;
                }

                tl = ngx_chain_get_free_buf(r->pool, &rb->free);
                if (tl == NULL) {
                    return NGX_HTTP_INTERNAL_SERVER_ERROR;
                }

                b = tl->buf;

                ngx_memzero(b, sizeof(ngx_buf_t));

                b->temporary = 1;
                b->tag = NGX_HTTP_RB_TAG;
                b->start = cl->buf->pos;
                b->pos = cl->buf->pos;
                b->last = cl->buf->last;
                b->end = cl->buf->end;
                b->flush = r->request_body_no_buffering;

                *ll = tl;
                ll = &tl->next;

                size = cl->buf->last - cl->buf->pos;

                if ((off_t) size > rb->chunked->size) {
                    cl->buf->pos += (size_t) rb->chunked->size;
                    r->headers_in.content_length_n += rb->chunked->size;
                    rb->chunked->size = 0;

                } else {
                    rb->chunked->size -= size;
                    r->headers_in.content_length_n += size;
                    cl->buf->pos = cl->buf->last;
                }

                b->last = cl->buf->pos;

                continue;
            }

            if (rc == NGX_DONE) {

                /* a whole response has been parsed successfully */

                rb->rest = 0;

                tl = ngx_chain_get_free_buf(r->pool, &rb->free);
                if (tl == NULL) {
                    return NGX_HTTP_INTERNAL_SERVER_ERROR;
                }

                b = tl->buf;

                ngx_memzero(b, sizeof(ngx_buf_t));

                b->last_buf = 1;

                *ll = tl;
                ll = &tl->next;

                break;
            }

            if (rc == NGX_AGAIN) {

                /* set rb->rest, amount of data we want to see next time */

                cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);

                rb->rest = ngx_max(rb->chunked->length,
                               (off_t) cscf->large_client_header_buffers.size);

                break;
            }

            /* invalid */

            return NGX_HTTP_BAD_REQUEST;
        }

        rb->received += cl->buf->pos - p;

        if (rb->received / 8 > r->headers_in.content_length_n + 1048576) {
            return NGX_HTTP_BAD_REQUEST;
        }
    }

    rc = ngx_http_top_request_body_filter(r, out);

    ngx_chain_update_chains(r->pool, &rb->free, &rb->busy, &out,
                            NGX_HTTP_RB_TAG);

    return rc;
}
