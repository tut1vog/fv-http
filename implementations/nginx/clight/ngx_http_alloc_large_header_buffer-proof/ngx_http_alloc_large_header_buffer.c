/* HAND-WRITTEN (not generated): ngx_http_alloc_large_header_buffer from
 * nginx-1.31.10 src/http/ngx_http_request.c, lines 1657-1821.
 *
 * Differences from the original function text, and nothing else
 * (scripts/alloc_large_difftest.sh checks with diff that these are the only
 * lines that differ, and compares the function with the verbatim original
 * at run time):
 *   1. The five logging statements are removed: ngx_log_debug0 (line 1667),
 *      ngx_log_debug2 (1698 and 1716), ngx_log_debug1 (1740) and
 *      ngx_log_error(NGX_LOG_ALERT, ..., "too large header to copy") (1746).
 *      The debug ones expand to nothing in a build without --with-debug; the
 *      alert writes to the error log and changes nothing the function
 *      returns or stores (VST has no rule for variadic calls).
 *   2. `static` is dropped (so that the AST keeps the function under its own
 *      name; no other effect).
 * Everything else is the original text, including the macros
 * ngx_http_get_module_srv_conf (ngx_http_config.h:57) and ngx_memcpy
 * (ngx_string.h:106, NGX_MEMCPY_LIMIT off), defined below as in nginx.
 *
 * Shim (LP64, as in ngx_config.h / ngx_core.h / ngx_buf.h / ngx_module.h /
 * ngx_connection.h / ngx_http_core_module.h / ngx_http_request.h):
 *   - each struct keeps only the fields this function uses, in their
 *     original order, except ngx_buf_t, which keeps all its fields (as in the
 *     callee ideal of ngx_create_temp_buf);
 *   - struct tags added to ngx_bufs_t, ngx_http_core_srv_conf_t and
 *     ngx_http_connection_t (anonymous in nginx);
 *   - the eleven 1-bit flags of ngx_buf_t are plain `unsigned` (VST does
 *     not support bitfields; this function does not touch them);
 *   - ngx_pool_t, ngx_file_t and the type of `tag` are left incomplete or
 *     `void *`: the function only passes the pool on. */
typedef unsigned long   size_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef long            off_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_DECLINED   -5

void *memcpy(void *dst, const void *src, size_t n);
#define ngx_memcpy(dst, src, n)   (void) memcpy(dst, src, n)

typedef struct ngx_pool_s   ngx_pool_t;
typedef struct ngx_file_s   ngx_file_t;
typedef void               *ngx_buf_tag_t;

typedef struct ngx_buf_s  ngx_buf_t;

struct ngx_buf_s {
    u_char          *pos;
    u_char          *last;
    off_t            file_pos;
    off_t            file_last;

    u_char          *start;         /* start of buffer */
    u_char          *end;           /* end of buffer */
    ngx_buf_tag_t    tag;
    ngx_file_t      *file;
    ngx_buf_t       *shadow;

    unsigned         temporary;       /* :1 in nginx */
    unsigned         memory;          /* :1 */
    unsigned         mmap;            /* :1 */
    unsigned         recycled;        /* :1 */
    unsigned         in_file;         /* :1 */
    unsigned         flush;           /* :1 */
    unsigned         sync;            /* :1 */
    unsigned         last_buf;        /* :1 */
    unsigned         last_in_chain;   /* :1 */
    unsigned         last_shadow;     /* :1 */
    unsigned         temp_file;       /* :1 */

    /* STUB */ int   num;
};

typedef struct ngx_chain_s  ngx_chain_t;

struct ngx_chain_s {
    ngx_buf_t    *buf;
    ngx_chain_t  *next;
};

typedef struct ngx_bufs_s {
    ngx_int_t    num;
    size_t       size;
} ngx_bufs_t;

ngx_buf_t *ngx_create_temp_buf(ngx_pool_t *pool, size_t size);
ngx_chain_t *ngx_alloc_chain_link(ngx_pool_t *pool);

typedef struct ngx_module_s  ngx_module_t;

struct ngx_module_s {
    ngx_uint_t            ctx_index;
};

extern ngx_module_t  ngx_http_core_module;

#define ngx_http_get_module_srv_conf(r, module)  (r)->srv_conf[module.ctx_index]

typedef struct ngx_connection_s  ngx_connection_t;

struct ngx_connection_s {
    ngx_pool_t         *pool;
};

typedef struct ngx_str_s {
    size_t      len;
    u_char     *data;
} ngx_str_t;

typedef struct ngx_http_core_srv_conf_s {
    ngx_bufs_t                  large_client_header_buffers;
} ngx_http_core_srv_conf_t;

typedef struct ngx_http_connection_s {
    ngx_chain_t                      *busy;
    ngx_int_t                         nbusy;

    ngx_chain_t                      *free;
} ngx_http_connection_t;

typedef struct ngx_http_request_s  ngx_http_request_t;

struct ngx_http_request_s {
    ngx_connection_t                 *connection;
    void                            **srv_conf;
    ngx_buf_t                        *header_in;
    ngx_str_t                         http_protocol;
    ngx_http_connection_t            *http_connection;
    ngx_uint_t                        state;
    u_char                           *header_name_start;
    u_char                           *header_name_end;
    u_char                           *header_start;
    u_char                           *header_end;
    u_char                           *uri_start;
    u_char                           *uri_end;
    u_char                           *uri_ext;
    u_char                           *args_start;
    u_char                           *request_start;
    u_char                           *request_end;
    u_char                           *method_end;
    u_char                           *schema_start;
    u_char                           *schema_end;
    u_char                           *host_start;
    u_char                           *host_end;
};


ngx_int_t
ngx_http_alloc_large_header_buffer(ngx_http_request_t *r,
    ngx_uint_t request_line)
{
    u_char                    *old, *new;
    ngx_buf_t                 *b;
    ngx_chain_t               *cl;
    ngx_http_connection_t     *hc;
    ngx_http_core_srv_conf_t  *cscf;

    if (request_line && r->state == 0) {

        /* the client fills up the buffer with "\r\n" */

        r->header_in->pos = r->header_in->start;
        r->header_in->last = r->header_in->start;

        return NGX_OK;
    }

    old = request_line ? r->request_start : r->header_name_start;

    cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);

    if (r->state != 0
        && (size_t) (r->header_in->pos - old)
                                     >= cscf->large_client_header_buffers.size)
    {
        return NGX_DECLINED;
    }

    hc = r->http_connection;

    if (hc->free) {
        cl = hc->free;
        hc->free = cl->next;

        b = cl->buf;

    } else if (hc->nbusy < cscf->large_client_header_buffers.num) {

        b = ngx_create_temp_buf(r->connection->pool,
                                cscf->large_client_header_buffers.size);
        if (b == NULL) {
            return NGX_ERROR;
        }

        cl = ngx_alloc_chain_link(r->connection->pool);
        if (cl == NULL) {
            return NGX_ERROR;
        }

        cl->buf = b;

    } else {
        return NGX_DECLINED;
    }

    cl->next = hc->busy;
    hc->busy = cl;
    hc->nbusy++;

    if (r->state == 0) {
        /*
         * r->state == 0 means that a header line was parsed successfully
         * and we do not need to copy incomplete header line and
         * to relocate the parser header pointers
         */

        r->header_in = b;

        return NGX_OK;
    }

    if (r->header_in->pos - old > b->end - b->start) {
        return NGX_ERROR;
    }

    new = b->start;

    ngx_memcpy(new, old, r->header_in->pos - old);

    b->pos = new + (r->header_in->pos - old);
    b->last = new + (r->header_in->pos - old);

    if (request_line) {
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

    } else {
        r->header_name_start = new;

        if (r->header_name_end) {
            r->header_name_end = new + (r->header_name_end - old);
        }

        if (r->header_start) {
            r->header_start = new + (r->header_start - old);
        }

        if (r->header_end) {
            r->header_end = new + (r->header_end - old);
        }
    }

    r->header_in = b;

    return NGX_OK;
}
