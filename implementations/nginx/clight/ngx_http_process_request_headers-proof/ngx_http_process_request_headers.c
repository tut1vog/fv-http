/* HAND-WRITTEN (not generated): ngx_http_process_request_headers from
 * nginx-1.31.10 src/http/ngx_http_request.c:1400-1597, with an LP64 shim, for
 * VST.  The body is the original's, statement for statement, except:
 *   1. The ngx_log_debug0/ngx_log_debug2 calls are gone: they are empty
 *      macros in a build without --with-debug (ngx_log.h).
 *   2. ngx_log_error(level, log, err, fmt, args...) is a variadic macro over
 *      the variadic ngx_log_error_core, which calls it only when
 *      log->log_level >= level, and only then evaluates the arguments.  Here
 *      each call is one call of a fixed-arity function with the same
 *      arguments, evaluated always: ngx_log_error0 (no argument),
 *      ngx_log_error_s (a "%*s" length and pointer), ngx_log_error_sx
 *      ("%*s" and the "%02xd" byte).  VST cannot call a variadic function.
 *      The arguments are converted as the varargs are read by
 *      ngx_vslprintf: the %*s length as size_t, the %xd byte as int.
 *   3. ngx_memcpy(dst, src, n) is (void) memcpy(dst, src, n), as in
 *      ngx_string.h without NGX_MEMCPY_LIMIT.
 *   4. ngx_http_get_module_main_conf / _srv_conf are the macros of
 *      ngx_http_config.h, (r)->main_conf[module.ctx_index] and
 *      (r)->srv_conf[module.ctx_index].
 *   5. The six log formats are const char arrays initialised with
 *      the same strings, not string literals: clightgen names string
 *      literals ___stringlit_<n>, and ___stringlit_1 is the "HTTP" literal
 *      of the unit of ngx_http_parse_header_line, which its contract
 *      (theories/Verif_header.v) holds.
 *   6. Shim only, never called: ngx_fv_lowcase and ngx_fv_http return the
 *      two globals of the unit of ngx_http_parse_header_line, its static
 *      lowcase table and its "HTTP" literal, declared here extern, so
 *      that they are globals of this unit too (its contract names them).
 *   7. ngx_strlow is declared returning void; nginx's returns u_char *
 *      (ngx_string.h), and this function does not use the result.
 * scripts/process_request_headers_difftest.sh compares this function with
 * the verbatim original.
 *
 * Shim (LP64, as in ngx_config.h, ngx_core.h, ngx_string.h, ngx_buf.h,
 * ngx_list.h, ngx_hash.h, ngx_connection.h, ngx_event.h,
 * ngx_http_request.h, ngx_http_core_module.h):
 *   - every struct keeps only the fields this function uses, except the
 *     structs of the block shared with the header handlers' units (below:
 *     ngx_list_t, ngx_table_elt_t, ngx_connection_t, ngx_http_headers_in_t,
 *     ngx_http_request_t), which also hold the fields the handlers use;
 *     in ngx_http_request_t and ngx_buf_t the fields of the shim of
 *     ngx_http_parse_header_line (c/ngx_http_parse_header_line.c) first and in
 *     its order, so that its contract (theories/Verif_header.v) applies to
 *     the start of *r and *b; ngx_list_t is whole (only its address is used);
 *     struct tags added; ngx_log_t, ngx_pool_t, the upstream and the hash
 *     elements are opaque;
 *   - the bitfields invalid_header:1, http_state:4, lingering_close:1 (of
 *     ngx_http_request_t), timedout:1 (of ngx_event_t and ngx_connection_t)
 *     are plain unsigned: VST does not support bitfields.  The function
 *     stores only 1 into lingering_close and timedout and
 *     NGX_HTTP_PROCESS_REQUEST_STATE (2) into http_state, which fit;
 *   - NGX_ETIMEDOUT is ETIMEDOUT of the platform (60 on macOS, 110 on Linux);
 *     here 60.  It is only passed to the log;
 *   - the callees are declared, not defined (specified, not verified);
 *   - the function is not static, as it is in nginx: clightgen drops an
 *     unused static function. */
typedef unsigned long   size_t;
typedef long            ssize_t;
typedef long            off_t;
typedef unsigned short  in_port_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef intptr_t        ngx_flag_t;
typedef int             ngx_err_t;

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_AGAIN      -2
#define NGX_DECLINED   -5

#define NGX_LOG_INFO                       7
#define NGX_ETIMEDOUT                      60
#define NGX_MAX_ERROR_STR                  2048

#define NGX_HTTP_LC_HEADER_LEN             32
#define NGX_HTTP_PARSE_HEADER_DONE         1
#define NGX_HTTP_PARSE_INVALID_HEADER      14
#define NGX_HTTP_BAD_REQUEST               400
#define NGX_HTTP_REQUEST_TIME_OUT          408
#define NGX_HTTP_REQUEST_HEADER_TOO_LARGE  494
#define NGX_HTTP_INTERNAL_SERVER_ERROR     500
#define NGX_HTTP_PROCESS_REQUEST_STATE     2

typedef struct ngx_str_s {
    size_t      len;
    u_char     *data;
} ngx_str_t;

typedef struct ngx_log_s            ngx_log_t;
typedef struct ngx_pool_s           ngx_pool_t;
typedef struct ngx_http_upstream_s  ngx_http_upstream_t;
typedef struct ngx_hash_elt_s       ngx_hash_elt_t;

typedef struct ngx_buf_s {
    u_char          *pos;
    u_char          *last;
    u_char          *start;
    u_char          *end;
} ngx_buf_t;

typedef struct ngx_hash_s {
    ngx_hash_elt_t  **buckets;
    ngx_uint_t        size;
} ngx_hash_t;

typedef struct ngx_module_s {
    ngx_uint_t        ctx_index;
} ngx_module_t;

typedef struct ngx_event_s {
    void             *data;
    unsigned          timedout;          /* :1 in nginx */
} ngx_event_t;

/* The structs below are the same text in the three units of the request
 * header handlers and their caller (c/ngx_http_process_request_headers.c,
 * c/ngx_http_header_handlers.c, c/ngx_http_process_host.c), so that the
 * contract of a handler and the function pointer type the caller assumes
 * speak of one layout of *r: the fields each unit uses, ngx_http_request_t
 * beginning with the shim of ngx_http_parse_header_line, the
 * ngx_table_elt_t * fields host .. cookie of ngx_http_headers_in_t in
 * nginx's order (with NGX_HTTP_GZIP, NGX_HTTP_HEADERS,
 * NGX_HTTP_X_FORWARDED_FOR, NGX_HTTP_REALIP, NGX_HTTP_DAV), which the offset
 * of an entry of ngx_http_headers_in[] names; the bitfields as plain
 * unsigned (VST does not support bitfields). */
typedef struct ngx_list_part_s  ngx_list_part_t;

struct ngx_list_part_s {
    void             *elts;
    ngx_uint_t        nelts;
    ngx_list_part_t  *next;
};

typedef struct ngx_list_s {
    ngx_list_part_t  *last;
    ngx_list_part_t   part;
    size_t            size;
    ngx_uint_t        nalloc;
    ngx_pool_t       *pool;
} ngx_list_t;

typedef struct ngx_table_elt_s  ngx_table_elt_t;

struct ngx_table_elt_s {
    ngx_uint_t        hash;
    ngx_str_t         key;
    ngx_str_t         value;
    u_char           *lowcase_key;
    ngx_table_elt_t  *next;
};

typedef struct ngx_connection_s {
    void             *data;
    ngx_log_t        *log;
    unsigned          timedout;          /* :1 in nginx */
} ngx_connection_t;

typedef struct ngx_http_headers_in_s {
    ngx_list_t        headers;
    ngx_uint_t        count;
    ngx_table_elt_t  *host;
    ngx_table_elt_t  *connection;
    ngx_table_elt_t  *if_modified_since;
    ngx_table_elt_t  *if_unmodified_since;
    ngx_table_elt_t  *if_match;
    ngx_table_elt_t  *if_none_match;
    ngx_table_elt_t  *user_agent;
    ngx_table_elt_t  *referer;
    ngx_table_elt_t  *content_length;
    ngx_table_elt_t  *content_range;
    ngx_table_elt_t  *content_type;
    ngx_table_elt_t  *range;
    ngx_table_elt_t  *if_range;
    ngx_table_elt_t  *transfer_encoding;
    ngx_table_elt_t  *te;
    ngx_table_elt_t  *expect;
    ngx_table_elt_t  *upgrade;
    ngx_table_elt_t  *accept_encoding;
    ngx_table_elt_t  *via;
    ngx_table_elt_t  *authorization;
    ngx_table_elt_t  *proxy_authorization;
    ngx_table_elt_t  *keep_alive;
    ngx_table_elt_t  *x_forwarded_for;
    ngx_table_elt_t  *x_real_ip;
    ngx_table_elt_t  *accept;
    ngx_table_elt_t  *accept_language;
    ngx_table_elt_t  *depth;
    ngx_table_elt_t  *destination;
    ngx_table_elt_t  *overwrite;
    ngx_table_elt_t  *date;
    ngx_table_elt_t  *cookie;
    ngx_str_t         server;
    unsigned          connection_type;   /* :2 in nginx */
    unsigned          msie;              /* :1 in nginx */
    unsigned          msie6;             /* :1 in nginx */
    unsigned          opera;             /* :1 in nginx */
    unsigned          gecko;             /* :1 in nginx */
    unsigned          chrome;            /* :1 in nginx */
    unsigned          safari;            /* :1 in nginx */
    unsigned          konqueror;         /* :1 in nginx */
} ngx_http_headers_in_t;

typedef struct ngx_http_request_s  ngx_http_request_t;

struct ngx_http_request_s {
    /* the shim of ngx_http_parse_header_line */
    ngx_http_upstream_t    *upstream;
    unsigned                invalid_header;      /* :1 in nginx */
    ngx_uint_t              state;
    ngx_uint_t              header_hash;
    ngx_uint_t              lowcase_index;
    u_char                  lowcase_header[32];  /* NGX_HTTP_LC_HEADER_LEN */
    u_char                 *header_name_start;
    u_char                 *header_name_end;
    u_char                 *header_start;
    u_char                 *header_end;
    /* the other fields used */
    void                  **main_conf;
    void                  **srv_conf;
    ngx_pool_t             *pool;
    ngx_buf_t              *header_in;
    ngx_http_headers_in_t   headers_in;
    off_t                   request_length;
    unsigned                http_state;          /* :4 in nginx */
    unsigned                lingering_close;     /* :1 in nginx */
    ngx_connection_t       *connection;
    ngx_uint_t              http_version;
    in_port_t               port;
};
/* end of the shared structs */

typedef ngx_int_t (*ngx_http_header_handler_pt)(ngx_http_request_t *r,
    ngx_table_elt_t *h, ngx_uint_t offset);

typedef struct ngx_http_header_s {
    ngx_str_t                   name;
    ngx_uint_t                  offset;
    ngx_http_header_handler_pt  handler;
} ngx_http_header_t;

typedef struct ngx_http_core_main_conf_s {
    ngx_hash_t        headers_in_hash;
} ngx_http_core_main_conf_t;

typedef struct ngx_http_core_srv_conf_s {
    ngx_uint_t        max_headers;
    ngx_flag_t        ignore_invalid_headers;
    ngx_flag_t        underscores_in_headers;
} ngx_http_core_srv_conf_t;

extern ngx_module_t  ngx_http_core_module;

#define ngx_http_get_module_main_conf(r, module)                             \
    (r)->main_conf[module.ctx_index]
#define ngx_http_get_module_srv_conf(r, module)                              \
    (r)->srv_conf[module.ctx_index]

void *memcpy(void *dst, const void *src, size_t n);
#define ngx_memcpy(dst, src, n)   (void) memcpy(dst, src, n)

ngx_int_t ngx_http_alloc_large_header_buffer(ngx_http_request_t *r,
    ngx_uint_t request_line);
ssize_t ngx_http_read_request_header(ngx_http_request_t *r);
ngx_int_t ngx_http_parse_header_line(ngx_http_request_t *r, ngx_buf_t *b,
    ngx_uint_t allow_underscores);
void *ngx_list_push(ngx_list_t *list);
void *ngx_pnalloc(ngx_pool_t *pool, size_t size);
void ngx_strlow(u_char *dst, u_char *src, size_t n);
void *ngx_hash_find(ngx_hash_t *hash, ngx_uint_t key, u_char *name,
    size_t len);
ngx_int_t ngx_http_process_request_header(ngx_http_request_t *r);
void ngx_http_process_request(ngx_http_request_t *r);
void ngx_http_run_posted_requests(ngx_connection_t *c);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_log_error0(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt);
void ngx_log_error_s(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, size_t len, u_char *s);
void ngx_log_error_sx(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, size_t len, u_char *s, int x);

/* The log formats: named arrays, not string literals (see 5. above). */
const char  ngx_fmt_timed_out[] = "client timed out";
const char  ngx_fmt_too_large[] = "client sent too large request";
const char  ngx_fmt_too_long[] = "client sent too long header line: \"%*s...\"";
const char  ngx_fmt_invalid[] = "client sent invalid header line: \"%*s\"";
const char  ngx_fmt_too_many[] = "client sent too many header lines";
const char  ngx_fmt_invalid_x[] = "client sent invalid header line: \"%*s\\x%02xd...\"";


void
ngx_http_process_request_headers(ngx_event_t *rev)
{
    u_char                     *p;
    size_t                      len;
    ssize_t                     n;
    ngx_int_t                   rc, rv;
    ngx_table_elt_t            *h;
    ngx_connection_t           *c;
    ngx_http_header_t          *hh;
    ngx_http_request_t         *r;
    ngx_http_core_srv_conf_t   *cscf;
    ngx_http_core_main_conf_t  *cmcf;

    c = rev->data;
    r = c->data;

    if (rev->timedout) {
        ngx_log_error0(NGX_LOG_INFO, c->log, NGX_ETIMEDOUT, ngx_fmt_timed_out);
        c->timedout = 1;
        ngx_http_close_request(r, NGX_HTTP_REQUEST_TIME_OUT);
        return;
    }

    cmcf = ngx_http_get_module_main_conf(r, ngx_http_core_module);

    rc = NGX_AGAIN;

    for ( ;; ) {

        if (rc == NGX_AGAIN) {

            if (r->header_in->pos == r->header_in->end) {

                rv = ngx_http_alloc_large_header_buffer(r, 0);

                if (rv == NGX_ERROR) {
                    ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
                    break;
                }

                if (rv == NGX_DECLINED) {
                    p = r->header_name_start;

                    r->lingering_close = 1;

                    if (p == NULL) {
                        ngx_log_error0(NGX_LOG_INFO, c->log, 0,
                                       ngx_fmt_too_large);
                        ngx_http_finalize_request(r,
                                            NGX_HTTP_REQUEST_HEADER_TOO_LARGE);
                        break;
                    }

                    len = r->header_in->end - p;

                    if (len > NGX_MAX_ERROR_STR - 300) {
                        len = NGX_MAX_ERROR_STR - 300;
                    }

                    ngx_log_error_s(NGX_LOG_INFO, c->log, 0,
                                ngx_fmt_too_long,
                                len, r->header_name_start);

                    ngx_http_finalize_request(r,
                                            NGX_HTTP_REQUEST_HEADER_TOO_LARGE);
                    break;
                }
            }

            n = ngx_http_read_request_header(r);

            if (n == NGX_AGAIN || n == NGX_ERROR) {
                break;
            }
        }

        /* the host header could change the server configuration context */
        cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);

        rc = ngx_http_parse_header_line(r, r->header_in,
                                        cscf->underscores_in_headers);

        if (rc == NGX_OK) {

            r->request_length += r->header_in->pos - r->header_name_start;

            if (r->invalid_header && cscf->ignore_invalid_headers) {

                /* there was error while a header line parsing */

                ngx_log_error_s(NGX_LOG_INFO, c->log, 0,
                                ngx_fmt_invalid,
                                r->header_end - r->header_name_start,
                                r->header_name_start);
                continue;
            }

            /* a header line has been parsed successfully */

            if (r->headers_in.count++ >= cscf->max_headers) {
                r->lingering_close = 1;
                ngx_log_error0(NGX_LOG_INFO, c->log, 0,
                               ngx_fmt_too_many);
                ngx_http_finalize_request(r,
                                          NGX_HTTP_REQUEST_HEADER_TOO_LARGE);
                break;
            }

            h = ngx_list_push(&r->headers_in.headers);
            if (h == NULL) {
                ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
                break;
            }

            h->hash = r->header_hash;

            h->key.len = r->header_name_end - r->header_name_start;
            h->key.data = r->header_name_start;
            h->key.data[h->key.len] = '\0';

            h->value.len = r->header_end - r->header_start;
            h->value.data = r->header_start;
            h->value.data[h->value.len] = '\0';

            h->lowcase_key = ngx_pnalloc(r->pool, h->key.len);
            if (h->lowcase_key == NULL) {
                ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
                break;
            }

            if (h->key.len == r->lowcase_index) {
                ngx_memcpy(h->lowcase_key, r->lowcase_header, h->key.len);

            } else {
                ngx_strlow(h->lowcase_key, h->key.data, h->key.len);
            }

            hh = ngx_hash_find(&cmcf->headers_in_hash, h->hash,
                               h->lowcase_key, h->key.len);

            if (hh && hh->handler(r, h, hh->offset) != NGX_OK) {
                break;
            }

            continue;
        }

        if (rc == NGX_HTTP_PARSE_HEADER_DONE) {

            /* a whole header has been parsed successfully */

            r->request_length += r->header_in->pos - r->header_name_start;

            r->http_state = NGX_HTTP_PROCESS_REQUEST_STATE;

            rc = ngx_http_process_request_header(r);

            if (rc != NGX_OK) {
                break;
            }

            ngx_http_process_request(r);

            break;
        }

        if (rc == NGX_AGAIN) {

            /* a header line parsing is still not complete */

            continue;
        }

        /* rc == NGX_HTTP_PARSE_INVALID_HEADER */

        ngx_log_error_sx(NGX_LOG_INFO, c->log, 0,
                         ngx_fmt_invalid_x,
                         r->header_end - r->header_name_start,
                         r->header_name_start, *r->header_end);

        ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
        break;
    }

    ngx_http_run_posted_requests(c);
}

extern u_char      lowcase[256];
extern const char  __stringlit_1[5];

u_char *ngx_fv_lowcase(void) { return lowcase; }
const char *ngx_fv_http(void) { return __stringlit_1; }
