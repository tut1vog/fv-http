/* HAND-WRITTEN (not generated): ngx_http_process_host from nginx-1.31.10
 * src/http/ngx_http_request.c:1866-1915, with an LP64 shim, for VST.
 * The body is the original's, statement for statement, except:
 *   1. ngx_log_error(level, log, err, fmt, args...) is a variadic macro over
 *      the variadic ngx_log_error_core, which calls it only when
 *      log->log_level >= level, and only then evaluates the arguments.  Here
 *      each call is one call of a fixed-arity function with the same
 *      arguments, evaluated always: ngx_log_error0 (no argument) and
 *      ngx_log_error_vvvv (four "%V" arguments, ngx_str_t *).  VST cannot
 *      call a variadic function.
 *   2. The struct assignments `host = h->value;` and
 *      `r->headers_in.server = host;` are written as the assignments of
 *      their two members: VST does not support a struct copy.
 *   3. The function is not static, as it is in nginx: clightgen drops an
 *      unused static function.
 * scripts/check-host-copy.py (at the top of fv-http) undoes these three
 * changes and compares the result with the nginx source.
 *
 * Shim (LP64, as in ngx_config.h, ngx_core.h, ngx_string.h, ngx_hash.h,
 * ngx_connection.h, ngx_http_request.h): the structs of the request are the
 * block shared with the other handlers and their caller; ngx_log_t and
 * ngx_pool_t are opaque; the callees are declared, not defined (specified,
 * not verified here; ngx_http_validate_host is verified in the unit
 * ngx_http_validate_host-proof). */
typedef unsigned long   size_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef unsigned short  in_port_t;
typedef long            off_t;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef int             ngx_err_t;

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_DECLINED   -5

#define NGX_LOG_INFO                       7
#define NGX_HTTP_BAD_REQUEST               400
#define NGX_HTTP_INTERNAL_SERVER_ERROR     500

typedef struct ngx_str_s {
    size_t      len;
    u_char     *data;
} ngx_str_t;

typedef struct ngx_log_s  ngx_log_t;

typedef struct ngx_pool_s  ngx_pool_t;
typedef struct ngx_buf_s  ngx_buf_t;
typedef struct ngx_http_upstream_s  ngx_http_upstream_t;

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

ngx_int_t ngx_http_validate_host(ngx_str_t *host, in_port_t *portp,
    ngx_pool_t *pool, ngx_uint_t alloc);
ngx_int_t ngx_http_set_virtual_server(ngx_http_request_t *r, ngx_str_t *host);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_log_error0(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt);
void ngx_log_error_vvvv(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ngx_str_t *a1, ngx_str_t *a2, ngx_str_t *a3,
    ngx_str_t *a4);


ngx_int_t
ngx_http_process_host(ngx_http_request_t *r, ngx_table_elt_t *h,
    ngx_uint_t offset)
{
    ngx_int_t  rc;
    ngx_str_t  host;
    in_port_t  port;

    if (r->headers_in.host) {
        ngx_log_error_vvvv(NGX_LOG_INFO, r->connection->log, 0,
                      "client sent duplicate host header: \"%V: %V\", "
                      "previous value: \"%V: %V\"",
                      &h->key, &h->value, &r->headers_in.host->key,
                      &r->headers_in.host->value);
        ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }

    r->headers_in.host = h;
    h->next = NULL;

    host.len = h->value.len;
    host.data = h->value.data;

    rc = ngx_http_validate_host(&host, &port, r->pool, 0);

    if (rc == NGX_DECLINED) {
        ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                      "client sent invalid host header");
        ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }

    if (rc == NGX_ERROR) {
        ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
        return NGX_ERROR;
    }

    if (r->headers_in.server.len) {
        return NGX_OK;
    }

    if (ngx_http_set_virtual_server(r, &host) == NGX_ERROR) {
        return NGX_ERROR;
    }

    r->headers_in.server.len = host.len;
    r->headers_in.server.data = host.data;
    r->port = port;

    return NGX_OK;
}
