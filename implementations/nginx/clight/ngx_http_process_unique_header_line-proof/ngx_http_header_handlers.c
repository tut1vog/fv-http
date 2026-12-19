/* HAND-WRITTEN (not generated): five request header handlers from
 * nginx-1.31.10 src/http/ngx_http_request.c, with an LP64 shim, for VST:
 *   ngx_http_process_header_line         :1825-1838
 *   ngx_http_process_unique_header_line  :1842-1863
 *   ngx_http_process_connection          :1919-1934
 *   ngx_http_process_proxy_connection    :1938-1949
 *   ngx_http_process_user_agent          :1953-2019
 * The bodies are the original's, statement for statement, except:
 *   1. ngx_log_error(level, log, err, fmt, args...) is a variadic macro over
 *      the variadic ngx_log_error_core, which calls it only when
 *      log->log_level >= level, and only then evaluates the arguments.  Here
 *      each call is one call of a fixed-arity function with the same
 *      arguments, evaluated always: ngx_log_error0 (no argument) and
 *      ngx_log_error_vvvv (four "%V" arguments, ngx_str_t *).  VST cannot
 *      call a variadic function.
 *   2. The "#if 0" block of ngx_http_process_user_agent is left out (the
 *      preprocessor drops it).
 *   3. The functions are not static, as they are in nginx: clightgen drops
 *      an unused static function.
 *   4. The switch of ngx_http_process_user_agent gets "default: break;".
 *      C does nothing in both forms when no case matches; VST's switch rule
 *      (switch_ret_assert) does not let the body of a switch end normally,
 *      only by break, so the form without default cannot be proved.
 * scripts/header_handlers_difftest.sh compares these functions with the
 * verbatim originals.
 *
 * Shim (LP64, as in ngx_config.h, ngx_core.h, ngx_string.h, ngx_hash.h,
 * ngx_connection.h, ngx_http_request.h):
 *   - the structs of the request (ngx_list_t, ngx_table_elt_t,
 *     ngx_connection_t, ngx_http_headers_in_t, ngx_http_request_t) are the
 *     block shared with the caller and ngx_http_process_host (below); the
 *     other structs keep only the fields these functions use; ngx_log_t is
 *     opaque; struct tags added;
 *   - ngx_http_headers_in_t keeps the ngx_table_elt_t * fields host ..
 *     cookie of nginx (with NGX_HTTP_GZIP, NGX_HTTP_HEADERS,
 *     NGX_HTTP_X_FORWARDED_FOR, NGX_HTTP_REALIP, NGX_HTTP_DAV), which the
 *     offset of a table entry names, and the bitfields connection_type:2,
 *     msie:1, msie6:1, opera:1, gecko:1, chrome:1, safari:1, konqueror:1 as
 *     plain unsigned: VST does not support bitfields.  The functions store
 *     only 0, 1 and 2 into them, which fit;
 *   - the callees are declared, not defined (specified, not verified). */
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

#define NGX_LOG_INFO                       7
#define NGX_HTTP_VERSION_20                2000
#define NGX_HTTP_CONNECTION_CLOSE          1
#define NGX_HTTP_CONNECTION_KEEP_ALIVE     2
#define NGX_HTTP_BAD_REQUEST               400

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

u_char *ngx_strstrn(u_char *s1, char *s2, size_t n);
u_char *ngx_strcasestrn(u_char *s1, char *s2, size_t n);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_log_error0(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt);
void ngx_log_error_vvvv(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ngx_str_t *a1, ngx_str_t *a2, ngx_str_t *a3,
    ngx_str_t *a4);


ngx_int_t
ngx_http_process_header_line(ngx_http_request_t *r, ngx_table_elt_t *h,
    ngx_uint_t offset)
{
    ngx_table_elt_t  **ph;

    ph = (ngx_table_elt_t **) ((char *) &r->headers_in + offset);

    while (*ph) { ph = &(*ph)->next; }

    *ph = h;
    h->next = NULL;

    return NGX_OK;
}


ngx_int_t
ngx_http_process_unique_header_line(ngx_http_request_t *r, ngx_table_elt_t *h,
    ngx_uint_t offset)
{
    ngx_table_elt_t  **ph;

    ph = (ngx_table_elt_t **) ((char *) &r->headers_in + offset);

    if (*ph == NULL) {
        *ph = h;
        h->next = NULL;
        return NGX_OK;
    }

    ngx_log_error_vvvv(NGX_LOG_INFO, r->connection->log, 0,
                  "client sent duplicate header line: \"%V: %V\", "
                  "previous value: \"%V: %V\"",
                  &h->key, &h->value, &(*ph)->key, &(*ph)->value);

    ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);

    return NGX_ERROR;
}


ngx_int_t
ngx_http_process_connection(ngx_http_request_t *r, ngx_table_elt_t *h,
    ngx_uint_t offset)
{
    if (ngx_http_process_header_line(r, h, offset) != NGX_OK) {
        return NGX_ERROR;
    }

    if (ngx_strcasestrn(h->value.data, "close", 5 - 1)) {
        r->headers_in.connection_type = NGX_HTTP_CONNECTION_CLOSE;

    } else if (ngx_strcasestrn(h->value.data, "keep-alive", 10 - 1)) {
        r->headers_in.connection_type = NGX_HTTP_CONNECTION_KEEP_ALIVE;
    }

    return NGX_OK;
}


ngx_int_t
ngx_http_process_proxy_connection(ngx_http_request_t *r, ngx_table_elt_t *h,
    ngx_uint_t offset)
{
    if (r->http_version >= NGX_HTTP_VERSION_20) {
        ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                      "client sent \"Proxy-Connection\" header");
        ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }

    return NGX_OK;
}


ngx_int_t
ngx_http_process_user_agent(ngx_http_request_t *r, ngx_table_elt_t *h,
    ngx_uint_t offset)
{
    u_char  *user_agent, *msie;

    if (ngx_http_process_header_line(r, h, offset) != NGX_OK) {
        return NGX_ERROR;
    }

    /* check some widespread browsers while the header is in CPU cache */

    user_agent = h->value.data;

    msie = ngx_strstrn(user_agent, "MSIE ", 5 - 1);

    if (msie && msie + 7 < user_agent + h->value.len) {

        r->headers_in.msie = 1;

        if (msie[6] == '.') {

            switch (msie[5]) {
            case '4':
            case '5':
                r->headers_in.msie6 = 1;
                break;
            case '6':
                if (ngx_strstrn(msie + 8, "SV1", 3 - 1) == NULL) {
                    r->headers_in.msie6 = 1;
                }
                break;
            default:            /* added: see 4. above */
                break;
            }
        }

    }

    if (ngx_strstrn(user_agent, "Opera", 5 - 1)) {
        r->headers_in.opera = 1;
        r->headers_in.msie = 0;
        r->headers_in.msie6 = 0;
    }

    if (!r->headers_in.msie && !r->headers_in.opera) {

        if (ngx_strstrn(user_agent, "Gecko/", 6 - 1)) {
            r->headers_in.gecko = 1;

        } else if (ngx_strstrn(user_agent, "Chrome/", 7 - 1)) {
            r->headers_in.chrome = 1;

        } else if (ngx_strstrn(user_agent, "Safari/", 7 - 1)
                   && ngx_strstrn(user_agent, "Mac OS X", 8 - 1))
        {
            r->headers_in.safari = 1;

        } else if (ngx_strstrn(user_agent, "Konqueror", 9 - 1)) {
            r->headers_in.konqueror = 1;
        }
    }

    return NGX_OK;
}
