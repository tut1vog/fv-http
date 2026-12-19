/* HAND-WRITTEN (not generated): ngx_http_process_request_header from
 * nginx-1.31.10 src/http/ngx_http_request.c:2024-2122, with an LP64 shim, for
 * VST.  The body is the original's, statement for statement, except:
 *   1. `static` is dropped on `ngx_http_process_request_header` because
 *      clightgen drops unused static functions.
 *   2. `ngx_log_error(level, log, err, fmt, ...)` is a variadic macro over the
 *      variadic `ngx_log_error_core`.  VST cannot call variadic functions, so
 *      each call is replaced by a fixed-arity stand-in (`ngx_log_error0` for
 *      no extra args, `ngx_log_error_v` for the single `"%V"` `ngx_str_t *`
 *      arg) that receives the exact same arguments.
 *   3. `ngx_http_get_module_srv_conf(r, module)` is the macro of
 *      `ngx_http_config.h`: `(r)->srv_conf[module.ctx_index]`.
 *   4. The bitfields `connection_type:2`, `chunked:1` (in
 *      `ngx_http_headers_in_t`) and `allow_connect:1` (in
 *      `ngx_http_core_srv_conf_t`) are plain `unsigned`: VST does not support
 *      bitfields.  Only 0/1/2 values are read or written, which fit.
 *   5. Every struct keeps only the fields this function uses, except that
 *      the structs it shares with ngx_http_set_virtual_server are those of
 *      that function's verified copy (c/ngx_http_vserver.c), member for
 *      member: ngx_str_t, ngx_log_t, ngx_connection_t ({data, log}) and
 *      ngx_module_t; ngx_http_request_t starts with that copy's four fields
 *      ({connection, srv_conf, loc_conf, http_connection}) before this
 *      function's own, and ngx_http_core_srv_conf_t is {ctx, allow_connect}.
 *      Opaque types are incomplete; callees are declared, not defined
 *      (specified in VST, not verified here).
 * scripts/prh_header_difftest.sh compares this file with the verbatim
 * nginx-1.31.10 source (both textually and dynamically under ASan/UBSan).
 */

typedef unsigned long   size_t;
typedef long            off_t;
typedef long            time_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef int             ngx_err_t;

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1

#define NGX_LOG_INFO                   7

#define NGX_HTTP_VERSION_10            1000
#define NGX_HTTP_VERSION_11            1001

#define NGX_HTTP_TRACE                 0x00008000
#define NGX_HTTP_CONNECT               0x00010000

#define NGX_HTTP_CONNECTION_KEEP_ALIVE 2

#define NGX_HTTP_BAD_REQUEST           400
#define NGX_HTTP_NOT_ALLOWED           405
#define NGX_HTTP_NOT_IMPLEMENTED       501

typedef struct ngx_str_s {
    size_t      len;
    u_char     *data;
} ngx_str_t;

typedef struct ngx_open_file_s   ngx_open_file_t;
typedef struct ngx_log_s         ngx_log_t;

typedef void (*ngx_log_writer_pt) (ngx_log_t *log, ngx_uint_t level,
    u_char *buf, size_t len);

struct ngx_log_s {
    ngx_uint_t           log_level;
    ngx_open_file_t     *file;
    ngx_log_writer_pt    writer;
    void                *wdata;
    ngx_log_t           *next;
};

typedef struct ngx_table_elt_s  ngx_table_elt_t;

struct ngx_table_elt_s {
    ngx_uint_t        hash;
    ngx_str_t         key;
    ngx_str_t         value;
    u_char           *lowcase_key;
    ngx_table_elt_t  *next;
};

typedef struct ngx_connection_s {
    void       *data;
    ngx_log_t  *log;
} ngx_connection_t;

typedef struct ngx_http_conf_ctx_s     ngx_http_conf_ctx_t;
typedef struct ngx_http_connection_s   ngx_http_connection_t;

typedef struct ngx_http_headers_in_s {
    ngx_table_elt_t  *host;
    ngx_table_elt_t  *content_length;
    ngx_table_elt_t  *transfer_encoding;
    ngx_table_elt_t  *keep_alive;
    ngx_str_t         server;
    off_t             content_length_n;
    time_t            keep_alive_n;
    unsigned          connection_type;   /* :2 in nginx */
    unsigned          chunked;           /* :1 in nginx */
} ngx_http_headers_in_t;

typedef struct ngx_http_request_s {
    ngx_connection_t      *connection;
    void                 **srv_conf;
    void                 **loc_conf;
    ngx_http_connection_t *http_connection;
    ngx_http_headers_in_t  headers_in;
    ngx_uint_t             method;
    ngx_uint_t             http_version;
} ngx_http_request_t;

typedef struct ngx_http_core_srv_conf_s {
    ngx_http_conf_ctx_t  *ctx;
    unsigned              allow_connect;  /* :1 in nginx */
} ngx_http_core_srv_conf_t;

typedef struct ngx_module_s {
    ngx_uint_t  ctx_index;
} ngx_module_t;

extern ngx_module_t  ngx_http_core_module;

#define ngx_http_get_module_srv_conf(r, module)                              \
    (r)->srv_conf[module.ctx_index]

ngx_int_t ngx_http_set_virtual_server(ngx_http_request_t *r, ngx_str_t *host);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
off_t ngx_atoof(u_char *line, size_t n);
time_t ngx_atotm(u_char *line, size_t n);
ngx_int_t ngx_strncasecmp(u_char *s1, u_char *s2, size_t n);

void ngx_log_error0(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt);
void ngx_log_error_v(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ngx_str_t *arg);

ngx_int_t
ngx_http_process_request_header(ngx_http_request_t *r)
{
    ngx_http_core_srv_conf_t  *cscf;

    if (r->headers_in.server.len == 0
        && ngx_http_set_virtual_server(r, &r->headers_in.server)
           == NGX_ERROR)
    {
        return NGX_ERROR;
    }

    if (r->headers_in.host == NULL && r->http_version > NGX_HTTP_VERSION_10) {
        ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                   "client sent HTTP/1.1 request without \"Host\" header");
        ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }

    if (r->headers_in.content_length) {
        r->headers_in.content_length_n =
                            ngx_atoof(r->headers_in.content_length->value.data,
                                      r->headers_in.content_length->value.len);

        if (r->headers_in.content_length_n == NGX_ERROR) {
            ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                          "client sent invalid \"Content-Length\" header");
            ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
            return NGX_ERROR;
        }
    }

    if (r->headers_in.transfer_encoding) {
        if (r->http_version < NGX_HTTP_VERSION_11) {
            ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                          "client sent HTTP/1.0 request with "
                          "\"Transfer-Encoding\" header");
            ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
            return NGX_ERROR;
        }

        if (r->headers_in.transfer_encoding->value.len == 7
            && ngx_strncasecmp(r->headers_in.transfer_encoding->value.data,
                               (u_char *) "chunked", 7) == 0)
        {
            if (r->headers_in.content_length) {
                ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                              "client sent \"Content-Length\" and "
                              "\"Transfer-Encoding\" headers "
                              "at the same time");
                ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
                return NGX_ERROR;
            }

            r->headers_in.chunked = 1;

        } else {
            ngx_log_error_v(NGX_LOG_INFO, r->connection->log, 0,
                          "client sent unknown \"Transfer-Encoding\": \"%V\"",
                          &r->headers_in.transfer_encoding->value);
            ngx_http_finalize_request(r, NGX_HTTP_NOT_IMPLEMENTED);
            return NGX_ERROR;
        }
    }

    if (r->headers_in.connection_type == NGX_HTTP_CONNECTION_KEEP_ALIVE) {
        if (r->headers_in.keep_alive) {
            r->headers_in.keep_alive_n =
                            ngx_atotm(r->headers_in.keep_alive->value.data,
                                      r->headers_in.keep_alive->value.len);
        }
    }

    cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);

    if (r->method == NGX_HTTP_CONNECT) {
        if (r->http_version != NGX_HTTP_VERSION_11 || !cscf->allow_connect) {
            ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                          "client sent CONNECT method");
            ngx_http_finalize_request(r, NGX_HTTP_NOT_ALLOWED);
            return NGX_ERROR;
        }

        if (r->headers_in.content_length_n > 0 || r->headers_in.chunked) {
            ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                          "client sent CONNECT request with body");
            ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
            return NGX_ERROR;
        }
    }

    if (r->method == NGX_HTTP_TRACE) {
        ngx_log_error0(NGX_LOG_INFO, r->connection->log, 0,
                      "client sent TRACE method");
        ngx_http_finalize_request(r, NGX_HTTP_NOT_ALLOWED);
        return NGX_ERROR;
    }

    return NGX_OK;
}
