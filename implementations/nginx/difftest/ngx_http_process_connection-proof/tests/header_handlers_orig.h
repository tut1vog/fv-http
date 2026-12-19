/* Shim for the verbatim original header handlers and ngx_strstrn,
 * ngx_strcasestrn, ngx_strncasecmp (scripts/header_handlers_difftest.sh):
 * the fields they use, with the real bitfields and their neighbours
 * (ngx_http_request.h), and the macros ngx_log_error (variadic, ngx_log.h)
 * and ngx_strncmp (ngx_string.h), verbatim. */
#include <string.h>
#include <stddef.h>
#include <sys/types.h>
typedef unsigned char   u_char;
typedef long            ngx_int_t;
typedef unsigned long   ngx_uint_t;
typedef int             ngx_err_t;

#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_LOG_INFO    7
#define NGX_HTTP_VERSION_20                2000
#define NGX_HTTP_CONNECTION_CLOSE          1
#define NGX_HTTP_CONNECTION_KEEP_ALIVE     2
#define NGX_HTTP_BAD_REQUEST               400

typedef struct { size_t len; u_char *data; } ngx_str_t;
typedef struct ngx_log_s { ngx_uint_t log_level; } ngx_log_t;

typedef struct ngx_table_elt_s ngx_table_elt_t;
struct ngx_table_elt_s {
    ngx_uint_t hash; ngx_str_t key; ngx_str_t value; u_char *lowcase_key;
    ngx_table_elt_t *next;
};

typedef struct { void *data; ngx_log_t *log; } ngx_connection_t;

typedef struct {
    void *headers_list[7];      /* ngx_list_t headers */
    ngx_table_elt_t *host, *connection, *if_modified_since, *if_unmodified_since,
        *if_match, *if_none_match, *user_agent, *referer, *content_length,
        *content_range, *content_type, *range, *if_range, *transfer_encoding,
        *te, *expect, *upgrade, *accept_encoding, *via, *authorization,
        *proxy_authorization, *keep_alive, *x_forwarded_for, *x_real_ip,
        *accept, *accept_language, *depth, *destination, *overwrite, *date,
        *cookie;
    ngx_str_t user, passwd, server;
    off_t content_length_n;
    time_t keep_alive_n;
    unsigned                          connection_type:2;
    unsigned                          chunked:1;
    unsigned                          multi:1;
    unsigned                          multi_linked:1;
    unsigned                          msie:1;
    unsigned                          msie6:1;
    unsigned                          opera:1;
    unsigned                          gecko:1;
    unsigned                          chrome:1;
    unsigned                          safari:1;
    unsigned                          konqueror:1;
} ngx_http_headers_in_t;

typedef struct ngx_http_request_s {
    ngx_connection_t *connection;
    ngx_http_headers_in_t headers_in;
    ngx_uint_t http_version;
} ngx_http_request_t;

#define ngx_log_error(level, log, ...)                                        \
    if ((log)->log_level >= level) ngx_log_error_core(level, log, __VA_ARGS__)
#define ngx_strncmp(s1, s2, n)  strncmp((const char *) s1, (const char *) s2, n)

void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ...);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
ngx_int_t ngx_strncasecmp(u_char *s1, u_char *s2, size_t n);
u_char *ngx_strstrn(u_char *s1, char *s2, size_t n);
u_char *ngx_strcasestrn(u_char *s1, char *s2, size_t n);
