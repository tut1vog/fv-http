/* HAND-WRITTEN (not generated): ngx_http_process_request_line from
 * nginx-1.31.10 src/http/ngx_http_request.c:1114-1277, for VST, with the
 * table ngx_http_client_errors (lines 65-78) it reads.
 *
 * The function body is the original, byte for byte, but for two changes:
 *   A. `static` dropped (VST verifies a function by its global name).
 *   B. The struct assignment `r->headers_in.server = host;` is written as
 *      its two field assignments (`.len`, then `.data`): VST has no rule for
 *      a struct copy (clightgen turns it into __builtin_memcpy_aligned).
 * scripts/process_line_difftest.sh checks the text against the tarball and
 * compares this copy with the verbatim original compiled against the real
 * nginx 1.31.10 headers (real structs and bitfields).
 *
 * Shim (LP64, as in ngx_config.h / ngx_core.h / ngx_log.h / ngx_errno.h /
 * ngx_string.h / ngx_buf.h / ngx_list.h / ngx_hash.h / ngx_event.h /
 * ngx_connection.h / ngx_http_request.h), and every difference:
 *   1. The types and structs are those of the shared shim
 *      clight/_shared/ngx_http_shim.h (UL, the final layout of the request
 *      path; the parser includes it too): each struct keeps the fields that
 *      the eight units on the linked call edges use, in nginx's order, with
 *      their struct tags (tags ngx_list_part_s, ngx_list_s,
 *      ngx_http_headers_in_s added).  ngx_table_elt_t is complete (its size
 *      is passed to ngx_list_init); ngx_pool_t is incomplete.
 *   2. Bitfields are plain `unsigned` (VST does not support bitfields):
 *      ready:1, timedout:1, timer_set:1 (ngx_event_t); error:1, timedout:1
 *      (ngx_connection_t); complex_uri:1, quoted_uri:1, plus_in_uri:1,
 *      empty_path_in_uri:1 (ngx_http_request_t); `http_minor:16` and
 *      `http_major:16` are `unsigned short` (both are promoted to int when
 *      read and truncated to 16 bits when written).  The function stores 1
 *      into c->timedout and reads only rev->timedout, against 0.
 *   3. ngx_log_error_core is declared with its four fixed parameters and no
 *      `...`: no call passes a variadic argument.  ngx_log_error is the
 *      original variadic macro of ngx_log.h (NGX_HAVE_VARIADIC_MACROS);
 *      ngx_log_debug0 and ngx_log_debug1 expand to nothing, as without
 *      NGX_DEBUG.
 *   4. ngx_list_init is a static inline function in ngx_list.h; here it is
 *      an external function, whose ideal the proof assumes.
 *   5. NGX_ETIMEDOUT is ETIMEDOUT of Linux (110); macOS has 60.  The value
 *      is only passed to the log. */
#include "ngx_http_shim.h"

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_AGAIN      -2
#define NGX_DECLINED   -5
#define NGX_LOG_INFO    7
#define NGX_ETIMEDOUT   110

#define NGX_HTTP_VERSION_10                1000
#define NGX_HTTP_CLIENT_ERROR              10
#define NGX_HTTP_PARSE_INVALID_METHOD      10
#define NGX_HTTP_PARSE_INVALID_REQUEST     11
#define NGX_HTTP_PARSE_INVALID_VERSION     12
#define NGX_HTTP_PARSE_INVALID_09_METHOD   13
#define NGX_HTTP_BAD_REQUEST               400
#define NGX_HTTP_REQUEST_TIME_OUT          408
#define NGX_HTTP_REQUEST_URI_TOO_LARGE     414
#define NGX_HTTP_INTERNAL_SERVER_ERROR     500
#define NGX_HTTP_VERSION_NOT_SUPPORTED     505

void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt);

#define ngx_log_error(level, log, ...)                                        \
    if ((log)->log_level >= level) ngx_log_error_core(level, log, __VA_ARGS__)

#define ngx_log_debug0(level, log, err, fmt)
#define ngx_log_debug1(level, log, err, fmt, arg1)

ngx_int_t ngx_list_init(ngx_list_t *list, ngx_pool_t *pool, ngx_uint_t n,
    size_t size);

ssize_t ngx_http_read_request_header(ngx_http_request_t *r);
ngx_int_t ngx_http_parse_request_line(ngx_http_request_t *r, ngx_buf_t *b);
ngx_int_t ngx_http_alloc_large_header_buffer(ngx_http_request_t *r,
    ngx_uint_t request_line);
ngx_int_t ngx_http_process_request_uri(ngx_http_request_t *r);
ngx_int_t ngx_http_validate_host(ngx_str_t *host, in_port_t *port,
    ngx_pool_t *pool, ngx_uint_t alloc);
ngx_int_t ngx_http_set_virtual_server(ngx_http_request_t *r, ngx_str_t *host);
void ngx_http_process_request(ngx_http_request_t *r);
void ngx_http_process_request_headers(ngx_event_t *rev);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_run_posted_requests(ngx_connection_t *c);


static char *ngx_http_client_errors[] = {

    /* NGX_HTTP_PARSE_INVALID_METHOD */
    "client sent invalid method",

    /* NGX_HTTP_PARSE_INVALID_REQUEST */
    "client sent invalid request",

    /* NGX_HTTP_PARSE_INVALID_VERSION */
    "client sent invalid version",

    /* NGX_HTTP_PARSE_INVALID_09_METHOD */
    "client sent invalid method in HTTP/0.9 request"
};


void
ngx_http_process_request_line(ngx_event_t *rev)
{
    ssize_t              n;
    ngx_int_t            rc, rv;
    ngx_str_t            host;
    in_port_t            port;
    ngx_connection_t    *c;
    ngx_http_request_t  *r;

    c = rev->data;
    r = c->data;

    ngx_log_debug0(NGX_LOG_DEBUG_HTTP, rev->log, 0,
                   "http process request line");

    if (rev->timedout) {
        ngx_log_error(NGX_LOG_INFO, c->log, NGX_ETIMEDOUT, "client timed out");
        c->timedout = 1;
        ngx_http_close_request(r, NGX_HTTP_REQUEST_TIME_OUT);
        return;
    }

    rc = NGX_AGAIN;

    for ( ;; ) {

        if (rc == NGX_AGAIN) {
            n = ngx_http_read_request_header(r);

            if (n == NGX_AGAIN || n == NGX_ERROR) {
                break;
            }
        }

        rc = ngx_http_parse_request_line(r, r->header_in);

        if (rc == NGX_OK) {

            /* the request line has been parsed successfully */

            r->request_line.len = r->request_end - r->request_start;
            r->request_line.data = r->request_start;
            r->request_length = r->header_in->pos - r->request_start;

            ngx_log_debug1(NGX_LOG_DEBUG_HTTP, c->log, 0,
                           "http request line: \"%V\"", &r->request_line);

            r->method_name.len = r->method_end - r->request_start + 1;
            r->method_name.data = r->request_line.data;

            if (r->http_protocol.data) {
                r->http_protocol.len = r->request_end - r->http_protocol.data;
            }

            if (ngx_http_process_request_uri(r) != NGX_OK) {
                break;
            }

            if (r->schema_end) {
                r->schema.len = r->schema_end - r->schema_start;
                r->schema.data = r->schema_start;
            }

            if (r->host_end) {

                host.len = r->host_end - r->host_start;
                host.data = r->host_start;

                rc = ngx_http_validate_host(&host, &port, r->pool, 0);

                if (rc == NGX_DECLINED) {
                    ngx_log_error(NGX_LOG_INFO, c->log, 0,
                                  "client sent invalid host in request line");
                    ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
                    break;
                }

                if (rc == NGX_ERROR) {
                    ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
                    break;
                }

                if (ngx_http_set_virtual_server(r, &host) == NGX_ERROR) {
                    break;
                }

                r->headers_in.server.len = host.len;
                r->headers_in.server.data = host.data;
                r->port = port;
            }

            if (r->http_version < NGX_HTTP_VERSION_10) {

                if (r->headers_in.server.len == 0
                    && ngx_http_set_virtual_server(r, &r->headers_in.server)
                       == NGX_ERROR)
                {
                    break;
                }

                ngx_http_process_request(r);
                break;
            }


            if (ngx_list_init(&r->headers_in.headers, r->pool, 20,
                              sizeof(ngx_table_elt_t))
                != NGX_OK)
            {
                ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
                break;
            }

            c->log->action = "reading client request headers";

            rev->handler = ngx_http_process_request_headers;
            ngx_http_process_request_headers(rev);

            break;
        }

        if (rc != NGX_AGAIN) {

            /* there was error while a request line parsing */

            ngx_log_error(NGX_LOG_INFO, c->log, 0,
                          ngx_http_client_errors[rc - NGX_HTTP_CLIENT_ERROR]);

            if (rc == NGX_HTTP_PARSE_INVALID_VERSION) {
                ngx_http_finalize_request(r, NGX_HTTP_VERSION_NOT_SUPPORTED);

            } else {
                ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
            }

            break;
        }

        /* NGX_AGAIN: a request line parsing is still incomplete */

        if (r->header_in->pos == r->header_in->end) {

            rv = ngx_http_alloc_large_header_buffer(r, 1);

            if (rv == NGX_ERROR) {
                ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
                break;
            }

            if (rv == NGX_DECLINED) {
                r->request_line.len = r->header_in->end - r->request_start;
                r->request_line.data = r->request_start;

                ngx_log_error(NGX_LOG_INFO, c->log, 0,
                              "client sent too long URI");
                ngx_http_finalize_request(r, NGX_HTTP_REQUEST_URI_TOO_LARGE);
                break;
            }
        }
    }

    ngx_http_run_posted_requests(c);
}
