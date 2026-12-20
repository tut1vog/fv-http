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
 *   6. (Removed in CL2-02.)  This copy used to declare the static lowcase
 *      table and the "HTTP" literal of ngx_http_parse_header_line's unit
 *      extern, with two never-called functions returning them, so that
 *      they were globals of this unit too.  C does not export them, and
 *      CompCert's linker refuses to link this unit with the parser's (a
 *      private symbol of one unit named in the other).  The contract
 *      names them by the parser unit's identifiers instead.
 *   7. ngx_strlow is declared returning void; nginx's returns u_char *
 *      (ngx_string.h), and this function does not use the result.
 * scripts/process_request_headers_difftest.sh compares this function with
 * the verbatim original.
 *
 * Shim: the structs are those of clight/_shared/ngx_http_shim.h (UL, the
 * final layout of the request path), the one definition that the callees
 * ngx_http_parse_header_line.c and ngx_http_read_request_header.c include
 * too.  Before UL this file had its own shim: every struct kept only the
 * fields this function uses, except the block shared with the header
 * handlers' units (ngx_list_t, ngx_table_elt_t, ngx_connection_t,
 * ngx_http_headers_in_t, ngx_http_request_t), and ngx_http_request_t began
 * with the fields of the shim of ngx_http_parse_header_line.  The handlers'
 * units keep that older shim (their copies of this file are the pre-UL
 * text).  In both:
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
#include "ngx_http_shim.h"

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
