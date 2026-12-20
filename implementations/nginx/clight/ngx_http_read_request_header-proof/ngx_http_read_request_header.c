/* HAND-WRITTEN (not generated): ngx_http_read_request_header from
 * nginx-1.31.10 src/http/ngx_http_request.c:1599-1653, for VST.
 *
 * The function body is the original, byte for byte, but `static` is dropped
 * (VST verifies a function by its global name; the callers are not in this
 * file) and its two string literals are named arrays (6. below).
 * scripts/read_header_difftest.sh checks the text against the tarball (the
 * two names mapped back to the literals) and compares this copy with the verbatim original compiled against
 * the real nginx headers (real bitfields, variadic ngx_log_error_core).
 *
 * Shim (LP64, as in ngx_config.h / ngx_core.h / ngx_log.h / ngx_buf.h /
 * ngx_event.h / ngx_event_timer.h / ngx_connection.h / ngx_http_config.h /
 * ngx_http_core_module.h / ngx_http_request.h), and every difference:
 *   1. The types and structs are those of the shared shim
 *      clight/_shared/ngx_http_shim.h (UL, the final layout of the request
 *      path): each struct keeps the fields that the eight units on the
 *      linked call edges use, in nginx's order, with their struct tags (a
 *      tag, ngx_http_core_srv_conf_s, added to the anonymous
 *      ngx_http_core_srv_conf_t).  This function uses ngx_buf_t: pos, last,
 *      start, end; ngx_event_t: ready, timer_set; ngx_connection_t: read,
 *      recv, log, error; ngx_log_t: log_level, action; ngx_module_t:
 *      ctx_index; ngx_http_core_srv_conf_t: client_header_timeout;
 *      ngx_http_request_t: connection, srv_conf, header_in.
 *   2. The bitfields `unsigned ready:1`, `unsigned timer_set:1` (ngx_event_t)
 *      and `unsigned error:1` (ngx_connection_t) are plain `unsigned`: VST
 *      does not support bitfields.  The function only tests the first two
 *      against 0 and stores 1 into the third; the ideal takes them as 0 or 1.
 *   3. ngx_log_error_core is declared with its four fixed parameters and no
 *      `...`: the one call passes no variadic argument.
 *   4. ngx_add_timer is a macro for ngx_event_add_timer, a static inline
 *      function in ngx_event_timer.h; here it is an external function, whose
 *      ideal the proof assumes.
 *   5. `static` dropped (above).
 *   6. The log format and the action are arrays ngx_rrh_fmt_closed and
 *      ngx_rrh_action initialised with the same strings, not string
 *      literals: clightgen names string literals ___stringlit_<n> by
 *      position in the file, so the callers' literals (the error messages of
 *      ngx_http_process_request_line, the "HTTP" of the unit of
 *      ngx_http_parse_header_line) would share this file's names, and a
 *      contract that holds both would hold two different strings at one
 *      address.
 * The macros ngx_http_get_module_srv_conf and ngx_log_error are the
 * originals (the variadic-macro form of ngx_log.h). */
#include "ngx_http_shim.h"

#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_AGAIN      -2
#define NGX_LOG_INFO    7
#define NGX_HTTP_BAD_REQUEST               400
#define NGX_HTTP_INTERNAL_SERVER_ERROR     500

extern ngx_module_t  ngx_http_core_module;

void ngx_event_add_timer(ngx_event_t *ev, ngx_msec_t timer);
ngx_int_t ngx_handle_read_event(ngx_event_t *rev, ngx_uint_t flags);
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt);

#define ngx_add_timer        ngx_event_add_timer
#define ngx_http_get_module_srv_conf(r, module)  (r)->srv_conf[module.ctx_index]
#define ngx_log_error(level, log, ...)                                        \
    if ((log)->log_level >= level) ngx_log_error_core(level, log, __VA_ARGS__)

/* The two strings: named arrays, not string literals (see 6. above). */
const char  ngx_rrh_fmt_closed[] = "client prematurely closed connection";
char        ngx_rrh_action[] = "reading client request headers";

ssize_t
ngx_http_read_request_header(ngx_http_request_t *r)
{
    ssize_t                    n;
    ngx_event_t               *rev;
    ngx_connection_t          *c;
    ngx_http_core_srv_conf_t  *cscf;

    c = r->connection;
    rev = c->read;

    n = r->header_in->last - r->header_in->pos;

    if (n > 0) {
        return n;
    }

    if (rev->ready) {
        n = c->recv(c, r->header_in->last,
                    r->header_in->end - r->header_in->last);
    } else {
        n = NGX_AGAIN;
    }

    if (n == NGX_AGAIN) {
        if (!rev->timer_set) {
            cscf = ngx_http_get_module_srv_conf(r, ngx_http_core_module);
            ngx_add_timer(rev, cscf->client_header_timeout);
        }

        if (ngx_handle_read_event(rev, 0) != NGX_OK) {
            ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
            return NGX_ERROR;
        }

        return NGX_AGAIN;
    }

    if (n == 0) {
        ngx_log_error(NGX_LOG_INFO, c->log, 0,
                      ngx_rrh_fmt_closed);
    }

    if (n == 0 || n == NGX_ERROR) {
        c->error = 1;
        c->log->action = ngx_rrh_action;

        ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST);
        return NGX_ERROR;
    }

    r->header_in->last += n;

    return n;
}
