/* Appended to each copy (scripts/header_handlers_difftest.sh): builds the
 * request from an io_state, runs a handler, reads the state back; the
 * stubs of ngx_http_finalize_request and the log, which record. */
#include <stdarg.h>
#include <string.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include "header_handlers_io.h"

#ifndef ORIG
struct ngx_log_s { ngx_uint_t log_level; };
#endif

static struct io_state *cur;

static const size_t offs[IO_NF] = {
#define O(x) offsetof(ngx_http_headers_in_t, x)
    O(host), O(connection), O(if_modified_since), O(if_unmodified_since),
    O(if_match), O(if_none_match), O(user_agent), O(referer), O(content_length),
    O(content_range), O(content_type), O(range), O(if_range), O(transfer_encoding),
    O(te), O(expect), O(upgrade), O(accept_encoding), O(via), O(authorization),
    O(proxy_authorization), O(keep_alive), O(x_forwarded_for), O(x_real_ip),
    O(accept), O(accept_language), O(depth), O(destination), O(overwrite), O(date),
    O(cookie)
#undef O
};

static void logs(const char *s)
{
    size_t n = strlen(cur->log);
    snprintf(cur->log + n, IO_LOG - n, "%s", s);
}

static void logv(ngx_str_t *v)
{
    char b[128];
    snprintf(b, sizeof b, "[%.*s]", (int) v->len, (char *) v->data);
    logs(b);
}

void
ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc)
{
    (void) r;
    cur->finalized = rc;
}

#ifdef ORIG
void
ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ...)
{
    va_list ap;
    const char *p;
    char b[16];
    (void) log;
    snprintf(b, sizeof b, "%lu:%d:", (unsigned long) level, err);
    logs(b);
    logs(fmt);
    va_start(ap, fmt);
    for (p = fmt; (p = strstr(p, "%V")) != NULL; p += 2) {
        logv(va_arg(ap, ngx_str_t *));
    }
    va_end(ap);
    logs(";");
}
#else
/* What ngx_log_error does: the message only for log_level >= level. */
void
ngx_log_error0(ngx_uint_t level, ngx_log_t *log, ngx_err_t err, const char *fmt)
{
    char b[16];
    if (log->log_level < level) return;
    snprintf(b, sizeof b, "%lu:%d:", (unsigned long) level, err);
    logs(b); logs(fmt); logs(";");
}

void
ngx_log_error_vvvv(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ngx_str_t *a1, ngx_str_t *a2, ngx_str_t *a3, ngx_str_t *a4)
{
    char b[16];
    if (log->log_level < level) return;
    snprintf(b, sizeof b, "%lu:%d:", (unsigned long) level, err);
    logs(b); logs(fmt);
    logv(a1); logv(a2); logv(a3); logv(a4);
    logs(";");
}
#endif

static int idx(ngx_table_elt_t *el, ngx_table_elt_t *p)
{
    if (p == NULL) return -1;
    if (p < el || p >= el + IO_NE) abort();
    return (int) (p - el);
}

long
WRAP_RUN(int fn, struct io_state *s, int h, int f)
{
    static ngx_table_elt_t el[IO_NE];
    static ngx_http_request_t r;
    static ngx_connection_t c;
    static struct ngx_log_s log;
    u_char *k[IO_NE], *v[IO_NE];
    ngx_int_t rc;
    int i;

    cur = s;
    memset(el, 0, sizeof el); memset(&r, 0, sizeof r); memset(&c, 0, sizeof c);
    for (i = 0; i < IO_NE; i++) {
        /* exactly len + 1 bytes: ASan reports a read past the NUL */
        k[i] = malloc(s->el[i].klen + 1); memcpy(k[i], s->el[i].key, s->el[i].klen + 1);
        v[i] = malloc(s->el[i].vlen + 1); memcpy(v[i], s->el[i].value, s->el[i].vlen + 1);
        el[i].hash = s->el[i].hash;
        el[i].key.len = s->el[i].klen; el[i].key.data = k[i];
        el[i].value.len = s->el[i].vlen; el[i].value.data = v[i];
        el[i].lowcase_key = k[i];
        el[i].next = s->el[i].next < 0 ? NULL : &el[s->el[i].next];
    }
    for (i = 0; i < IO_NF; i++) {
        *(ngx_table_elt_t **) ((char *) &r.headers_in + offs[i]) =
            s->field[i] < 0 ? NULL : &el[s->field[i]];
    }
    r.headers_in.connection_type = s->connection_type;
    r.headers_in.msie = s->msie; r.headers_in.msie6 = s->msie6;
    r.headers_in.opera = s->opera; r.headers_in.gecko = s->gecko;
    r.headers_in.chrome = s->chrome; r.headers_in.safari = s->safari;
    r.headers_in.konqueror = s->konqueror;
    r.http_version = s->http_version;
    log.log_level = s->log_level;
    c.log = (ngx_log_t *) &log;
    r.connection = &c;

    switch (fn) {
    case 0: rc = ngx_http_process_header_line(&r, &el[h], offs[f]); break;
    case 1: rc = ngx_http_process_unique_header_line(&r, &el[h], offs[f]); break;
    case 2: rc = ngx_http_process_connection(&r, &el[h], offs[f]); break;
    case 3: rc = ngx_http_process_proxy_connection(&r, &el[h], offs[f]); break;
    default: rc = ngx_http_process_user_agent(&r, &el[h], offs[f]); break;
    }

    for (i = 0; i < IO_NE; i++) {
        if (el[i].key.data != k[i] || el[i].value.data != v[i]
            || el[i].key.len != s->el[i].klen || el[i].value.len != s->el[i].vlen
            || memcmp(k[i], s->el[i].key, s->el[i].klen + 1)
            || memcmp(v[i], s->el[i].value, s->el[i].vlen + 1)) abort();
        s->el[i].hash = el[i].hash;
        s->el[i].next = idx(el, el[i].next);
        free(k[i]); free(v[i]);
    }
    for (i = 0; i < IO_NF; i++) {
        s->field[i] = idx(el, *(ngx_table_elt_t **) ((char *) &r.headers_in + offs[i]));
    }
    s->connection_type = r.headers_in.connection_type;
    s->msie = r.headers_in.msie; s->msie6 = r.headers_in.msie6;
    s->opera = r.headers_in.opera; s->gecko = r.headers_in.gecko;
    s->chrome = r.headers_in.chrome; s->safari = r.headers_in.safari;
    s->konqueror = r.headers_in.konqueror;
    s->http_version = r.http_version;
    return rc;
}
