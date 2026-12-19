#!/bin/sh
# Differential test of c/ngx_http_process_request_header.c against the verbatim
# ngx_http_process_request_header from nginx 1.31.10 (src/http/ngx_http_request.c),
# linked with verbatim ngx_atoof, ngx_atotm, and ngx_strncasecmp from
# src/core/ngx_string.c, under ASan and UBSan.
#
# Runs on Linux:
#   NGX_VERSION=1.31.10 scripts/linux.sh scripts/prh_header_difftest.sh
# usage: scripts/prh_header_difftest.sh [random-cases] [seed]
set -eu
cd "$(dirname "$0")/.."
V=${NGX_VERSION:-1.31.10}
HTTP_SRC=vendor/nginx-$V/src/http
CORE_SRC=vendor/nginx-$V/src/core
NEW=${PRH_HEADER_C:-c/ngx_http_process_request_header.c}

W=$(mktemp -d)
trap 'rm -rf "$W"' EXIT

fn() {
    awk -v f="$2" '{ prev = cur; cur = $0 } $0 ~ "^" f "\\(" { print prev; on = 1 } on { print } on && /^}/ { exit }' "$1"
}

# 1. Textual diff check against nginx tarball
fn "$HTTP_SRC/ngx_http_request.c" ngx_http_process_request_header > "$W/orig_fn.c"
fn "$NEW" ngx_http_process_request_header > "$W/new_fn.c"

sed -e 's/^static ngx_int_t$/ngx_int_t/' \
    -e 's/ngx_log_error(/ngx_log_error0(/' \
    "$W/orig_fn.c" > "$W/orig_norm.c"
sed -e 's/ngx_log_error_v(/ngx_log_error0(/' \
    "$W/new_fn.c" > "$W/new_norm.c"

if ! diff -u "$W/orig_norm.c" "$W/new_norm.c"; then
    echo "FAIL: textual diff against vendor/nginx-$V/src/http/ngx_http_request.c!" >&2
    exit 1
fi
echo "PASS: textual diff matches vendor/nginx-$V/src/http/ngx_http_request.c verbatim (modulo static + variadic log stand-in)"

# 2. Build orig.o (verbatim nginx with real bitfields + variadic ngx_log_error)
cat > "$W/wrap_body.c" <<'EOF'
typedef struct {
    int        server_len;
    int        vs_ok;
    int        ac0;
    int        ac1;
    int        has_host;
    unsigned long http_version;
    int        has_cl;
    unsigned char cl_buf[32];
    size_t     cl_len;
    long       init_cl_n;
    int        has_te;
    unsigned char te_buf[32];
    size_t     te_len;
    unsigned   init_chunked;
    unsigned   connection_type;
    int        has_ka;
    unsigned char ka_buf[32];
    size_t     ka_len;
    long       init_ka_n;
    unsigned long method;
} wrap_case_t;

typedef struct {
    long       ret;
    long       content_length_n;
    unsigned   chunked;
    long       keep_alive_n;
    int        vs_called;
    int        fin_called;
    long       fin_status;
    int        log_called;
} wrap_result_t;

ngx_module_t ngx_http_core_module = { 0 };

static int      g_vs_ok;
static int      g_vs_called;
static int      g_fin_called;
static long     g_fin_status;
static int      g_log_called;
static void    *g_srv_conf1[1];

ngx_int_t ngx_http_set_virtual_server(ngx_http_request_t *r, ngx_str_t *host) {
    (void)host;
    g_vs_called++;
    if (!g_vs_ok) {
        return NGX_ERROR;
    }
    r->srv_conf = g_srv_conf1;
    return NGX_OK;
}

void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc) {
    (void)r;
    g_fin_called++;
    g_fin_status = rc;
}

#ifdef ORIG
void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ...)
{
    (void)level; (void)log; (void)err; (void)fmt;
    g_log_called++;
}
#else
void ngx_log_error0(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt)
{
    (void)level; (void)log; (void)err; (void)fmt;
    g_log_called++;
}

void ngx_log_error_v(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ngx_str_t *arg)
{
    (void)level; (void)log; (void)err; (void)fmt; (void)arg;
    g_log_called++;
}
#endif

void RUN_CASE_FN(const wrap_case_t *tc, wrap_result_t *out) {
    ngx_http_request_t r;
    ngx_connection_t conn;
    ngx_log_t log;
    ngx_http_core_srv_conf_t cscf0, cscf1;
    void *srv_conf0[1];
    ngx_table_elt_t host_elt, cl_elt, te_elt, ka_elt;
    u_char srv_buf[32];

    __builtin_memset(&r, 0, sizeof(r));
    __builtin_memset(&conn, 0, sizeof(conn));
    __builtin_memset(&log, 0, sizeof(log));
    __builtin_memset(&cscf0, 0, sizeof(cscf0));
    __builtin_memset(&cscf1, 0, sizeof(cscf1));
    __builtin_memset(&host_elt, 0, sizeof(host_elt));
    __builtin_memset(&cl_elt, 0, sizeof(cl_elt));
    __builtin_memset(&te_elt, 0, sizeof(te_elt));
    __builtin_memset(&ka_elt, 0, sizeof(ka_elt));
    __builtin_memset(srv_buf, 'a', sizeof(srv_buf));

    log.log_level = NGX_LOG_INFO;
    conn.log = &log;
    cscf0.allow_connect = (unsigned)(tc->ac0 & 1);
    cscf1.allow_connect = (unsigned)(tc->ac1 & 1);
    srv_conf0[0] = &cscf0;
    g_srv_conf1[0] = &cscf1;

    r.connection = &conn;
    r.srv_conf = srv_conf0;
    r.headers_in.server.len = (size_t)tc->server_len;
    r.headers_in.server.data = srv_buf;
    r.headers_in.host = tc->has_host ? &host_elt : NULL;
    if (tc->has_cl) {
        cl_elt.value.data = (u_char *)tc->cl_buf;
        cl_elt.value.len = tc->cl_len;
        r.headers_in.content_length = &cl_elt;
    }
    if (tc->has_te) {
        te_elt.value.data = (u_char *)tc->te_buf;
        te_elt.value.len = tc->te_len;
        r.headers_in.transfer_encoding = &te_elt;
    }
    if (tc->has_ka) {
        ka_elt.value.data = (u_char *)tc->ka_buf;
        ka_elt.value.len = tc->ka_len;
        r.headers_in.keep_alive = &ka_elt;
    }
    r.headers_in.content_length_n = tc->init_cl_n;
    r.headers_in.keep_alive_n = tc->init_ka_n;
    r.headers_in.connection_type = tc->connection_type & 3u;
    r.headers_in.chunked = tc->init_chunked & 1u;
    r.method = tc->method;
    r.http_version = tc->http_version;

    g_vs_ok = tc->vs_ok;
    g_vs_called = 0;
    g_fin_called = 0;
    g_fin_status = 0;
    g_log_called = 0;

    out->ret = ngx_http_process_request_header(&r);
    out->content_length_n = r.headers_in.content_length_n;
    out->chunked = r.headers_in.chunked;
    out->keep_alive_n = r.headers_in.keep_alive_n;
    out->vs_called = g_vs_called;
    out->fin_called = g_fin_called;
    out->fin_status = g_fin_status;
    out->log_called = g_log_called;
}
EOF

{
cat <<'EOF'
#define ORIG 1
#define RUN_CASE_FN orig_run_case
#include <stddef.h>
#include <stdint.h>
#include <limits.h>
typedef long            off_t;
typedef long            time_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef int             ngx_err_t;

#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_LOG_INFO    7
#define NGX_MAX_OFF_T_VALUE   LONG_MAX
#define NGX_MAX_TIME_T_VALUE  LONG_MAX

#define NGX_HTTP_VERSION_10            1000
#define NGX_HTTP_VERSION_11            1001
#define NGX_HTTP_TRACE                 0x00008000
#define NGX_HTTP_CONNECT               0x00010000
#define NGX_HTTP_CONNECTION_KEEP_ALIVE 2
#define NGX_HTTP_BAD_REQUEST           400
#define NGX_HTTP_NOT_ALLOWED           405
#define NGX_HTTP_NOT_IMPLEMENTED       501

typedef struct { size_t len; u_char *data; } ngx_str_t;
typedef struct { ngx_uint_t log_level; } ngx_log_t;
typedef struct ngx_table_elt_s ngx_table_elt_t;
struct ngx_table_elt_s {
    ngx_uint_t hash; ngx_str_t key; ngx_str_t value;
    u_char *lowcase_key; ngx_table_elt_t *next;
};
typedef struct { ngx_log_t *log; } ngx_connection_t;
typedef struct {
    ngx_table_elt_t *host;
    ngx_table_elt_t *content_length;
    ngx_table_elt_t *transfer_encoding;
    ngx_table_elt_t *keep_alive;
    ngx_str_t        server;
    off_t            content_length_n;
    time_t           keep_alive_n;
    unsigned         connection_type:2;
    unsigned         chunked:1;
} ngx_http_headers_in_t;
typedef struct {
    ngx_connection_t      *connection;
    void                 **srv_conf;
    ngx_http_headers_in_t  headers_in;
    ngx_uint_t             method;
    ngx_uint_t             http_version;
} ngx_http_request_t;
typedef struct { unsigned allow_connect:1; } ngx_http_core_srv_conf_t;
typedef struct { ngx_uint_t ctx_index; } ngx_module_t;
extern ngx_module_t ngx_http_core_module;
#define ngx_http_get_module_srv_conf(r, module) (r)->srv_conf[module.ctx_index]
void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err, const char *fmt, ...);
#define ngx_log_error(level, log, ...) \
    if ((log)->log_level >= level) ngx_log_error_core(level, log, __VA_ARGS__)
ngx_int_t ngx_http_set_virtual_server(ngx_http_request_t *r, ngx_str_t *host);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
EOF
fn "$CORE_SRC/ngx_string.c" ngx_strncasecmp
fn "$CORE_SRC/ngx_string.c" ngx_atoof
fn "$CORE_SRC/ngx_string.c" ngx_atotm
cat "$W/orig_fn.c"
cat "$W/wrap_body.c"
} > "$W/orig.c"

{
echo '#define RUN_CASE_FN new_run_case'
echo '#define NGX_MAX_OFF_T_VALUE 9223372036854775807L'
echo '#define NGX_MAX_TIME_T_VALUE 9223372036854775807L'
cat "$NEW"
fn "$CORE_SRC/ngx_string.c" ngx_strncasecmp
fn "$CORE_SRC/ngx_string.c" ngx_atoof
fn "$CORE_SRC/ngx_string.c" ngx_atotm
cat "$W/wrap_body.c"
} > "$W/new.c"

if [ -n "${NOSAN:-}" ]; then
    CFLAGS="-O1 -g -w"
else
    CFLAGS="-O1 -g -fsanitize=address,undefined -fno-sanitize=nonnull-attribute -fno-sanitize-recover=all -w"
fi

ren() {
    for f in ngx_http_set_virtual_server ngx_http_finalize_request \
        ngx_atoof ngx_atotm ngx_strncasecmp \
        ngx_log_error_core ngx_log_error0 ngx_log_error_v \
        ngx_http_core_module ngx_http_process_request_header
    do printf ' -D%s=%s_%s' "$f" "$1" "$f"; done
}

cc $CFLAGS $(ren orig) -c -o "$W/orig.o" "$W/orig.c"
cc $CFLAGS $(ren new) -c -o "$W/new.o" "$W/new.c"
cc $CFLAGS -o "$W/diff" tests/prh_header_diff.c "$W/orig.o" "$W/new.o"
ASAN_OPTIONS=${ASAN_OPTIONS:-detect_leaks=0} "$W/diff" "${1:-200000}" "${2:-1}"
