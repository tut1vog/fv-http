/* Shim for the verbatim original ngx_http_process_request_headers and
 * ngx_http_parse_header_line (scripts/process_request_headers_difftest.sh):
 * the fields they use, with the real bitfields and their neighbours
 * (ngx_http_request.h, ngx_event.h, ngx_connection.h), and the nginx macros
 * ngx_log_error (variadic, ngx_log.h), ngx_log_debugN (empty, no
 * --with-debug), ngx_http_get_module_main_conf / _srv_conf
 * (ngx_http_config.h), ngx_memcpy (ngx_string.h), ngx_hash (ngx_hash.h),
 * ngx_strncmp, verbatim.  NGX_ETIMEDOUT is 60 as in the copy (ETIMEDOUT of
 * macOS; only passed to the log). */
#include <string.h>
#include <sys/types.h>
typedef long            off_t_;
typedef long            intptr_t_;
typedef unsigned char   u_char;
typedef long            ngx_int_t;
typedef unsigned long   ngx_uint_t;
typedef long            ngx_flag_t;
typedef int             ngx_err_t;

#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_AGAIN      -2
#define NGX_DECLINED   -5
#define NGX_LOG_INFO    7
#define NGX_LOG_DEBUG_HTTP 0x100
#define NGX_ETIMEDOUT  60
#define NGX_MAX_ERROR_STR  2048
#define NGX_HTTP_LC_HEADER_LEN             32
#define NGX_HTTP_PARSE_HEADER_DONE         1
#define NGX_HTTP_PARSE_INVALID_HEADER      14
#define NGX_HTTP_BAD_REQUEST               400
#define NGX_HTTP_REQUEST_TIME_OUT          408
#define NGX_HTTP_REQUEST_HEADER_TOO_LARGE  494
#define NGX_HTTP_INTERNAL_SERVER_ERROR     500
#define NGX_HTTP_PROCESS_REQUEST_STATE     2
#define LF     (u_char) '\n'
#define CR     (u_char) '\r'

typedef struct { size_t len; u_char *data; } ngx_str_t;
typedef struct ngx_log_s { ngx_uint_t log_level; } ngx_log_t;
typedef struct ngx_pool_s ngx_pool_t;
typedef struct ngx_http_upstream_s ngx_http_upstream_t;
typedef struct ngx_hash_elt_s ngx_hash_elt_t;

typedef struct ngx_buf_s {
    u_char *pos; u_char *last; off_t_ file_pos; off_t_ file_last;
    u_char *start; u_char *end;
} ngx_buf_t;

typedef struct ngx_list_part_s ngx_list_part_t;
struct ngx_list_part_s { void *elts; ngx_uint_t nelts; ngx_list_part_t *next; };
typedef struct { ngx_list_part_t *last; ngx_list_part_t part; size_t size;
                 ngx_uint_t nalloc; ngx_pool_t *pool; } ngx_list_t;

typedef struct ngx_table_elt_s ngx_table_elt_t;
struct ngx_table_elt_s {
    ngx_uint_t hash; ngx_str_t key; ngx_str_t value; u_char *lowcase_key;
    ngx_table_elt_t *next;
};

typedef struct { ngx_hash_elt_t **buckets; ngx_uint_t size; } ngx_hash_t;
typedef struct { ngx_uint_t ctx_index; } ngx_module_t;

typedef struct ngx_event_s {
    void *data;
    unsigned write:1; unsigned accept:1; unsigned instance:1; unsigned active:1;
    unsigned disabled:1; unsigned ready:1; unsigned oneshot:1; unsigned complete:1;
    unsigned eof:1; unsigned error:1; unsigned timedout:1; unsigned timer_set:1;
    unsigned delayed:1; unsigned deferred_accept:1; unsigned pending_eof:1;
    unsigned posted:1; unsigned closed:1;
    ngx_log_t *log;
} ngx_event_t;

typedef struct ngx_connection_s {
    void *data; ngx_event_t *read; ngx_event_t *write; ngx_log_t *log;
    unsigned buffered:8; unsigned log_error:3; unsigned timedout:1; unsigned error:1;
    unsigned destroyed:1; unsigned pipeline:1; unsigned idle:1; unsigned reusable:1;
    unsigned close:1; unsigned shared:1;
} ngx_connection_t;

typedef struct { ngx_list_t headers; ngx_uint_t count; } ngx_http_headers_in_t;

typedef struct ngx_http_request_s ngx_http_request_t;
struct ngx_http_request_s {
    ngx_uint_t signature; ngx_connection_t *connection;
    void **ctx; void **main_conf; void **srv_conf; void **loc_conf;
    ngx_buf_t *header_in;
    ngx_http_headers_in_t headers_in;
    ngx_http_upstream_t *upstream;
    ngx_pool_t *pool;
    off_t_ request_length;
    unsigned http_state:4;
    unsigned complex_uri:1; unsigned quoted_uri:1; unsigned plus_in_uri:1;
    unsigned empty_path_in_uri:1; unsigned invalid_header:1;
    unsigned add_uri_to_alias:1; unsigned valid_location:1;
    unsigned keepalive:1; unsigned lingering_close:1; unsigned discard_body:1;
    unsigned reading_body:1; unsigned internal:1;
    ngx_uint_t state;
    ngx_uint_t header_hash;
    ngx_uint_t lowcase_index;
    u_char lowcase_header[NGX_HTTP_LC_HEADER_LEN];
    u_char *header_name_start; u_char *header_name_end;
    u_char *header_start; u_char *header_end;
};

typedef ngx_int_t (*ngx_http_header_handler_pt)(ngx_http_request_t *r,
    ngx_table_elt_t *h, ngx_uint_t offset);
typedef struct { ngx_str_t name; ngx_uint_t offset; ngx_http_header_handler_pt handler; }
    ngx_http_header_t;
typedef struct { void *servers; ngx_hash_t headers_in_hash; } ngx_http_core_main_conf_t;
typedef struct { size_t connection_pool_size; ngx_uint_t max_headers;
                 ngx_flag_t underscores_in_headers; ngx_flag_t ignore_invalid_headers; }
    ngx_http_core_srv_conf_t;

extern ngx_module_t ngx_http_core_module;

ngx_int_t ngx_http_alloc_large_header_buffer(ngx_http_request_t *r, ngx_uint_t request_line);
ssize_t ngx_http_read_request_header(ngx_http_request_t *r);
void *ngx_list_push(ngx_list_t *list);
void *ngx_pnalloc(ngx_pool_t *pool, size_t size);
u_char *ngx_strlow(u_char *dst, u_char *src, size_t n);
void *ngx_hash_find(ngx_hash_t *hash, ngx_uint_t key, u_char *name, size_t len);
ngx_int_t ngx_http_process_request_header(ngx_http_request_t *r);
void ngx_http_process_request(ngx_http_request_t *r);
void ngx_http_run_posted_requests(ngx_connection_t *c);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, ngx_err_t err, const char *fmt, ...);

#define ngx_log_error(level, log, ...)                                        \
    if ((log)->log_level >= level) ngx_log_error_core(level, log, __VA_ARGS__)
#define ngx_log_debug0(level, log, err, fmt)
#define ngx_log_debug2(level, log, err, fmt, arg1, arg2)
#define ngx_http_get_module_main_conf(r, module)  (r)->main_conf[module.ctx_index]
#define ngx_http_get_module_srv_conf(r, module)   (r)->srv_conf[module.ctx_index]
#define ngx_memcpy(dst, src, n)   (void) memcpy(dst, src, n)
#define ngx_hash(key, c)        ((ngx_uint_t) key * 31 + c)
#define ngx_strncmp(s1, s2, n)  strncmp((const char *) s1, (const char *) s2, n)
