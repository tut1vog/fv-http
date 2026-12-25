#!/bin/sh
# Cut ngx_http_create_request, ngx_http_alloc_request and (IV-VI-D3) their
# caller on a kept connection, ngx_http_set_keepalive, VERBATIM from the
# pinned nginx release, with the structs they read and write, into
# c/ngx_http_create_request_extract.c:
#   - the three functions: src/http/ngx_http_request.c, no line changed, and
#     ngx_list_init (src/core/ngx_list.h), which alloc_request calls inline;
#   - (IV-VI-D4) from src/http/ngx_http_request_body.c, no line changed:
#     ngx_http_copy_pipelined_header, ngx_http_discard_request_body,
#     ngx_http_discard_request_body_filter and ngx_http_test_expect; and
#     ngx_create_temp_buf (src/core/ngx_buf.c), with ngx_http_request_body_t
#     and struct ngx_http_chunked_s;
#   - the macros they use (ngx_set_connection_log, ngx_timeofday,
#     ngx_http_get_module_*_conf and the constants): the #define's own text;
#   - for ngx_http_set_keepalive also ngx_alloc_chain_link
#     (src/core/ngx_buf.c), the macros ngx_free_chain, ngx_post_event and
#     ngx_queue_insert_tail, and ngx_event_t, ngx_pool_t and what is inside;
#     ngx_log_debug0..2 are empty, as without --with-debug, and the event
#     struct is that of kqueue (macOS, the ABI of the unit);
#   - ngx_http_request_t, ngx_http_connection_t, ngx_connection_t, ngx_log_t,
#     the core module's three configurations and the structs inside them: cut
#     whole from the headers, with every field and every bitfield.  The one
#     change: `typedef struct {` ... `} X;` gets the tag X_s, so that clightgen
#     gives the struct a stable name.
# The shim holds only scalar typedefs, incomplete types behind pointers and the
# declarations of what the two functions call or name.
# Configuration macros: those of clight/ngx_http_handler-proof/extract.sh, a
# default ./configure without PCRE, SSL, HTTP/2, HTTP/3 and the stub status
# module (NGX_HTTP_CACHE, NGX_HTTP_GZIP, NGX_HTTP_HEADERS,
# NGX_HTTP_X_FORWARDED_FOR on).
set -eu
cd "$(dirname "$0")/.."
VER=${NGX_VERSION:-1.31.10}
SRC=vendor/nginx-$VER/src
CORE=$SRC/core
RC=$SRC/http/ngx_http_request.c
RB=$SRC/http/ngx_http_request_body.c
RH=$SRC/http/ngx_http_request.h
CH=$SRC/http/ngx_http_core_module.h
CF=$SRC/http/ngx_http_config.h

# The files this script reads, as released in 1.31.10.
if [ "$VER" = 1.31.10 ]; then
(cd "vendor/nginx-$VER" && sha256sum -c --quiet) <<SUMS
e0f2a3977fa558f0c9a7dc19ff934284f1355291e8be38476c2732f1c1a9368c  src/core/ngx_array.h
5c6c87caf8a7155ab39d08fba21f1a47578e570d7951c78dec9bfba0bb7438e5  src/core/ngx_buf.c
c6e2f27aef9ab5d23cd8f82d9e8f22e2dd024e6e652756946a4292a99d55e34f  src/core/ngx_buf.h
234ac0765d0ba480315efc4dfca8ac85e746ab3215ffbb14428828053b78b013  src/core/ngx_connection.h
af1b8056994c32d495df189e7d4cd3eb4052389082bbf3b27cb46f0c7d5030a1  src/core/ngx_core.h
967283b7eeaba5bc29303c675ad5a7cffb44a07a414a1df596c68c10efcf6f10  src/core/ngx_hash.h
c17c7efb7118986c6aad10384737c5b5e6f03603019fded56fdf6adc915870b8  src/core/ngx_list.h
593d4865185998115df7920c9684b6c5019ea08feb054068639aad162ec1e830  src/core/ngx_log.h
3beccf1990ece6e71a363fbcdf29d6d14c8eadf43af3a5c933502c7bb28864f1  src/core/ngx_module.h
9aad30ffa8526de5e2fb9ba735289082607c74e5db822889cbf899eae294f4fe  src/core/ngx_palloc.h
6982256c6994ac34da85e81266701a9dd278daace4b15b3b120aacd927e4b9cc  src/core/ngx_queue.h
3cec32142c6b602123fe5a9f5f44bd8537dd2d13a159c3115619934f786633f7  src/core/ngx_rbtree.h
ed0e4e28e037e146ab4c69bad94ec2901796e6bfbf95cb6434430f27082ec84f  src/core/ngx_string.h
e3ec12acf4641e1eba8ae81e76017a84405493c87b4cc2d80c4321fd6bb8886a  src/core/ngx_times.h
a71c197ade793d9cfcd0f888f87f1831f81d5448f85cfc88547eedfbee852886  src/event/ngx_event.h
9218b4d6fbb230a134b088ca8fee1efce16e21fdd94e89cb4e9ba5064422f456  src/event/ngx_event_posted.h
3df71e1afbca78e0b8fecef788d7f5532b01a598b5ba13f9608a47c80814c265  src/http/ngx_http.h
a6da7e8e93d7b59ed58861b146e61d71999c3eacfd725ea701ba20a0f12dc150  src/http/ngx_http_config.h
1230e5083ce3d6efe7ef2f6d620593457c5e1e864be311558c408d9fad83fa9f  src/http/ngx_http_core_module.h
331ad5839a98451e31fdec6c67c727416480b1b188665899aa08f1b949e02455  src/http/ngx_http_request.c
3f0338fb0bfe8253da74ae63fb01023b23505e457b52c0a357c942988708e941  src/http/ngx_http_request.h
54733c31405f8dc0bcd46f11914b7b76897a5a107f59776a7840a289fe27eaaa  src/http/ngx_http_request_body.c
14e983489045ac3de47aa4eeed491737b8f4632f95e185c9efbc68d7d6cb1d59  src/http/ngx_http_variables.h
0b22fb6e27b243eca50cdc8d4845a8f0f431d615e2fdb37af45334a1e89e42ba  src/os/unix/ngx_errno.h
240097e95d918622678a2f89ea6b0b42be06d89fea3dcc7bbcf4c173d51b25fa  src/os/unix/ngx_socket.h
SUMS
fi

# fn FILE NAME: from the return-type line preceding "^NAME(" up to the closing "^}"
fn() { awk -v f="^$2\\\\(" '
  { prev = cur; cur = $0 }
  $0 ~ f { print prev; on = 1 }
  on { print }
  on && /^}/ { exit }' "$1"; }
# st FILE TAG: struct TAG { ... };
st() { awk -v t="struct $2 {" '$0 == t { on = 1; n = 1 } on { print } on && /^};/ { exit } END { if (!n) exit 1 }' "$1"; echo; }
# td FILE NAME: typedef struct { ... } NAME;  with the tag NAME_s added
td() { awk -v e="} $2;" -v h="typedef struct $2_s {" '
  /^typedef struct \{$/ { b = h; on = 1; next }
  on { b = b "\n" $0 }
  on && $0 == e { print b; n = 1; exit }
  /^}/ { on = 0 }
  END { if (!n) exit 1 }' "$1"; echo; }
# en FILE NAME: typedef enum { ... } NAME;
en() { awk -v e="} $2;" '
  /^typedef enum \{$/ { b = $0; on = 1; next }
  on { b = b "\n" $0 }
  on && $0 == e { print b; n = 1; exit }
  /^}/ { on = 0 }
  END { if (!n) exit 1 }' "$1"; echo; }
# df FILE MACRO: the #define line, verbatim
df() { grep -E "^#define $2 " "$1"; }

# mc FILE MACRO: the whole #define of a function-like macro, with its
# continuation lines, verbatim
mc() { awk -v m="#define $2(" 'index($0, m) == 1 { on = 1; n = 1 } on { print } on && !/\\$/ { exit } END { if (!n) exit 1 }' "$1"; }

OUT=c/ngx_http_create_request_extract.c
{
cat <<HDR
/* AUTO-GENERATED by extract.sh -- do not edit.
 * ngx_http_create_request, ngx_http_alloc_request, ngx_http_set_keepalive,
 * ngx_list_init and the
 * structs below are cut from nginx-$VER. */
#define NGX_HTTP_CACHE            1
#define NGX_HTTP_GZIP             1
#define NGX_HTTP_HEADERS          1
#define NGX_HTTP_X_FORWARDED_FOR  1
#define NGX_HAVE_KQUEUE           1
#define NGX_COMPAT_BEGIN(slots)
#define NGX_COMPAT_END
#define NULL  ((void *) 0)

/* LP64 scalars (src/core/ngx_config.h, src/os/unix) */
typedef unsigned long   size_t;
typedef long            ssize_t;
typedef long            off_t;
typedef long            time_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef unsigned int    uint32_t;
typedef unsigned short  in_port_t;
typedef unsigned int    socklen_t;
typedef intptr_t        ngx_int_t;
typedef intptr_t        ngx_flag_t;
typedef uintptr_t       ngx_uint_t;
typedef ngx_uint_t      ngx_msec_t;
typedef int             ngx_socket_t;
typedef unsigned long   ngx_atomic_uint_t;

/* incomplete types, used only behind pointers */
typedef struct ngx_pool_s             ngx_pool_t;
typedef struct ngx_buf_s              ngx_buf_t;
typedef struct ngx_file_s             ngx_file_t;
typedef struct ngx_chain_s            ngx_chain_t;
typedef struct ngx_event_s            ngx_event_t;
typedef struct ngx_pool_large_s       ngx_pool_large_t;
typedef struct ngx_pool_cleanup_s     ngx_pool_cleanup_t;
typedef struct ngx_open_file_s        ngx_open_file_t;
typedef struct ngx_listening_s        ngx_listening_t;
typedef struct ngx_proxy_protocol_s   ngx_proxy_protocol_t;
typedef struct ngx_udp_connection_s   ngx_udp_connection_t;
typedef struct ngx_table_elt_s        ngx_table_elt_t;
typedef struct ngx_hash_elt_s         ngx_hash_elt_t;
typedef struct ngx_hash_keys_arrays_s ngx_hash_keys_arrays_t;
typedef struct ngx_cycle_s            ngx_cycle_t;
typedef struct ngx_command_s          ngx_command_t;
typedef struct ngx_http_cache_s              ngx_http_cache_t;
typedef struct ngx_http_upstream_s           ngx_http_upstream_t;
typedef struct ngx_http_chunked_s            ngx_http_chunked_t;
typedef struct ngx_temp_file_s               ngx_temp_file_t;
typedef struct ngx_http_postponed_request_s  ngx_http_postponed_request_t;
typedef struct ngx_http_post_subrequest_s    ngx_http_post_subrequest_t;
typedef struct ngx_http_posted_request_s     ngx_http_posted_request_t;
typedef struct ngx_http_v2_stream_s          ngx_http_v2_stream_t;
typedef struct ngx_http_v3_parse_s           ngx_http_v3_parse_t;
typedef struct ngx_http_cleanup_s            ngx_http_cleanup_t;
typedef struct ngx_path_s             ngx_path_t;
typedef struct ngx_open_file_cache_s  ngx_open_file_cache_t;
typedef struct ngx_resolver_s         ngx_resolver_t;
typedef struct ngx_http_complex_value_s       ngx_http_complex_value_t;
typedef struct ngx_http_location_tree_node_s  ngx_http_location_tree_node_t;
typedef struct ngx_http_addr_conf_s           ngx_http_addr_conf_t;
typedef struct ngx_http_core_loc_conf_s       ngx_http_core_loc_conf_t;
typedef struct ngx_http_log_ctx_s             ngx_http_log_ctx_t;
typedef void *                                ngx_buf_tag_t;
struct sockaddr;

typedef struct ngx_log_s           ngx_log_t;
typedef struct ngx_connection_s    ngx_connection_t;
typedef struct ngx_module_s        ngx_module_t;
typedef struct ngx_list_part_s     ngx_list_part_t;
typedef struct ngx_queue_s         ngx_queue_t;
typedef struct ngx_http_request_s  ngx_http_request_t;

typedef void (*ngx_event_handler_pt)(ngx_event_t *ev);
typedef u_char *(*ngx_log_handler_pt)(ngx_log_t *log, u_char *buf, size_t len);
typedef void (*ngx_log_writer_pt)(ngx_log_t *log, ngx_uint_t level,
    u_char *buf, size_t len);
typedef ssize_t (*ngx_recv_pt)(ngx_connection_t *c, u_char *buf, size_t size);
typedef ssize_t (*ngx_recv_chain_pt)(ngx_connection_t *c, ngx_chain_t *in,
    off_t limit);
typedef ssize_t (*ngx_send_pt)(ngx_connection_t *c, u_char *buf, size_t size);
typedef ngx_chain_t *(*ngx_send_chain_pt)(ngx_connection_t *c, ngx_chain_t *in,
    off_t limit);
typedef ngx_int_t (*ngx_http_handler_pt)(ngx_http_request_t *r);
typedef void (*ngx_http_event_handler_pt)(ngx_http_request_t *r);
typedef u_char *(*ngx_http_log_handler_pt)(ngx_http_request_t *r,
    ngx_http_request_t *sr, u_char *buf, size_t len);

HDR
grep -E '^#define  NGX_(OK|ERROR|AGAIN|DONE) ' "$CORE/ngx_core.h"
df "$CORE/ngx_log.h" NGX_LOG_DEBUG_CONNECTION
df "$CORE/ngx_log.h" NGX_LOG_ALERT
df "$CORE/ngx_log.h" NGX_LOG_ERR
grep -A1 -F '#define ngx_log_error(level, log, ...) ' "$CORE/ngx_log.h"
grep -E '^#define (LF|CR|CRLF) ' "$CORE/ngx_core.h"
mc "$CORE/ngx_core.h" ngx_max
mc "$CORE/ngx_string.h" ngx_memcpy
mc "$CORE/ngx_buf.h" ngx_calloc_buf
df "$RH" NGX_HTTP_VERSION_11
df "$RH" NGX_HTTP_SPECIAL_RESPONSE
df "$RH" NGX_HTTP_BAD_REQUEST
df "$RH" NGX_HTTP_INTERNAL_SERVER_ERROR
df "$CF" NGX_HTTP_MODULE
df "$RH" NGX_HTTP_MAX_URI_CHANGES
df "$RH" NGX_HTTP_MAX_SUBREQUESTS
df "$RH" NGX_HTTP_VERSION_10
df "$RH" NGX_HTTP_UNKNOWN
df "$RH" NGX_HTTP_LC_HEADER_LEN
mc "$CF" ngx_http_get_module_main_conf
mc "$CF" ngx_http_get_module_srv_conf
mc "$CF" ngx_http_get_module_loc_conf
mc "$CORE/ngx_connection.h" ngx_set_connection_log
mc "$CORE/ngx_times.h" ngx_timeofday
mc "$CORE/ngx_queue.h" ngx_queue_insert_tail
mc "$CORE/ngx_buf.h" ngx_free_chain
mc "$SRC/event/ngx_event_posted.h" ngx_post_event
df "$SRC/event/ngx_event.h" NGX_USE_LEVEL_EVENT
grep -E '^#define NGX_WRITE_EVENT    EVFILT_WRITE' "$SRC/event/ngx_event.h"
grep -E '^#define (ngx_del_event|ngx_add_timer|ngx_del_timer) ' "$SRC/event/ngx_event.h"
df "$SRC/os/unix/ngx_errno.h" ngx_socket_errno
grep -A1 -E '^#define ngx_tcp_nopush_n   "setsockopt\(TCP_NOPUSH' "$SRC/os/unix/ngx_socket.h"
cat <<LOGS
/* src/core/ngx_log.h without NGX_DEBUG */
#define ngx_log_debug0(level, log, err, fmt)
#define ngx_log_debug1(level, log, err, fmt, arg1)
#define ngx_log_debug2(level, log, err, fmt, arg1, arg2)
/* <sys/event.h>, <errno.h> on macOS */
#define EVFILT_WRITE  (-2)
int *__error(void);
#define errno  (*__error())
LOGS
echo
td "$CORE/ngx_string.h" ngx_str_t
td "$CORE/ngx_string.h" ngx_variable_value_t
grep -E '^typedef ngx_variable_value_t  ngx_http_variable_value_t;' "$SRC/http/ngx_http_variables.h"; echo
td "$CORE/ngx_array.h" ngx_array_t
st "$CORE/ngx_list.h" ngx_list_part_s
td "$CORE/ngx_list.h" ngx_list_t
st "$CORE/ngx_queue.h" ngx_queue_s
td "$CORE/ngx_hash.h" ngx_hash_t
st "$CORE/ngx_hash.h" ngx_table_elt_s
st "$CORE/ngx_buf.h" ngx_buf_s
st "$CORE/ngx_buf.h" ngx_chain_s
td "$CORE/ngx_buf.h" ngx_bufs_t
grep -E '^typedef void \(\*ngx_http_client_body_handler_pt\)' "$RH"; echo
td "$RH" ngx_http_request_body_t
st "$SRC/http/ngx_http.h" ngx_http_chunked_s
td "$CORE/ngx_times.h" ngx_time_t
st "$CORE/ngx_log.h" ngx_log_s
td "$CORE/ngx_palloc.h" ngx_pool_data_t
st "$CORE/ngx_palloc.h" ngx_pool_s
grep -E '^typedef (ngx_uint_t  ngx_rbtree_key_t|struct ngx_rbtree_node_s  ngx_rbtree_node_t);' "$CORE/ngx_rbtree.h"; echo
st "$CORE/ngx_rbtree.h" ngx_rbtree_node_s
st "$SRC/event/ngx_event.h" ngx_event_s
td "$SRC/event/ngx_event.h" ngx_event_actions_t
en "$CORE/ngx_connection.h" ngx_connection_tcp_nopush_e
st "$CORE/ngx_connection.h" ngx_connection_s
st "$CORE/ngx_module.h" ngx_module_s
td "$CF" ngx_http_conf_ctx_t
en "$RH" ngx_http_state_e
td "$RH" ngx_http_headers_in_t
td "$RH" ngx_http_headers_out_t
td "$RH" ngx_http_connection_t
st "$RH" ngx_http_request_s
st "$SRC/http/ngx_http.h" ngx_http_log_ctx_s
en "$CH" ngx_http_phases
echo 'typedef struct ngx_http_phase_handler_s  ngx_http_phase_handler_t;'; echo
td "$CH" ngx_http_phase_engine_t
td "$CH" ngx_http_phase_t
td "$CH" ngx_http_core_main_conf_t
td "$CH" ngx_http_core_srv_conf_t
st "$CH" ngx_http_core_loc_conf_s
cat <<DECL
extern ngx_module_t          ngx_http_core_module;
extern ngx_uint_t            ngx_http_max_module;
extern volatile ngx_time_t  *ngx_cached_time;

ngx_pool_t *ngx_create_pool(size_t size, ngx_log_t *log);
void ngx_destroy_pool(ngx_pool_t *pool);
void *ngx_palloc(ngx_pool_t *pool, size_t size);
void *ngx_pcalloc(ngx_pool_t *pool, size_t size);
void ngx_http_block_reading(ngx_http_request_t *r);
u_char *ngx_http_log_error_handler(ngx_http_request_t *r,
    ngx_http_request_t *sr, u_char *buf, size_t len);

extern ngx_queue_t           ngx_posted_events;
extern ngx_event_actions_t   ngx_event_actions;
extern ngx_uint_t            ngx_event_flags;
extern ngx_uint_t            ngx_tcp_nodelay_and_tcp_nopush;

ngx_int_t ngx_pfree(ngx_pool_t *pool, void *p);
ngx_int_t ngx_handle_read_event(ngx_event_t *rev, ngx_uint_t flags);
void ngx_event_add_timer(ngx_event_t *ev, ngx_msec_t timer);
void ngx_event_del_timer(ngx_event_t *ev);
void ngx_reusable_connection(ngx_connection_t *c, ngx_uint_t reusable);
ngx_int_t ngx_connection_error(ngx_connection_t *c, int err, char *text);
int ngx_tcp_push(ngx_socket_t s);
ngx_int_t ngx_tcp_nodelay(ngx_connection_t *c);
void ngx_http_empty_handler(ngx_event_t *wev);
void ngx_http_close_connection(ngx_connection_t *c);
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_free_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_process_request_line(ngx_event_t *rev);
void ngx_http_keepalive_handler(ngx_event_t *ev);

ngx_http_request_t *ngx_http_create_request(ngx_connection_t *c);
static ngx_http_request_t *ngx_http_alloc_request(ngx_connection_t *c);

void *memcpy(void *dst, const void *src, size_t n);
void ngx_log_error_core(ngx_uint_t level, ngx_log_t *log, int err,
    const char *fmt, ...);
ngx_int_t ngx_strncasecmp(u_char *s1, u_char *s2, size_t n);
ngx_int_t ngx_http_parse_chunked(ngx_http_request_t *r, ngx_buf_t *b,
    ngx_http_chunked_t *ctx, ngx_uint_t keep_trailers);
void ngx_http_discarded_request_body_handler(ngx_http_request_t *r);
ngx_int_t ngx_http_read_discarded_request_body(ngx_http_request_t *r);
ngx_buf_t *ngx_create_temp_buf(ngx_pool_t *pool, size_t size);
ngx_chain_t *ngx_alloc_chain_link(ngx_pool_t *pool);
static ngx_int_t ngx_http_discard_request_body_filter(ngx_http_request_t *r,
    ngx_buf_t *b);
static ngx_int_t ngx_http_test_expect(ngx_http_request_t *r);

#define ngx_inline      inline
DECL
echo
fn "$CORE/ngx_list.h" ngx_list_init; echo
fn "$RC" ngx_http_create_request; echo
fn "$RC" ngx_http_alloc_request; echo
fn "$CORE/ngx_buf.c" ngx_alloc_chain_link; echo
fn "$RC" ngx_http_set_keepalive; echo
fn "$CORE/ngx_buf.c" ngx_create_temp_buf; echo
fn "$RB" ngx_http_copy_pipelined_header; echo
fn "$RB" ngx_http_discard_request_body; echo
fn "$RB" ngx_http_discard_request_body_filter; echo
fn "$RB" ngx_http_test_expect; echo
echo '/* a use of the static functions: clightgen drops an unused one */'
echo 'void (*ngx_http_set_keepalive_use)(ngx_http_request_t *r) = ngx_http_set_keepalive;'
echo 'ngx_int_t (*ngx_http_copy_pipelined_header_use)(ngx_http_request_t *r, ngx_buf_t *buf) = ngx_http_copy_pipelined_header;'
} > "$OUT"
# the declarations written by hand above, against the sources
grep -qE '^extern volatile ngx_time_t  \*ngx_cached_time;' "$CORE/ngx_times.h"
grep -qE '^static u_char \*ngx_http_log_error_handler\(ngx_http_request_t \*r,' "$RC"
grep -A1 '^typedef enum {' "$RH" | grep -q 'NGX_HTTP_INITING_REQUEST_STATE'
echo "wrote $OUT"
