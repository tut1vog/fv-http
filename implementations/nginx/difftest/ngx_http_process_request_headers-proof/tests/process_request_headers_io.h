/* Interface between the driver (tests/process_request_headers_diff.c) and
 * the two harnesses (tests/process_request_headers_wrap.c, compiled once
 * with the original and once with the verified copy).  Plain C types only:
 * the two units have different ngx_http_request_t. */
#include <stddef.h>

/* One run: the bytes the client sends after the request line, in chunks
 * (one chunk per read event), and how the callees behave. */
struct scen {
    const unsigned char *in;     /* header bytes */
    size_t len;
    const size_t *cuts;          /* chunk ends, increasing, last = len */
    int ncuts;
    size_t client_size;          /* client_header_buffer_size (>= 16) */
    size_t large_size;           /* large_client_header_buffers size */
    int large_num;               /*                             number */
    int alloc_fail_at;           /* the k-th allocation of a large buffer fails (0: none) */
    int push_fail_at;            /* the k-th ngx_list_push returns NULL */
    int pnalloc_fail_at;         /* the k-th ngx_pnalloc returns NULL */
    int handler_fail_at;         /* the k-th header handler finalizes and fails */
    int prh_fail;                /* ngx_http_process_request_header fails */
    int timeout_at;              /* the k-th read event (1-based) has timed out */
    int eof;                     /* the client closes after the last chunk */
    int host_switch;             /* the Host handler switches to the 2nd server */
    long max_headers, ignore_invalid, underscores;
};

/* The trace of a run: text. */
void tr(const char *fmt, ...);
void tr_bytes(const unsigned char *p, size_t n);

/* One arena for every buffer, element and request of a run, reset before
 * each run: the original and the copy see the same addresses.  Free bytes
 * are poisoned under ASan. */
void *arena_alloc(size_t n);
long arena_off(const void *p);   /* offset in the arena, or a marker */
void arena_poison(void *p, size_t n);

/* Finding 1: ngx_http_alloc_large_header_buffer(r, 0) entered with
 * r->state != 0 and a non-NULL header_name_end, header_start or header_end
 * that is not in [header_name_start, pos] of the current buffer. */
extern long f1_before, f1_other_buf, f1_after, f1_calls;
void f1_note(int kind);

void orig_wrap_run(const struct scen *s);
void new_wrap_run(const struct scen *s);
