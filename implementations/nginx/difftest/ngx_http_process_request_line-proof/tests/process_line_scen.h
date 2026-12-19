/* Shared by the driver (tests/process_line_diff.c), the two sides
 * (tests/process_line_side.c compiled over the real nginx headers and over
 * the shim of c/ngx_http_process_request_line.c) and the real
 * ngx_http_validate_host (tests/process_line_host.c).  Plain C types only:
 * the shim defines size_t and NULL itself, so no libc header is included. */

/* reads: what ngx_http_read_request_header does when the buffer holds no
 * unread byte (with unread bytes it returns their count, as nginx does) */
enum { RD_AGAIN = 1, RD_ERROR, RD_DATA };
/* ngx_http_alloc_large_header_buffer when r->state != 0 (with state 0 it
 * rewinds the buffer and returns NGX_OK, as nginx does) */
enum { AL_MOVE = 1, AL_DECLINED, AL_ERROR };

#define SC_MAXRD   1024
#define SC_MAXAL   6
#define SC_MAXRET  4

struct sc_read { int kind; long off, len; };          /* RD_DATA: bytes[off, off+len) */
struct sc_alloc { int kind; unsigned long size; };    /* AL_MOVE: new buffer size */
struct sc_host { long rc, newlen, port; int lower; };  /* scripted validate_host */

struct scen {
    const unsigned char  *bytes;
    unsigned long         nbytes;
    int                   nreads;
    struct sc_read        reads[SC_MAXRD];
    int                   prefill;          /* reads[0] is in the buffer before the first call */
    unsigned long         bufsize;          /* client_header_buffer_size */
    int                   nalloc;
    struct sc_alloc       allocs[SC_MAXAL];
    int                   timedout_at;      /* invocation that sees rev->timedout = 1, or -1 */
    int                   nuri;             /* process_request_uri returns (then NGX_OK) */
    long                  uri[SC_MAXRET];
    int                   host_real;        /* 1: the real 1.31.10 validate_host */
    int                   nhost;
    struct sc_host        host[SC_MAXRET];  /* scripted (then OK, host unchanged, port 0) */
    int                   pnalloc_fail;     /* real validate_host: ngx_pnalloc returns NULL */
    int                   nvs;              /* set_virtual_server returns (then NGX_OK) */
    long                  vs[SC_MAXRET];
    long                  list_rc;          /* ngx_list_init: 0 = OK, else its palloc fails */
    unsigned long         log_level;
};

/* driver services */
void *h_alloc(unsigned long size);              /* tracked block of exactly size bytes */
void  h_zero(void *p, unsigned long n);
void  h_copy(void *d, const void *s, unsigned long n);
void *h_pool_alloc(void *pool, unsigned long size);   /* ngx_pnalloc of the real validate_host */

/* trace */
void t_begin(const char *event);
void t_num(const char *k, long v);
void t_ptr(const char *k, const void *p);
void t_str(const char *k, unsigned long len, const void *data);
void t_cstr(const char *k, const char *s);
void t_text(const char *k, const char *v);

long real_validate_host(void *host, unsigned short *port, void *pool, unsigned long alloc);

void orig_run(const struct scen *s);
void new_run(const struct scen *s);
