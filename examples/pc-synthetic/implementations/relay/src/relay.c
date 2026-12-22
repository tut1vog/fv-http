/* PC125: a synthetic relay, the "source" of the synthetic component of
 * docs/pc-method.md.  Not an HTTP implementation; never built or run by
 * this repository.  theories/PCSynth.v models it as SStep. */
#include <stddef.h>
#include <string.h>

#define RELAY_CAP 4096

struct relay {
    unsigned char buf[RELAY_CAP]; /* s_buf: received, not yet moved */
    size_t buf_len;
    unsigned char out[RELAY_CAP]; /* s_out: moved, not yet flushed */
    size_t out_len;
    size_t seen;                  /* length of s_seen */
};

void relay_init(struct relay *r)
{
    r->buf_len = 0;
    r->out_len = 0;
    r->seen = 0;
}

/* SSRecv: append a chunk to the input buffer. */
int relay_recv(struct relay *r, const unsigned char *p, size_t n)
{
    if (n > RELAY_CAP - r->buf_len || n > RELAY_CAP - r->out_len - r->buf_len)
        return -1;
    memcpy(r->buf + r->buf_len, p, n);
    r->buf_len += n;
    r->seen += n;
    return 0;
}

/* SSMove: move the first byte of the input buffer to the output area. */
void relay_move(struct relay *r)
{
    if (r->buf_len == 0)
        return;
    r->out[r->out_len++] = r->buf[0];
    memmove(r->buf, r->buf + 1, --r->buf_len);
}

/* SSFlush: send the output area once the input buffer is empty. */
size_t relay_flush(struct relay *r, unsigned char *dst)
{
    size_t n = r->out_len;
    if (r->buf_len != 0)
        return 0;
    memcpy(dst, r->out, n);
    r->out_len = 0;
    return n;
}
