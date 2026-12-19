/* Appended (by scripts/parse_chunked_difftest.sh) to each of the two versions
 * of ngx_http_parse_chunked, after their shims.  FN names the function, WRAP
 * the wrapper.  The buffer position is passed as an offset; the result packs
 * the new b->pos and the return value. */
long WRAP(unsigned char *buf, unsigned long pos, unsigned long n,
          unsigned long *state, long *size, long *length, unsigned long kt)
{
    ngx_buf_t           b;
    ngx_http_chunked_t  ctx;
    long                rc;

    b.pos = buf + pos;
    b.last = buf + n;
    ctx.state = *state;
    ctx.size = *size;
    ctx.length = *length;
    rc = FN((ngx_http_request_t *) 0, &b, &ctx, kt);
    *state = ctx.state;
    *size = ctx.size;
    *length = ctx.length;
    return (long) (b.pos - buf) * 16 + (rc + 8);     /* rc is 0, -1, -2 or -4 */
}
