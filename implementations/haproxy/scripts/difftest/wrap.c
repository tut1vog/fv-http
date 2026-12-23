/* Included after one copy of the code: exposes its functions under a suffix. */
#define CAT2(a, b) a##b
#define CAT(a, b) CAT2(a, b)
int CAT(size_, V)(struct buffer *b, int start, int stop, uint64_t *res)
{ return h1_parse_chunk_size(b, start, stop, res); }
ssize_t CAT(ext_, V)(const char *end, ssize_t ridx)
{ return h1_parse_chunk_ext(end, ridx); }
int CAT(crlf_, V)(const struct buffer *b, int start, int stop)
{ return h1_skip_chunk_crlf(b, start, stop); }
size_t CAT(chunk_, V)(struct h1m *h1m, struct htx **dst, struct buffer *b, size_t ofs, size_t *max)
{ return h1_parse_chunk(h1m, dst, b, ofs, max, NULL); }
