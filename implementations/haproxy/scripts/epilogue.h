/* Epilogue (not upstream): the definitions above are static inline and never
 * called in this file, so clightgen would drop them.  Taking their addresses
 * here keeps them in the Clight program; it does not change their code. */
int (*const hap_keep_parse_chunk_size)(struct buffer *, int, int, uint64_t *) = h1_parse_chunk_size;
int (*const hap_keep_skip_chunk_crlf)(const struct buffer *, int, int) = h1_skip_chunk_crlf;
ssize_t (*const hap_keep_parse_chunk_ext)(const char *, ssize_t) = h1_parse_chunk_ext;
