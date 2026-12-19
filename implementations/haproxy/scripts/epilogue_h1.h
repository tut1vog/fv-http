
/* Function pointers, so that clightgen keeps the static functions. */
int (*const keep_h1_headers_to_hdr_list)(char *, const char *, struct http_hdr *, unsigned int, struct h1m *, union h1_sl *) = h1_headers_to_hdr_list;
