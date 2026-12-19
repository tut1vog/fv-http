/* The state the differential test of the header handlers compares
 * (scripts/header_handlers_difftest.sh): the request fields the handlers
 * read and write, with the list pointers as element indices. */
#define IO_NF 31        /* ngx_table_elt_t * fields host .. cookie */
#define IO_NE 8         /* elements */
#define IO_LOG 512

struct io_elt {
    unsigned long hash;
    char key[24];   unsigned long klen;
    char value[80]; unsigned long vlen;   /* value[vlen] = 0 */
    int next;                             /* element index, -1: NULL */
};

struct io_state {
    int field[IO_NF];                     /* head element, -1: NULL */
    struct io_elt el[IO_NE];
    unsigned connection_type, msie, msie6, opera, gecko, chrome, safari, konqueror;
    unsigned long http_version;
    unsigned long log_level;
    long finalized;                       /* rc of ngx_http_finalize_request, -1: none */
    char log[IO_LOG];                     /* the messages logged */
};

/* fn: 0 header_line, 1 unique_header_line, 2 connection, 3 proxy_connection,
 * 4 user_agent; h: element index; f: field index.  Returns the handler's rc. */
long orig_wrap_run(int fn, struct io_state *s, int h, int f);
long new_wrap_run(int fn, struct io_state *s, int h, int f);
