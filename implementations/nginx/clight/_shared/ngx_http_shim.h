/* The final shared shim of the nginx 1.31.10 structs on the HTTP/1.1 request
 * path (UL, final layout): for each struct, the union of the fields that the
 * eight units on the linked call edges (CL03..CL08) use, in nginx's order.
 * The units are ngx_http_process_request_line, ngx_http_parse_request_line,
 * ngx_http_process_request_headers, ngx_http_parse_header_line,
 * ngx_http_read_request_header, ngx_http_alloc_large_header_buffer,
 * ngx_http_request_body_chunked_filter and ngx_http_parse_chunked.
 * tools/layout-audit.py checks the order against the nginx source.
 * LP64.  Bitfields are plain `unsigned` and `http_minor:16`/`http_major:16`
 * are `unsigned short` (VST has no bitfields), as in every unit's shim.
 * Every field declaration is copied from a unit's shim; no two units declare
 * one field with different types (UL01).  Structs that only one unit uses
 * (ngx_http_connection_t, ngx_http_request_body_t, the core module's
 * configurations, ngx_http_header_t) are here too, so that a unit that
 * includes this header declares no struct of its own. */

#ifndef NGX_HTTP_SHIM_H
#define NGX_HTTP_SHIM_H

typedef unsigned long   size_t;
typedef long            ssize_t;
typedef long            off_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned short  in_port_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef intptr_t        ngx_flag_t;
typedef int             ngx_err_t;
typedef ngx_uint_t      ngx_rbtree_key_t;
typedef ngx_rbtree_key_t ngx_msec_t;
typedef void           *ngx_buf_tag_t;

typedef struct ngx_pool_s             ngx_pool_t;
typedef struct ngx_file_s             ngx_file_t;
typedef struct ngx_log_s              ngx_log_t;
typedef struct ngx_buf_s              ngx_buf_t;
typedef struct ngx_chain_s            ngx_chain_t;
typedef struct ngx_event_s            ngx_event_t;
typedef struct ngx_connection_s       ngx_connection_t;
typedef struct ngx_module_s           ngx_module_t;
typedef struct ngx_hash_elt_s         ngx_hash_elt_t;
typedef struct ngx_list_part_s        ngx_list_part_t;
typedef struct ngx_table_elt_s        ngx_table_elt_t;
typedef struct ngx_http_upstream_s    ngx_http_upstream_t;
typedef struct ngx_http_request_s     ngx_http_request_t;

typedef ssize_t (*ngx_recv_pt)(ngx_connection_t *c, u_char *buf, size_t size);
typedef void (*ngx_event_handler_pt)(ngx_event_t *ev);
typedef ngx_int_t (*ngx_http_header_handler_pt)(ngx_http_request_t *r,
    ngx_table_elt_t *h, ngx_uint_t offset);

typedef struct ngx_str_s {
    size_t      len;
    u_char     *data;
} ngx_str_t;

struct ngx_log_s {
    ngx_uint_t           log_level;
    char                *action;
};

struct ngx_buf_s {
    u_char          *pos;
    u_char          *last;
    off_t            file_pos;
    off_t            file_last;
    u_char          *start;         /* start of buffer */
    u_char          *end;           /* end of buffer */
    ngx_buf_tag_t    tag;
    ngx_file_t      *file;
    ngx_buf_t       *shadow;
    unsigned         temporary;       /* :1 in nginx */
    unsigned         memory;          /* :1 */
    unsigned         mmap;            /* :1 */
    unsigned         recycled;        /* :1 */
    unsigned         in_file;         /* :1 */
    unsigned         flush;           /* :1 */
    unsigned         sync;            /* :1 */
    unsigned         last_buf;        /* :1 */
    unsigned         last_in_chain;   /* :1 */
    unsigned         last_shadow;     /* :1 */
    unsigned         temp_file;       /* :1 */
    /* STUB */ int   num;
};

struct ngx_chain_s {
    ngx_buf_t    *buf;
    ngx_chain_t  *next;
};

typedef struct ngx_bufs_s {
    ngx_int_t    num;
    size_t       size;
} ngx_bufs_t;

struct ngx_event_s {
    void            *data;
    unsigned         ready;            /* :1 in nginx */
    unsigned         timedout;         /* :1 in nginx */
    unsigned         timer_set;        /* :1 in nginx */
    ngx_event_handler_pt  handler;
};

struct ngx_connection_s {
    void               *data;
    ngx_event_t        *read;
    ngx_recv_pt         recv;
    ngx_log_t          *log;
    ngx_pool_t         *pool;
    unsigned            timedout;      /* :1 in nginx */
    unsigned            error;         /* :1 in nginx */
};

struct ngx_module_s {
    ngx_uint_t        ctx_index;
};

typedef struct ngx_hash_s {
    ngx_hash_elt_t  **buckets;
    ngx_uint_t        size;
} ngx_hash_t;

struct ngx_list_part_s {
    void             *elts;
    ngx_uint_t        nelts;
    ngx_list_part_t  *next;
};

typedef struct ngx_list_s {
    ngx_list_part_t  *last;
    ngx_list_part_t   part;
    size_t            size;
    ngx_uint_t        nalloc;
    ngx_pool_t       *pool;
} ngx_list_t;

struct ngx_table_elt_s {
    ngx_uint_t        hash;
    ngx_str_t         key;
    ngx_str_t         value;
    u_char           *lowcase_key;
    ngx_table_elt_t  *next;
};

typedef struct ngx_http_header_s {
    ngx_str_t                   name;
    ngx_uint_t                  offset;
    ngx_http_header_handler_pt  handler;
} ngx_http_header_t;

typedef struct ngx_http_core_main_conf_s {
    ngx_hash_t        headers_in_hash;
} ngx_http_core_main_conf_t;

typedef struct ngx_http_core_srv_conf_s {
    ngx_bufs_t        large_client_header_buffers;
    ngx_msec_t        client_header_timeout;
    ngx_uint_t        max_headers;
    ngx_flag_t        ignore_invalid_headers;
    ngx_flag_t        underscores_in_headers;
} ngx_http_core_srv_conf_t;

typedef struct ngx_http_core_loc_conf_s {
    off_t         client_max_body_size;    /* client_max_body_size */
} ngx_http_core_loc_conf_t;

typedef struct ngx_http_headers_in_s {
    ngx_list_t        headers;
    ngx_uint_t        count;
    ngx_table_elt_t  *host;
    ngx_table_elt_t  *connection;
    ngx_table_elt_t  *if_modified_since;
    ngx_table_elt_t  *if_unmodified_since;
    ngx_table_elt_t  *if_match;
    ngx_table_elt_t  *if_none_match;
    ngx_table_elt_t  *user_agent;
    ngx_table_elt_t  *referer;
    ngx_table_elt_t  *content_length;
    ngx_table_elt_t  *content_range;
    ngx_table_elt_t  *content_type;
    ngx_table_elt_t  *range;
    ngx_table_elt_t  *if_range;
    ngx_table_elt_t  *transfer_encoding;
    ngx_table_elt_t  *te;
    ngx_table_elt_t  *expect;
    ngx_table_elt_t  *upgrade;
    ngx_table_elt_t  *accept_encoding;
    ngx_table_elt_t  *via;
    ngx_table_elt_t  *authorization;
    ngx_table_elt_t  *proxy_authorization;
    ngx_table_elt_t  *keep_alive;
    ngx_table_elt_t  *x_forwarded_for;
    ngx_table_elt_t  *x_real_ip;
    ngx_table_elt_t  *accept;
    ngx_table_elt_t  *accept_language;
    ngx_table_elt_t  *depth;
    ngx_table_elt_t  *destination;
    ngx_table_elt_t  *overwrite;
    ngx_table_elt_t  *date;
    ngx_table_elt_t  *cookie;
    ngx_str_t         server;
    off_t             content_length_n;
    unsigned          connection_type;   /* :2 in nginx */
    unsigned          chunked;           /* :1 in nginx */
    unsigned          msie;              /* :1 in nginx */
    unsigned          msie6;             /* :1 in nginx */
    unsigned          opera;             /* :1 in nginx */
    unsigned          gecko;             /* :1 in nginx */
    unsigned          chrome;            /* :1 in nginx */
    unsigned          safari;            /* :1 in nginx */
    unsigned          konqueror;         /* :1 in nginx */
} ngx_http_headers_in_t;

typedef struct ngx_http_chunked_s {
    ngx_uint_t           state;
    off_t                size;
    off_t                length;
} ngx_http_chunked_t;

typedef struct ngx_http_request_body_s {
    off_t                             rest;
    off_t                             received;
    ngx_chain_t                      *free;
    ngx_chain_t                      *busy;
    ngx_http_chunked_t               *chunked;
} ngx_http_request_body_t;

typedef struct ngx_http_connection_s {
    ngx_chain_t                      *busy;
    ngx_int_t                         nbusy;
    ngx_chain_t                      *free;
} ngx_http_connection_t;

struct ngx_http_request_s {
    ngx_connection_t                 *connection;
    void                            **main_conf;
    void                            **srv_conf;
    void                            **loc_conf;
    ngx_http_upstream_t              *upstream;
    ngx_pool_t                       *pool;
    ngx_buf_t                        *header_in;
    ngx_http_headers_in_t             headers_in;
    ngx_http_request_body_t          *request_body;
    ngx_uint_t                        method;
    ngx_uint_t                        http_version;
    ngx_str_t                         request_line;
    ngx_str_t                         method_name;
    ngx_str_t                         http_protocol;
    ngx_str_t                         schema;
    off_t                             request_length;
    ngx_http_connection_t            *http_connection;
    in_port_t                         port;
    unsigned                          http_state;          /* :4 in nginx */
    unsigned                          complex_uri;         /* :1 in nginx */
    unsigned                          quoted_uri;          /* :1 in nginx */
    unsigned                          plus_in_uri;         /* :1 in nginx */
    unsigned                          empty_path_in_uri;   /* :1 in nginx */
    unsigned                          invalid_header;      /* :1 in nginx */
    unsigned                          request_body_no_buffering;  /* :1 */
    unsigned                          lingering_close;     /* :1 in nginx */
    ngx_uint_t                        state;
    ngx_uint_t                        header_hash;
    ngx_uint_t                        lowcase_index;
    u_char                            lowcase_header[32];  /* NGX_HTTP_LC_HEADER_LEN */
    u_char                           *header_name_start;
    u_char                           *header_name_end;
    u_char                           *header_start;
    u_char                           *header_end;
    u_char                           *uri_start;
    u_char                           *uri_end;
    u_char                           *uri_ext;
    u_char                           *args_start;
    u_char                           *request_start;
    u_char                           *request_end;
    u_char                           *method_end;
    u_char                           *schema_start;
    u_char                           *schema_end;
    u_char                           *host_start;
    u_char                           *host_end;
    unsigned short                    http_minor;          /* unsigned :16 in nginx */
    unsigned short                    http_major;          /* unsigned :16 in nginx */
};

#endif /* NGX_HTTP_SHIM_H */
