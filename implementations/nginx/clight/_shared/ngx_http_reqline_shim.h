/* Shim of the nginx 1.31.10 structs on the request-line path (UL02): the
 * one definition that ngx_http_process_request_line.c and
 * ngx_http_parse_request_line.c both include, so the caller's and the
 * parser's proofs are about one layout.  LP64.  Each struct keeps the fields
 * these functions or the ideals they assume use, in nginx's order
 * (tools/layout-audit.py checks the order against the nginx source);
 * bitfields are plain `unsigned`, `http_minor:16`/`http_major:16` are
 * `unsigned short` (VST has no bitfields).  Taken unchanged from the shim
 * ngx_http_process_request_line.c had inline. */
#ifndef NGX_HTTP_REQLINE_SHIM_H
#define NGX_HTTP_REQLINE_SHIM_H

typedef unsigned long   size_t;
typedef long            ssize_t;
typedef long            off_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned short  in_port_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef int             ngx_err_t;


typedef struct ngx_pool_s        ngx_pool_t;
typedef struct ngx_buf_s         ngx_buf_t;
typedef struct ngx_event_s       ngx_event_t;
typedef struct ngx_connection_s  ngx_connection_t;
typedef struct ngx_log_s         ngx_log_t;
typedef struct ngx_http_request_s ngx_http_request_t;

typedef ssize_t (*ngx_recv_pt)(ngx_connection_t *c, u_char *buf, size_t size);
typedef void (*ngx_event_handler_pt)(ngx_event_t *ev);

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
    u_char          *start;
    u_char          *end;
};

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
    unsigned            error;         /* :1 in nginx */
    unsigned            timedout;      /* :1 in nginx */
};

typedef struct ngx_list_part_s  ngx_list_part_t;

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

typedef struct ngx_table_elt_s  ngx_table_elt_t;

struct ngx_table_elt_s {
    ngx_uint_t        hash;
    ngx_str_t         key;
    ngx_str_t         value;
    u_char           *lowcase_key;
    ngx_table_elt_t  *next;
};

typedef struct ngx_http_headers_in_s {
    ngx_list_t                        headers;
    ngx_str_t                         server;
} ngx_http_headers_in_t;

struct ngx_http_request_s {
    ngx_connection_t                 *connection;
    ngx_pool_t                       *pool;
    ngx_buf_t                        *header_in;
    ngx_http_headers_in_t             headers_in;
    ngx_uint_t                        method;
    ngx_uint_t                        http_version;
    ngx_str_t                         request_line;
    ngx_str_t                         method_name;
    ngx_str_t                         http_protocol;
    ngx_str_t                         schema;
    off_t                             request_length;
    in_port_t                         port;
    unsigned                          complex_uri;         /* :1 in nginx */
    unsigned                          quoted_uri;          /* :1 in nginx */
    unsigned                          plus_in_uri;         /* :1 in nginx */
    unsigned                          empty_path_in_uri;   /* :1 in nginx */
    ngx_uint_t                        state;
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

#endif
