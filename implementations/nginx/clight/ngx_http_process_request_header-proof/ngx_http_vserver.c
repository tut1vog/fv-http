/* HAND-WRITTEN (not generated): ngx_hash_find_wc_head, ngx_hash_find_wc_tail,
 * ngx_hash_find_combined (nginx-1.31.10 src/core/ngx_hash.c:53-245) and
 * ngx_http_set_virtual_server, ngx_http_find_virtual_server
 * (src/http/ngx_http_request.c:2474-2650), configured with NGX_PCRE,
 * NGX_HTTP_SSL and SSL_CTRL_SET_TLSEXT_HOSTNAME (the full code), for VST.
 *
 * The function bodies are the originals but for these changes:
 *   A. `static` dropped from ngx_http_find_virtual_server (VST verifies a
 *      function by its global name); the `#if 0` debug blocks of the hash
 *      functions and the `#if (NGX_SUPPRESS_WARN)` line are dropped, the
 *      configuration `#if` lines are resolved (all true).
 *   B. The low-bit tests and masks of a wildcard hash value
 *      (`(uintptr_t) value & 2`, `(uintptr_t) value & 1` and
 *      `(uintptr_t) value & (uintptr_t) ~3`) call ngx_hash_vtag(value) & 2,
 *      ngx_hash_vtag(value) & 1 and ngx_hash_vuntag(value): CompCert gives
 *      no meaning to `&` on a pointer cast to an integer.  The two helpers
 *      are specified (theories/VsDefs.v), not verified; their C bodies are
 *      the original expressions (tests/vserver_helpers.c).
 * scripts/vserver_difftest.sh checks the text against the tarball and
 * compares this copy with the verbatim originals compiled against the real
 * nginx 1.31.10 headers and ngx_hash.c, on wildcard hashes built by the real
 * ngx_hash_add_key / ngx_hash_wildcard_init.
 *
 * Shim (LP64, as in ngx_config.h / ngx_core.h / ngx_log.h / ngx_string.h /
 * ngx_hash.h / ngx_connection.h / ngx_http_request.h / ngx_http_config.h /
 * ngx_http_core_module.h / ngx_http_variables.h / ngx_http_ssl_module.h /
 * ngx_module.h / ngx_regex.h), and every difference:
 *   1. ngx_log_t, ngx_connection_t, ngx_http_request_t,
 *      ngx_http_connection_t, ngx_http_addr_conf_t, ngx_http_conf_ctx_t,
 *      ngx_http_core_srv_conf_t, ngx_http_core_loc_conf_t,
 *      ngx_http_ssl_srv_conf_t, ngx_http_regex_t and ngx_module_t keep only
 *      the fields these functions read or write, in their original order,
 *      with struct tags (added where nginx has none); the bitfields of
 *      ngx_http_addr_conf_t are not read and are dropped.  The hash types,
 *      ngx_str_t, ngx_http_server_name_t and ngx_http_virtual_names_t are
 *      complete.  ngx_regex_t and ngx_open_file_t are incomplete.
 *   2. ngx_log_error is the original macro of ngx_log.h
 *      (NGX_HAVE_VARIADIC_MACROS); ngx_log_error_core, variadic in nginx, is
 *      a macro choosing by the number of arguments between two stand-ins with
 *      fixed parameters: ngx_log_error_core4 (no variadic argument) and
 *      ngx_log_error_core_ivv (an ngx_int_t and two ngx_str_t *, the one
 *      call here that passes some).
 *   3. ngx_strncmp is the original macro of ngx_string.h (strncmp).
 *   4. ngx_hash_find, ngx_hash_key, ngx_regex_exec, ngx_http_regex_exec,
 *      ngx_http_close_request and ngx_http_finalize_request are external
 *      (their ideals are assumed). */
typedef unsigned long   size_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef unsigned short  u_short;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef int             ngx_err_t;

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_DECLINED   -5

#define NGX_LOG_ALERT             2
#define NGX_LOG_INFO              7
#define NGX_LOG_DEBUG_CONNECTION  0x80000000

#define NGX_REGEX_NO_MATCHED      -1
#define ngx_regex_exec_n          "pcre2_match()"

#define NGX_HTTP_MISDIRECTED_REQUEST       421
#define NGX_HTTP_INTERNAL_SERVER_ERROR     500

typedef struct ngx_str_s {
    size_t      len;
    u_char     *data;
} ngx_str_t;

typedef struct ngx_open_file_s   ngx_open_file_t;
typedef struct ngx_log_s         ngx_log_t;
typedef struct ngx_connection_s  ngx_connection_t;
typedef struct ngx_regex_s       ngx_regex_t;

typedef void (*ngx_log_writer_pt) (ngx_log_t *log, ngx_uint_t level,
    u_char *buf, size_t len);

struct ngx_log_s {
    ngx_uint_t           log_level;
    ngx_open_file_t     *file;
    ngx_log_writer_pt    writer;
    void                *wdata;
    ngx_log_t           *next;
};

struct ngx_connection_s {
    void               *data;
    ngx_log_t          *log;
};

/* ngx_hash.h */

typedef struct ngx_hash_elt_s {
    void             *value;
    u_short           len;
    u_char            name[1];
} ngx_hash_elt_t;

typedef struct ngx_hash_s {
    ngx_hash_elt_t  **buckets;
    ngx_uint_t        size;
} ngx_hash_t;

typedef struct ngx_hash_wildcard_s {
    ngx_hash_t        hash;
    void             *value;
} ngx_hash_wildcard_t;

typedef struct ngx_hash_combined_s {
    ngx_hash_t            hash;
    ngx_hash_wildcard_t  *wc_head;
    ngx_hash_wildcard_t  *wc_tail;
} ngx_hash_combined_t;

#define ngx_hash(key, c)   ((ngx_uint_t) key * 31 + c)

void *ngx_hash_find(ngx_hash_t *hash, ngx_uint_t key, u_char *name, size_t len);
ngx_uint_t ngx_hash_key(u_char *data, size_t len);

ngx_uint_t ngx_hash_vtag(void *value);
void *ngx_hash_vuntag(void *value);

/* ngx_module.h, ngx_http_config.h */

typedef struct ngx_module_s {
    ngx_uint_t            ctx_index;
} ngx_module_t;

extern ngx_module_t  ngx_http_core_module;
extern ngx_module_t  ngx_http_ssl_module;

typedef struct ngx_http_conf_ctx_s {
    void        **srv_conf;
    void        **loc_conf;
} ngx_http_conf_ctx_t;

#define ngx_http_get_module_srv_conf(r, module)  (r)->srv_conf[module.ctx_index]
#define ngx_http_get_module_loc_conf(r, module)  (r)->loc_conf[module.ctx_index]

/* ngx_http_variables.h, ngx_http_core_module.h, ngx_http_ssl_module.h */

typedef struct ngx_http_regex_s {
    ngx_regex_t                  *regex;
    ngx_str_t                     name;
} ngx_http_regex_t;

typedef struct ngx_http_core_srv_conf_s {
    ngx_http_conf_ctx_t        *ctx;
} ngx_http_core_srv_conf_t;

typedef struct ngx_http_core_loc_conf_s {
    ngx_log_t    *error_log;
} ngx_http_core_loc_conf_t;

typedef struct ngx_http_ssl_srv_conf_s {
    ngx_uint_t                      verify;
} ngx_http_ssl_srv_conf_t;

typedef struct ngx_http_server_name_s {
    ngx_http_regex_t          *regex;
    ngx_http_core_srv_conf_t  *server;   /* virtual name server conf */
    ngx_str_t                  name;
} ngx_http_server_name_t;

typedef struct ngx_http_virtual_names_s {
    ngx_hash_combined_t        names;

    ngx_uint_t                 nregex;
    ngx_http_server_name_t    *regex;
} ngx_http_virtual_names_t;

typedef struct ngx_http_addr_conf_s {
    ngx_http_core_srv_conf_t  *default_server;

    ngx_http_virtual_names_t  *virtual_names;
} ngx_http_addr_conf_t;

/* ngx_http_request.h */

typedef struct ngx_http_connection_s {
    ngx_http_addr_conf_t             *addr_conf;
    ngx_str_t                        *ssl_servername;
    ngx_http_regex_t                 *ssl_servername_regex;
} ngx_http_connection_t;

typedef struct ngx_http_request_s {
    ngx_connection_t                 *connection;
    void                            **srv_conf;
    void                            **loc_conf;
    ngx_http_connection_t            *http_connection;
} ngx_http_request_t;

/* callees */

#define ngx_log_error(level, log, ...)                                        \
    if ((log)->log_level >= level) ngx_log_error_core(level, log, __VA_ARGS__)

#define NGX_LOG_CORE_SEL(_1, _2, _3, _4, _5, _6, _7, NAME, ...)  NAME
#define ngx_log_error_core(...)                                               \
    NGX_LOG_CORE_SEL(__VA_ARGS__, ngx_log_error_core_ivv, -, -,               \
                     ngx_log_error_core4, -, -, -)(__VA_ARGS__)

void ngx_log_error_core4(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt);
void ngx_log_error_core_ivv(ngx_uint_t level, ngx_log_t *log, ngx_err_t err,
    const char *fmt, ngx_int_t a1, ngx_str_t *a2, ngx_str_t *a3);

int strncmp(const char *s1, const char *s2, size_t n);
#define ngx_strncmp(s1, s2, n)  strncmp((const char *) s1, (const char *) s2, n)

ngx_int_t ngx_regex_exec(ngx_regex_t *re, ngx_str_t *s, int *captures,
    ngx_uint_t size);
ngx_int_t ngx_http_regex_exec(ngx_http_request_t *r, ngx_http_regex_t *re,
    ngx_str_t *s);
void ngx_http_close_request(ngx_http_request_t *r, ngx_int_t rc);
void ngx_http_finalize_request(ngx_http_request_t *r, ngx_int_t rc);

ngx_int_t ngx_http_find_virtual_server(ngx_connection_t *c,
    ngx_http_virtual_names_t *virtual_names, ngx_str_t *host,
    ngx_http_request_t *r, ngx_http_core_srv_conf_t **cscfp);

#define ngx_set_connection_log(c, l)                                         \
                                                                             \
    c->log->file = l->file;                                                  \
    c->log->next = l->next;                                                  \
    c->log->writer = l->writer;                                              \
    c->log->wdata = l->wdata;                                                \
    if (!(c->log->log_level & NGX_LOG_DEBUG_CONNECTION)) {                   \
        c->log->log_level = l->log_level;                                    \
    }


void *
ngx_hash_find_wc_head(ngx_hash_wildcard_t *hwc, u_char *name, size_t len)
{
    void        *value;
    ngx_uint_t   i, n, key;

    n = len;

    while (n) {
        if (name[n - 1] == '.') {
            break;
        }

        n--;
    }

    key = 0;

    for (i = n; i < len; i++) {
        key = ngx_hash(key, name[i]);
    }

    value = ngx_hash_find(&hwc->hash, key, &name[n], len - n);

    if (value) {

        /*
         * the 2 low bits of value have the special meaning:
         *     00 - value is data pointer for both "example.com"
         *          and "*.example.com";
         *     01 - value is data pointer for "*.example.com" only;
         *     10 - value is pointer to wildcard hash allowing
         *          both "example.com" and "*.example.com";
         *     11 - value is pointer to wildcard hash allowing
         *          "*.example.com" only.
         */

        if (ngx_hash_vtag(value) & 2) {

            if (n == 0) {

                /* "example.com" */

                if (ngx_hash_vtag(value) & 1) {
                    return NULL;
                }

                hwc = (ngx_hash_wildcard_t *) ngx_hash_vuntag(value);
                return hwc->value;
            }

            hwc = (ngx_hash_wildcard_t *) ngx_hash_vuntag(value);

            value = ngx_hash_find_wc_head(hwc, name, n - 1);

            if (value) {
                return value;
            }

            return hwc->value;
        }

        if (ngx_hash_vtag(value) & 1) {

            if (n == 0) {

                /* "example.com" */

                return NULL;
            }

            return ngx_hash_vuntag(value);
        }

        return value;
    }

    return hwc->value;
}


void *
ngx_hash_find_wc_tail(ngx_hash_wildcard_t *hwc, u_char *name, size_t len)
{
    void        *value;
    ngx_uint_t   i, key;

    key = 0;

    for (i = 0; i < len; i++) {
        if (name[i] == '.') {
            break;
        }

        key = ngx_hash(key, name[i]);
    }

    if (i == len) {
        return NULL;
    }

    value = ngx_hash_find(&hwc->hash, key, name, i);

    if (value) {

        /*
         * the 2 low bits of value have the special meaning:
         *     00 - value is data pointer;
         *     11 - value is pointer to wildcard hash allowing "example.*".
         */

        if (ngx_hash_vtag(value) & 2) {

            i++;

            hwc = (ngx_hash_wildcard_t *) ngx_hash_vuntag(value);

            value = ngx_hash_find_wc_tail(hwc, &name[i], len - i);

            if (value) {
                return value;
            }

            return hwc->value;
        }

        return value;
    }

    return hwc->value;
}


void *
ngx_hash_find_combined(ngx_hash_combined_t *hash, ngx_uint_t key, u_char *name,
    size_t len)
{
    void  *value;

    if (hash->hash.buckets) {
        value = ngx_hash_find(&hash->hash, key, name, len);

        if (value) {
            return value;
        }
    }

    if (len == 0) {
        return NULL;
    }

    if (hash->wc_head && hash->wc_head->hash.buckets) {
        value = ngx_hash_find_wc_head(hash->wc_head, name, len);

        if (value) {
            return value;
        }
    }

    if (hash->wc_tail && hash->wc_tail->hash.buckets) {
        value = ngx_hash_find_wc_tail(hash->wc_tail, name, len);

        if (value) {
            return value;
        }
    }

    return NULL;
}


ngx_int_t
ngx_http_set_virtual_server(ngx_http_request_t *r, ngx_str_t *host)
{
    ngx_int_t                  rc;
    ngx_http_connection_t     *hc;
    ngx_http_core_loc_conf_t  *clcf;
    ngx_http_core_srv_conf_t  *cscf;

    hc = r->http_connection;

    if (hc->ssl_servername) {
        if (hc->ssl_servername->len == host->len
            && ngx_strncmp(hc->ssl_servername->data,
                           host->data, host->len) == 0)
        {
            if (hc->ssl_servername_regex
                && ngx_http_regex_exec(r, hc->ssl_servername_regex,
                                          hc->ssl_servername) != NGX_OK)
            {
                ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
                return NGX_ERROR;
            }
            return NGX_OK;
        }
    }

    rc = ngx_http_find_virtual_server(r->connection,
                                      hc->addr_conf->virtual_names,
                                      host, r, &cscf);

    if (rc == NGX_ERROR) {
        ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR);
        return NGX_ERROR;
    }

    if (hc->ssl_servername) {
        ngx_http_ssl_srv_conf_t  *sscf;

        if (rc == NGX_DECLINED) {
            cscf = hc->addr_conf->default_server;
            rc = NGX_OK;
        }

        sscf = ngx_http_get_module_srv_conf(cscf->ctx, ngx_http_ssl_module);

        if (sscf->verify) {
            ngx_log_error(NGX_LOG_INFO, r->connection->log, 0,
                          "client attempted to request the server name "
                          "different from the one that was negotiated");
            ngx_http_finalize_request(r, NGX_HTTP_MISDIRECTED_REQUEST);
            return NGX_ERROR;
        }
    }

    if (rc == NGX_DECLINED) {
        return NGX_OK;
    }

    r->srv_conf = cscf->ctx->srv_conf;
    r->loc_conf = cscf->ctx->loc_conf;

    clcf = ngx_http_get_module_loc_conf(r, ngx_http_core_module);

    ngx_set_connection_log(r->connection, clcf->error_log);

    return NGX_OK;
}


ngx_int_t
ngx_http_find_virtual_server(ngx_connection_t *c,
    ngx_http_virtual_names_t *virtual_names, ngx_str_t *host,
    ngx_http_request_t *r, ngx_http_core_srv_conf_t **cscfp)
{
    ngx_http_core_srv_conf_t  *cscf;

    if (virtual_names == NULL) {
        return NGX_DECLINED;
    }

    cscf = ngx_hash_find_combined(&virtual_names->names,
                                  ngx_hash_key(host->data, host->len),
                                  host->data, host->len);

    if (cscf) {
        *cscfp = cscf;
        return NGX_OK;
    }

    if (host->len && virtual_names->nregex) {
        ngx_int_t                n;
        ngx_uint_t               i;
        ngx_http_server_name_t  *sn;

        sn = virtual_names->regex;

        if (r == NULL) {
            ngx_http_connection_t  *hc;

            for (i = 0; i < virtual_names->nregex; i++) {

                n = ngx_regex_exec(sn[i].regex->regex, host, NULL, 0);

                if (n == NGX_REGEX_NO_MATCHED) {
                    continue;
                }

                if (n >= 0) {
                    hc = c->data;
                    hc->ssl_servername_regex = sn[i].regex;

                    *cscfp = sn[i].server;
                    return NGX_OK;
                }

                ngx_log_error(NGX_LOG_ALERT, c->log, 0,
                              ngx_regex_exec_n " failed: %i "
                              "on \"%V\" using \"%V\"",
                              n, host, &sn[i].regex->name);

                return NGX_ERROR;
            }

            return NGX_DECLINED;
        }

        for (i = 0; i < virtual_names->nregex; i++) {

            n = ngx_http_regex_exec(r, sn[i].regex, host);

            if (n == NGX_DECLINED) {
                continue;
            }

            if (n == NGX_OK) {
                *cscfp = sn[i].server;
                return NGX_OK;
            }

            return NGX_ERROR;
        }
    }

    return NGX_DECLINED;
}
