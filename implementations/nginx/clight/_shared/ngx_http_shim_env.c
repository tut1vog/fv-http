/*
 * The composite environment of the shared shim (UL09).
 *
 * clightgen keeps a struct definition in a unit's Clight only if the unit
 * uses the struct, so the units' composite environments are different
 * subsets of ngx_http_shim.h.  This file is not nginx code and has no
 * function: its one object embeds every struct of ngx_http_shim.h, so its
 * Clight has all 21 definitions, and each unit's environment is contained
 * in it (cspecs_sub, proofs/_shared/ShimEnv.v).
 */
#include "ngx_http_shim.h"

struct ngx_http_shim_env {
    ngx_str_t                  str;
    ngx_log_t                  log;
    ngx_buf_t                  buf;
    ngx_chain_t                chain;
    ngx_bufs_t                 bufs;
    ngx_event_t                event;
    ngx_connection_t           connection;
    ngx_module_t               module;
    ngx_hash_t                 hash;
    ngx_list_part_t            list_part;
    ngx_list_t                 list;
    ngx_table_elt_t            table_elt;
    ngx_http_header_t          http_header;
    ngx_http_core_main_conf_t  core_main_conf;
    ngx_http_core_srv_conf_t   core_srv_conf;
    ngx_http_core_loc_conf_t   core_loc_conf;
    ngx_http_headers_in_t      headers_in;
    ngx_http_chunked_t         chunked;
    ngx_http_request_body_t    request_body;
    ngx_http_connection_t      http_connection;
    ngx_http_request_t         request;
};

struct ngx_http_shim_env ngx_http_shim_env;
