/* Appended (by scripts/process_line_difftest.sh) to the verbatim 1.31.10
 * ngx_http_validate_host and ngx_strlow, compiled over the real nginx
 * headers: the real validate_host, which both sides may call.  ngx_str_t
 * has the same layout in the real headers and in the shim. */
#include "process_line_scen.h"

void *
ngx_pnalloc(ngx_pool_t *pool, size_t size)
{
    return h_pool_alloc(pool, size);
}


long
real_validate_host(void *host, unsigned short *port, void *pool,
    unsigned long alloc)
{
    return ngx_http_validate_host(host, port, pool, alloc);
}
