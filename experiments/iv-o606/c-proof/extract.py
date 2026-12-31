#!/usr/bin/env python3
"""Extract release structs, macros and function text for Clight, with checked inputs."""
import hashlib
from pathlib import Path
import sys
src, out = Path(sys.argv[1]) / 'src/core', Path(sys.argv[2])
expected = {
    'ngx_palloc.h': '9aad30ffa8526de5e2fb9ba735289082607c74e5db822889cbf899eae294f4fe',
    'ngx_buf.h': 'c6e2f27aef9ab5d23cd8f82d9e8f22e2dd024e6e652756946a4292a99d55e34f',
    'ngx_buf.c': '5c6c87caf8a7155ab39d08fba21f1a47578e570d7951c78dec9bfba0bb7438e5',
}
for name, digest in expected.items():
    if hashlib.sha256((src / name).read_bytes()).hexdigest() != digest:
        raise SystemExit('Unexpected nginx source hash for ' + name)
h, c = (src / 'ngx_buf.h').read_text(), (src / 'ngx_buf.c').read_text()
def structure(tag):
    start = h.index('struct ' + tag + ' {')
    return h[start:h.index('\n};', start) + 3]
def macro(name):
    lines = h.splitlines()
    i = next(i for i, line in enumerate(lines) if line.startswith('#define ' + name + '('))
    result = []
    while True:
        result.append(lines[i])
        i += 1
        if not result[-1].endswith('\\'):
            return '\n'.join(result)
a = c.index('ngx_chain_t *\nngx_chain_update_sent(')
b = c.index('\n}', a) + 2
header = '''/* nginx 1.31.10 ngx_buf.h and ngx_buf.c, original structs, macros and function.
 * Copyright (C) Igor Sysoev, Nginx, Inc. See the nginx release LICENSE.
 * Scalar ABI declarations below are for arm64 macOS. */
typedef unsigned char u_char;
typedef long off_t;
typedef unsigned long size_t;
typedef void *ngx_buf_tag_t;
typedef struct ngx_file_s ngx_file_t;
typedef struct ngx_buf_s ngx_buf_t;
typedef struct ngx_chain_s ngx_chain_t;
'''
out.write_text(header + structure('ngx_buf_s') + '\n' + structure('ngx_chain_s') + '\n' +
               '\n'.join(macro(n) for n in ('ngx_buf_in_memory', 'ngx_buf_special', 'ngx_buf_size')) +
               '\n' + c[a:b] + '\n')

pool = (src / 'ngx_palloc.h').read_text()
start = pool.index('typedef struct {\n    u_char               *last;')
end = pool.index('} ngx_pool_data_t;', start) + len('} ngx_pool_data_t;')
# A stable tag on the otherwise unchanged anonymous typedef, as in existing extracts.
data = pool[start:end].replace('typedef struct {', 'typedef struct ngx_pool_data_s {', 1)
start = pool.index('struct ngx_pool_s {')
end = pool.index('\n};', start) + 3
pool_declarations = """typedef unsigned long ngx_uint_t;
typedef struct ngx_pool_s ngx_pool_t;
typedef struct ngx_pool_large_s ngx_pool_large_t;
typedef struct ngx_pool_cleanup_s ngx_pool_cleanup_t;
typedef struct ngx_log_s ngx_log_t;
#define NULL ((void *)0)
"""
recycle_start = c.index('void\nngx_chain_update_chains(')
recycle_end = c.index('\n}', recycle_start) + 2
out.with_name('Recycle.c').write_text(
    header + structure('ngx_buf_s') + '\n' + structure('ngx_chain_s') + '\n' +
    '\n'.join(macro(n) for n in ('ngx_buf_in_memory', 'ngx_buf_special', 'ngx_buf_size', 'ngx_free_chain')) +
    '\n' + pool_declarations + data + '\n' + pool[start:end] + '\n' +
    c[recycle_start:recycle_end] + '\n')
