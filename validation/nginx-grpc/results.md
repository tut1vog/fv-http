| case | theorem | as modelled | observed |
| --- | --- | --- | --- |
| x-id: 7, body in 3 DATA frames | `ngx_grpc_plain / ngx_grpc_resp_agree` | yes | server fields [b':method', b':scheme', b':path', b':authority', b'te', b'content-type', b'x-id'], DATA sizes [7]; client trailers [(b'grpc-status', b'0')] |
| metadata x_id: 7 | `ngx_drops_underscore_meta` | yes | server fields [b':method', b':scheme', b':path', b':authority', b'te', b'content-type'] |
| metadata expect: x | `ngx_drops_expect_meta` | yes | server fields [b':method', b':scheme', b':path', b':authority', b'te', b'content-type'] |
| HTTP/1.1 client, TE: xtrailers | `ngx_te_substring` | yes | server te: b'trailers' |
| Trailers-Only, grpc-status 12 | `ngx_trailers_only` | yes | client header section ends stream: True, fields [b':status', b'server', b'date', b'content-type', b'content-length', b'grpc-status'] |
| upstream content-length: 0 then trailers grpc-status 0 | `ngx_cl0_drops_status` | yes | client header section ends stream: True, fields [b':status', b'server', b'date', b'content-type', b'content-length'], trailers None |
