# nginx 的 HTTP/2、HTTP/3 实测结果

`nginx version: nginx/1.31.10`，`run.py --n 4000 --seed 1` 生成。

## 见证

| 定理 | 版本 | 请求的字段 | 模型 | RFC | nginx | 一致 |
| --- | --- | --- | --- | --- | --- | --- |
| `ngx_dev_drop_high_name` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, a\x80: b` | ACCEPT [（空）] | RFC-REJECTS | ACCEPT [（空）]  | 是 |
| `ngx_dev_drop_at_name` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, a@b: 1` | ACCEPT [（空）] | RFC-SOME | ACCEPT [（空）]  | 是 |
| `ngx_dev_edge_ws` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, a:  b` | ACCEPT [a:  b] | RFC-REJECTS | ACCEPT [a:  b]  | 是 |
| `ngx_refuses_proxy_connection` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, proxy-connection: x` | REFUSED | RFC-REJECTS | REFUSED (400) | 是 |
| `ngx_lim_dup_unique` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, if-match: 1, if-match: 2` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `ngx_refuses_empty_name` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, : b` | REFUSED | RFC-REJECTS | REFUSED (GOAWAY 1) | 是 |
| `ngx_checks_bad_host` | H2 | `:method: GET, :scheme: https, :path: /, host: a/b` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `ngx_lim_trace` | H2 | `:method: TRACE, :scheme: https, :authority: a, :path: /` | REFUSED | RFC-SOME | REFUSED (405) | 是 |
| `ngx_lim_method` | H2 | `:method: get, :scheme: https, :authority: a, :path: /` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `ngx_lim_asterisk` | H2 | `:method: OPTIONS, :scheme: https, :authority: a, :path: *` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `ngx_lim_no_authority` | H2 | `:method: GET, :scheme: https, :path: /` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `ngx_lim_host_spelling` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, host: A:443` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `ngx_checks_host` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /, host: b` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `ngx_path_is_byte_class` | H2 | `:method: GET, :scheme: https, :authority: a, :path: /\x80` | ACCEPT [（空）] | RFC-SOME | ACCEPT [（空）]  | 是 |
| `ngx3_dev_drop_pseudo` | H3 | `:x_y: 1, :method: GET, :scheme: https, :authority: a, :path: /` | ACCEPT [（空）] | RFC-REJECTS | ACCEPT [（空）]  | 是 |
| `ngx3_dev_drop_name` | H3 | `:method: GET, :scheme: https, :authority: a, :path: /, a@b: 1` | ACCEPT [（空）] | RFC-REJECTS | ACCEPT [（空）]  | 是 |
| `ngx3_dev_edge_ws` | H3 | `:method: GET, :scheme: https, :authority: a, :path: /, a:  b` | ACCEPT [a:  b] | RFC-REJECTS | ACCEPT [a:  b]  | 是 |
| `ngx3_refuses_proxy_connection` | H3 | `:method: GET, :scheme: https, :authority: a, :path: /, proxy-connection: x` | REFUSED | RFC-REJECTS | REFUSED (400) | 是 |
| `ngx3_path_is_not_h3_conforming` | H3 | `:method: GET, :scheme: https, :authority: a, :path: /\x80` | ACCEPT [（空）] | RFC-REJECTS | ACCEPT [（空）]  | 是 |
| `ngx3_host_same_value (differs)` | H3 | `:method: GET, :scheme: https, :authority: a, :path: /, host: b` | REFUSED | RFC-REJECTS | REFUSED (400) | 是 |
| `ngx3_host_same_value (spelling)` | H3 | `:method: GET, :scheme: https, :authority: a, :path: /, host: A:443` | REFUSED | RFC-REJECTS | REFUSED (400) | 是 |
| `ngx3_lim_trace` | H3 | `:method: TRACE, :scheme: https, :authority: a, :path: /` | REFUSED | RFC-SOME | REFUSED (405) | 是 |
| `ngx3_lim_method` | H3 | `:method: get, :scheme: https, :authority: a, :path: /` | REFUSED | RFC-SOME | REFUSED (400) | 是 |
| `（`ngx3_dev_drop_pseudo` 在 HTTP/2 上）` | H2 | `:x_y: 1, :method: GET, :scheme: https, :authority: a, :path: /` | REFUSED | RFC-REJECTS | REFUSED (400) | 是 |

模型有意比 nginx 宽的地方（URI 规范化不在模型里，见 `NgxH2` 文件头）：

| 情形 | 版本 | 请求的字段 | 模型 | nginx |
| --- | --- | --- | --- | --- |
| URI 规范化：坏的 %-编码 | H2 | `:method: GET, :scheme: https, :authority: a, :path: /%zz` | ACCEPT | REFUSED (400) |
| URI 规范化：根之上的 .. | H2 | `:method: GET, :scheme: https, :authority: a, :path: /..` | ACCEPT | REFUSED (400) |
| URI 规范化：%00 | H3 | `:method: GET, :scheme: https, :authority: a, :path: /%00` | ACCEPT | REFUSED (400) |
| URI 规范化：%2e%2e | H3 | `:method: GET, :scheme: https, :authority: a, :path: /%2e%2e` | ACCEPT | REFUSED (400) |

## 流状态（HTTP/2）

- DATA 发到空闲的流 3，再在流 1 上发请求（`ngx_idle_data_is_dropped`、`ngx_violates_5_1`；RFC 9113 §5.1 要求连接错误 PROTOCOL_ERROR）：status 200, GOAWAY None
- 流 1 带 END_STREAM 之后再发 DATA（半关闭（远端），模型：RST_STREAM STREAM_CLOSED = 5）：RST_STREAM 5, GOAWAY None

## 降级：nginx 写给 HTTP/1.1 上游的请求

- POST，没有 content-length，DATA 3 字节：

  ```
  POST / HTTP/1.1
  Host: 127.0.0.1:39251
  Content-Length: 3
  abc
  ```
- POST，content-length: 3，DATA 3 字节：

  ```
  POST / HTTP/1.1
  Host: 127.0.0.1:39251
  Content-Length: 3
  abc
  ```
- path `/a%2Fb/../c?x=%41`：

  ```
  GET /a%2Fb/../c?x=%41 HTTP/1.1
  Host: 127.0.0.1:39251
  ```
- path `/\x80`：

  ```
  GET /\x80 HTTP/1.1
  Host: 127.0.0.1:39251
  ```

## 随机用例

| 版本 | 模型 | 一致 | 不一致 |
| --- | --- | --- | --- |
| H2 | ACCEPT | 365 | 0 |
| H2 | REFUSED | 1635 | 0 |
| H3 | ACCEPT | 376 | 0 |
| H3 | REFUSED | 1624 | 0 |
