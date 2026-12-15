# nginx 1.31.10 上的 HTTP/2、HTTP/3 实测

`theories/NgxH2.v`、`theories/NgxH3.v` 是按 nginx 源码转写的模型。这里在真实的 nginx 上逐条比较：模型说接受的，nginx 也接受并保留同样的字段；模型说拒绝的，nginx 也拒绝。

```sh
# nginx：GitHub 上 nginx/nginx 的 release-1.31.10 标签
auto/configure --with-http_ssl_module --with-http_v2_module --with-http_v3_module \
  --without-http_rewrite_module --without-http_gzip_module && make
pip install h2 aioquic
nix develop -c dune build ./validation/nginx-h2h3/ngxh2h3.exe
python3 validation/nginx-h2h3/run.py objs/nginx _build/default/validation/nginx-h2h3/ngxh2h3.exe \
  --n 4000 --seed 1 > validation/nginx-h2h3/results.md
```

- `NgxH2H3Dump.v` 把 `NgxH2.ngx_h2_section`、`NgxH3.ngx3_section` 以及 RFC 一侧的 `rfc_rejects`、`h3_rejects` 抽取成 OCaml，`ngxh2h3.ml` 是读一行、答一行的驱动。
- `run.py` 启动 nginx（`nginx.conf`，HTTP/2 与 HTTP/3 同一个端口，`proxy_pass` 到脚本里的上游），上游把收到的 HTTP/1.1 请求原样作为响应体返回，所以能看到 nginx 保留并转发了哪些字段。每个用例一条新连接：HTTP/2 用 h2 库（关掉出站校验和规范化），HTTP/3 用 aioquic（出站不校验）。nginx 回 400/405、RST_STREAM 或 GOAWAY 都算拒绝；接受时比较转发的字段，代理模块自己改写的 Host、Connection、Content-Length、Transfer-Encoding、TE、Keep-Alive、Expect、Upgrade 不参与比较。
- 先跑 `NgxH2`、`NgxH3` 里每条见证定理的输入，再跑「模型有意更宽」的 URI 规范化用例（模型接受、nginx 拒绝才算对），然后是 DATA 帧的两个流状态用例和降级观察（nginx 写给 HTTP/1.1 上游的请求），最后是随机头部节。有任何不一致，脚本以 1 退出。
- aioquic 不能发空名字，HTTP/3 的随机用例里去掉了空名字（HTTP/3 的空名字由 `ngx_http_v3_parse_field_l` 拒绝，见 `NgxH2` 文件头）。

[results.md](results.md) 是在 nginx 1.31.10（Linux x86-64，OpenSSL 3.0 的 QUIC 兼容层）上的结果。

## 发现并改掉的模型错误

第一轮（400 个随机用例）与 nginx 不一致的地方，全部是转写漏掉的检查，都让 nginx 比模型拒绝得多：

1. **Proxy-Connection**：`ngx_http_headers_in` 里的 `ngx_http_process_proxy_connection` 对 HTTP/2 起的请求回 400。原模型只读了 HTTP/2、HTTP/3 的代码，把它记成偏差 `AcceptProxyConnection`（`ngx_dev_proxy_connection`、`ngx3_dev_proxy_connection`）。改正后 nginx 在 `H2ConnSpecificFields` 上符合 RFC（`ngx_refuses_proxy_connection`）。
2. **唯一头重复**：`ngx_http_process_unique_header_line` 对 If-Match 等 11 个名字的第二次出现回 400（`ngx_lim_dup_unique`）；Host 不过 `ngx_http_validate_host` 也回 400（`ngx_checks_bad_host`）。
3. **空字段名**：HTTP/2 是连接错误（「client sent zero header name length」，GOAWAY PROTOCOL_ERROR），HTTP/3 由 `ngx_http_v3_parse_field_l` 拒绝（`ngx_refuses_empty_name`）。
4. **HTTP/2 的 CONNECT 与 TRACE**：`ngx_http_v2_construct_request` 之后同样回 405，原来只在 HTTP/3 的模型里（`ngx_lim_trace`）。

URI 规范化（`ngx_http_process_request_uri`：坏的 %-编码、`%00`、根之上的 `..`）同样只让 nginx 多拒绝，与 HTTP/1 的模型（`NgxReq` 文件头）一样有意不建模，结果里单独列出。

## 降级一侧的观察

nginx 把 HTTP/2、HTTP/3 请求转给 HTTP/1.1 上游时：没有 content-length 的请求体按收到的 DATA 写成 `Content-Length`（默认 `proxy_request_buffering on`，即 `BfClFromData`）；`:path` 原样转发，包括 `%2F`、`..` 和 0x80 字节（`TPathReencode = Verbatim`）。这两点与 `docs/h2-h3-design.md` §7 的文字说明一致，现在有了实测；仍没有 Rocq 模型。
