# 各实现的转发模型与配对定理（补充）

`docs/pair-nginx-haproxy.md` 给出了 nginx、HAProxy 两两组合的配对定理。本文记录在它之后补上的转发模型和配对，对应 `docs/modeling-gaps.md` 第 9、10 条里「实现侧」的部分。所有定理都不含 `Admitted`、不依赖公理，`scripts/check-assumptions.sh` 逐条检查。

## 一、Pingora 作前端：上游请求写出器（`theories/PingoraFwd.v`）

源码：Pingora 0.9.1，`pingora-proxy/src/proxy_h1.rs`（`proxy_1to1`）、`proxy_common.rs`（`sanitize_h1_upstream_request`、`strip_standard_hop_by_hop_headers`、`set_h1_host_from_authority`、`finalize_h1_upstream_request_framing`）、`pingora-core/src/protocols/http/v1/client.rs`（`http_req_header_to_wire`、`init_body_writer_comm`）、`body.rs`（`do_write_chunked_body`）。配置是默认的 `HttpUpstreamRequestPolicy`（去掉逐跳字段、去掉 Connection 点名的字段、只转发 WebSocket 升级），没有应用层过滤器。

| 步骤 | Pingora 的做法 | 模型 |
| --- | --- | --- |
| 请求行 | 方法、`raw_path`（即 Pingora 读到的 target：R3 转义后的、R2 去掉片段后的）、版本固定为 `HTTP/1.1` | `pg_fwd` 的 `m`、`u` |
| 逐跳字段 | 删去 keep-alive、proxy-connection、proxy-authenticate、proxy-authorization、te、trailer、transfer-encoding、connection、upgrade、http2-settings | `pg_req_hidden` |
| Connection 点名的字段 | 删去 | 参数 `ns` |
| 升级 | WebSocket 升级请求重写成 `Connection: Upgrade`、`Upgrade: websocket`，其他删去 | 参数 `upg` |
| Host | absolute-form 时用 target 的 authority 替换 | `pg_host` |
| 分帧 | 读请求时已在 TE 与 CL 并存时删去 CL；剩下的 CL 原样转发；内容非空又没有 CL 时补 `Transfer-Encoding: chunked`；之后按 TE 写 chunked，否则按 CL | `pg_chunk_out`、`pg_fields` |
| chunk | 大小用 `{:X}`（大写十六进制），每个缓冲区一个 chunk，空缓冲区不写，结尾 `0\r\n\r\n`，不带 trailer | `hexU`、`QChunk (part body) []` |

近似：`http::HeaderMap` 把同名字段写在一起、插入的字段放在映射决定的位置；模型保留原有字段的顺序，Host 放最前，Upgrade 与 TE 放最后。两者对每个名字的值列表完全相同，而 `qser_ok`、`qfr_ok` 只看值列表。

定理：

- `pg_fwd_is_qser`：前端 `pg_req` 接受了请求、可检查的副条件 `pg_fwd_ok` 成立时，Pingora 写出的是同一方法、target、内容的 `ReqFwd.qser`。原样转发的 Content-Length 必须是单个十进制数，它的值等于内容长度这一点从 `pg_req` 的接受推出。
- `pair_pg_ngx`、`pair_pg_hap`、`pair_pg_rfc`、`pair_pg_pg`、`pair_pg_node`：Pingora 在前，nginx、HAProxy、任意 RFC 收方、Pingora 自己、Node.js 在后。

副条件不成立的地方：

- `pg_cl_list_uncovered`：`Content-Length: 1, 1`。Pingora 读成 1 并原样转发；严格发送方写不出这样的值，所以不在定理里；nginx、HAProxy 作后端时都拒绝。
- `pg_conn_cl_rechunked`（不是反例）：Connection 点名了 Content-Length。Pingora 把它当逐跳字段删去，内容非空又没有分帧字段，于是补上 chunked。分帧变了，但前后一致，副条件成立，配对定理覆盖它。

## 二、Pingora、Node.js 作后端（`faithful_pg`、`faithful_node`）

`ReqFwd.faithful` 要求：后端在一条转发写出的请求上若接受，就读出同样的方法、target、内容并停在同一个字节。

- `faithful_pg`：由 `pg_req_agree` 得到方法、内容、剩余字节。target 需要「没有发生 URI 转义」：严格的请求行第一次就能被 httparse 解析（`hp_req_qser`），而 httparse 字段节的错误从来不是触发转义的 `Token`/`Version` 错误（`hp_hdrs_noesc`），所以 Pingora 在 `qser` 写出的字节上不转义（`pg_req_qser_noesc`）。
- `faithful_node`：由 `node_req_agree` 得到。llhttp 在服务器接受升级时提前退出（`MUpgrade`，D18），之后的字节交给 `upgrade` 事件，不再当作请求；`be_node` 在这种情况下不再取请求（`None`），这正是 Node 的行为。

于是还有 `pair_ngx_pg`、`pair_hap_pg`、`pair_ngx_node`、`pair_hap_node`，以及第三节的 `pair_hapx_pg`、`pair_hapx_node`。

## 三、HAProxy 重生成的分帧字段写在原位（`theories/HapFwdPos.v`）

`Pair.hap_fwd_req` 把 HAProxy 重新生成的 Content-Length 或 Transfer-Encoding 写在字段节末尾。实际上 `h1_make_headers`（src/mux_h1.c）按 HTX 块的顺序写出，在原来的分帧字段块处写出重新生成的值；只有既没有 CL 也没有 TE 的请求才在 `h1_make_eoh` 里把 `content-length: 0` 加在末尾。

- `hap_place g fs`：去掉隐藏字段，把 `g` 放在第一个分帧字段的位置，没有分帧字段时放在末尾；`hap_fwd_req_pos` 是用它的转发模型。
- `hap_place_values`：每个名字的值列表只是在某个位置插入了 `g` 的值；`hap_pos_same_values`：与末尾放置相比，任何名字的值列表都不变。
- `hap_fwd_pos_is_qser`：在同一个副条件 `Pair.hap_fwd_ok` 下，原位写出仍是 `qser`。
- `pair_hapx_ngx`、`pair_hapx_hap`、`pair_hapx_rfc`、`pair_hapx_pg`、`pair_hapx_node`：用原位写出的 HAProxy 在前时的配对定理。
- `hap_place_mid`：算例，`Content-Length` 在客户端请求中间时，转发后仍在中间。

仍然保留的近似：HAProxy 可能保留的 `te: trailers` 在模型里被删去；`te` 不是分帧字段，不影响 `qser_ok`。

## 四、Pingora 读上游响应的一致定理（`theories/PingoraRespAgree.v`）

```coq
Theorem pg_resp_agree rp eof upg m x code fs b r k resp r' c' :
  bytes_eqb m s_CONNECT = false ->
  pg_resp eof upg m x = PRAccept code fs b r k ->
  Resp rp eof m x resp r' c' -> 200 <= rsp_status resp ->
  te_consistent (field_values s_transfer_encoding (rsp_fields resp)) ->
  rsp_status resp = code /\ rsp_fields resp = fs /\ rsp_body resp = b /\ r' = r.
```

Pingora 接受一个最终响应、请求不是 CONNECT、任意 response profile 的客户端从同一段字节读出一个 2xx 以上的响应时，两边读出的状态码、字段节、内容和停止位置都相同。三个前提各对应一条已知偏差：

- `te_consistent`：Pingora 只看最后一行 Transfer-Encoding 最后一个逗号之后的文本，RFC 看最后一个列表元素的名字（忽略空元素、去掉参数）。两者不同的地方正是 S1、S2（`pg_resp_te_comma_inconsistent`、`pg_resp_te_param_inconsistent`）；`te_consistent_examples` 检查了常见写法（`chunked`、`gzip, chunked`、两行、`chunked, gzip`）。
- 不是 CONNECT：S4。
- 状态码 200 以上：排除 S3（对普通请求回的 101）。状态行前的空行（S5）在证明里处理：RFC 会把那个空行当作状态行，任何 profile 都读不出来（`sl_nil`）。

证明：`hp_resp_ok` 把 httparse 接受的状态行拆成版本、SP、三位数字、行尾或 SP 加原因短语，字段节是 HAProxy 关系 `XFields` 的实例（与请求方向同一台字段机）；`pg_sl_agree` 说明任何 `StatusLine` 在这样的行上读出同一个状态码；`HapReq.hap_det` 给出字段节一致；内容按 chunked（`pg_chunked_agree`）、Content-Length、TE 读到关闭、两者都没有读到关闭逐一对照。

模型不含 Pingora 对响应打开的两个 httparse 开关（名字后的空白、obs-fold），Pingora 在这两处接受得更多，定理不覆盖这些输入。

## 五、nginx 的 URI 规范化与转发的 target（`theories/NgxUri.v`）

源码：nginx 1.31.10，`src/http/ngx_http_parse.c`（`ngx_http_parse_complex_uri`）、`src/core/ngx_string.c`（`ngx_escape_uri`）、`src/http/modules/ngx_http_proxy_module.c`（`ngx_http_proxy_create_request`）。

`Pair.ngx_fwd` 转发 nginx 收到的 target，这正是 `proxy_pass` 不带 URI 部分时的行为（复制 `r->unparsed_uri`）。但 nginx 自己按规范化后的 `r->uri` 匹配 location、算缓存键；`proxy_pass` 带 URI 部分时转发的 target 也由 `r->uri` 构造。

- `ngx_norm`：`ngx_http_parse_complex_uri`（`merge_slashes on`，origin-form）的状态机转写：合并斜杠、去掉 `.` 和 `..` 段、解码 `%XX` 后在原状态下继续处理（`%`、`#`、`?` 解码后按字面保留），`%00` 和越过根的 `..` 拒绝。
- `ngx_escape_uri`：`NGX_ESCAPE_URI` 表。`ngx_proxy_target`：两种 `proxy_pass` 下写给上游的 target。
- `ngx_target_verbatim`：不带 URI 部分时上游收到的 target 与 nginx 收到的逐字节相同，`Pair` 的配对定理不变。
- `ngx_escape_safe`：转义后的路径里没有 SP、CTL、`#`、`?`，`%` 只出现在转义开头，不会切开请求行。
- `ngx_norm_plain`：不含 `%` 时，规范化只删字节。
- `pair_ngx_uri_hap`、`pair_ngx_uri_ngx`、`pair_ngx_uri_rfc`、`pair_ngx_uri_pg`、`pair_ngx_uri_node`：`proxy_pass` 带 URI 部分时的配对定理。
- 反例：`ngx_uri_dot_segments`（nginx 按 `/admin` 路由，上游收到 `/static/../admin`）、`ngx_uri_encoded_slash`（`%2F` 对 nginx 是分隔符，对 RFC 3986 不是）、`ngx_uri_rewrite_decodes`（带 URI 部分时 `%2e%2e` 被当作真正的 `..` 去掉）。

这些差异不是请求分帧上的分歧，配对定理照样成立；它们说明的是「nginx 的访问控制规则看到的路径」与「上游解析的路径」可以不同，这属于路由层面，需要上游也做同样的规范化才能对齐。

## 六、curl 整个响应的一致定理

见 `docs/curl-profile.md`「整个响应的一致定理」（`theories/CurlRespFull.v`）。
