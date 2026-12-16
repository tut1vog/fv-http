# Apache httpd 在组合里：请求走私与响应错配

`theories/ApacheReq.v`（httpd 作接收方）、`theories/ApachePair.v`（mod_proxy_http 写给上游的请求，httpd 在前、在后的请求方向配对）、`theories/ApacheResp.v`（响应方向）。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh` 的 Apache 一组）。

## 先说清楚证明建立在什么上

**httpd 一侧不是代码级证明。** 和 Envoy、Tomcat 一样：

- httpd 读请求的方式是 `docs/apache-profile.md` 的 profile `apache_profile` 加那里登记的六条偏差 A1–A6，来自读源码和对编译出的 httpd 2.4.72 的实测，**没有证明**模型等于 httpd；
- mod_proxy_http 写给上游的请求 `ap_fwd` 是读源码、看实测转发字节写出的，同样没有和代码连起来；
- 在这两个模型之上，下面的定理是严格证明。

## httpd 读请求：`ApReq`

`ApReq` 是 `Spec.Req` 在 `apache_profile` 上的版本，偏差全部打开：

| 偏差 | 在模型里的位置 |
| --- | --- |
| A1 TE 只看最后一个元素 | `ABody` 的 `AB_chunked`：只要求最后一个元素的名字是 `chunked`、不带参数 |
| A2 chunk 扩展不检查、BWS 不需 `;` | `AChunked` 用 `chunk_ext_ok apache_cdev`（`ext_skip`） |
| A3 HTTP/1.0 chunked 不关连接 | `AB_chunked` 的「强制关闭」只看 CL 是否同时出现 |
| A4 HTTP/0.9 | `AR_09` |
| A5 主版本 ≠ 1 当 1.1 | `AR_intro` 要求 `1 <= maj`，持久性用 `ap_minor` |
| A6 target 是任意可见 ASCII | `XReqLine.XHead` 加 `TargetExtraBytes` |

另外模型里没有 Host 检查（httpd 的 Host 检查只会多拒绝）。模型比 httpd 宽，这是配对定理安全的方向：httpd 读到的，模型都读得到。

**httpd 后端** `apache_be` 是一个类：只接受 `ApReq` 允许的读法、读完一条请求后要么在边界接着读、要么关闭的函数都算。限制表里的拒绝、提前回应后关闭（`apache_be_close`）都在类里。

`ApacheReq.v` 里还有对**所有**输入成立的体读法限制：`ap_body_cl_dup`（两段 Content-Length 拒绝）、`ap_body_te_semi`（`chunked;a=b` 拒绝）、`ap_te_cl_closes`（TE 与 CL 并存则关闭连接）；以及每条偏差的见证 `ap_a1_witness` … `ap_a6_witness`、`apache_reqline_dev_witnessed`。

## 证明的关键一步：`ap_write`

对任何「中间件写出的请求」（`NgxTomcat.qw_ok_vis`：严格的请求行、可见 ASCII 的 target、字段值可以有 CTL、内容按 Content-Length 或 chunked），httpd 读出的方法、target、字段节、内容都和写出的一样，并停在边界上：

- A1 不触发：写出的 TE 恰好是 `chunked`；
- A2 不触发：写出的 chunk 行是纯十六进制，没有扩展（`ap_chunked_write`）；
- A3 不触发：写出的是 HTTP/1.1；A4、A5 同理，写出的版本是 `HTTP/1.1`；
- A6 只多接受；字段行是「名字: 值 CRLF」（`ap_fields_write`）。

于是 `apache_faithful`：类里每个后端在这类写法上「读对或者关闭」（`Expect.faithful_close_on`）。

## mod_proxy_http 写给上游的请求：`ap_fwd`

- 请求行：方法、规范化后的 target（可见 ASCII）、`HTTP/1.1`；
- 字段：Host 第一个，然后删掉 `ap_hidden`（Host、CL、TE、Connection、Keep-Alive、Upgrade、Trailer、TE、Expect）和 Connection 列出的名字（参数 `ns`）后保留的字段，再加 `ex`（X-Forwarded-*、`RequestHeader set` 等），然后分帧字段，最后 Connection（`Keep-Alive`/`close`，或升级时 `Upgrade` 加 `Upgrade: websocket`）；
- 分帧 `ap_frame`：无体（`ApNone`）、`Content-Length`（`ApLen`，httpd 写它解析出的十进制值）、chunked（`ApChunk`，每个 brigade 一个 chunk）。

`ap_fwd_is_qser`：可检查条件 `ap_fwd_ok` 成立时，写出的是一个 `qw_ok_vis` 写法，方法、target、内容不变。`ap_fwd_ok` 要求方法合文法、target 是严格 `request-target` 或以 `/` 开头且全是可见 ASCII、不是 CONNECT、字段合 `field_ok_ctl`、恰一个 Host、`ex` 不含分帧字段（`NgxTomcat.set_ok`）、分帧描述内容。

## 结论：请求方向

记 `ap_front w`：`w` 是某个满足 `ap_fwd_ok` 的 `ap_fwd` 写法。

| 前端 → 后端 | 定理 |
| --- | --- |
| httpd → 任意 RFC profile | `pair_ap_rfc` |
| httpd → nginx | `pair_ap_ngx` |
| httpd → HAProxy | `pair_ap_hap` |
| httpd → Tomcat 类 | `pair_ap_tomcat` |
| httpd → Envoy 类 | `pair_ap_env` |
| httpd → httpd 类 | `pair_ap_ap` |
| nginx → httpd 类 | `pair_ngx_ap` |
| HAProxy（target 可见 ASCII）→ httpd 类 | `pair_hap_ap` |
| Pingora → httpd 类 | `pair_pg_ap` |
| Envoy → httpd 类 | `pair_env_ap` |

每条都是：后端在这条连接上读出的请求序列，是前端写出的请求序列的一个前缀（`be_stream ... = map qw_view (firstn k ws)`）。没有一条前端写的字节能被后端读成另一种请求切分。

## 升级与隧道

- `pair_ngx_ws_ap`：nginx 的 WebSocket 配置在前、httpd 在后，101 之后从边界起是隧道；
- `pair_ap_ws_rfc`、`pair_ap_ws_ap`：httpd 在前（`ProxyPass ... upgrade=websocket`），只在后端回 101 之后才建隧道（MH，`ap_proxy_tunnel_create` 只在 `HTTP_SWITCHING_PROTOCOLS` 时调用），否则客户端后面的字节按下一个请求读。

## 没有 mod_proxy 自己的检查会怎样：target 里的 CR LF

`ap_crlf_target_smuggles`：mod_rewrite `[P]` 把解码后的 path 代入代理 URL；2.4.56 之前没有东西拦住解码出的 `%0d%0a`（CVE-2023-25690）。写出的请求里就藏着第二个请求，RFC 严格后端读出两条（`/x` 和 `/admin`）。这个写法 `ap_fwd_ok` 为假（target 不是可见 ASCII）。2.4.72 的 `proxy_http_canon` 拒绝 path/query 里的 CTL 和 SP（`ap_canon_refuses`）；可见 ASCII 的 target 都能过这个检查（`ap_canon_vis`）。

## 响应方向（`ApacheResp.v`）

**httpd 作后端的写法** `ap_rw`：用 Tomcat 的写法 `tc_rw` 表达（204/304 无 CL/TE、HEAD 无体、已知长度写 CL、HTTP/1.1 持久连接上 chunked、否则以关闭结束），去掉 205，前提 `ap_ok` 要求 handler 声明的长度等于写出的长度（httpd 不截断，和 `RespWriters.node_honest` 同样的前提；作反向代理时 httpd 写的是它读到的长度，前提成立）。`ap_writes_tc`：每个 httpd 写法都是 Tomcat 写法，所以 `rw_ok`。`ap_rw_whole`：有前提时整个体都发出去。`ap_rw_close`：只有不保持连接时才以关闭结束。

**httpd 作前端的读法** `ap_rd`：一个类，凡是不从空输入读出响应、并且每次接受时读出的都是 RFC 最宽响应 profile（`Resp rlenient`）在那里读出的响应的读法都算。httpd 的 `ap_proxy_read_headers` 比 RFC 宽的那几处（裸 LF、夹在头部里的 `HTTP/x.x nnn` 行、两个 CL 取第一个）在格式正确的响应上不触发，而模型里的后端只写格式正确的响应。`rfaithful_ap`：类里每个读法都是忠实的读法（由 `Response.resp_unique`）；`ap_rd_lenient`：类不空。

| 前端读法 → 后端写法 | 定理 |
| --- | --- |
| httpd → nginx | `rpair_ap_ngx` |
| httpd → HAProxy | `rpair_ap_hap` |
| httpd → Tomcat | `rpair_ap_tomcat` |
| httpd → httpd | `rpair_ap_ap` |
| nginx → httpd | `rpair_ngx_ap` |
| HAProxy → httpd | `rpair_hap_ap` |
| Pingora → httpd | `rpair_pg_ap` |

每条都是 `RPairs.reads_answers`：前端为它转发的第 i 个请求读到的，正是后端对第 i 个请求的回答，不会把一个客户端的请求配上另一个请求的响应（响应队列投毒）。

## 范围与缺口

- target 里的 obs-text（0x80–0xFF）：httpd 作接收方接受，模型没有（配对定理的写法都是可见 ASCII，不受影响）；`nocanon` 配置下 mod_proxy 把原样 target 转发出去，可能含 obs-text，没有覆盖。
- CONNECT（mod_proxy_connect）不在配对定理里。
- `RequestHeader set Content-Length ...` 之类在前端改分帧字段的配置：`ap_fwd_ok` 要求 `ex` 不含分帧字段，所以这种配置下定理不适用（Envoy 的 `env_set_cl_smuggles` 是同类问题的见证）。
- httpd 作前端读响应的那几处宽松没有实测，也没有建模；`ap_rd` 只是一个类，httpd 属于这个类是在「后端写的是格式正确的响应」这一前提下的论证。
- handler 设错 Content-Length 时 httpd 不截断：这是 `ap_ok` 的前提，没有在真实 httpd 上复现（编译的模块里没有 mod_cgi）。
