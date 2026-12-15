# HTTP/2、HTTP/3 客户端经 nginx：请求走私

`theories/NgxH2Pair.v`（定理）、`theories/NgxH2Witness.v`（计算见证）。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh` 末尾一段逐条检查）。

## 缺的是哪一段

在这之前：

- H1 配对定理（`Pair`、`ReqFwdDev`、`NgxNgx`、`NgxNode`、`NgxTomcat`、`EnvoyPair`、`PingoraFwd`，响应方向 `RPairs`）说的是 **HTTP/1.1 客户端** → nginx → 后端实现；
- 降级定理（`DowngradeAgree`、`DowngradeChunked`、`H2Connect`）说的是 HTTP/2、HTTP/3 → 一个抽象翻译器 → **用 RFC profile 表示的** HTTP/1.1 后端。

两者之间没有接上：没有一条定理说「H2/H3 客户端 → nginx → nginx / HAProxy / Tomcat / Envoy / Node / Pingora」。本文件把降级一侧的输出接到配对定理的输入上。

## nginx 的降级就是 `Pair.ngx_fwd`

nginx 没有单独的 H2→H1 翻译器。HTTP/2、HTTP/3 模块把一条请求流填进和 HTTP/1.1 解析器相同的 `ngx_http_request_t`（方法、`r->unparsed_uri`、头部列表、体），`ngx_http_proxy_create_request` 从它写上游请求，与客户端协议无关。所以 nginx 的降级 = `NgxH2.ngx_h2_section`（或 `NgxH3.ngx3_section`）接受的结果，再经 `Pair.ngx_fwd`：

- 方法是 `:method`，target 是原样的 `:path`，字段是 nginx 保留的普通字段；
- 内容是 DATA 帧拼起来的字节。源码（release-1.31.10）：`ngx_http_v2_filter_request_body` 在把字节交出去**之前**就拒绝超过声明 Content-Length 的 DATA，流结束时拒绝短于声明的体；没有 Content-Length 且头部块之后流还开着时置 `r->headers_in.chunked`，代理模块要么重新分块（`proxy_request_buffering off`），要么写缓冲后的长度。HTTP/3（`ngx_http_v3_request.c`）相同。所以完成的请求恰好是以 DATA 拼接为体的 `ngx_fwd`；没完成的是它的一个前缀，之后 nginx 结束请求并关闭上游连接。

模型 `ngx_v2_fwd sec hostv buffering part hs chunked body`：`sec` 是头部节读取器，`hs` 是解码后的字段块，`chunked` 任取（定理不依赖 nginx 何时置这个标志）。类 `ngx_v2_front sec` 的配置条件与 `Pair.ngx_front` 相同。

## 和 HTTP/1.1 客户端相比唯一新出现的轴：字段值两端的空白

nginx 的 HTTP/1.1 解析器会去掉字段值两端的空白，HTTP/2、HTTP/3 模块不去（`NgxH2.ngx_dev_edge_ws`，实测上游收到 `a:  b`）。`ReqFwdDev` 的写出类要求值已经 trim（`field_ok_ctl`），装不下这种写出。所以再放宽一次：

- `qw_ok_ws`：每个值写出来是 OWS + 已 trim 的值 + OWS，trim 后的字段满足 `ReqFwdDev.qser_ok_dev`（CTL、`slash_safe` target 都还在）；
- `qser_roundtrip_ws`：RFC 接收方（`strict_ctl`）读回的请求就是字段 trim 后的那条，停在同一字节；
- 由它重做后端的 faithful：`faithful_ws_ngx`、`faithful_ws_hap`（含 `slash_safe` target 的 twin 论证）、`faithful_ws_spec`、`tomcat_faithful_ws`（请求行偏差 D1/D2 不触发，`NgxTomcat.xreq_write_mt`）。

`ngx_h2_front_ws`、`ngx_h3_front_ws`：nginx 为它经 HTTP/2、HTTP/3 接受的任何请求写出的字节都在这个类里。证明只用到读取器的几条不变量（`sec_ok`）：方法是 token 且不是 CONNECT、`:path` 是 `slash_safe`、保留的字段名是 token、值里没有 NUL/CR/LF、Connection 被拒绝。

附带的事实：`DowngradeAgree.ser_sp` / `DowngradeChunked.ser_ch` 写 `name: value`，即值前带一个 SP，也是这个类的写出（`qw_of_sp_ok`、`qw_of_ch_ok`）。nginx 真实写的也是 `name: value`，`Pair.ngx_fwd` 的模型写 `name:value`，这个类把两种都装下了。

## 结论

| 情况 | 结论 | 定理 |
| --- | --- | --- |
| H2/H3 → nginx（默认配置）→ nginx 后端 | **无走私**（全类：CTL、两端空白、`slash_safe` target） | `pair_h2_ngx_ngx`、`pair_h3_ngx_ngx`（`pair_v2_ngx_ngx`） |
| → HAProxy 后端 | **无走私**（全类） | `pair_h2_ngx_hap`、`pair_h3_ngx_hap` |
| → 任意 RFC 9112 接收方（任意 profile） | **无走私**，target 在 `request-target` 里（与 H1 的 `pair_dev_ngx_rfc` 同条件） | `pair_h2_ngx_rfc`、`pair_h3_ngx_rfc` |
| → 任意 Tomcat 后端（`tomcat_be`：profile 模型 + D1/D2、限制、提前回应后关闭） | **无走私**，同上条件 | `pair_h2_ngx_tomcat`、`pair_h3_ngx_tomcat` |
| → Envoy（`envoy_be`） | **无走私**，值两端无空白、target 为可见 ASCII（经 `NgxTomcat.ngx_front_vis` 用 `EnvoyPair.pair_ngx_env`） | `pair_v2_ngx_env` |
| → Node.js，任意读切分、有无 `upgrade` 监听器 | **无走私**，值两端无空白、target 严格（经 `NgxNode.ngx_front_ctl`） | `pair_v2_ngx_node` |
| → Pingora | **无走私**，写出在严格文法内（经 `Pair.ngx_front`，与 H1 的 `pair_ngx_pg` 同条件） | `pair_v2_ngx_pg` |
| `proxy_request_buffering off`，流中途失败（RST、体比 Content-Length 短或长） | **无走私**：nginx 关上游连接，后端读到完整请求的前缀，截断的那条读不出 | `pair_v2_ngx_abort_ngx`（nginx 后端，任意读切分）、`pair_v2_ngx_abort_rfc` |
| 响应方向（上游一跳仍是 HTTP/1.1） | nginx 对第 i 条转发请求读到的就是后端对它的回答 | `rpair_v2_ngx_ngx`、`rpair_v2_ngx_hap`、`rpair_v2_ngx_tomcat`、`rpair_v2_ngx_node` |
| 任何 RFC 9113/9114 前端 + 检查渲染的通用翻译器（`BfClFromData`，或 `BfChunked` 且不写 trailer 节）→ 实现后端 | **无走私**，后端是 nginx、HAProxy、任意 RFC profile、任意 Tomcat 后端 | `trans_pair_h2`、`trans_pair_h2_chunked`（任意 acceptor，含 `H2Msg.accept` 与 `H3Msg.h3_accept`） |
| `proxy_set_header Content-Length 0` + upstream keep-alive，H2 POST 的 DATA 是一条完整请求 | **有走私见证**（与 H1 相同）：默认写出读成一条，配置后读成两条 | `NgxH2Witness.h2_set_cl_smuggles` |
| `proxy_pass http://b$uri`，`:path` 带 `%0D%0A` | **有走私见证**，默认配置下也成立：nginx 的 `:path` 检查只看原始字节 | `NgxH2Witness.h2_uri_var_smuggles` |
| 不检查渲染的翻译器的两条见证（`:method` 带 HTAB、带 `:path` 的 CONNECT） | nginx 的 H2/H3 读取器**都拒绝**，经 nginx 没有输入 | `NgxH2Witness.ngx_refuses_unchecked_witnesses` |
| 两端空白（`ngx_dev_edge_ws`） | 在定理覆盖内：属于 `qw_ok_ws`、不属于 `ReqFwdDev` 的类，后端读成那一条 | `NgxH2Witness.edge_ws_covered` |

「无走私」的形状与 `Pair.v` 相同：后端交给应用的请求序列是 nginx 转发序列的前缀，每个位置的方法、target、内容都相同。转发序列是任意的：一条或多条客户端连接上的流，按 nginx 复用到这条上游连接上的任意顺序。

## H2 出现在其他跳上

- **nginx 作 H2 客户端（`grpc_pass`）**：`NgxGrpc.ngx_grpc_agree` 已经证过上游 gRPC 服务器读到同一调用。H2 这一跳没有「消息在哪结束」的问题：`H2Wire.units_profile_free` 说任何两个 H2 接收方在同样的字节上解出同样的帧单元序列，边界由长度前缀决定，决策点只能把接受变成拒绝。
- **别的代理用 H2 连 nginx（HAProxy `proto h2`、Envoy `http2_protocol_options`），nginx 再降级给 H1 后端**：本文件的定理对任意字段块 `hs` 与任意 DATA 成立，不关心 H2 发送方是谁，所以 nginx 之后这一段已经覆盖；H2 那一跳同上没有分帧歧义。HAProxy、Envoy 自己的 H2 接收方（作为 H2 前端时）没有建模；它们写 H1 的一侧与客户端协议无关（HAProxy 经 HTX 到 `h1_make_*`），`ReqFwdDev.pair_dev_hap_ngx` 等定理照样适用，前提是写出满足那些定理的可检查条件。

## 剩下的缺口

- Envoy、Node、Pingora 作后端时，值两端带空白的写出没有证明（它们的 faithful 证明逐字段走各自的读取器，要再放宽一层）；表中这几行因此多了「值两端无空白」的前提。nginx、HAProxy、任意 RFC profile、Tomcat 没有这个前提。
- 体为空且流在头部块就结束时，nginx 不写 Content-Length，模型写 `Content-Length: 0`（继承自 `Pair.ngx_fwd`）；两者对任何接收方都是空体。
- 真实环境复现不在本次范围内（作为遗留问题记录）。
