# 响应方向的组合无走私：响应队列投毒与响应拆分

`theories/RPair.v`、`theories/RPairImpl.v`、`theories/RespWriters.v`、`theories/RPairs.v`。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh`）。

## 要证的是什么

请求方向的配对定理（`Pair.v`、`PingoraFwd.v`、`NgxNode.v`、`NgxTomcat.v`）说：后端从连接上读出的请求，逐个位置就是前端转发的请求（一个前缀）。这只是一半。后端在同一条连接上回响应，前端用**自己的**响应解析器读，并按 RFC 9112 §9.2 把读到的第 i 个最终响应配给第 i 个未完成的请求。如果前端在后端没结束的地方结束一个响应（或者反过来），从那以后第 i 个响应就不是第 i 个请求的回答：响应队列投毒、响应拆分都是这一半出了错。

响应方向要证的是：**前端读到的第 i 个响应，正是后端为它转发的第 i 个请求写出的那个响应**，状态码和内容相同，停在后端写完的那个字节；前端读到的响应个数不超过请求数，多出来的字节不会被当成响应。

## 结构

| 层 | 定义与定理 | 说明 |
| --- | --- | --- |
| 写出 | `RPair.rwrite`、`rw_ok` | 后端写出的一个响应：`FwdSer.oser`（无内容、Content-Length、chunked、读到关闭四种分帧），加上它回答的请求方法。`rw_ok`：分帧字段与分帧一致（`ofr_ok`），元素符合严格文法，状态码 200–999，请求不是 CONNECT，Transfer-Encoding 要么没有要么恰为一个 `chunked` |
| 读取 | `RPair.rreader`、`rfaithful` | 前端读一个响应：状态码、内容、剩下的字节、是否复用连接。`rfaithful`：在一个 `rw_ok` 响应后接任意字节上，要么拒绝，要么恰好读出那个状态码与内容并停在它的结尾 |
| 一条连接 | `RPair.rd_stream`、`rd_stream_prefix`、`rd_stream_bounded` | 按未完成请求的顺序逐个读，遇到拒绝或不复用就停。前端读到的序列是后端写出序列的前缀；个数不超过请求数 |
| 两个方向合起来 | `RPair.exchange_pair_of`、`exchange_pair` | 接上任何请求方向的配对定理：后端应用 `serve` 不论怎么回答，只要每个回答都是 `rw_ok` 且回答的是它收到的那个方法，前端读到的第 i 个响应就是 `serve` 对第 i 个转发请求的回答。后端在读到关闭定界的回答之后关闭连接（`upto_close`） |
| RFC 客户端 | `RPair.rd_spec`、`rfaithful_spec` | 任何 RFC 响应 profile 都是忠实的读者 |

## 前端（读者）

| 实现 | 读者 | 忠实性 | 依据 |
| --- | --- | --- | --- |
| nginx 1.31.10 | `rd_ngx` | `rfaithful_ngx` | `NgxRespAgree.ngx_resp_agree`；HTTP/0.9 回退在写出的状态行上不会触发（`srun_oser`）；上游一个字节都没发就关闭时 nginx 报错（`ngx_http_upstream_process_header`） |
| HAProxy 3.5.0 | `rd_hap` | `rfaithful_hap` | `HapResp.hap_resp_agree` |
| Pingora 0.9.1 | `rd_pg` | `rfaithful_pg` | `PingoraRespAgree.pg_resp_agree`；`te_consistent` 由 `rw_ok` 的 Transfer-Encoding 条件给出（定理的前提改为关于 RFC 读出的字段，证明不变） |
| Node.js 26.15.0（llhttp 客户端） | `rd_node` | `rfaithful_node` | `LlhttpResp.node_resp_agree`；CONNECT 与非纯 token 的 TE 两个例外都被 `rw_ok` 排除 |
| 任意 RFC profile | `rd_spec` | `rfaithful_spec` | `FwdSer.oser_roundtrip`、`Resp_mono` |

## 后端（写出器）

| 实现 | 写出器 | 定理 | 条件 |
| --- | --- | --- | --- |
| nginx（转发上游响应给客户端） | `NgxW.ngx_rw`、`ngx_writes` | `NgxW.ngx_writes_ok` | `NgxFwd.ngx_fwd_no_split` 的前提 |
| HAProxy | `HapW.hap_writes` | `HapW.hap_fwd_rw`、`hap_writes_cover` | `HapFwd.hap_fwd_no_split` 的前提；HEAD、304 上 HAProxy 会写 `transfer-encoding: chunked`，这是 `rw_ok` 允许 TE 出现在无内容响应上的原因 |
| Node.js 26.15.0 `ServerResponse` | `node_write`、`node_writes` | `node_writes_ok` | 应用设置的分帧字段**诚实**（`node_honest`）：没有，或一个等于实际写出长度的 Content-Length，或恰为一个 `Transfer-Encoding: chunked` |
| Tomcat 11.0.30 `Http11Processor.prepareResponse` | `tc_write`、`tc_writes` | `tc_writes_ok` | 应用写出的字节不少于它宣告的长度；应用不自己设置 Transfer-Encoding |

Node 与 Tomcat 的写出器是新补的模型，依据源码：

- Node（`lib/_http_server.js`、`lib/internal/http/outgoing.js`）：HEAD、204、304 不写内容（`_hasBody = false`，写入被丢弃）；应用没设置分帧字段时，整个内容交给 `end()` 的写 Content-Length，否则写 `Transfer-Encoding: chunked`，每次非空写入一个 chunk；应用设置了 Content-Length 时原样写出，内容照写，**不检查两者是否一致**（`strictContentLength` 默认关闭）；应用设置了 Transfer-Encoding 时，值匹配 `/(?:^|\W)chunked(?:$|\W)/i`（`re_chunked`）就做 chunked 编码（204、304 除外），否则原样写。
- Tomcat（`java/org/apache/coyote/http11/Http11Processor.java`、`filters/IdentityOutputFilter.java`、`org/apache/coyote/Response.java`）：204、205、304 与 HEAD 不写内容（VOID 过滤器；205 写 `Content-Length: 0`）；已知长度（`setContentLength`，或以头部设置的 Content-Length，`checkSpecialHeader` 把它变成同一件事）写成 Content-Length，IDENTITY 过滤器**丢掉超出长度的写入**；否则 HTTP/1.1 上用 chunked，应用设置了 `Connection: close` 时读到关闭定界。

## 组合

`RPairs.v`，结论都是 `reads_answers`：前端读到的是后端对各个转发请求的回答的前缀。

| 前端 → 后端 | 定理 | 请求方向依据 |
| --- | --- | --- |
| nginx → HAProxy | `rpair_ngx_hap` | `Pair.pair_ngx_hap` |
| HAProxy → nginx | `rpair_hap_ngx` | `Pair.pair_hap_ngx` |
| nginx → nginx | `rpair_ngx_ngx` | `Pair.pair_ngx_ngx` |
| HAProxy → HAProxy | `rpair_hap_hap` | `Pair.pair_hap_hap` |
| Pingora → nginx | `rpair_pg_ngx` | `PingoraFwd.pair_pg_ngx` |
| Pingora → HAProxy | `rpair_pg_hap` | `PingoraFwd.pair_pg_hap` |
| Node（`http.request`）→ nginx | `rpair_node_ngx` | `NgxNode.pair_node_ngx` |
| nginx → Node | `rpair_ngx_node` | `PingoraFwd.pair_ngx_node` |
| HAProxy → Node | `rpair_hap_node` | `PingoraFwd.pair_hap_node` |
| Pingora → Node | `rpair_pg_node` | `PingoraFwd.pair_pg_node` |
| nginx → Tomcat | `rpair_ngx_tomcat` | `NgxTomcat.pair_ngx_tomcat` |
| 任意 RFC 客户端 → 任意忠实后端 | `rpair_rfc_reader` | `ReqFwd.be_stream_prefix` |

## 见证

- **Node 应用写错 Content-Length 会投毒响应队列**（`node_cl_poison`）。应用为第一个 GET 设置 `Content-Length: 0`，却写出一段本身是完整响应的内容（`HTTP/1.1 200 OK`、`Content-Length: 4`、`evil`）；第二个回答是正常的 `real`。严格的 RFC 客户端、nginx、HAProxy、Node 的 llhttp 客户端都把第二个请求的回答读成 `evil`，应用真正的第二个回答留在连接上，会被配给再下一个请求。`node_cl_pg_stops`：Pingora 不受影响，它只在响应之后缓冲区里没有剩余字节时才复用上游连接，所以读完第一个回答就丢掉连接。所以 `node_honest` 这个前提不能去掉。
- **同样的错误在 Tomcat 上无害**（`tc_cl_truncates`）：IDENTITY 过滤器丢掉超出长度的字节，前端读到的正是 Tomcat 想发的两个回答。
- 已有的响应方向偏差在组合里的位置：nginx 把带 Content-Length 的 100 当成最终响应（`NgxResp.ngx_resp_dev_1xx`、`NgxFwd.ngx_fwd_dev_1xx_split`）需要上游违反 RFC 发 1xx 内容；nginx 转发 204 时保留上游 Content-Length（`NgxFwd.ngx_fwd_dev_204_cl`），HAProxy 在前时直接拒绝（`HapResp.hap_resp_lim_204_cl`），在组合里是拒绝而不是错位。

## 范围与未覆盖

- 只讲最终响应（200–999）。1xx 中间响应在 RFC 前端与 `rser` 写出器之间的配对见 `ExpectResp.resp_pair`；实现级的 1xx 配对没有一般定理：nginx 把 101、103 以外的 1xx 当最终响应读（偏差），HAProxy、Pingora 跳过 1xx；后端什么时候发 1xx 没有对每个后端建模。
- CONNECT 与 101 隧道不在这里，见 `Tunnel.v`。
- Tomcat 应用写出的字节**少于**宣告长度时的行为没有建模（`IdentityOutputFilter.end()` 不检查剩余长度，是否关闭连接取决于上层，未核实），`tc_ok` 把它列为前提。应用自己设置 Transfer-Encoding 时 Tomcat 不拦截，也列为前提。
- Node 应用设置 `Transfer-Encoding: chunked, gzip` 时 Node 做 chunked 编码，RFC 客户端按「chunked 不是最后一个编码」读到关闭；这不是错位而是卡住，未写成定理。
- 前端的「是否复用连接」只用来停止读取；它与后端是否关闭连接是否一致不影响上面的结论（后端关闭后没有字节可读）。
