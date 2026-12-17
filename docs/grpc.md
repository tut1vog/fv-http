# gRPC 的形式化语义

gRPC 跑在 HTTP/2 上，只在 H2 之上再加一层分帧。这里的模型因此是现有 H2 模型（`H2Wire`、`Hpack`、`H2Msg`、`Locality`）上的一层薄扩展：`theories/Grpc.v` 是 gRPC 消息层，`theories/NgxGrpc.v` 是 nginx `grpc_pass` 的转发模型和一致定理。依据是 grpc/grpc 的 `doc/PROTOCOL-HTTP2.md`、`doc/http-grpc-status-mapping.md`，以及 nginx 1.31.10 的 `src/http/modules/ngx_http_grpc_module.c`。

## 1. 消息层（`Grpc.v`）

| 内容 | 定义 | 说明 |
| --- | --- | --- |
| Length-Prefixed-Message | `drain`、`gdecode` | 1 字节 Compressed-Flag（只能是 0 或 1），4 字节大端长度，然后是消息本体。在 END_STREAM 处没读完的消息是协议错误（`MsgsTrunc`） |
| 流式读取 | `feed` | 每收到一个 DATA 就读出所有已完整的消息，留下没读完的前缀 |
| 请求头约束 | `grpc_read_req` | `:method POST`；有 `te: trailers`；恰好一个 `content-type`，是 `application/grpc`，后面可以跟 `+…` 或 `;…`；`:path` 是 `/服务名/方法名`，两段都非空；Compressed-Flag 为 1 的消息要求有不是 `identity` 的 `grpc-encoding` |
| metadata | `gcall.g_meta` | 除 `te`、`content-type`、`content-length`、`host` 以外的普通字段，按顺序保留 |
| 响应（客户端读法） | `grpc_read_resp` | Response-Headers、消息、带 `grpc-status`/`grpc-message` 的 Trailers；或者一个自己结束流的头部节（Trailers-Only）。判定顺序见下 |
| 响应（协议文法） | `grpc_resp_conforms` | `:status 200`、gRPC 的 Content-Type、trailer 节（或 Trailers-Only 的唯一一节）里有合法的 `grpc-status`、消息能解开、Compressed-Flag 与 `grpc-encoding` 一致 |

定理：

- `drain_app`、`feed_concat`、`feed_split_free`：流式读取逐条消息、逐个错误地等于读拼接后的内容，与 DATA 帧怎么切无关。中间方重新切分内容不改变 gRPC 读出的消息。
- `drain_limit_irrelevant`、`gdecode_limit_irrelevant`：这一层唯一的决策点（接收方的最大消息长度）只能拒绝，不能移动消息边界。这对应 `H2Wire.frames_limit_irrelevant`。
- `grpc_server_profile_free`：从连接上的字节到 gRPC 调用的整条栈（帧大小、padding 校验、HPACK 两个决策点、消息层四个决策点、消息长度上限）都只决定接受与否：两个 gRPC 服务端如果都接受同一串字节，读出同一个调用。
- `grpc_read_resp_filter`、`grpc_read_resp_rechunk`：响应的读法只看 `:status`、`content-type`、`grpc-status`、`grpc-message`、`grpc-encoding` 这几个名字，以及 DATA 的拼接（和「有没有 DATA 帧」）。

响应读法的判定顺序（2026-12 按外部评审 F03、F06 修订）：

1. 没有唯一的 `:status`：协议错误（`None`，客户端报 INTERNAL）。
2. Content-Type 不是 gRPC 的：不是 gRPC 响应，按 `http-grpc-status-mapping.md` 用 HTTP 状态合成状态码（`non_grpc_ctype_synthesized`）。Trailers-Only 和带头部的响应一样检查 Content-Type（修订前 Trailers-Only 不查）。
3. 携带状态的那一节（Trailers-Only 就是头部节本身，否则是 trailer 节）里有合法的 `grpc-status`：就用它，不管 HTTP 状态是什么（`grpc_status_wins_trailers_only`、`grpc_status_wins_trailers`）。映射表文档原文是 "If grpc-status was provided, it _must_ be used"；修订前 `:status` 不是 200 时直接查表。
4. 没有 `grpc-status`：查映射表，200 也查，得 UNKNOWN（`missing_status_uses_table`、`ok_without_status_is_unknown`）；修订前这里返回协议错误。流结束时没有 trailer 节也属于这一类。
5. `grpc-status` 重复或不是数字、消息解不开、Compressed-Flag 为 1 而响应头里没有非 identity 的 `grpc-encoding`（`compressed_response_needs_encoding`）：协议错误。

第 2 步排在第 3 步之前是**客户端兼容策略**，不是 gRPC 文档规定的顺序（外部复审 R03）。`http-grpc-status-mapping.md` 只按有没有 `grpc-status` 分情况（"This table is to be used _only_ for clients that received a response that did not include grpc-status. If grpc-status was provided, it _must_ be used"），没有提 Content-Type；`PROTOCOL-HTTP2.md` 说实现应预期「非 200 的状态码以及各种非 gRPC 的 content-type」并合成状态，也没有说两者冲突时谁优先。模型取的读法是：Content-Type 不是 `application/grpc` 时整条响应当作非 gRPC 响应（例如中间代理生成的错误页），即使带了 `grpc-status` 也合成。因此 `grpc_status_wins_trailers_only`、`grpc_status_wins_trailers` 都以 `grpc_ctype = true` 为前提，`non_grpc_ctype_synthesized` 不看 `grpc-status`。按字面读映射表文档（先看 `grpc-status`）的实现，只在「非 gRPC Content-Type 却带合法 `grpc-status`」这一类响应上给出不同的状态码，接受与否不变。

### 整条响应流：先是 HTTP/2 响应，再是 gRPC 响应（外部复审 T03）

`grpc_client` 读的是一条流上的事件（头部节、DATA、RST_STREAM），它是两层读法的组合（`grpc_client_factors`）：

1. `h2_resp_stream`：HTTP/2 客户端对这条响应流的读法。头部节的阶段由 `H2Resp.resp_headers` 决定（1xx 跳过，101 和带 END_STREAM 的 1xx 畸形，终响应之后的头部节必须结束流）；不结束流的头部节到达时就检查 `:status` 投影与 §8.2 字段规则（`h2_section_ok`）；流结束时整条响应交给 `H2Resp.accept_resp`，请求方法取 `POST`（gRPC 的调用只用 POST）。结果是完整且合法的响应 `HrOk`、复位 `HrReset`、畸形 `HrMalformed`、尚未结束 `HrOpen`。
2. `grpc_of_h2`：gRPC 对这个结果的读法：`HrOk` 交给 `grpc_read_resp`，复位按 `rst_to_grpc` 映射，畸形报 INTERNAL。

第三轮复审指出，修订前 `grpc_client` 只用了 `resp_headers` 的阶段判定，trailer 里的伪头字段（RFC 9113 §8.3）、响应里的请求伪头字段、§8.2 的字段规则、Content-Length 与 DATA 不符（§8.1.1）都没有检查，`client_follows_h2resp` 只说明「H2 状态机拒绝的头部节 gRPC 也拒绝」。现在 `grpc_status_is_h2_valid` 给出复审要的方向（第四轮复审 U05 后统一的表述：**gRPC 客户端读出的状态，若不是由 RST_STREAM 映射而来，就对应于所选 H2 profile `p` 下 `H2Resp.accept_resp` 接受的完整 HTTP/2 响应**；它不直接说「该响应符合 RFC 9113」，后者还依赖 `p` 是否落在 RFC 允许的 profile 内，以及 `accept_resp` 对 RFC 的忠实程度，这两点属于规范层，靠需求审计与独立用例支撑，见 `docs/assurance.md`）：读出状态，就说明这条流是 `H2Resp.accept_resp` 接受的完整响应（且状态就是 `grpc_read_resp` 读出的），或是带映射码的 RST_STREAM。H2 的规则是复用而不是重写，gRPC 这一层没有它们的副本。`grpc_client` 因此多了一个参数：HTTP/2 消息层的 profile（xcheck 驱动用最严格的 `grpc_h2_profile`，即 `H2Msg.p_strict`）。

结果分四种：`GStatus`、`GMalformed`、`GNoStatus`（流已结束但没有状态：STREAM_CLOSED 复位）、`GPending`（流尚未结束）。第三轮复审（T04）前后两者是同一个 `GNoStatus`；现在 `grpc_pending_iff`、`grpc_no_status_iff` 分别刻画它们，`grpc_pending_no_end` 说等待中的客户端没有见过结束流的事件，`grpc_final_is_final` 说 `GPending` 以外的结果不会被后来的事件改变。取消、超时、截止时间仍不在模型里。

两点取舍：响应在流结束前被复位时，只检查已到达头部节的字段规则，Content-Length 一致性无从检查；`HrOk` 之后的 RST_STREAM 不影响读法（`H2Resp.rst_keeps_complete`）。

`conforming_response_reports_sent_status`：合乎文法的响应，客户端读出的就是服务端发的状态，不会走合成。三层分开建模：文法（`grpc_resp_conforms`）、客户端读法（`grpc_read_resp`）、对非 gRPC 响应的合成（`synth`）。

近似：消息本体保持为字节，不解 Protocol Buffers；压缩只建模 Compressed-Flag 与 `grpc-encoding` 声明是否一致，不建模具体算法和「每条消息独立压缩上下文」；`grpc-message` 在 `r_message` 里保持线上的字节，`grpc_message_text` 给出百分号解码后的文本；`grpc-timeout`、`grpc-accept-encoding` 等可选请求头当普通 metadata 处理；请求方向的 trailer 节不参与读法。

适用范围（外部评审 F05、6.5、6.6）：

- metadata 是过滤后的原始 HTTP 字段序列：`-bin` 的 base64 解码、重复 metadata 的合并语义、应用层看到的 metadata 都没有建模，所以「读出同一个 `gcall`」是原始字段层面的相等，不是应用层语义等价。
- `grpc_server_profile_free` 的 HPACK 解码从新连接的空动态表开始；连接中途、带任意历史压缩状态的版本是 `grpc_server_st_profile_free`（`Hpack.v` 的 `pipeline_st`）。两者都只看一条流，不是整条多路复用连接，也不覆盖整个 RPC 生命周期。

## 2. nginx `grpc_pass`（`NgxGrpc.v`）

默认配置：没有 `grpc_set_header`、`grpc_hide_header`，`grpc_pass_request_headers on`，location 里没有 URI 改写。

请求方向（`ngx_http_grpc_create_request`、`ngx_http_grpc_body_output_filter`）：

- 伪头部依次是 `:method`、`:scheme`（grpcs:// 为 https，否则 http）、`:path`（`r->unparsed_uri`，对 H2 客户端就是原来的 `:path`）、`:authority`（`grpc_pass` 的主机）；
- 模块自己的头：`Content-Length: $content_length`、`TE: $grpc_internal_trailers`（客户端第一个 TE 忽略大小写包含子串 "trailers" 时为 "trailers"），以及值为空、因此被去掉的 Host、Connection、Proxy-Connection、Transfer-Encoding、Keep-Alive、Expect、Upgrade；
- 然后是 nginx 保留下来的客户端字段，去掉上面九个名字；
- 内容原样转发，DATA 帧大小由缓冲区和流控窗口决定；客户端的 trailer 节不转发。

响应方向（`ngx_http_grpc_process_header`、`ngx_http_grpc_filter`、`ngx_http_v2_header_filter`）：头部节自己结束流时，nginx 也用一个结束流的头部节回应（Trailers-Only 保持不变）；否则依次转发头部节、DATA、trailer 节；没有 trailer 节时用空 DATA 加 END_STREAM 结束。但只要上游的 Content-Length 是 0（且没有配置 `add_trailer`），H2 头部过滤器就在头部节上结束流。

定理与见证：

| 名字 | 内容 |
| --- | --- |
| `ngx_grpc_agree` | 一个 RFC 9113 接收方接受、并读成 gRPC 调用的请求，如果 nginx 也接受，那么 nginx 后面的 gRPC 服务端用同一个 H2 profile 接受转发出去的请求，读出同样的路径、content-type 和消息（不论 nginx 怎么切 DATA），metadata 恰好少了 `ngx_passes` 不放行的那些 |
| `ngx_grpc_agree_clean` | 没有被丢的 metadata 时，读出的调用完全相同 |
| `ngx_drops_underscore_meta` | gRPC 允许 metadata 名里有 `_`；24 个 RFC profile 都接受，nginx 的 H2 接收方（`underscores_in_headers off`）丢掉它 |
| `ngx_drops_expect_meta` | `expect` 是合法的 metadata 名，H2 下没有含义（nginx 自己在 H2 上也不理会 Expect），`grpc_pass` 照样去掉 |
| `ngx_no_te_no_call` | 没有 `te: trailers` 的请求不是 gRPC 调用，nginx 不会凭空补上 |
| `ngx_te_substring` | TE 规则是忽略大小写的子串查找：HTTP/1.1 客户端的 `TE: xtrailers` 到上游变成 `te: trailers`，而 RFC 9113 §8.2.2 只允许 "trailers" 本身 |
| `ngx_grpc_resp_agree` | 上游响应没有 Content-Length 时，nginx 后面的客户端读出上游发出的状态码、消息和 messages |
| `ngx_cl0_drops_status` | 上游发 `content-length: 0` 再发带 `grpc-status: 0` 的 trailer 节：直连的客户端读出 OK，nginx 后面的客户端只收到一个结束流、没有 grpc-status 的头部节，按映射表读成 UNKNOWN（修订前模型记为协议错误、报 INTERNAL；两种读法下都不是 OK） |
| `ngx_trailers_only` | Trailers-Only 原样通过 |

证不出来的地方就是上面的见证：metadata 一致需要 `ngx_passes` 这个前提，响应一致需要「上游没有 Content-Length」这个前提，两处都有具体反例。

### 实测

`validation/nginx-grpc/run.py` 在编译出的 nginx 1.31.10 上逐条复现上面的见证：前面是 `grpc_pass`，后面是用 `h2` 包写的假 gRPC 服务端，客户端走 h2c（和一条 HTTP/1.1 请求）。CI 里跟 `validation/nginx-h2h3` 一起跑。2026-12-15 的结果：

| case | theorem | as modelled | observed |
| --- | --- | --- | --- |
| x-id: 7, body in 3 DATA frames | `ngx_grpc_plain` / `ngx_grpc_resp_agree` | yes | 服务端字段 `:method :scheme :path :authority te content-type x-id`，内容一致；客户端 trailers `grpc-status: 0` |
| metadata x_id: 7 | `ngx_drops_underscore_meta` | yes | 服务端没有 `x_id` |
| metadata expect: x | `ngx_drops_expect_meta` | yes | 服务端没有 `expect` |
| HTTP/1.1 client, TE: xtrailers | `ngx_te_substring` | yes | 服务端 `te: trailers` |
| Trailers-Only, grpc-status 12 | `ngx_trailers_only` | yes | 客户端的头部节结束流，带 `grpc-status` |
| upstream content-length: 0 then trailers grpc-status 0 | `ngx_cl0_drops_status` | yes | 客户端的头部节结束流，没有 `grpc-status`，没有 trailers |

## 3. 不在这次范围内（后续工作）

- **gRPC-Web**（Envoy 的 `grpc_web` 过滤器等）：HTTP/1.1 或 H2 上的 `application/grpc-web(-text)`，trailers 编进内容里（标志位 0x80 的帧），`-text` 还有 base64。它在 H1、gRPC-Web 和 gRPC 之间转换，正是容易出现「两边读法不一致」的地方，和已经证过的 H2 降级同一类问题。
- **Envoy 的 JSON 转码**（`grpc_json_transcoder`）：HTTP/1.1 + JSON 到 gRPC + protobuf 的映射，需要 protobuf 的语义和 HTTP 规则（`google.api.http`）的模型。
- **nginx 的 HTTP/1.1 客户端**：除了 TE 规则，内容按 `Stream` 的读法到达，再按字节转发；没有给出组合定理。
- **配置**：`grpc_set_header`、`grpc_hide_header`、`grpc_pass_request_headers off`、rewrite 改写后的 `:path`（`valid_unparsed_uri` 为 0 时 nginx 转义 `r->uri`）。
- **响应方向的 HTTP/1.1 客户端**：trailer 只在 chunked 编码里能发出去，`grpc-status` 怎么到达客户端没有建模。
