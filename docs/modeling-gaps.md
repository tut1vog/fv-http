# HTTP 形式化语义的建模缺口清单

本文汇总 fv-http 目前**没有建模、或只建了一半**的地方，覆盖 HTTP/1.1、HTTP/2、HTTP/3、转发与代理改写、连接状态、缓存，以及各实现 profile 与实现证明（nginx、HAProxy、curl、Pingora、Envoy、Node.js、Tomcat）。基线是 main `101576a`（#93）。

每一条都回到仓库里核对过：定理是否存在用 `grep` 查过 `theories/`，文档里的说法与当前代码不一致的，以代码为准，并在第七节单独列出。每条写三件事：**缺什么**、**影响哪些定理或攻击**、**出处**（仓库里的文件、定理或文档章节）。

优先级的含义：

- **P0**：挡住一整族已知攻击的定理级覆盖。不补，这一族在模型里「构造不出来」，而不是「被证明不可能」。
- **P1**：已有的结论覆盖面不够：某个实现、某个方向、某个版本没有定理，或者定理和 C 代码之间还隔着人工核对。
- **P2**：词汇、RFC 层的细节、范围外条目里与攻击沾边的部分，以及文档同步。

## 总表

| # | 缺口 | 优先级 | 主要影响 |
| --- | --- | --- | --- |
| 1 | 内容分帧的偏差词汇 `BodyDev`（CL.0 / 0.CL / H2.0），以及「回应但不关闭、不读内容」 | P0 | Kettle 第 5、6 类；`pair_*` 前提 4 |
| 2 | 连接级 profile：读法随连接上的位置变化 | P0 | first-request validation/routing、double desync；`RouteAgree`；`pair_*` 前提 5 |
| 3 | 时间维度：超时后仍复用连接 | P0 | pause-based desync；`pair_*` 前提 7 |
| 4 | HTTP/1.1 的 Expect/100-continue 与早响应（请求与响应方向交错） | P0 | Kettle 第 7、8 类；`pair_*` 前提 6 |
| 5 | 带偏差的请求发送器（`qser` 只写严格文法） | P0 | `Pair.ngx_ctl_value_uncovered`、`hap_target_byte_uncovered`；`pair_*` 前提 2 |
| 6 | ~~降级（H2/H3 → H1）只有算例，没有正面的一般定理；H3 → H1 没有组合；路由候选见证没构造~~ 已补（`DowngradeAgree.v`）；剩 `BfChunked` | P0 | `Downgrade.TransAgree`、`RouteAgree`；`docs/h2-h3-design.md` §7 |
| 7 | 隧道：CONNECT、Upgrade/101 之后的字节流 | P1 | `pair_*` 前提 3；Node D16/D18；Pingora S3/S4；WebSocket 类走私 |
| 8 | 「读」的粒度：TCP 分段、跨缓冲区续读 | P1 | Node D16、curl N1/G9、nginx 桥接的续读 |
| 9 | 代理改写的语义面：URI 规范化、Host 改写、路由；Pingora 没有转发模型（Envoy 有读源码写出的 `env_fwd`） | P1 | V-H/H-V、Host 路由分歧；配对定理只覆盖 nginx/HAProxy |
| 10 | 有 profile 但没有定理（或定理不全）的实现与方向 | P1 | Envoy、Tomcat（没有代码级工具链；在 profile 模型上的定理已补：`NgxTomcat.v`、`EnvoyReq.v`/`EnvoyPair.v`）；~~HAProxy trusted、Pingora 响应、curl 整个响应、Node 客户端~~ 已补，见正文 |
| 11 | HTTP/2、HTTP/3 的实现覆盖只有 nginx、HAProxy、Envoy 接收方的一部分，HAProxy、Envoy 没有实测 | P1 | `NgxH2`、`NgxH3`、`HapH2`、`EnvoyH2`；H2 降级的实现侧 |
| 12 | 实现证明（模型与 C 代码）的未接部分 | P1 | nginx、HAProxy、curl、Node、Pingora 的可信基 |
| 13 | 缓存：~~实现侧只有存储判定~~、~~缓存键与源站读法的一致~~、~~Vary~~（已补，见正文）；缓存与 desync 的组合；实测 | P1 | 缓存投毒、缓存欺骗；`NgxCache`、`HapCache` |
| 14 | schema 词汇缺口（各 profile 文档的 G 表汇总）。字段节、chunk 行的新偏差，请求行偏差的语义（`XReqLine.v`），Envoy/Node/Pingora/curl 的限制取值已补；剩组合的 `XReq`、请求行分隔字节类、状态行、交换层、连接保持等 | P2 | 各实现的偏差只能写在文字里 |
| 15 | RFC 层 H1 规约的遗留缺陷（V10–V13 与拒绝分支已处理；V6 已收紧到行内死前缀、chunk 内容、头部收齐前的语义检查与响应方向；V8 残留未处理） | P2 | `Allowed` 的等待分支 |
| 16 | 范围外条目里与攻击沾边的部分；H2/H3 的永久近似 | P2 | 需求表 |
| 17 | ~~文档与代码不同步的地方~~（已同步） | P2 | 阅读者会被误导 |
| 18 | gRPC：消息层与 nginx `grpc_pass` 已补（`Grpc.v`、`NgxGrpc.v`，`docs/grpc.md`）；gRPC-Web、Envoy JSON 转码、nginx 的 H1 客户端组合与配置项未做 | P1 | 做 H1/gRPC-Web/gRPC 转换的代理（Envoy `grpc_web`、`grpc_json_transcoder`）上的读法分歧 |

---

## 一、P0：挡住已知攻击族的缺口

### 1. 内容分帧的偏差词汇 `BodyDev`

**缺什么。** `theories/Deviation.v` 的偏差词汇只有 chunk 行与 trailer（`ChunkDev`：`ext_skip`、`trailer_skip`、`size_limit`）和字段节（`HeaderDev`：`ignore_bad_names`、`cr_run`、`trim_sp_only`）。内容分帧这一步（挂载点 `Spec.ReqBody`）没有任何偏差词汇，`grep BodyDev theories/` 为空。至少要能表达：

- 无条件忽略 `Content-Length`（CL.0、H2.0）；
- 按状态码或处理路径决定读不读内容（CL.0 多发于错误响应、重定向、静态文件）；
- 对 GET/HEAD/OPTIONS 不读内容；
- 把 `Content-Length` 读成 0（0.CL）。

同一个缺口的另一半在连接模型里：`Stream.stop` 只有 `SClose`、`SReject status`（回应**并关闭**）、`SWait` 三种结局。「回一个错误或重定向、不读内容、连接照常保持」这种 CL.0 的典型行为表达不了。Tomcat 的 G5（应用不读体时先回 200，体的错误只导致之后关闭）是同一形状。

**影响。** `Kettle.cl0_needs_a_deviation` 已证在 CL.0 载荷上任何 RFC profile 的读法唯一，`Kettle.zero_cl_stream_takes_two` 已证把 CL 读成 0 时 `stream` 取出两条请求。所以这一族的分歧只能来自偏差，而偏差无处挂载。`Pair.pair_ngx_hap` 等四条配对定理因此说不了 CL.0：不是证明了不可能，而是模型里构造不出来。

**出处。** `docs/pair-nginx-haproxy.md` 前提 (4)；`docs/kettle-mapping.md` 第 5、6 类与扩展顺序第 1 条；`docs/tomcat-profile.md` G5；`theories/Stream.v` 的 `stop`。

> **状态：已补上 CL.0/0.CL**（`theories/BodyDev.v`）。偏差是请求头上的谓词 `bd_skip`（方法、target → 不读 Content-Length 宣告的内容），覆盖无条件（`cl0_all`）、按方法（`cl0_methods`）、按路径（`cl0_paths`，即错误页、重定向、静态文件）三种形状；只在 Content-Length 分帧上生效。`XReq` 是带偏差的 `Req`，`xreq_rfc` 证明无偏差时二者相同。「回应但不关闭」用剩余输入表达：偏差生效时请求以空内容被接受，连接从头部结束处接着读（`cl0_xreq_leaves_prefix`），不需要给 `Stream.stop` 加新结局。配对：`faithful_xspec`、`pair_ngx_xspec`（偏差不生效或没有内容时配对定理成立），`cl0_backend_smuggles` 与 `cl0_backend_not_prefix` 证明这个条件不能去掉（nginx 在前、CL.0 后端在后，Kettle 载荷让后端读到 nginx 从未转发的 `GET /evil`），`zero_cl_hops_disagree` 是 0.CL 形状。H2.0（前端降级时忽略 CL）属于第 6 条降级。Tomcat G5 的「先回 200、体错误之后才关闭」仍未建模，它要第 4 条的响应方向。

### 2. 连接级 profile

**缺什么。** `Stream.stream p x` 对整条连接用同一个 `Profile`；`ReqFwd.be_stream` 对一条后端连接上的每个请求用同一个后端函数。没有「已处理请求数（或上一个请求的结果）→ profile」这个维度。

**影响。**

- first-request validation / first-request routing（只校验或只按 Host 路由第一条请求）、double desync（后一个请求的读法依赖前一个）都需要它。
- `Downgrade.RouteAgree` 只有定义，没有任何实例或证明，只有平凡的 `trans_agree_gives_route`；路由分歧要靠这一维才能陈述。
- `docs/pair-nginx-haproxy.md` 第三节记下的 Host 处理相反（nginx 转发时把 Host 换成 `$proxy_host`，HAProxy 保留客户端的 Host）在分帧层无害，在路由层要靠这一维才能写成定理。
- 响应方向也受影响：请求被走私后，前端按自己发出的请求去配后端的响应（响应队列错位）。`RStream` 按未完成请求顺序读响应，`be_stream` 读请求，两者没有接成一个「请求流 + 响应流」的联合模型。

> **状态：联合模型已补上**（`theories/RPair.v`、`RPairs.v`，见 `docs/pair-response.md`）。`exchange_pair_of` 把请求方向的 `be_stream` 前缀与响应方向的 `rd_stream` 接起来：前端读到的第 i 个响应就是后端对第 i 个转发请求的回答；十一个实现组合各有定理（`rpair_*`），Node 应用写错 Content-Length 的投毒见证是 `RespWriters.node_cl_poison`。仍未做：1xx 中间响应的配对、按位置变化的后端（`ConnState`）与响应方向的组合。

**出处。** `theories/Stream.v`、`theories/ReqFwd.v`（`be_stream`）、`theories/Downgrade.v:566`（`RouteAgree`）；`docs/pair-nginx-haproxy.md` 前提 (5)；`docs/kettle-mapping.md` 第 6、9 类。

> **状态：已补上主体**（`theories/ConnState.v`）。`cstream`、`be_cstream` 按连接上的位置取 profile 或后端（`cstream_const`、`be_cstream_const`：常数排程即原定义）。`cstream_comparable`：任意两种 profile 排程在边界上都不分歧，所以 first-request validation 一类只能经由偏差起作用；`be_cstream_prefix_on`、`pair_ngx_xspec_sched` 把配对定理推广到按位置变化的后端，`position_decides_cl0` 给出同一条转发请求排第一时安全、排第二时走私 `GET /evil` 的排程（double desync 的形状）。路由：`route_each`、`route_first`，`route_first_ok` 刻画二者何时一致，`first_request_routing` 是反例。仍未做：`Downgrade.RouteAgree` 的实例（归第 6 条降级），以及请求流与响应流的联合模型（响应队列错位，要第 4 条的响应方向）。

### 3. 时间维度

**缺什么。** 模型里没有时间。`Stream.stream_wait_is_real` 说明 `SWait` 代表输入里确有不完整的请求，但「等到超时之后」没有表示。RFC 9112 §6.3（需求表 #68）要求接收方把超时的报文视为不完整**并关闭连接**，所以「超时后仍复用」是对一条 MUST 的违反，本可以陈述为偏差，现在只能用「不完整后仍继续读」近似。

**影响。** pause-based desync（Varnish CVE-2022-23959、Apache CVE-2022-22720）。需求表把 RFC 9112 #92（收到不完整请求时是否先回错误）标为范围外，也是这一维缺失的结果。

**出处。** `docs/pair-nginx-haproxy.md` 前提 (7)；`docs/kettle-mapping.md` 第 9 类；`docs/rfc-requirements.md` RFC 9112 #68、#92。

> **状态：已补上**（`theories/ConnState.v`）。`tstream` 读分段到达的连接，段与段之间是超过超时的停顿：空缓冲上的停顿是空闲连接，不影响；不完整请求上的停顿，RFC 接收方关闭（RFC 9112 §6.3），偏差 `reuse_after_timeout` 则把已有头部的请求当作无内容应答并从头部结束处接着读。`tstream_rfc_prefix`、`tstream_rfc`：RFC 接收方有停顿时读到的是无停顿时的前缀（停顿只会提前结束连接，不会增加或移动请求）；`pause_desync`：带偏差时 Kettle 载荷在头部后停顿一次，就读出 `GET /evil`。#92（不完整时是否先回错误）仍按范围外处理：模型只区分关闭与否，不建模关闭前的响应。

### 4. HTTP/1.1 的 Expect/100-continue 与早响应

**缺什么。** 发送侧已经有：`Server.server_ok` 的 1xx 规则（Expect + Upgrade 时先 100 再 101），`Sender.on_expect`（源服务器对 100-continue 立即回应），`ClientReq.client_ok`（100-continue 只用于有内容的请求）。缺的是攻击依赖的那一半：**请求方向与响应方向在同一条 H1 连接上的交错**，特别是「前端把非 100 的最终响应读成不用再读内容了」。`EarlyResponse.v` 只在 HTTP/2、HTTP/3 的流状态机上证了早响应（`early_final_response_is_allowed`、`early_answer_is_the_late_answer`），H1 没有对应物，`stream` 只读请求方向。

需求表把 RFC 9110 §10.1.1 的八条（#204–#207、#209、#211、#213、#215）标为「范围外：Expect 的等待时机」，RFC 9112 §9.5 的 #114、#115（客户端发内容时监视错误响应、看到错误响应后停止发送）标为「范围外：连接管理策略」。它们正是这一类攻击的条款。

**影响。** 2025 年的 Expect 类 desync（T-Mobile、GitLab、Akamai CVE-2025-32094）与早响应 gadget；Node.js 的 417（`docs/node-profile.md` 限制表：417 后下一条请求照常回答）、Tomcat 的 `OPTIONS *` 先回答后读体（偏差 D4）在模型里都没有位置。

**出处。** `docs/kettle-mapping.md` 第 7、8 类与扩展顺序第 4 条；`docs/pair-nginx-haproxy.md` 前提 (6)；`theories/EarlyResponse.v`；`docs/rfc-requirements.md` 上述各行。

> **状态：已补上分帧这一半**（`theories/Expect.v`）。两跳各有一个 RFC 做法和一个偏差。后端早答：答完关闭（`be_eclose`，`faithful_eclose`、`pair_ngx_eclose`）或继续读完内容（即 `be_spec`，`pair_ngx_rfc`），都不分歧；答完从头部结束处接着读是 `BodyDev.cl0_paths`，`early_skip_smuggles` 算出 `GET /evil`。前端停发内容（RFC 9112 §9.5）：随后关闭连接时后端只读到完整请求的前缀（`abort_then_close`，依据 `spec_strict_prefix_none`：RFC 后端不接受转发请求的真前缀）；复用连接时后端把下一条转发请求读成上一条的内容（`abort_then_reuse_desyncs`，Expect 版 0.CL）。响应方向已补上（`theories/ExpectResp.v`）：`fe_rstream` 按请求逐个读交换（1xx 之后一个最终响应）；`resp_pair`、`final_pair`：后端按 `Server.server_ok` 作答时，前端任何 profile 都把第 k 条请求配到第 k 个最终响应，不管有没有 100、100 是否被请求；`early_final_pairs` 是不带 100 的早答 417；`naive_100_poisons`：每条请求只读一个响应的前端把 100 当成 Expect 请求的回答，把它的最终响应配给下一条请求（响应队列投毒）。Node 的 417 已实测（v22.23.5）：回 417、保持连接、读掉声明的内容、照常回答之后的请求，即 `pair_ngx_rfc` 的读法，不是 CL.0。仍未做：Tomcat D4 的实现侧实例。

### 5. 带偏差的请求发送器

> **状态：已补上主体**（`theories/ReqFwdDev.v`，见 `docs/pair-nginx-haproxy.md` 前提 (2)）。两条见证已改为 `ngx_ctl_value_covered`、`hap_target_byte_covered`，配对定理推广为 `pair_dev_*`。剩下的是 curl 的 G8：客户端发送规则 `H1Ser.ser`/`ClientReq.client_ok` 仍不能写 HTTP/1.0 请求与 chunked 上传。

**缺什么。** `ReqFwd.qser` 只写严格文法：`qser_ok` 要求请求行在严格文法内、字段值在 `field_line_rest` 内且已 trim、恰好一个合法 Host。两端实际会转发严格文法之外、但不影响分帧的字节，配对定理因此不覆盖这些输入。需要给发送器加偏差参数（允许 `ctl_fields` 那样的值、非 token 的 target），并配一条「后端若接受，则边界仍一致」的定理。

**影响。** 两条见证现在是「未覆盖」：`Pair.ngx_ctl_value_uncovered`（`X-A: \x01`，nginx 接受并转发，`ngx_fwd_ok` 判 false）、`Pair.hap_target_byte_uncovered`（`GET /a"b`，HAProxy 和 nginx 都接受，`hap_fwd_ok` 判 false）。另外 curl 的 G8：`ser_ok`/`client_ok` 只覆盖用 Content-Length 定界的 HTTP/1.1 请求，curl 的 HTTP/1.0 请求和 chunked 上传判不了（`qser` 已能写 chunked，但 `H1Ser.ser` 与 `ClientReq.client_ok` 还不能）。这是本清单里最便宜的一步。

**出处。** `docs/pair-nginx-haproxy.md` 前提 (2) 与第四节第 1 条；`theories/Pair.v:440`、`:464`；`docs/curl-profile.md` G8。

### 6. 降级（H2/H3 → H1）的正面定理与组合

**缺什么。**

- **没有正面的一般定理。** `Locality.TAgree p t b` 定义了单报文的翻译一致，`Locality.v` 把搜索切到 8 个点的切片并证了切片不空（`slice_needs_body_framing`），但「切片上哪些取值对所有输入都 `TAgree`」没有定理。`H2Trans.v`、`H2Stream.v` 里的结论全是 `vm_compute` 的算例：`ex_get_agrees`、`ex_post_agrees`、`ex_merged_trailer_cl_rejected`、`ex_cl_verbatim_smuggles`、`ex_progressive_smuggles`、`ex_progressive_capped_safe` 等。像 `qser_roundtrip` 那样的「`BfClFromData` + `ClAtEnd` 时后端恰好读出一条请求」的全称定理还没有。
- **只到一条报文。** `TAgree` 与 `front_then_back` 都是一条 H2 报文翻译后交给后端；`Downgrade.TransAgree` 要求的是一条 H2 连接上多条流复用到一条 H1 后端连接后的整条序列，没有接到 `be_stream`。
- **H3 → H1 没有组合。** `H2Trans.v` 只导入 `H2Msg`；`H3ClCheckTiming` 在目录里，也在 `Locality.rfc_slice` 里，但没有 H3 报文经翻译交给 `stream` 的定义或算例。
- **候选见证 3 没构造。** `docs/h2-h3-design.md` §7 的第三个候选（`:path = "/a /b"` 在 `PlFieldValue` 下合规，翻译后后端按 `lenient_request_line` 切成 `/a`）是 `RouteAgree` 的反例，仓库里没有对应的 Rocq 见证，`RouteAgree` 也没有任何实例。
- **响应方向的翻译**（H1 上游响应 → H2/H3 客户端）没有建模，`Translate.v` 只做请求方向。

**影响。** 降级走私这一类目前是「公开向量逐条定位到决策点 + 若干算例」，还不是「RFC 内部署不会走私」的定理。

**出处。** `theories/Locality.v`（`TAgree`、`rfc_slice`）、`theories/H2Trans.v`、`theories/H2Stream.v`、`theories/Downgrade.v`（`TransAgree`、`RouteAgree`、`DowngradeAmbiguous`）；`docs/h2-h3-design.md` §7。

**现状（`theories/DowngradeAgree.v`）。** 上面五项都已补上：

- **正面的一般定理。** `from_data_reads_one`：`BfClFromData` 下，只要翻译出的请求在 H1 严格文法内（`h1_ok`，即 `H1Ser.ser_ok`，可计算），**任何**后端 profile 从翻译字节里恰好读出这一条请求（到 SP 串为止相同，方法、目标、版本、内容逐字节相同），并停在报文末尾，后面跟什么字节都一样。`tagree_on_clean` 把它读成 `TAgree`；`tagree_chk_from_data` 对「先检查 `h1_ok`、不合格就自己回应」的翻译器给出对所有消息 profile、所有后端 profile、所有输入成立的 `TAgree`。`ClAtEnd` 就是 `H2Msg.accept`；`ClProgressive` 发出的字节不是已接受报文的函数，不属于 `TransAgree` 的形状，由 `H2Stream` 的算例覆盖。
- **连接级。** `Downgrade.TransAgreeSim`（`TransAgree` 到 `SpRun.req_sim` 为止；这是 `Ambiguity.req_unique` 在 H1 profile 之间留下的唯一余地）。`trans_agree_h2`：一条 H2 连接上的多条流（被拒绝或翻译不合格的流由前端自己回应，不转发）依次复用到一条 H1 后端连接，后端切出的请求序列与前端转发的序列逐条对应；`d_front` 从目录的 `XProfile` 读出（`mprof_h2`、`tprof`）。`CfClose` 的翻译不能与下一条流共用连接，由 `fwd_ok` 的 `persistent` 条件排除。
- **H3 → H1。** `trans_agree_h3`、`tagree_h3_on_clean`：前端换成 `H3Msg.h3_accept`（`mprof_h3`），结论相同。
- **候选见证 3。** 构造不出来：`witness3_accepted` 说 `PlFieldValue` 的 H2 前端确实接受 `:path = "/a /b"`，但 `witness3_refuted` 证明**任何** H1 profile（含最宽的 `lenient`）都不从 `GET /a /b HTTP/1.1` 读出请求——RFC 9112 §3 的按空白切词仍要求恰好三个词，结果是 400 而不是路由到 `/a`；nginx、HAProxy 的请求行模型也拒绝（`witness3_ngx_rejects`、`witness3_hap_rejects`）。H3 下 `PlSyntax` 是唯一合规取值，前端就拒绝（`witness3_not_h3`）。`RouteAgree` 的正面实例：`route_agree_h2`、`route_agree_h3`（经 `Downgrade.trans_agree_sim_gives_route`）。
- **响应方向。** `up_translate`：H1 上游响应 → H2/H3 字段列表（去掉连接专用字段、Connection 点名的字段、TE、Content-Length，名字转小写，101 不翻译）。`up_translate_accepted`：客户端按 `H2Resp.accept_resp` 接受，状态码与内容不变；`up_fields_allowed`：连接专用字段检查对翻译结果恒成立。

**原先仍缺的两项（已补上）。**

- **`BfChunked`（`theories/DowngradeChunked.v`）。** `chunked_reads_one`：翻译成 chunked 时，只要渲染在严格文法内（`h1_ok_ch`，可计算：方法、目标、字段、trailer 合格，Transfer-Encoding 恰好是 `chunked`，没有 Content-Length，不是 CONNECT），任何后端 profile 都恰好读出这一条请求（方法、目标、版本、内容相同，字段与 trailer 到 SP 串为止相同），停在最后一个 chunk 的 trailer 节之后，后面跟什么字节都一样；连接关闭标志就是字段宣布的那个（HTTP/1.1 上 chunked 不强制关闭）。`tagree_clean`：检查渲染的翻译器在两种 RFC 允许的分帧下都对所有消息 profile、后端 profile、输入成立；`trans_agree_h2_chunked`、`trans_agree_h3_chunked`、`route_agree_*_chunked` 是连接级的版本；`mixed_stream_clean`：同一条后端连接上可以混用两种分帧（小请求缓冲后按长度发、大请求流式按 chunked 发）。
- **不检查 `h1_ok` 的翻译器（`theories/DowngradeUnchecked.v`，`BfClFromData`）。** 结论是「基本成立，但有一个 RFC 内部的例外」：
  - `unchecked_boundary`：对任何消息 profile、任何后端 profile、任何被接受的 H2 消息，只要后端接受了请求、且没有把方法读成 CONNECT，它读出的内容就是翻译的内容，停止位置就是渲染的末尾。证明不假设 `h1_ok`：头部按翻译器自己的 CRLF 切行（H2 字段值与伪头部值不能含 CR、LF），没有一行会被读成 obs-fold、空白行或冒号前有空白的行（字段名首字节大于 0x20），没有字段会被读成 Transfer-Encoding（RFC 9113 §8.2.2 禁止），翻译器自己写的 Content-Length 是每个 `Body` 推导都必须一致的元素之一（`fields_det`、`head_det`、`unchecked_req`）。
  - `unchecked_no_resplit`：后端严格解析请求行（只认单个 SP，默认取值），**或者**前端至少按字节类检查伪头部值（`PlByteClass`、`PlSyntax`）时，后端读出的方法就是前端接受的 `:method`（`rl_strict_method`、`rl_class_method`），所以非 CONNECT 的消息只会被拒绝，或按原边界读出，不会被切成别的边界。
  - **例外是真的。** `ex_method_ws_smuggles`：前端取 `PlFieldValue`（RFC 内部），接受 `:method = "CONNECT<HTAB>a:80"`、非 http 的 `:scheme`、空 `:path`；后端按空白切请求行（`lenient_request_line`，RFC 9112 §3 的 MAY），读出 `CONNECT a:80 HTTP/1.1`，这条流的 DATA 不再是内容，后端从一条转发的流里读出两条请求（第二条是 `GET /admin`）。两边的取值都在 RFC 内，所以这是未检查翻译器的 **RFC 层降级走私见证**；严格请求行的后端拒绝同样的字节（`ex_method_ws_strict_refuses`），检查渲染的翻译器在写之前就拒绝（`ex_method_ws_not_clean`）。
  - `ex_connect_path_smuggles`：`:method = CONNECT` 加 `:path = "a:80"`，按 RFC 9113 §8.5 是畸形的（CONNECT 请求不带 `:scheme`、`:path`），但 `H2Msg.accept` 没有建模 §8.5，在 `PlByteClass` 下也放行；此时连严格的后端都把 DATA 读成第二条请求。CONNECT 的建模见第 16 条：`H2Connect.classify` 拒绝它（`connect_path_rejected`），`classify_no_resplit` 把 `unchecked_no_resplit` 的方法条件消掉。
  - 范围：`BfClFromData`。`BfChunked` 的未检查版本要在任意 trailer 字段上分析 chunk 解析器，没有做；检查过的版本见上。

响应队列错位仍属第 2 条。

**与实现后端的组合（`theories/NgxH2Pair.v`，`docs/pair-h2-nginx.md`）。** 上面的定理以 RFC profile 作后端；H1 配对定理以 HTTP/1.1 客户端作输入。两者已接上：nginx 的降级就是 `NgxH2.ngx_h2_section`（`NgxH3.ngx3_section`）的结果经 `Pair.ngx_fwd`，它为任何经 H2/H3 接受的请求写出的字节都在写出类 `qw_ok_ws` 里（H2/H3 不去掉字段值两端空白，这是相对 H1 唯一新增的轴），nginx、HAProxy、任意 RFC profile、任意 Tomcat 后端在这个类上 faithful；Envoy、Node、Pingora 经 H1 的类，多一个「值两端无空白」的前提。通用翻译器 `ser_sp`、`ser_ch` 的输出也在这个类里（`trans_pair_h2`、`trans_pair_h2_chunked`）。

---

## 二、P1：覆盖面不够

### 7. 隧道：CONNECT 与 Upgrade/101 之后的字节流

**缺什么。** `qser_ok` 排除 CONNECT；`LastHop.rfwd_up_keeps_upgrade` 只管 101 转发时的字段，不管之后的字节流。前端与后端对「这条连接是否已进入隧道」的判断是否一致，没有建模。

**影响。** `pair_*` 不覆盖 CONNECT 与升级；Node.js 的 `node_req_agree` 唯一例外就是升级提前退出（D18，`node_dev_upgrade_chunked`），D16 让边界取决于 TCP 分段；Pingora 的 S3（对普通请求回的 101 按 Content-Length 读）、S4（对 CONNECT 回的 200 按 Content-Length 读）把隧道字节当作内容；WebSocket 类走私（后端拒绝升级而代理以为已升级）也落在这里。Node 的 G4（内容分帧依赖 Upgrade/Connection 标志，规范里升级不影响分帧）是 schema 侧的同一缺口。另外，单独的 `spec_resp` 不知道请求是否带 Upgrade，仍把 101 当隧道（V8 的残留，见 `docs/validation.md`）。

**出处。** `docs/pair-nginx-haproxy.md` 前提 (3)；`docs/node-profile.md` D16、D18、G4；`docs/pingora-profile.md` S3、S4；`theories/LastHop.v`。

> **状态：已补上 Upgrade 一侧**（`theories/Tunnel.v`）。是否进入隧道由后端的状态码决定（RFC 9110 §7.8、§15.2.2）。`be_ustream`：后端读请求直到回 101，之后是隧道；`fwd_conn`：前端写到后端连接上的字节（转发的请求，到它认为切换的那一条为止，然后是原样的隧道字节）。`tunnel_agree`：前端恰在看到 101 时切换，则后端读到转发请求的前缀，且若读到切换那条，它的隧道正是前端发出的隧道字节。`ws_smuggle`：前端只看请求里的 Upgrade 就切换、后端回 426 拒绝时，后端把「隧道」里的 `GET /evil` 读成请求；`ws_accepted` 是回 101 时的对照。
>
> **CONNECT 一侧已补上**（`theories/Connect.v`）。`cser`：忠实的 CONNECT 写法（authority-form、没有 Content-Length/Transfer-Encoding、头部之后没有内容），`cser_roundtrip`；`faithful_connect_spec/ngx/hap`：每个 RFC profile、nginx、HAProxy 对 `qser` 加 CONNECT 的写法类都忠实。`switches`：101（§15.2.2）或对 CONNECT 的 2xx（§9.3.6）才进入隧道；`switch_agree` 及三个实例是这条规则下的 `tunnel_agree`。见证：`connect_optimistic_smuggle`（前端转发 CONNECT 后不等回答就当隧道，后端回 407，把隧道字节读成 `GET /evil`），`connect_cl_smuggle`（前端按 Content-Length 把 CONNECT 的「内容」一起转发，RFC 后端拒绝隧道后把它读成下一条请求），`connect_accepted`、`get_200_no_switch` 是对照。仍未做：Pingora S3/S4、Node D18 与 `spec_resp` 的 101 残留属响应方向与实现侧。

### 8. 「读」的粒度

**缺什么。** `Req`、`stream`、`rstream` 的输入是一整串字节，不是一列「读」。`NodeReq.node_feed` 是仓库里唯一以读为单位的模型，规范侧没有对应关系。nginx 的桥接只证了请求行跨读的情形（`SpecProcessLine.reach_parse`），chunked 与头部行的调用方按「一个缓冲区装下全部输入」建模。

**影响。** Node D16（Upgrade 之后的字节同一次读丢掉、下一次读照常处理）、curl N1/G9（chunked 之后同一次读到的字节被丢弃，之后才到的留在连接上）；nginx 跨缓冲区续读没有证明；HAProxy 的环形缓冲区外层循环靠差分测试。

**出处。** `docs/node-profile.md` G6；`docs/curl-profile.md` G9；`docs/nginx-bridge.md`「还没有接上的部分」；`implementations/haproxy/README.md`「没有证明的部分」。

> **状态：规范侧已补上**（`theories/Reads.v`）。`rd_stream` 以读为单位：每次读追加到缓冲区，取出缓冲区里能取的所有请求。`rd_stream_concat`：它取出的请求与 `stream_fuel` 在拼接后的字节上取出的完全相同，所以读法与切分无关（`rd_split_invariant`）。偏差 `rd_drop`（请求结束时丢掉同一次读里剩下的字节，curl G9、Node D16 的形状）：`rd_drop_split_matters` 证明同样的字节按切分不同读出两条或一条请求。仍未做：nginx 跨缓冲区续读与 HAProxy 环形缓冲区的 C 层证明（属第 12 条）。

### 9. 代理改写的语义面与转发模型

**缺什么。**

- `Pair.ngx_fwd` 转发收到的 target，nginx 的 URI 规范化（`ngx_http_process_request_uri` 的 unescape/merge_slashes、`proxy_pass` 带 URI 时的路径替换）没有建模；`proxy_set_header`、`proxy_method`、缓存时的 HEAD→GET 也没有。HAProxy 重生成的 Content-Length 位置一律写在节尾（真实位置是原 HTX 块处）。
- `Translate` 的 `TPathReencode`（原样 vs 重新转义）在 H2 侧有决策点，H1 → H1 转发没有对应的路径改写决策点。
- Envoy、Pingora 都没有请求方向的转发模型：kettle 映射里说 Envoy 改写请求的字节级细节（target 归一、Host 改写、注入头）「与横贯缺口是同一个」；Pingora 有读请求的模型和 `pg_default_agree`，但没有它写给上游的字节，所以 Pingora 作前端的配对定理无从组合。（更新：Tomcat、Envoy 作后端的配对已在 profile 模型上补上，见 `docs/pair-nginx-tomcat.md`、`docs/pair-envoy.md`；Envoy 作前端也有了读源码写出的转发模型 `EnvoyPair.env_fwd`。）Pingora 作后端的配对定理没有做（Node 作后端见 `NgxNode.v`；Node 与 Pingora 有分帧一致定理，原则上可以照 `pair_ngx_rfc` 组合）。
- `Proxy.proxy_host_agrees` 只在 RFC 层成立（absolute-form 时用目标的 authority 重写 Host），实现侧没有对应。

**影响。** Kettle 的 V-H/H-V（前后端看到的头部或路径不同）停在语义面；配对定理只覆盖 nginx 与 HAProxy 的两两组合。

**出处。** `docs/pair-nginx-haproxy.md` 前提 (1) 的三处近似；`theories/Pair.v:198`；`docs/kettle-mapping.md`「Envoy 代理的实测对应」；`docs/pingora-profile.md`。

### 10. 有 profile 但没有定理的实现与方向

| 实现 / 方向 | 现状 | 缺的 | 出处 |
| --- | --- | --- | --- |
| Envoy 1.40.2（请求接收 + 响应转发） | `EnvoyProfile.v` 是定义；`EnvoyReq.v`、`EnvoyPair.v` 在 profile 加 D1–D7 的模型上证明了读法、写法与配对（`docs/pair-envoy.md`），profile 本身仍是读源码 + 实测 | BalsaFrame 的函数模型与精化；响应转发「不拆分」只是实测 + 引 RFC 层定理；连接管理没有模型 | `docs/envoy-profile.md`「下一步」 |
| Tomcat 11.0.30 | `TomcatProfile.v` 只有定义，0 条定理 | `parseRequestLine`、`parseHeader`、`parseChunkHeader` 的函数模型与精化；Java 代码没有到 Rocq 的通道 | `docs/tomcat-profile.md`「下一步」 |
| curl 8.24.0（读响应） | 有函数模型 `curl_resp`、偏差定理、`curl_sl_agree`、`curl_chunked_agree`；`CurlProfile.v` 本身 0 条定理 | 已补（`theories/CurlRespFull.v`）：`curl_resp_agree` 与含 1xx 的 `curl_exchange_agree` | `docs/curl-profile.md`「下一步」 |
| curl（发请求） | 只用 `spec strict` 检查 | HTTP/1.0 与 chunked 上传的发送器（见第 5 条） | `docs/curl-profile.md` G8 |
| Pingora 0.9.1（读上游响应） | `PingoraResp.v` 有六条偏差见证 | 一致定理已补（`theories/PingoraRespAgree.v` 的 `pg_resp_agree`，前提排除 S1–S4）；模型仍不含响应专用的「名字后允许空白」「允许 obs-fold」两个 httparse 开关 | `docs/pingora-profile.md`「已知局限」 |
| HAProxy 3.5.0 trusted 加固集合 | `HapReqLine.hap_profile_trusted` 是一个 `Profile`，读源码 + `diff/hap_hardening.py` 核对 | 字段节已补（`theories/HapTrusted.v`）：函数模型 `hap_headers_t`、保守性定理 `hap_trusted_conservative`/`hap_trusted_fields` 与各项放宽的见证。仍缺：trusted 机对一个自身关系的精化（它的 obs-fold 读法保留续行开头的 HTAB，`Deviation.v` 表达不了，见 `trusted_fold_htab`）；请求层（CL 与 TE 并存、小写方法）的 trusted 模型；配对定理只针对 untrusted（`hap_req`） | [`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md) HAProxy 节 |
| Node.js 26.15.0（客户端方向） | 已补上（`theories/LlhttpResp.v`）：响应模型、`node_rprofile`、`node_resp_agree` 与含 1xx 的 `node_exchange_agree`，前提的必要性各有见证并已实测 | 无 | `docs/node-profile.md`「客户端方向」 |
| Node.js 配置 | 模型只覆盖默认配置 | `insecureHTTPParser`、`httpValidation: 'relaxed'` 的 lenient 分支没有模型 | `docs/node-profile.md`「配置」；`theories/Llhttp.v:17` |
| WAF（ModSecurity、Coraza） | `theories/Waf.v`：检查器模型、`waf_no_bypass` 与 ModSecurity-nginx 的实例、ProcessPartial 与四条走私转成的 bypass 见证（读源码，未实测） | 宿主已接上（nginx、httpd、Go）；Coraza 的 `URL.String()` 与 `RequestURI()`、ModSecurity 的 `r->unparsed_uri` 与转发 target 不同时的情形；规则对内容的解析（multipart/JSON）与后端是否一致；`req.URL.String()`、`r->unparsed_uri` 与转发 target 的差别 | `docs/waf.md`「没做的」 |

### 11. HTTP/2、HTTP/3 的实现覆盖

**缺什么。**

- 只有 nginx 的接收方，而且只到头部节与 DATA 帧的流状态视图（`NgxH2.v`、`NgxH3.v`）。nginx 的流控、SETTINGS、HPACK/QPACK 实现、响应方向没有模型；nginx 把 H2/H3 请求交给 H1 上游的那一步（降级的实现侧，即 nginx 的 `tprofile` 取值）没有模型，`h2-h3-design.md` §7 只在文字里给了 nginx 的 `TPathReencode = Verbatim`、`BfClFromData`。
- ~~nginx 的 H2/H3 偏差与限制都只来自源码转写，没有在真实 nginx 上实测~~（已补：`validation/nginx-h2h3/` 在 nginx 1.31.10 上逐条复现见证定理、DATA 帧的流状态读法，并跑 4000 个随机头部节与抽取出来的模型比较。实测找到四处转写错误并改正：Proxy-Connection 其实被拒，`ngx_dev_proxy_connection` 改为 `ngx_refuses_proxy_connection`；唯一头重复、空字段名被拒；HTTP/2 的 CONNECT/TRACE 回 405。降级一侧的 `BfClFromData`、`TPathReencode = Verbatim` 也有了实测，但仍没有 Rocq 模型。）
- ~~HAProxy、Envoy 的 H2/H3 没有模型~~（已补：`theories/HapH2.v`、`theories/EnvoyH2.v` 是两者的头部节读取器，偏差各有见证；`theories/HapEnvH2Pair.v` 把它们接到 H1 写出器与配对定理上，见 `docs/pair-h2-hap-envoy.md`。只读源码，没有实测；Envoy 的 inline header 合并是近似。）Pingora、Node.js 的 H2/H3 仍没有模型；客户端侧（curl 的 H2/H3）也没有。

**影响。** 降级走私的实现侧（第 6 条）只能停在 schema 层；nginx 的 H2/H3 结论没有真实二进制兜底。

**出处。** `theories/NgxH2.v`、`theories/NgxH3.v`；[`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md)「nginx 的 HTTP/2 接收方」「nginx 的 HTTP/3 接收方」。

### 12. 实现证明（模型与代码）的未接部分

| 实现 | 已接上 | 还靠人工核对或测试 | 出处 |
| --- | --- | --- | --- |
| nginx 1.31.10 | 请求行（含交给 `validate_host` 的主机与方法码）、chunked、头部行、`validate_host`、`ngx_http_process_request_header`（`BridgePrh.prh_bridge`）五组桥接定理 | `ngx_http_process_connection`、unique header 检查（VST 合同没有纯函数模型，没接；HTTP/2、HTTP/3 上有实测）；1xx 处理；跨缓冲区续读；响应读取、转发、缓存模型全部只靠读源码；`process_request_header` 的 VST 证明依赖未证明的 `Verif_hash_find.base_aligned8` | `docs/nginx-bridge.md` |
| HAProxy 3.5.0 | chunked：字符表、`hex2i`、`h1_parse_chunk_ext`、chunk-size 行；Content-Length 值：`http_parse_cont_len_header` 精化 `HapHeaders.cl_parse`（`Verif_clen.body_clen`，untrusted 加固配置）（VST） | 去 goto 改写、结构体赋值改写与环形缓冲区外层循环靠差分测试；`h1_skip_chunk_crlf` 与 `b_peek` 等没证；Content-Length 空值；请求行与字段节（`h1_headers_to_hdr_list`，上千行的 goto 状态机）、整条请求、响应、转发、缓存模型没有 C 层证明；终止性没有证明 | `implementations/haproxy/README.md` |
| curl 8.24.0 | `str_num_base`、`Curl_verify_header`（VST） | 调用方 `curlx_str_numblanks`、`http_header_c`、`http_rw_hd`，chunk 解码器的 17 位上限；`base = 8` 路径 | `docs/curl-profile.md`「与 C 代码的对接」 |
| Node.js / llhttp 9.5.0 | 无 | `Llhttp.v` 是按 llparse 状态图手写的模型，与生成的 C 代码之间没有机器检查 | `theories/Llhttp.v` |
| Pingora 0.9.1 / httparse 1.10.1 | 无 | httparse 的 Rocq 模型与 fv-httparse 的 Lean 抽取之间没有等价证明 | `docs/pingora-profile.md`「已知局限」 |
| Envoy、Tomcat | 无函数模型 | C++、Java 没有现成通道 | 两份 profile 文档 |

所有配对与一致定理的前提都是「profile 读源码读对了」，上表右列就是这个前提的未验证部分。

### 13. 缓存

**已补上的部分。**

- **复用的实现实例。** `theories/NgxCacheUse.v`、`theories/HapCacheUse.v` 把 nginx 与 HAProxy 何时用存下的响应（键匹配、Vary、新鲜度、nginx 的验证请求、HAProxy 请求侧不查缓存的条件）转写成函数 `ngx_use`、`hap_use`，并证 `ngx_use_sound`、`hap_use_sound`：实现提供的，`Cache.reuse` 也提供，前提逐条列出，每条前提都有见证说明不能去掉。`ngx_reval_sound`：nginx 的验证请求带的 ETag 与 `CacheMore.validation_fields` 相同。
- **Vary。** nginx 的变体哈希（`ngx_http_file_cache_vary`）与 HAProxy 的 `process-vary on`（Accept-Encoding 位图、Referer、Origin）都建了模；`hap_store_pv_sound` 补上打开 `process-vary` 后的存储判定。新偏差：`ngx_vary_dev_tab`（逗号后的制表符藏住后一个名字，按 Cookie 变化的响应提供给任何 Cookie）、`ngx_vary_dev_star`、`ngx_vary_dev_empty`、`hap_vary_dev_ae`（按可接受编码而非字段值匹配）。
- **缓存键与源站读法的一致。** `theories/CacheKey.v` 的 `KeySound`：同键的两个请求转发给源站的目标与 Host 相同，于是任何源站（含任何规范化）对二者的回答相同。`ngx_default_key_sound`、`hap_key_sound` 给出默认配置下成立的条件；`ngx_key_host_poison`（`proxy_set_header Host $host` 配默认键）、`ngx_uri_key_poison`（`$uri` 做键）、`hap_key_abs_collide`、`hap_key_dev_scheme` 是不成立的形状。
- 其余新见证：`ngx_reval_dev_long_etag`（超过 128 字节的 ETag 在验证请求里丢掉，违反 RFC 9111 §4.3.1 的 MUST）、`ngx_use_dev_no_cache`、`ngx_use_dev_only_if_cached`、`hap_use_dev_only_if_cached`。

**还缺什么。**

- **缓存与 desync 的组合。** 走私造成的响应错位被缓存存下（缓存投毒式的 desync 利用），需要第 2 条的请求流 + 响应流联合模型，再接到 `may_store` 与 `ngx_use`/`hap_use`。
- **实现缓存的偏差没有实测。** `ngx_cache_dev_*`、`hap_cache_dev_*`、`ngx_vary_dev_*`、`hap_vary_dev_ae`、键的见证都是源码转写加 `vm_compute` 见证；`hap_key_host_slash` 所需的 Host 是否被 HAProxy 接受也没有核对。
- **模型的取舍。** 哈希按输入建模（假定无碰撞）；nginx 的 `stale-while-revalidate`、`stale-if-error`、`proxy_cache_use_stale`、`proxy_cache_bypass` 与 HAProxy 从缓存回答条件请求（`should_send_notmodified_response`，304）没有建模；源站的读法只取目标与 Host，其余字段交给 Vary；URI 规范化只用于见证，完整的规范化依赖第 9 条。

**影响。** RFC 9111 的需求表是满的（82/82 已形式化）。「某个真实缓存在默认配置下会不会因键或 Vary 被投毒」现在能陈述并已对 nginx、HAProxy 证明了正面结论与反例；与走私组合的投毒仍不能陈述。

**出处。** `theories/Cache.v`（`key_ok`、`vary_match`、`reuse`）、`theories/NgxCache.v`、`theories/HapCache.v`、`theories/NgxCacheUse.v`、`theories/HapCacheUse.v`、`theories/CacheKey.v`；[`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md)「缓存」节。

---

## 三、P2：词汇、RFC 层细节与范围外

### 14. schema 词汇缺口

各 profile 文档的「schema 表达不了的地方」汇总如下。`theories/Schema.v` 已经补上了限制层（`Limit`、`LimSite`、`limit_only_rejects`、`limit_keeps_agreement`、`lstream_prefix`）和请求行偏差词汇（`LeadDev`、`ReqLineDev`），所以 Tomcat G3/G6、Envoy G3/G6、curl G5、Node G1 的「没有词汇」已部分过时。划掉的行已补上：

- `Deviation.v`：`ChunkDev` 加了 `ext_to_lf`（chunk 行读到 LF，CR 也在其中）和 `data_crs`（数据之后任意多个 CR 再 LF），由新关系 `XChunkedL` 读，两个开关都关时它就是 `XChunked`（`xchunkedl_off`）；`curl_cdev` 两个都开。`HeaderDev` 加了 `keep_bad_names`（不是 token 的名字保留）、`strip_lone_cr`（值里单独 CR 去掉）、`fold_keeps_ws`（折行原样接上，保留开头空白），后两个由 `XFields` 的新分支 `XF_xline` 读，只在开关打开时可用，所以 `xfields_rfc_iff` 和各实现的定理不变；`curl_hdev` 开 `keep_bad_names`，`envoy_hdev` 开后两个。
- `XReqLine.v`（新）：`LeadDev`、`ReqLineDev` 的语义关系 `XLead`、`XReqLine`、`XHead`、`xtarget_ok`、`XReq`。不选任何条目时 `XReq` 就是 `Req`（`xreq_rfc_iff`）；每个条目各有一条见证（`xhead_skip_bare_cr`、`xreq_http09`、`xrl_target_extra`、`xrl_minor_digits`、`xrl_asterisk_any`），`Schema.reqline_dev_semantics` 把它们挂到词汇上。`Schema.v` 还加了 Envoy、Node、Pingora 的请求行偏差列表，Node 和 Pingora 由各自模型的定理见证。
- `Schema.v` 的限制词汇加了 `LVersion11Only`、`LMethodAllow`、`LTeClBoth`、`LTeNotChunked`、`LStatusVersion`、`LStatusLineWs`、`LWsLineNoColon`，并列出 `envoy_limits`、`node_limits`、`pingora_limits`、`curl_limits`。

| 位置 | 缺的词汇或决策点 | 谁需要 | 出处 |
| --- | --- | --- | --- |
| ~~内容分帧~~ | ~~`BodyDev`（见第 1 条）~~ 已补（`BodyDev.v`，#98） | 后端侧 CL.0/0.CL | — |
| 请求行 | ~~`ReqLineDev`、`LeadDev` 只是目录里的名字，没有语义关系~~ 已补（`XReqLine.v`）。仍缺：一个把 `ChunkDev`、`HeaderDev`、请求行偏差、`BodyDev` 组合起来的通用 `XReq`，每个实现的一致定理都是专门证的；`XReqLine` 的偏差请求行只用单个 SP 分隔，和 `lenient_request_line` 的组合没有建模；nginx 仍用自己的文法 `NgxRL` | Tomcat、Envoy、Node 的 profile 因此无法带着全部偏差运行 | `theories/XReqLine.v`、`theories/Schema.v` |
| 请求行 | `lenient_request_line` 是布尔；Tomcat、Envoy 在两值之间（分隔字节类 × 是否允许首尾空白） | Tomcat G1、Envoy G1 | 两份 profile 文档 |
| 请求行 | 版本只有 `HTTP/1.x`：HTTP/2.0、RTSP/ICE 协议名、HTTP/0.9 后接字段节表达不了 | Node G2（D2、D3、D7） | `docs/node-profile.md` |
| ~~方法~~ | ~~没有白名单~~ 已补：限制 `LMethodAllow`（Envoy、Node 都列了） | Node G3、Envoy（35 个方法的白名单） | `theories/Schema.v` |
| ~~版本~~ | ~~没有「只认 1.1」~~ 已补：限制 `LVersion11Only` | Envoy（1.0 回 426） | `theories/Schema.v` |
| target | 没有 `Target` 位置的决策点族（路径字节类、%-编码、UTF-8、`%2F`）；限制层只有 `LTargetBytes`、`LPathChecks` 两个粗粒度条目 | Tomcat G4、Envoy G4（`isUrlValid` 一边偏宽 D7、一边偏严） | 两份 profile 文档 |
| Host | Host 处理依赖版本（HTTP/1.0 用 target 的主机覆盖 Host） | Tomcat G8 | `docs/tomcat-profile.md` |
| ~~字段节~~ | ~~`HeaderDev` 没有 `keep_bad_names`、`fold_keeps_leading_ws`、`strip_lone_cr_in_value`~~ 已补（`keep_bad_names`、`fold_keeps_ws`、`strip_lone_cr`）；Tomcat G7 是限制 `LFoldLeadingSp` | curl G6（C6）、Envoy G5（D3、D4）、Tomcat G7 | `theories/Deviation.v` |
| chunk 行 | ~~curl 跳到 LF（C1）、数据之后的 CR 串（C2）没有词汇~~ 已补（`ext_to_lf`、`data_crs`、`XChunkedL`）。仍缺：`size_limit` 只限值不限位数（位数只能记为限制 `LChunkSizeDigits`） | Tomcat G2、Envoy G2 | 两份 profile 文档 |
| 状态行 | `lenient_status_line` 是布尔；curl 只接受恰好一个 SP/HTAB 又不查状态码后的字节 | curl G1 | `docs/curl-profile.md` |
| 交换层 | `RProfile` 没有交换层的点：意外 101 当最终响应（C9）、无法解析的 `HTTP/` 行当 200（C10）、字段节中途关闭当完整（C12）；nginx、HAProxy 的响应 profile 也需要 | curl G7 | `docs/curl-profile.md` |
| 连接保持 | `persistent` 写死为 RFC 9112 §9.3，没有「HTTP/1.0 只看 keep-alive」之类的选择；nginx 的多行 Connection、子串匹配只能写成偏差定理 | Node G5（D13–D15）、`NgxConn` | `docs/node-profile.md` |
| ~~限制层~~ | ~~Envoy、Node、Pingora、curl 没有取值~~ 已补（`envoy_limits`、`node_limits`、`pingora_limits`、`curl_limits`）；这些取值来自源码和差分，没有证明出来的见证 | — | `theories/Schema.v` |
| 可观测性 | `Schema.observ` 只给六个点标了注；没有定理的点不标 | 搜索的切片 | [`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md)「schema 的第二轮扩展」 |
| `Opaque` | 是否进 schema、CI 是否统计数量，仍是「待确认的选择」 | — | [`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md)「待确认的选择」 |

### 15. RFC 层 HTTP/1.1 规约的遗留缺陷

`docs/validation.md` 的缺陷表里，下面几条在 #53 时标为未处理。V6、V10–V13 已在后续提交里处理（状态见 `docs/validation.md` 修复状态表），这里只留下还没做完的部分：

- ~~**V10**：`Content-Length: 5,` 的空元素一律无效~~：已修，`Spec.cl_elems` 忽略空元素，`5,` 是列表形式，由 `cl_duplicates` 决定。
- ~~**V11**：`ctl_fields` 对 Connection 也生效~~：已修，`Spec.conn_noctl` 是 `Req` 的前提，Connection 的值里不保留 CTL。
- ~~**V12**：HTTP/1.0 带 TE 的读法有争议~~：已定，两种读法都必须关闭连接，`Spec.te_http10_closes` 证明任何 profile 接受时都关闭，所以读法差别不影响走私。
- ~~**V13**：`CONNECT :80` 的空 host 被接受~~：已修，`Spec.target_ok` 要求 CONNECT 的 host 非空。
- **V6 / 已知近似第 7 条：等待分支的活性只到头部。** `Spec.Allowed` 的 `ONeedMore` 分支现在要求：头部收齐（`HeadEnded`）之后，头部必须被最宽的请求 profile 接受（`HeadValid`），所以 `Content-Length: zz`、`Host : a` 这类已经确定无效的头部不能再等（`Ambiguity.wait_cl_zz_not_allowed`、`wait_host_ws_not_allowed`，可执行层满足它由 `Wait.exec_wait_head` 证明）。之后又加了两条（`Spec.HeadDead`、`Spec.BodyDead`，`theories/Dead.v`）：当前未结束的行已经没有任何补全能通过该行自己的检查时不许等。判定用 `Viable.viable`（某个规则的语言里是否有以它开头的词，`viable_spec` 证明这一点；末尾的 CR 可能是行尾 CRLF 的开头，先去掉，裸 CR 按 SP 读）：请求行按最宽 profile 的请求行文法 `rl_rule`（明文端口收到 TLS ClientHello、`GET /%zz`、`GET / HTTP/1.1x`，`Ambiguity.wait_tls_not_allowed`、`wait_pct_not_allowed`、`wait_ver_not_allowed`），不以空白开头的字段行到第一个冒号为止按 `field-name OWS ":"`（`X Y`，`wait_name_sp_not_allowed`），chunk-size 行按 `chunk-size chunk-ext`（`zz`、`1;=`，`wait_chunk_zz_not_allowed`、`wait_chunk_ext_not_allowed`）；chunk 数据之后不是 CR（`wait_chunk_nocr_not_allowed`）。可执行层在这些地方立即回 400；`Dead.head_loop_dead_app` 等三条证明无论后面来什么都会在行结束时回同一个 400，所以 `spec_prefix_reject` 不变；`Dead.exec_wait_not_dead` 证明可执行层等待时输入不是死的，`exec_fuel_no_oof` 证明燃料够用。响应方向的 `RAllowed` 同样收紧（`Response.RHeadEnded`、`RHeadValid`、`RHeadDead`、`RBodyDead`）：头部收齐后必须被 `rlenient` 接受且分帧还能完成，状态行没有补全能符合 `sl_rule`、字段名或 chunk 已死时不许等（`RWait.rwait_cl_zz_not_allowed`、`rwait_status_not_allowed`、`rwait_chunk_zz_not_allowed`），可执行层满足它由 `Response.resp_wait_live` 证明。头部收齐之前的语义检查也收紧了（`Spec.HeadEarlyBad`、`theories/Early.v`）：已经到达的字节严格合法地读出请求行和若干完整字段行时，主版本不是 1、request-target 没有 profile 接受、已定的字段里有第二个 Host 或无效 Host、Connection 含 CTL，都不许等；可执行层在请求行到达时就回 505（`Spec.UnsupportedVersion` 改为只看请求行，`ReqStart`），其余回 400（`Exec.early`；`Early.exec_wait_not_early`，`Ambiguity.wait_v2_not_allowed`、`wait_dup_host_not_allowed`），`exec_fuel_prefix` 照旧成立。这一项的 RFC 侧只认严格读法下的完整字段行（不含 obs-fold、裸 CR），更宽的读法下才看得出的情形仍到头部收齐才约束。死前缀按所有 profile 的并集判定，所以严格 profile 对 ` GET /`（前导空白）这类只有宽松 profile 才可能接受的行仍会等到行尾。这一条和第 3 条（时间）相邻：pause-based 类攻击依赖的「等」现在在行内与 chunk 内容上也有约束。
- ~~**已知近似第 8、11 条：拒绝分支允许任意 4xx/5xx**~~：已收紧，状态码只能是 400、505（主版本不是 1）、501（不实现的编码序列或方法）、411、301、417、408 及上限 413/414/431（`Ambiguity.reject_403_not_allowed`）。完备性仍只在接受分支成立，差的是上限类状态码（`Ambiguity.allowed_reject_not_complete` 用 431）。
- **V8 残留**：单独的 `spec_resp` 不知道请求是否带 Upgrade，仍把 101 当隧道（`spec_exchange` 已修）。
- **Garden 对照里 2 处「RFC 允许、规约未建模」**：拒绝带 Content-Length 的 trailer 字段（Node、gunicorn，RFC 9110 §6.5.1）。

### 16. 范围外条目里与攻击沾边的部分；H2/H3 的永久近似

需求表的「范围外」标准是「既不移动报文边界、也不改变接收方接受集」。下面这些按这个标准归为范围外，但正是 P0 各条要建模的对象，补 P0 时应改回范围内：

| 条目 | 归类 | 关联 |
| --- | --- | --- |
| RFC 9110 #204–#207、#209、#211、#213、#215（§10.1.1） | 范围外：Expect 的等待时机 | 第 4 条 |
| RFC 9112 #114、#115（§9.5，客户端发内容时监视错误响应） | 范围外：连接管理策略 | 第 4 条（早响应） |
| RFC 9112 #92（§8，不完整请求是否先回错误） | 范围外：超时与取消 | 第 3 条 |
| RFC 9112 #104（§9.3.2，并行处理流水线请求时响应必须按序） | 范围外：连接管理策略 | 第 2 条（响应队列） |
| RFC 9112 #125–#131（§9.8，TLS 不完整关闭） | 范围外：TLS 层 | 读到关闭定界的响应被截断时客户端怎样处理 |

HTTP/2、HTTP/3 方面：原先需求表剩 H2 1 条、H3 6 条「有意近似（永久）」（H2 33；H3 39、92、153、154、176、192）。H2 33（§5.1 关闭信号）以信号为输入建模（`theories/H2ClosedSignal.v`：这个 MAY 只会把接受改成连接错误，不改流状态）；H3 39、153、154 改为建模 HTTP/3 层向 QUIC 发出的中止请求（`theories/H3Abort.v`，动作本身仍在可信基）；剩下 H3 92（服务器对 origin 是否权威是部署事实）、176（是否记住服务器设置，RFC 允许不存）、192（「长时间内」不复用 push ID 没有时间窗口），都不涉及报文边界。扩展 CONNECT（RFC 8441 / RFC 9220）已建模（`theories/H2Connect.v`，逐条状态见 `docs/rfc-coverage.md`），同时把 RFC 9113 §8.5 的 CONNECT 与普通请求接成一个分类器 `classify`，`DowngradeUnchecked.ex_connect_path_smuggles` 那条带 `:path` 的 CONNECT 被拒绝。H3 的 W 层以「一条 QUIC 双向流上的有序字节流」为输入，QUIC 本身是可信基。

### 17. 文档与代码不同步的地方

下面几处已经同步，保留在这里作记录：

- ~~`README.md` 的结构表漏了不少文件~~：已补上全部 `theories/*.v`（包括 H2/H3、HPACK/QPACK、nginx 与 HAProxy 的连接、响应、转发、缓存模型，`Schema.v`、`SenderRules.v`、`RRole.v`、`SpRun.v`），以及新加的 `Wait.v`。
- ~~`docs/h2-h3-design.md` §1 仍写「不做：响应方向、服务器推送、CONNECT 隧道」「HPACK/QPACK 的解码正确性证明」，§11 第 6 步写「QPACK 待做」~~：§1 已把做完的几项划掉并注明文件，只留扩展 CONNECT、QUIC 与优先级；§11 第 6 步已改为 QPACK 完成。
- ~~`docs/tomcat-profile.md` G3、G6，`docs/envoy-profile.md` G3、G6，`docs/curl-profile.md` G5 仍写「没有限制层」「没有请求行偏差词汇」~~：已注明 `Schema.v` 补上的词汇和各实现有没有取值；请求行偏差的语义关系后来也补上了（`XReqLine.v`，见第 14 条）。
- ~~[`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md) HAProxy 节的「未建模：`close` 标志……没有定理」~~：已改为指向 `HapConn.hap_keep_rfc`、`hap_req_close`。
- ~~`docs/validation.md` 修复状态表停在 #53~~：已回填 #55、#56 与第二轮的去向，并写上 V6、V10–V13 的处理。

---

## 建议的推进顺序

1. **带偏差的发送器**（第 5 条）。最便宜，直接把两条「未覆盖」见证变成定理，并顺带补上 curl 的 chunked/HTTP/1.0 发送。
2. **`BodyDev` 与「回应不关闭」**（第 1 条）。CL.0/0.CL 这一族只差这一步；同时给 `Stream.stop` 加一种「已回应、连接保持」的结局。
3. **连接级 profile + 时间**（第 2、3 条），并把请求流与响应流接成联合模型。first-request、double desync、pause-based、响应队列错位都在这里。
4. **H1 的 Expect 与早响应**（第 4 条），以 `EarlyResponse.v` 为样板，把第 16 条里的需求行改回范围内。
5. **降级的正面定理**（第 6 条）：先证 `BfClFromData` + `ClAtEnd` 时单报文 `TAgree` 对所有输入成立，再提升到连接级 `TransAgree`，补 H3 组合与候选见证 3。
6. 其后是 P1：隧道（第 7 条）、读粒度（第 8 条）、各实现的定理与转发模型（第 9、10 条）、nginx H2/H3 实测（第 11 条）、缓存与 desync 的组合（第 13 条，复用与键已补）。实现证明（第 12 条）可与上面并行。
