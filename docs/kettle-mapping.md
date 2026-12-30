# 把 James Kettle 的 desync 工作映射到本项目的形式化 profile

本文把 PortSwigger（James Kettle）2019–2025 的请求走私/desync 系列工作，逐类映射到本仓库的决策点、偏差与定理上，目的有两个：

1. 说明**从形式化出发**能不能推导出这些由 RFC 实现不一致引发的问题——哪些类别已经被现有定理或已证偏差覆盖，哪些只是「能表达但还没建模」。
2. 给后续扩展排序：缺口写成「要加什么定义、要证什么定理」，而不是「要再跑一轮测试」。

方法上的一条界线：这里引用这些工作只作为**覆盖检验的标尺**，不复现它们的实验。本项目的偏差一律由精化证明产生（[`docs/profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md)），差分测试只用于核对模型是否读错了源码（`docs/differential.md`）。所以下表里「本项目的对应」一列给的是定理名或缺口，不是载荷命中率。

## 结论

- **2026-12-16 再核对（`theories/TwoHop.v`、`theories/ExpectTiming.v` 之后），三类未覆盖都补上了定理。** 状态仍是三档：有定理 / 只有见证 / 未覆盖。「有定理」指有对所有输入或所有 profile 成立的陈述（某类分歧必须来自偏差，或某种组合下没有走私）；「只有见证」指 `vm_compute` 在固定字节上算出的例子。现在十类里**没有整类未覆盖的**；攻击本身仍几乎都只有见证，定理说明的是「什么时候不出事」和「出事必须来自哪个偏差或哪个越界动作」。
  - 两跳头部混淆（第 2 类）：配对定理扩到了头部。重新序列化的前端写出的字段表，任何 RFC 后端读回同一张表（`TwoHop.ffaithful_spec`），nginx 后端读回名字只含字母、数字、`-` 的那部分（`TwoHop.ffaithful_ngx`）。所以 H-V 在这些组合下不可能（`two_hop_no_hv`），V-H 只剩 nginx 的名字过滤一个来源（`two_hop_ngx_values`、见证 `hap_ngx_vh`）。
  - Expect 的等待时机（第 7 类）：把时机抽象成两边独立的排程，每条请求客户端是发完、停发后关闭、还是停发后复用，服务器是先 100、早答后读完、早答后关闭、还是早答后跳过内容。`ExpectTiming.expect_timing_safe`：只要客户端停发后不复用、服务器不跳过内容，任何时机下后端读到的都是完整发出请求的前缀。两个被排除的动作各自足以走私（`expect_abort_reuse_desyncs`、`expect_skip_smuggles`）。
  - first-request validation/routing（第 9 类）：后端读到的第 i 个 Host 就是前端写的第 i 个 Host（`TwoHop.pair_hosts`）。逐条校验的前端不会放过 Host 不合格的请求（`validation_each_safe`）；前端一条上游连接只放一个 Host 时，按首个请求路由的后端也不会错（`routing_first_safe`）。绕过见证：`first_request_validation_bypass`、`first_request_routing_pair`。
  - 仍是近似或缺口的：pause 与 client-side desync 的时间维度是输入而不是模型（第 9、10 类），浏览器复用策略读源码、没有实测（第 10 类）；时机在第 7 类里也是排程（任意取值都证了），没有时钟；HAProxy 作后端的字段级读法没有定理（只有分帧级，见下文「已知缺口」）；所有新结论都**没有在真实环境复现**。
- 2026-12-15 的核对（保留作对照）：三处明确未覆盖：两跳头部混淆（第 2 类）、Expect 的等待时机（第 7 类）、first-request validation（第 9 类）；另有三处只是粗略建模：first-request routing 只有见证、配对定理不含按 Host 路由（第 9 类），pause 与 client-side desync 的时间维度是输入而不是模型（第 9、10 类），浏览器复用策略读源码、没有实测（第 10 类）。
- 最初的判断（保留作对照）：十类里最初四类有定理级的对应（client-side desync 见 `theories/Browser.v`）。最初的四类是：TE/CL 混淆、行结尾与头部混淆、响应拆分与响应队列投毒、HTTP/2 降级走私。HTTP/2 降级这一类上，形式化给出的结论比公开向量表**多一条**：`H2Stream.ex_progressive_smuggles` 的走私不需要任何实现 bug，全部取值都在 RFC 内（§「比文献多出来的一条」）。
- **三类能被精确陈述、但要先补一个偏差维度**（现已补上，见第 5、6、10 行）：CL.0、0.CL、client-side desync。它们都是「一跳读了内容、另一跳没读」，而本仓库的偏差词汇（`theories/Deviation.v`）只覆盖 chunk 行与字段节，**内容分帧这一步没有偏差词汇**。本文附带的 `theories/Kettle.v` 把这件事证了下来：在这些载荷上，RFC 侧的读法是唯一的，所以攻击必须由偏差提供，而那个偏差现在无处挂载。
- **两类需要给 profile 加一个维度**：Expect/早响应类与连接状态类（first-request routing、double desync、pause-based desync）。它们都要求 profile 随**连接上的位置**变化，而现在 `Stream.stream` 对一条连接只用一个固定的 `Profile`。（现已由 `theories/ConnState.v` 与 `theories/Expect.v` 补上，见第 6–9 行。）
- 还有一条横贯所有类别的缺口，和 HTTP Garden 对照时已经指出过：**代理改写请求后发往后端的那一步没有建模**。这一条已经补上：`theories/ReqFwd.v` 给出请求方向的通用发送器，`theories/Pair.v` 给出 nginx proxy 模块与 HAProxy `h1_make_*` 的请求方向模型，并证出 nginx/HAProxy 两两组合的配对定理；剩下的前提与缺口见 `docs/pair-nginx-haproxy.md`。Kettle 的 V-H/H-V（前后端看到的头部不同）原先落在配对定理没比较的头部上，现已由 `theories/TwoHop.v` 补上（第 2 行）。

## 逐类映射

| # | 攻击类别（出处） | 形式化里的位置 | 本项目的对应 | 状态 |
| --- | --- | --- | --- | --- |
| 1 | CL.TE / TE.CL / TE.TE，混淆 `Transfer-Encoding`（2019） | 决策点 `te_with_cl`、`other_codings`、`te_in_http10`、`cl_duplicates` | `Ambiguity.req_unique`、`Stream.stream_comparable`：任何两个 RFC 内 profile 接受时边界相同，所以这一族必须有一方偏离 RFC。实现侧：`HapChunked.hap_chunked_refines`（chunk 行必须 CRLF 收尾，这一段无偏差）、`HapReq` 的 `hap_te_elem_rejected`（`TE: a@b, chunked` 回 422）、nginx 只认精确的 `chunked`（`NgxReq`） | **有定理**（`req_unique`、`stream_comparable` 对所有 profile 成立） |
| 2 | 头部混淆探测：行前空格、裸 LF 作终止符、重复 Host、冒号前空白、obs-fold（2019/2025 的 V-H、H-V 探测） | `bare_lf_start/fields/trailer`、`skip_leading_empty`、`consume_ws_lines`、`unfold_obs_fold_*`、`lenient_request_line`、`ws_colon` | 这些取值**都在 RFC 内**（MAY），所以同一跳上的分歧只能是「一方接受、一方拒绝」（`req_unique` 的拒绝支由 `Ambiguity.allowed_reject_not_complete` 说明更宽）。2025 文里「某库把裸 LF 当头部终止符、RFC 9112 允许、因而在前端后面可利用」这一条，在模型里就是 `bare_lf_fields = true`，而且是 `NgxHeaders.ngx_headers_refines` 的前提之一。已证偏差：`NgxReqLine.ngx_leading_crlf_needed`（方法前的裸 CR 串）、`NgxHeaders.ngx_ignore_bad_names_needed`（名字非 token 的行被丢掉而不是拒绝，正是 H-V 的形状）。两跳：`TwoHop.v` 把配对定理从（方法、target、内容）扩到字段表（`ffaithful_on`、`fbe_stream_prefix`），H-V 要求前端转发它没当作字段解析的字节，重新序列化的 nginx/HAProxy/Envoy/Pingora 都不这样做 | **有定理（单跳）**；两跳组合**有定理**（`TwoHop.two_hop_no_hv`、`two_hop_rfc_values`、`two_hop_ngx_values`：重新序列化的前端后面，RFC 后端看到的字段表与前端写的相同，nginx 后端只隐藏名字含字母数字 `-` 以外字符的字段；`verbatim_rfc_same_fields`：原样透传的前端配两个 RFC 读者也不行）；V-H **只有见证**（`hap_ngx_vh`：HAProxy 转发 `X_A`、nginx 看不到；`ngx_verbatim_vh`）；HAProxy 作后端**有定理**（`TwoHopHap.two_hop_hap_values`：重新序列化的前端后面，HAProxy 看到的普通字段与 Host 的取值和前端写的相同，名字含 `_` 的字段一律看不到；`two_hop_hap_no_hv`：HAProxy 看到的每个字段名都来自前端写的字段），对应的 V-H 见证 `hap_vh`（`X_A` 被 HAProxy 隐藏、RFC 后端看得到） |
| 3 | 响应队列投毒、响应拆分（2021/2025） | 响应方向的转发 | `RSer.no_response_splitting_through_proxy`、`NgxFwd.ngx_fwd_no_split`、`HapFwd.hap_fwd_no_split`：合规转发不可能拆出第二个响应。唯一能拆的是 nginx 的 1xx 偏差 `NgxResp.ngx_resp_dev_1xx` → `NgxFwd.ngx_fwd_dev_1xx_split`：带 `Content-Length` 的 100 被当成最终响应，下游多读出一个响应。前后端组合上的响应队列：`RPairs.rpair_*`（前端读到的第 i 个响应就是后端对第 i 个请求的回答），`RespWriters.node_cl_poison`（Node 应用写错 Content-Length 时的投毒见证），见 `docs/pair-response.md` | **有定理**（不拆分、`rpair_*`）；Node 写错 CL 的投毒**只有见证**（`node_cl_poison`）；实现级 1xx 配对**未覆盖** |
| 4 | HTTP/2 降级走私：H2.CL、H2.TE、头部/伪头里的 CR LF、`:method` 含 SP（2021） | `docs/h2-h3-design.md` §6–§8 的 H2/H3/T 决策点 | 八条公开向量逐条定位到决策点（§8 末表），其中六条违反 MUST。正面结论：`H2Msg.accept_cl_consistent` 说明 H2.CL 在 RFC 内构造不出来；`H2Trans.ex_cl_verbatim_smuggles` 说明沿用收到的 CL 确实走私（故归为偏差）；`NgxH2`/`NgxH3` 的验证器共用给出跨版本不对称 `ngx3_path_is_not_h3_conforming` | **有定理**（`accept_cl_consistent`、`DowngradeUnchecked.unchecked_boundary`）；各向量的走私本身**只有见证**；实现侧只有 nginx 接收方（`modeling-gaps` 第 11 条） |
| 5 | CL.0、H2.0（后端忽略 `Content-Length`，2022） | 内容分帧（`Spec.ReqBody`） | 新增 `Kettle.cl0_needs_a_deviation`：在 CL.0 载荷上，**任何** RFC profile 都把内容读完、连接上不留字节；`Kettle.cl0_not_nginx`：nginx 的模型读法相同；`Kettle.prefix_is_a_request`：那段内容本身是一条合法请求。所以后端那一侧的读法是偏差。`BodyDev.cl0_backend_smuggles` 用偏差 `cl0_all` 证明了走私 | **有定理**（`cl0_needs_a_deviation`、配对定理 `pair_ngx_xspec`）；攻击本身**只有见证**（`cl0_backend_smuggles`） |
| 6 | 0.CL 与 double desync（2025） | 同上，加连接级状态 | 新增 `Kettle.zero_cl_second_request`、`Kettle.zero_cl_stream_takes_two`：把 `Content-Length` 读成 0 时，`stream` 在同一条连接上取出两条请求（`/x` 与 `/evil`），strict 与 lenient 一致。double desync 还多一层：**同一条连接上后一个请求的读法依赖前一个**，而 `stream` 现在对整条连接用一个固定 profile。前半已有定理：`BodyDev.zero_cl_hops_disagree`；后半见 `ConnState.position_decides_cl0`（按位置变化的偏差） | 0.CL **有定理**（`zero_cl_second_request`）；double desync：安全条件**有定理**（`pair_ngx_xspec_sched`），攻击**只有见证**（`position_decides_cl0`） |
| 7 | Expect / 100-continue 类 desync（2025，T-Mobile、GitLab、Akamai CVE-2025-32094） | `Server.server_ok`、RFC 9110 §10.1.1 | 发送侧已形式化：`Server.v` 的 1xx 规则（Expect + Upgrade 时先 100 再 101），`rfc-requirements.md` 的 #208、#212、#214 已形式化。缺的恰是攻击依赖的那一半：**前端把非 100 的最终响应读成「不用再读内容了」**。`rfc-requirements.md` 把这些（#204–#207、#209、#211）标为「范围外：Expect 的等待时机」。现已建模分帧这一半：`Expect.abort_then_reuse_desyncs`（前端停发内容后复用连接）与 `Expect.abort_then_close`（关闭则安全）。等待时机：`theories/ExpectTiming.v` 给每条请求一个客户端动作（`CSend`/`CAbortClose`/`CAbortReuse`）和一个服务器动作（`S100Read`/`SFinalRead`/`SFinalClose`/`SFinalSkip`），两边独立取值，于是每种交错都是某一对排程；#205、#206、#209、#211、#213 允许的取值都在定理里。需求表（自动生成）里这些条目的状态没有改：它们的原文不涉及报文边界，本文说的是它们对边界的后果 | 分帧一半**有定理**（`abort_then_close`、`ExpectResp.resp_pair`）；等待时机**有定理**（`ExpectTiming.expect_timing_safe`：客户端与服务器的动作按任意排程取值，只要停发后不复用、服务器不跳过内容就不分歧）；攻击**只有见证**（`abort_then_reuse_desyncs`、`expect_abort_reuse_desyncs`、`expect_skip_smuggles`、`naive_100_poisons`）；时机是排程不是时钟 |
| 8 | 早响应 gadget（在读完内容前回最终响应，2025） | 请求与响应方向的交错 | HTTP/2 一侧已经证过：`EarlyResponse.early_final_response_is_allowed`、`early_answer_is_the_late_answer`（RFC 9113 §8.1.1 的两条 MAY）。HTTP/1.1 一侧没有对应物，`stream` 只读请求方向。现已搬到 H1：`Expect.pair_ngx_eclose`（早答后关闭）、`Expect.early_skip_smuggles`（早答后接着读即 CL.0） | **有定理**（H2 `EarlyResponse`、H1 `pair_ngx_eclose`）；H1 攻击**只有见证**（`early_skip_smuggles`） |
| 9 | 连接状态攻击：first-request validation / routing（2022）、pause-based desync（2022，Varnish CVE-2022-23959、Apache CVE-2022-22720） | 连接级 profile 与路由 | 路由分歧在 `Downgrade.RouteAgree` 定义，已在 H2/H3 降级上证出（`DowngradeAgree.route_agree_*`、`DowngradeChunked.route_agree_h2_chunked`），但比较的是请求目标、不是 Host；first-request routing 是它在 H1 连接上的一个实例。超时一侧：`Stream.stream_wait_is_real` 已说明 `SWait` 代表输入里确有不完整请求；RFC 9112 §6.3（需求表 #68）要求接收方把超时的报文视为不完整**并关闭连接**，所以「超时后保留连接复用」是对一条 MUST 的违反，不需要扩模型就能陈述为偏差——缺的是时间维度，模型里以「不完整后仍继续读」代替。现已补上：`ConnState.tstream` 带停顿，`pause_desync` 证明偏差 `reuse_after_timeout` 读出 `GET /evil`，`tstream_rfc_prefix` 证明 RFC 接收方不会；first-request routing 见 `ConnState.first_request_routing`。配对层（`theories/TwoHop.v`）：后端读到的 Host 逐条就是前端写的 Host（`pair_hosts`，RFC 后端与 nginx 后端），所以只要前端**逐条**校验/路由，后端就看不到没过校验的 Host；前端一条上游连接只放一个 Host 时，按首个请求路由的后端也一致（`routing_first_safe`）。只校验首个请求时 `Host: internal` 到达后端（`first_request_validation_bypass`） | pause：RFC 一侧**有定理**（`tstream_rfc_prefix`），攻击**只有见证**（`pause_desync`），时间只粗略建模（「两段之间超时」是输入，`reuse_after_timeout` 是布尔）；first-request routing **有定理**（`TwoHop.pair_hosts`、`routing_first_safe`，Envoy 后端 `EnvoyPair.env_reads_hosts`），攻击**只有见证**（`first_request_routing`、`first_request_routing_pair`、`EnvoyPair.env_pool_first_routing`）；first-request validation **有定理**（`TwoHop.validation_each_safe`），绕过**只有见证**（`first_request_validation_bypass`） |
| 10 | client-side desync：浏览器作前端，服务器不读 POST 内容就回答并保持连接，浏览器复用连接（2022，*Browser-Powered Desync Attacks*） | 浏览器的请求写出、攻击者（网页）的能力、连接复用策略；服务器一侧是 `BodyDev` | `theories/Browser.v`，见 `docs/browser-client.md`。攻击者能力：`fetch_allowed`（Fetch 标准与 Chromium 源码），`br_write_framing`：页面碰不到分帧。不可能性：`pair_browser_spec`/`_ngx`/`_hap`/`_node`/`_tomcat`/`_eclose`，服务器忠实或提前回应后关闭时，浏览器第 i 个回答就是它第 i 个请求的回答；`browser_get_only_safe`：只对 GET/HEAD/OPTIONS 不读内容的服务器对 `no-cors`/表单攻击者安全（`cors_options_smuggles` 说明预检放行时不再成立）。见证：`csd_smuggles`（`no-cors` POST 走私 `GET /evil`）、`csd_hijack`（不完整的走私请求吞下受害者的下一次导航）。复用策略从 Chromium/Firefox 源码读出（`chrome_reuse`、`firefox_reuse`，没有规范，可信度低一档）：`csd_needs_reuse`、`chrome_extra_no_reuse`、`incomplete_leftover_waits` | 服务器与分帧一侧**有定理**（`pair_browser_*`、`browser_get_only_safe`），攻击**只有见证**（`csd_smuggles`、`csd_hijack`、`cors_options_smuggles`）；复用策略只来自 Chromium/Firefox 源码、未实测；时序（回答是否已在缓冲里）是输入 `extra`，不是模型算出的 |

## 新增的定理（`theories/TwoHop.v`、`theories/ExpectTiming.v`，2026-12-16）

| 定理 | 类别 | 内容 |
| --- | --- | --- |
| `TwoHop.fbe_stream_prefix` | 2、9 | 连接级：后端逐条读到的（方法、target、字段表、内容）就是前端写的，字段表按给定关系比较 |
| `TwoHop.ffaithful_spec` | 2、9 | 任何 RFC profile 读 `qw_ok_ctl` 写出：字段表与写出的相同（值里 SP 串除外） |
| `TwoHop.ngx_req_fields`、`ffaithful_ngx` | 2、9 | nginx 与它同意的 RFC 读者都接受时，nginx 的字段表 = RFC 字段表滤掉名字非字母数字 `-` 的、值去首尾空白；作后端时即 `nview` 写出字段表 |
| `TwoHop.two_hop_no_hv` | 2 | H-V 不可能：后端（RFC 或 nginx）看到的每个字段都是前端写出的字段 |
| `TwoHop.two_hop_rfc_values`、`two_hop_ngx_rfc` | 2 | RFC 后端：每个名字的值列表与写出的相同；nginx 在前的特例 |
| `TwoHop.two_hop_ngx_values`、`two_hop_hap_ngx` | 2 | nginx 后端：字母数字 `-` 的名字原样可见，其他名字一律不可见；HAProxy 在前的特例。`framing_names_alnum_dash`：Host、CL、TE、Connection 都属于前者 |
| `TwoHopHap.ffaithful_hap`、`two_hop_hap_no_hv`、`two_hop_hap_values`、`hap_vh` | 2 | HAProxy 后端（`hap_req` 交给上层的字段表）：普通名字与 Host 原样可见，名字含 `_` 的字段不可见，看到的名字都来自前端写的字段；V-H 只能来自 `_` 过滤 |
| `TwoHop.hap_ngx_vh` | 2 | 见证：HAProxy 转发 `X_A: 1`，nginx 后端看不到，RFC 后端看得到（V-H） |
| `TwoHop.verbatim_rfc_same_fields`、`ngx_verbatim_vh` | 2 | 原样透传：两个 RFC 读者读出同一张表；换成 nginx 读者就出现 H-V |
| `TwoHop.pair_hosts` | 9 | 后端逐条读到的 Host 就是前端写的 Host |
| `TwoHop.validation_each_safe` | 9 | 逐条校验 Host 的前端后面，后端读到的每个 Host 都合格 |
| `TwoHop.first_request_validation_bypass` | 9 | 见证：只校验首个请求，`Host: internal` 到达后端 |
| `TwoHop.routing_first_safe`、`first_request_routing_pair` | 9 | 一条上游连接一个 Host 时按首个请求路由也一致；两个 Host 共用连接时路错 |
| `ExpectTiming.expect_timing_safe`、`_const` | 7 | 任意时机排程下，停发后关闭、服务器不跳过内容 ⇒ 后端读到完整发出请求的前缀 |
| `ExpectTiming.expect_abort_reuse_desyncs` | 7 | 见证（0.CL）：客户端看到最终响应后停发内容、复用连接，三种 RFC 服务器动作都把下一条请求读成内容 |
| `ExpectTiming.expect_skip_smuggles` | 7 | 见证（CL.0）：服务器早答后跳过内容，内容里的 `GET /evil` 被读成请求；三种 RFC 服务器动作只读出 POST |

已知缺口：

- **没有在真实环境复现。** 这批结论全部是模型层的，`hap_ngx_vh` 等见证没有在真实 nginx/HAProxy 上跑过。
- **HAProxy 作后端的字段级读法**没有定理：`hap_req` 的字段表经过 `index_all` 的整理（合并、补头），与 RFC 字段表的关系没有证；分帧级（`faithful_dev_hap`）不受影响。Envoy 作后端只有 Host（`EnvoyPair.env_reads_hosts`）。
- **透传前端**没有对应的实现模型：现有四个前端都重新序列化，`ngx_verbatim_vh` 用的是假想的透传。
- **校验与路由的谓词**是任意的 `bytes -> bool` 和按 Host 的路由；按 target、按 SNI 或按其他头部的路由没有单独陈述（按头部的情形由 `two_hop_rfc_values` 推出）。
- **时机**是排程而不是时钟：定理对所有排程成立，所以覆盖了所有时机，但不能回答「多长的超时才安全」这类问题（RFC 也不规定）。

## 与公开研究对照：有没有 Kettle 没发表过的走私（2026-12-15 核对）

对照的是 Kettle/PortSwigger 的公开文章（含 2026 年 Tom Stacey 的 *CRLF-Powered Desync Attacks*）与公开 CVE。「模型」指只有 Rocq 里 `vm_compute` 的见证，「实测」指在真实软件上跑过。

| 候选 | 本仓库 | 判断 | 已有的公开工作 |
| --- | --- | --- | --- |
| H2 降级：`:method = "CONNECT<HTAB>a:80"`，后端按空白切请求行读成 CONNECT（`DowngradeUnchecked.ex_method_ws_smuggles`） | 模型 | **变体**。Kettle 2021 已有「`:method` 里放空格做请求行注入」（Apache mod_proxy）；这里换成 HTAB、目标是让后端进入隧道，公开材料里没找到。「两边都在 RFC 内」要打折扣：RFC 9113 §8.3.1 要求 `:method` 是「valid value」（RFC 9110 的 method 是 token），§10.3 也明说伪头部拼成请求行前必须完全校验，所以接受它的前端违反的是一条 MUST，而不是全在 MAY 里 | [HTTP/2: The Sequel is Always Worse](https://portswigger.net/research/http2) |
| H2 前端边收边转、CL 与 DATA 不符时字节已发出（`H2Stream.ex_progressive_smuggles`） | 模型 | **变体**（H2.CL 的一种成因）。线上的字节和 H2.CL 相同；新的只是指出 RFC 9113 §8.1.1 明文允许「先转发、后发现畸形」 | 同上 |
| nginx `proxy_pass` 带 `$uri`，`%0D%0A` 解码进上游请求行（`NgxNgx.ngx_ngx_uri_var_smuggles`） | 模型 | **已知** | gixy `httpsplitting` 插件；PortSwigger 2026 *CRLF-Powered Desync Attacks* |
| nginx 前端 keep-alive 配置 + 上游对无 `Upgrade` 请求回 101（`ngx_ngx_ka_101_smuggles`） | 模型 | **已知**（WebSocket 走私的形状） | 0ang3el *websocket-smuggle*（2019）；Pingora 0.8.0 修复的 Upgrade 走私（不等 101 就转发，2026-03） |
| nginx 前端 `proxy_set_header Content-Length` 设错值 / 设成空（`ngx_ngx_set_cl_smuggles`、`ngx_ngx_set_te_smuggles`） | 模型 | 配置错误导致的 CL 不符 / CL.TE，**机制已知**；这两个具体配置没找到公开描述，价值有限 | Kettle 2019 |
| CONNECT：前端不等回答就进隧道，或按 CL 转发 CONNECT 的「内容」（`Connect.connect_optimistic_smuggle`、`connect_cl_smuggle`） | 模型 | **已知** | Traefik CVE-2026-71324（2026-08，H2/H3 CONNECT 体在后端确认前就发出）；Pingora 0.8.0 的 Upgrade 走私（同一形状） |
| Node 应用写错 Content-Length 造成响应队列投毒（`RespWriters.node_cl_poison`） | 模型 | **已知**（Node 的 `strictContentLength` 选项就是为此加的；响应队列投毒是 Kettle 2021） | Node.js 文档；Kettle 2021 |
| client-side desync 里 CORS 预检放行后的 OPTIONS 带体（`Browser.cors_options_smuggles`） | 模型 | **变体**，没找到公开描述；前提是目标服务器对攻击者的源放行 OPTIONS，实用性低 | Kettle 2022 只用 `no-cors` POST |
| Chrome/Firefox 对 `Connection: keep-alive, close`、回答后多余字节的复用分歧（`reuse_disagree`、`reuse_disagree_extra`） | 读源码，未实测 | 浏览器行为差异本身不是走私；Kettle 2022 只笼统说「浏览器收到多余数据会丢掉连接」，两家的具体分歧没找到公开描述 | Kettle 2022 |

结论：**目前没有一条可以算作 Kettle 和其他公开工作都没发表过的新走私类。** 最接近的是 `CONNECT<HTAB>` 降级，它是 Kettle 2021 `:method` 请求行注入的变体，而且在真实前端上还没有复现（还不知道有哪个前端接受 HTAB）。本仓库真正多出来的是**定理**一侧：哪些组合证明了没有走私、哪些攻击必须依赖哪个偏差。

## 比文献多出来的一条

`docs/h2-h3-design.md` §7 的候选见证 2 已经在 `theories/H2Stream.v` 里判定**成立**：前端在 `H2ClCheckTiming = Progressive`（RFC 9113 §8.1.1 明文承认的做法）下边收边转，内容还没收完就只能沿用报文自带的 `content-length` 并开始发；等发现 CL 与 DATA 总长不符时，字节已经在后端连接上，后端取出了两条请求，第二条是攻击者的。

这一条**不需要任何实现 bug**：所有取值都在 RFC 内。因此它不会出现在以漏洞为单位的报告里，公开向量表里也没有它。（2026-12-15 补注：线上字节与 H2.CL 相同，应算作 H2.CL 的一种成因，而不是新类别，见上一节。）这是本文范围内，形式化相对差分测试给出的一个具体增量；同一节里的候选见证 1（trailer 合并带 `content-length`）则被判为**构造不出来**（`H2Trans.ex_merged_trailer_cl_rejected`），这是个负面结论，但它把风险范围收窄了。

## 新增的见证（`theories/Kettle.v`）

| 定理 | 内容 |
| --- | --- |
| `prefix_is_a_request` | 被当作内容的那 31 个字节，本身是一条合法请求（目标 `/evil`） |
| `cl0_needs_a_deviation` | 在 `Content-Length: 31` 的载荷上，任何 RFC profile 读出的内容恰是那段前缀，连接上不留字节 |
| `cl0_not_nginx` | nginx 1.31.10 的模型读法相同（`acc_view` 给出同一内容、空余量） |
| `zero_cl_second_request` | 把同一段字节的 `Content-Length` 换成 0，任何 RFC profile 都在空行处结束请求，前缀留在连接上 |
| `zero_cl_stream_takes_two` | 连接级读法：`stream` 取出 `/x` 与 `/evil` 两条请求，strict 与 lenient 一致 |
| `leftover_reading_is_unique` | 留在连接上的字节，任何两个 profile 读成同一条请求（`req_unique` 在该载荷上的实例） |

这六条合起来说明：CL.0/0.CL 这一族的分歧**不在语法层**。模型在两种载荷上都没有给出第二种读法，分歧只在「这一跳有没有读内容」。所以偏差维度要加在内容分帧上，不是在字段文法上。

## Node.js（llhttp 9.5.0）的补充

`docs/node-profile.md` 把 Node.js 26.15.0 的 `http` 模块按同样的方法做了：函数模型 `theories/Llhttp.v`，`node_req_agree` 证明 Node.js 与任何 RFC profile 都接受时读法相同，唯一例外是「升级提前退出」。对照上表：

- 第 9 类：`NodeReq.node_dev_upgrade_split` 是第一个以「读」为输入的模型（`node_feed`）。没有 `upgrade` 监听器时，Upgrade 请求之后同一次读里的字节被丢掉，下一次读里的照常处理，所以边界取决于 TCP 分段；`node_upgrade_next_read` 给出随之而来的回应错位。
- 第 1 类：`NodeReq.node_dev_upgrade_chunked`：`Transfer-Encoding: chunked;x=1` 加 Upgrade，llhttp 认为没有内容并升级，带 `chunked_params` 的 profile 读出 chunked 内容和其后的第二条请求，是一处真实的边界分歧（已在 Node.js 26.15.0 上看到）。
- 第 3 类：`Connection: close`（含 trailer 里的 close）后的流水线请求让 Node.js 回 400，400 取代了第一条请求的回应（`node_trailer_close`；RFC 不把 trailer 当连接选项，`rfc_trailer_close`）。

## Envoy 代理的实测对应（`docs/envoy-profile.md`）

Envoy 1.40.2 的 profile 覆盖代理的两个方向，所以对上表几类直接相关（读源码 + 实测，不是证明）：

- **第 1 类（TE/CL 混淆）**：Envoy 对 TE+CL 并存回 400、对非精确 `chunked` 的 TE 回 501、对重复 Content-Length 回 400（限制表）。请求与响应两个方向都如此，畸形的上游响应（TE+CL、204/1xx 带 CL）一律回 502 而不透传。
- **第 2 类（头部混淆探测）**：偏差 D3「字段值里单独 CR 被剥、后面字节并进值」正是 H-V 探测的形状——前端把 `X: b\rY: c` 读成一个头、后端可能读成两个。D6「重复 Host 被转发」是另一个一跳接受、一跳可能拒的点。这些取值在 `envoy_profile` 里要么是偏差、要么被字段 token 校验拒绝，和 `req_unique` 的结论一致：同一跳 RFC 内分歧只能是接受/拒绝之差。
- **第 3 类（响应拆分/队列投毒）**：`diff/envoy_resp.py` 实测 Envoy 不拆响应——按 Content-Length 分帧时体里像响应的字节留在体内，close-delimited 重编码成 chunked，畸形响应 fail-closed 502。这对应 `RSer.no_response_splitting_through_proxy` 与 `NgxFwd.ngx_fwd_no_split`/`HapFwd.hap_fwd_no_split` 证明的 RFC 层性质；Envoy 这里是实测，把那几条定理当底。
- **缺口**：Envoy 改写请求发往后端的字节级细节（target 归一、Host 改写、注入头）与「代理改写请求后发往后端」这个横贯缺口是同一个——目前只有 `H1Ser.fwd` 这个 RFC 合规转发器，没有 Envoy 自己的请求方向转发模型。

## 扩展顺序建议

1. **`BodyDev`：内容分帧的偏差词汇。** 至少要能表达三种做法：无条件忽略 `Content-Length`；按状态码或响应路径决定是否读完内容（CL.0 多发于错误响应、重定向、静态文件）；对 GET/HEAD/OPTIONS 不读内容。挂载点是 `Spec.ReqBody`，对应 `Deviation.XChunked`/`XFields` 的写法。这一步做完，第 5、6 类就从「可陈述」变成「有定理」。
   **已完成**（`theories/BodyDev.v`）：`cl0_backend_smuggles`（nginx 在前、CL.0 后端读出未转发的 `GET /evil`）、`zero_cl_hops_disagree`（0.CL），以及偏差不生效时的配对定理 `pair_ngx_xspec`。
2. ~~**代理改写请求后发往后端。**~~ 已完成：`theories/ReqFwd.v` 与 `theories/Pair.v`。下一步是给发送器加偏差参数，让它能写出两端实际会转发、而严格文法之外的字节（`docs/pair-nginx-haproxy.md` 前提 2）。
3. ~~**连接级 profile。**~~ 已完成：`theories/ConnState.v`，配对层的 Host 一致性见 `theories/TwoHop.v`。 让 `stream` 的 profile 可以随连接上已处理的请求数或上一次的结果变化。first-request validation/routing、double desync、pause-based desync 都需要它，`RouteAgree` 也要靠它才能证。
4. ~~**Expect 与早响应搬到 H1。**~~ 已完成：`theories/Expect.v`、`theories/ExpectTiming.v`。 以 `EarlyResponse.v` 为样板，把「最终响应早于内容读完」写进 H1 的连接模型，再把需求表里 Expect 的几条从「范围外」改回范围内。

## 出处

- *HTTP Desync Attacks: Request Smuggling Reborn*（2019）：<https://portswigger.net/research/http-desync-attacks-request-smuggling-reborn>
- *HTTP/2: The Sequel is Always Worse*（2021）：<https://portswigger.net/research/http2>
- *Browser-Powered Desync Attacks: A New Frontier in HTTP Request Smuggling*（2022）：<https://portswigger.net/research/browser-powered-desync-attacks>
- *HTTP/1.1 must die: the desync endgame*（2025）：<https://portswigger.net/research/http1-must-die>
- Tom Stacey、Tobia Righi，*CRLF-Powered Desync Attacks*（PortSwigger，2026）：<https://portswigger.net/research/crlf-powered-desync-attacks>
- gixy `httpsplitting`：<https://github.com/yandex/gixy/blob/master/docs/en/plugins/httpsplitting.md>
- 0ang3el，*websocket-smuggle*（2019）：<https://github.com/0ang3el/websocket-smuggle>
- Cloudflare，Pingora 的走私漏洞（2026-03）：<https://blog.cloudflare.com/pingora-oss-smuggling-vulnerabilities>
- Traefik CVE-2026-71324（2026-08）：<https://securelayer7.net/lab/cve-2026-71324-traefik-h2-connect-pool-poisoning-response-smuggling>
