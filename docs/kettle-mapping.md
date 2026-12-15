# 把 James Kettle 的 desync 工作映射到本项目的形式化 profile

本文把 PortSwigger（James Kettle）2019–2025 的请求走私/desync 系列工作，逐类映射到本仓库的决策点、偏差与定理上，目的有两个：

1. 说明**从形式化出发**能不能推导出这些由 RFC 实现不一致引发的问题——哪些类别已经被现有定理或已证偏差覆盖，哪些只是「能表达但还没建模」。
2. 给后续扩展排序：缺口写成「要加什么定义、要证什么定理」，而不是「要再跑一轮测试」。

方法上的一条界线：这里引用这些工作只作为**覆盖检验的标尺**，不复现它们的实验。本项目的偏差一律由精化证明产生（`docs/profile-design.md`），差分测试只用于核对模型是否读错了源码（`docs/differential.md`）。所以下表里「本项目的对应」一列给的是定理名或缺口，不是载荷命中率。

## 结论

- **十类攻击里（第 10 类 client-side desync 是后加的一行），最初四类有定理级的对应；现在每一行都有定理（第 7 类只有分帧那一半）**（client-side desync 见 `theories/Browser.v`）。最初的四类是：TE/CL 混淆、行结尾与头部混淆、响应拆分与响应队列投毒、HTTP/2 降级走私。HTTP/2 降级这一类上，形式化给出的结论比公开向量表**多一条**：`H2Stream.ex_progressive_smuggles` 的走私不需要任何实现 bug，全部取值都在 RFC 内（§「比文献多出来的一条」）。
- **三类能被精确陈述、但要先补一个偏差维度**（现已补上，见第 5、6、10 行）：CL.0、0.CL、client-side desync。它们都是「一跳读了内容、另一跳没读」，而本仓库的偏差词汇（`theories/Deviation.v`）只覆盖 chunk 行与字段节，**内容分帧这一步没有偏差词汇**。本文附带的 `theories/Kettle.v` 把这件事证了下来：在这些载荷上，RFC 侧的读法是唯一的，所以攻击必须由偏差提供，而那个偏差现在无处挂载。
- **两类需要给 profile 加一个维度**：Expect/早响应类与连接状态类（first-request routing、double desync、pause-based desync）。它们都要求 profile 随**连接上的位置**变化，而现在 `Stream.stream` 对一条连接只用一个固定的 `Profile`。
- 还有一条横贯所有类别的缺口，和 HTTP Garden 对照时已经指出过：**代理改写请求后发往后端的那一步没有建模**。这一条已经补上：`theories/ReqFwd.v` 给出请求方向的通用发送器，`theories/Pair.v` 给出 nginx proxy 模块与 HAProxy `h1_make_*` 的请求方向模型，并证出 nginx/HAProxy 两两组合的配对定理；剩下的前提与缺口见 `docs/pair-nginx-haproxy.md`。Kettle 的 V-H/H-V（前后端看到的头部不同）落在那里尚未覆盖的语义面上。

## 逐类映射

| # | 攻击类别（出处） | 形式化里的位置 | 本项目的对应 | 状态 |
| --- | --- | --- | --- | --- |
| 1 | CL.TE / TE.CL / TE.TE，混淆 `Transfer-Encoding`（2019） | 决策点 `te_with_cl`、`other_codings`、`te_in_http10`、`cl_duplicates` | `Ambiguity.req_unique`、`Stream.stream_comparable`：任何两个 RFC 内 profile 接受时边界相同，所以这一族必须有一方偏离 RFC。实现侧：`HapChunked.hap_chunked_refines`（chunk 行必须 CRLF 收尾，这一段无偏差）、`HapReq` 的 `hap_te_elem_rejected`（`TE: a@b, chunked` 回 422）、nginx 只认精确的 `chunked`（`NgxReq`） | 已覆盖 |
| 2 | 头部混淆探测：行前空格、裸 LF 作终止符、重复 Host、冒号前空白、obs-fold（2019/2025 的 V-H、H-V 探测） | `bare_lf_start/fields/trailer`、`skip_leading_empty`、`consume_ws_lines`、`unfold_obs_fold_*`、`lenient_request_line`、`ws_colon` | 这些取值**都在 RFC 内**（MAY），所以同一跳上的分歧只能是「一方接受、一方拒绝」（`req_unique` 的拒绝支由 `Ambiguity.allowed_reject_not_complete` 说明更宽）。2025 文里「某库把裸 LF 当头部终止符、RFC 9112 允许、因而在前端后面可利用」这一条，在模型里就是 `bare_lf_fields = true`，而且是 `NgxHeaders.ngx_headers_refines` 的前提之一。已证偏差：`NgxReqLine.ngx_leading_crlf_needed`（方法前的裸 CR 串）、`NgxHeaders.ngx_ignore_bad_names_needed`（名字非 token 的行被丢掉而不是拒绝，正是 H-V 的形状） | 已覆盖（单跳） |
| 3 | 响应队列投毒、响应拆分（2021/2025） | 响应方向的转发 | `RSer.no_response_splitting_through_proxy`、`NgxFwd.ngx_fwd_no_split`、`HapFwd.hap_fwd_no_split`：合规转发不可能拆出第二个响应。唯一能拆的是 nginx 的 1xx 偏差 `NgxResp.ngx_resp_dev_1xx` → `NgxFwd.ngx_fwd_dev_1xx_split`：带 `Content-Length` 的 100 被当成最终响应，下游多读出一个响应。前后端组合上的响应队列：`RPairs.rpair_*`（前端读到的第 i 个响应就是后端对第 i 个请求的回答），`RespWriters.node_cl_poison`（Node 应用写错 Content-Length 时的投毒见证），见 `docs/pair-response.md` | 已覆盖 |
| 4 | HTTP/2 降级走私：H2.CL、H2.TE、头部/伪头里的 CR LF、`:method` 含 SP（2021） | `docs/h2-h3-design.md` §6–§8 的 H2/H3/T 决策点 | 八条公开向量逐条定位到决策点（§8 末表），其中六条违反 MUST。正面结论：`H2Msg.accept_cl_consistent` 说明 H2.CL 在 RFC 内构造不出来；`H2Trans.ex_cl_verbatim_smuggles` 说明沿用收到的 CL 确实走私（故归为偏差）；`NgxH2`/`NgxH3` 的验证器共用给出跨版本不对称 `ngx3_path_is_not_h3_conforming` | 已覆盖 |
| 5 | CL.0、H2.0（后端忽略 `Content-Length`，2022） | 内容分帧（`Spec.ReqBody`） | 新增 `Kettle.cl0_needs_a_deviation`：在 CL.0 载荷上，**任何** RFC profile 都把内容读完、连接上不留字节；`Kettle.cl0_not_nginx`：nginx 的模型读法相同；`Kettle.prefix_is_a_request`：那段内容本身是一条合法请求。所以后端那一侧的读法是偏差。`BodyDev.cl0_backend_smuggles` 用偏差 `cl0_all` 证明了走私 | 有定理（`BodyDev`） |
| 6 | 0.CL 与 double desync（2025） | 同上，加连接级状态 | 新增 `Kettle.zero_cl_second_request`、`Kettle.zero_cl_stream_takes_two`：把 `Content-Length` 读成 0 时，`stream` 在同一条连接上取出两条请求（`/x` 与 `/evil`），strict 与 lenient 一致。double desync 还多一层：**同一条连接上后一个请求的读法依赖前一个**，而 `stream` 现在对整条连接用一个固定 profile。前半已有定理：`BodyDev.zero_cl_hops_disagree`；后半见 `ConnState.position_decides_cl0`（按位置变化的偏差） | 有定理（`BodyDev`、`ConnState`） |
| 7 | Expect / 100-continue 类 desync（2025，T-Mobile、GitLab、Akamai CVE-2025-32094） | `Server.server_ok`、RFC 9110 §10.1.1 | 发送侧已形式化：`Server.v` 的 1xx 规则（Expect + Upgrade 时先 100 再 101），`rfc-requirements.md` 的 #208、#212、#214 已形式化。缺的恰是攻击依赖的那一半：**前端把非 100 的最终响应读成「不用再读内容了」**。`rfc-requirements.md` 把这些（#204–#207、#209、#211）标为「范围外：Expect 的等待时机」。现已建模分帧这一半：`Expect.abort_then_reuse_desyncs`（前端停发内容后复用连接）与 `Expect.abort_then_close`（关闭则安全） | 有定理（`Expect`，分帧一半） |
| 8 | 早响应 gadget（在读完内容前回最终响应，2025） | 请求与响应方向的交错 | HTTP/2 一侧已经证过：`EarlyResponse.early_final_response_is_allowed`、`early_answer_is_the_late_answer`（RFC 9113 §8.1.1 的两条 MAY）。HTTP/1.1 一侧没有对应物，`stream` 只读请求方向。现已搬到 H1：`Expect.pair_ngx_eclose`（早答后关闭）、`Expect.early_skip_smuggles`（早答后接着读即 CL.0） | 有定理（`Expect`） |
| 9 | 连接状态攻击：first-request validation / routing（2022）、pause-based desync（2022，Varnish CVE-2022-23959、Apache CVE-2022-22720） | 连接级 profile 与路由 | 路由分歧已在 `Downgrade.RouteAgree` 定义、未证，first-request routing 正是它的一个实例。超时一侧：`Stream.stream_wait_is_real` 已说明 `SWait` 代表输入里确有不完整请求；RFC 9112 §6.3（需求表 #68）要求接收方把超时的报文视为不完整**并关闭连接**，所以「超时后保留连接复用」是对一条 MUST 的违反，不需要扩模型就能陈述为偏差——缺的是时间维度，模型里以「不完整后仍继续读」代替。现已补上：`ConnState.tstream` 带停顿，`pause_desync` 证明偏差 `reuse_after_timeout` 读出 `GET /evil`，`tstream_rfc_prefix` 证明 RFC 接收方不会；first-request routing 见 `ConnState.first_request_routing` | 有定理（`ConnState`） |
| 10 | client-side desync：浏览器作前端，服务器不读 POST 内容就回答并保持连接，浏览器复用连接（2022，*Browser-Powered Desync Attacks*） | 浏览器的请求写出、攻击者（网页）的能力、连接复用策略；服务器一侧是 `BodyDev` | `theories/Browser.v`，见 `docs/browser-client.md`。攻击者能力：`fetch_allowed`（Fetch 标准与 Chromium 源码），`br_write_framing`：页面碰不到分帧。不可能性：`pair_browser_spec`/`_ngx`/`_hap`/`_node`/`_tomcat`/`_eclose`，服务器忠实或提前回应后关闭时，浏览器第 i 个回答就是它第 i 个请求的回答；`browser_get_only_safe`：只对 GET/HEAD/OPTIONS 不读内容的服务器对 `no-cors`/表单攻击者安全（`cors_options_smuggles` 说明预检放行时不再成立）。见证：`csd_smuggles`（`no-cors` POST 走私 `GET /evil`）、`csd_hijack`（不完整的走私请求吞下受害者的下一次导航）。复用策略从 Chromium/Firefox 源码读出（`chrome_reuse`、`firefox_reuse`，没有规范，可信度低一档）：`csd_needs_reuse`、`chrome_extra_no_reuse`、`incomplete_leftover_waits` | 已覆盖（`Browser`） |

## 比文献多出来的一条

`docs/h2-h3-design.md` §7 的候选见证 2 已经在 `theories/H2Stream.v` 里判定**成立**：前端在 `H2ClCheckTiming = Progressive`（RFC 9113 §8.1.1 明文承认的做法）下边收边转，内容还没收完就只能沿用报文自带的 `content-length` 并开始发；等发现 CL 与 DATA 总长不符时，字节已经在后端连接上，后端取出了两条请求，第二条是攻击者的。

这一条**不需要任何实现 bug**：所有取值都在 RFC 内。因此它不会出现在以漏洞为单位的报告里，公开向量表里也没有它。这是本文范围内，形式化相对差分测试给出的一个具体增量；同一节里的候选见证 1（trailer 合并带 `content-length`）则被判为**构造不出来**（`H2Trans.ex_merged_trailer_cl_rejected`），这是个负面结论，但它把风险范围收窄了。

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
3. **连接级 profile。** 让 `stream` 的 profile 可以随连接上已处理的请求数或上一次的结果变化。first-request validation/routing、double desync、pause-based desync 都需要它，`RouteAgree` 也要靠它才能证。
4. **Expect 与早响应搬到 H1。** 以 `EarlyResponse.v` 为样板，把「最终响应早于内容读完」写进 H1 的连接模型，再把需求表里 Expect 的几条从「范围外」改回范围内。

## 出处

- *HTTP Desync Attacks: Request Smuggling Reborn*（2019）：<https://portswigger.net/research/http-desync-attacks-request-smuggling-reborn>
- *HTTP/2: The Sequel is Always Worse*（2021）：<https://portswigger.net/research/http2>
- *Browser-Powered Desync Attacks: A New Frontier in HTTP Request Smuggling*（2022）：<https://portswigger.net/research/browser-powered-desync-attacks>
- *HTTP/1.1 must die: the desync endgame*（2025）：<https://portswigger.net/research/http1-must-die>
