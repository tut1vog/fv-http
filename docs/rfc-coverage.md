# RFC 章节覆盖度（H1 / H2 / H3）

本文按 RFC、按章节汇总「RFC 原文 → Rocq 形式化语义」的翻译进度，回答一个问题：HTTP/1.1、HTTP/2、HTTP/3 的 RFC 是否已经全部译成了形式化语义。

它不是新的基线，而是现有三张逐条基线的章节汇总：

- [`rfc-requirements.md`](rfc-requirements.md)：RFC 9112、9110、9111（由 `scripts/rfc-reqs/classify.py` 生成）
- [`h2-requirements.md`](h2-requirements.md)：RFC 9113、7541（`classify-h2.py`）
- [`h3-requirements.md`](h3-requirements.md)：RFC 9114、9204（`classify-h3.py`）

三张表逐条列出带 BCP 14 关键词（MUST、SHOULD、MAY 等）的句子并标注状态。本文的数字从这三张表按章节号聚合得到，基线是 main `039a615`（#110）。核对时：`theories/` 中没有 `Admitted`、`admit`、`Axiom`、`Parameter`（`scripts/check-assumptions.sh` 的检查项），main 上 CI 的 build 是 success，抽查的定理名（见各节「主要 Rocq 文件」列）都能在 `theories/` 里找到。

## 状态的含义

| 状态 | 含义 | 是否进分母 |
| --- | --- | --- |
| 已形式化 | 条款在 Rocq 里有定义或定理；含「生成侧（由严格文法体现）」和 H2 的「条款合读」 | 是 |
| 有意近似 | 范围内，但模型陈述不了（QUIC 的动作、部署事实、RFC 没给出的时间窗口），H2/H3 里标为「永久」 | 是 |
| 实现上限 | 长度、大小等由实现自定的上限，交给 profile 的上限字段 | 否 |
| 有意排除（范围外） | 不移动报文边界、也不改变接收方接受集的条款：注册表、TLS、应用语义、认证、内容协商、调度策略等 | 否 |
| 还没做 | 范围内、尚未形式化 | 是 |

截至 #110，三张表里「还没做」都是 0。

## 总表

| RFC | 条目 | 已形式化 | 有意近似 | 还没做 | 实现上限 | 有意排除 | 范围内完成度 | 有意排除占全部条目 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| RFC 9112（HTTP/1.1） | 133 | 100 | 0 | 0 | 3 | 30 | 100/100 = 100% | 23% |
| RFC 9110（语义） | 412 | 218 | 0 | 0 | 7 | 187 | 218/218 = 100% | 45% |
| RFC 9111（缓存） | 97 | 82 | 0 | 0 | 0 | 15 | 82/82 = 100% | 15% |
| RFC 9113（HTTP/2） | 279 | 205 | 0 | 0 | 3 | 71 | 205/205 = 100% | 25% |
| RFC 7541（HPACK） | 21 | 20 | 0 | 0 | 0 | 1 | 20/20 = 100% | 5% |
| RFC 9114（HTTP/3） | 240 | 152 | 3 | 0 | 0 | 85 | 152/155 ≈ 98% | 35% |
| RFC 9204（QPACK） | 47 | 42 | 0 | 0 | 2 | 3 | 42/42 = 100% | 6% |

---

## RFC 9112（HTTP/1.1）

| § | 标题 | 已形式化 | 有意近似 | 实现上限 | 有意排除 | 主要 Rocq 文件 | 说明 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Introduction | 0 | 0 | 0 | 1 | | BCP 14 声明 |
| 2 | Message | 11 | 0 | 0 | 2 | `Abnf`、`Grammar`、`Spec` | 排除：§2.3 何时降级到 HTTP/1.0（部署选择） |
| 3 | Request Line | 18 | 0 | 3 | 1 | `Spec`、`Grammar`、`Proxy`、`LastHop`、`SenderRules` | 上限：方法、target、请求行长度；排除：§3.3 从连接上下文推断 authority |
| 4 | Status Line | 4 | 0 | 0 | 0 | `Response`、`RRole` | |
| 5 | Field Syntax | 6 | 0 | 0 | 0 | `Spec`、`SpRun`、`RRole` | |
| 6 | Message Body | 30 | 0 | 0 | 0 | `Spec`、`Response`、`H1Ser`、`RSer` | |
| 7 | Transfer Codings | 12 | 0 | 0 | 4 | `Spec.Chunked`、`Grammar` | 排除：§7.3 注册表 |
| 8 | Handling Incomplete Messages | 1 | 0 | 0 | 1 | `ConnState` | 排除：超时或取消时是否先回错误 |
| 9 | Connection Management | 18 | 0 | 0 | 20 | `RStream`、`Client`、`SenderRules`、`LastHop`、`Stream` | 排除：10 条连接管理策略（超时、重试、并行处理），8 条 §9.8 TLS 关闭 |
| 10 | Enclosing Messages as Data | 0 | 0 | 0 | 1 | | message/http 媒体类型 |

**结论**：完整覆盖。所有影响分帧的条款都已形式化，排除的是连接策略和 TLS 关闭。

## RFC 9110（HTTP 语义）

| § | 标题 | 已形式化 | 实现上限 | 有意排除 | 主要 Rocq 文件 | 排除的理由 |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | Conformance | 1 | 2 | 5 | | 注册表、一般一致性声明 |
| 3 | Terminology and Core Concepts | 1 | 0 | 1 | | 连接与用户身份的关系 |
| 4 | Identifiers | 7 | 1 | 11 | `Grammar`、`Spec.target_ok`、`Spec.effective_authority` | §4.3 源的信任与 TLS 证书校验（9 条）、资源命名、TLS 通道 |
| 5 | Fields | 26 | 2 | 1 | `Grammar`、`Spec`、`Bytes.split_list`、`SenderRules` | 注册表 |
| 6 | Message Abstraction | 16 | 0 | 3 | `Response`、`Spec`（trailer）、`Origin` | 降级触发、字段定义规则、时钟精度 |
| 7 | Routing HTTP Messages | 37 | 0 | 8 | `Proxy`、`H1Ser`、`Server`、`Tunnel`、`LastHop` | §7.4 421、环路保护、Via 的接收端解释、防火墙部署、协议切换的应用语义 |
| 8 | Representation Data and Metadata | 17 | 0 | 17 | `Spec`（§8.6 Content-Length）、`Origin`（§8.8 验证器） | §8.3–§8.5、§8.7 内容类型、编码、语言、位置（15 条）等 |
| 9 | Methods | 10 | 0 | 36 | `Spec`（CONNECT、OPTIONS、HEAD）、`Proxy`（Max-Forwards）、`Server` | 方法的应用语义（GET/POST/PUT/DELETE 的效果、幂等与安全的应用后果）、TRACE 回显、客户端重试 |
| 10 | Message Context | 7 | 0 | 26 | `Expect`、`Server` | §10.1.2–§10.1.5 信息性请求字段（From、Referer、User-Agent 等，13 条）、§10.2 信息性响应字段（5 条）、Expect 的等待时机（8 条） |
| 11 | HTTP Authentication | 0 | 0 | 11 | | 按计划不做 |
| 12 | Content Negotiation | 2 | 0 | 10 | `Cache`（Vary） | 按计划不做；只形式化了 Vary |
| 13 | Conditional Requests | 40 | 0 | 0 | `Conditional`、`Origin` | |
| 14 | Range Requests | 22 | 0 | 1 | `Range`、`Client206`、`Sender` | 客户端对 Accept-Ranges 的推断 |
| 15 | Status Codes | 32 | 2 | 41 | `Response`、`Server`、`Spec.Allowed` | 状态码的应用语义（21 条）、§15.4 重定向的用户代理语义（18 条）、客户端重试 |
| 16 | Extending HTTP | 0 | 0 | 16 | | 注册表与给扩展作者的规则 |

**结论**：在定下的范围内完整覆盖，但这是七份 RFC 里排除得最多的一份，412 条里 187 条（45%）被划到范围外。已形式化的是与分帧、路由、转发、条件请求、Range、缓存相关的部分；§11 认证、§12 内容协商、§8 的内容元数据、§9 各方法的应用语义、§15 各状态码的应用语义与重定向，基本没有翻译。

## RFC 9111（缓存）

| § | 标题 | 已形式化 | 有意排除 | 主要 Rocq 文件 | 排除的理由 |
| --- | --- | --- | --- | --- | --- |
| 1 | Introduction | 2 | 1 | `Cache` | BCP 14 声明 |
| 2 | Overview of Cache Operation | 0 | 1 | | 代理身份与缓存键 |
| 3 | Storing Responses | 12 | 7 | `Cache`、`CacheMore`、`Client206` | 何时删除字段、trailer 的存储表示、省略更新的字段 |
| 4 | Constructing Responses from Caches | 36 | 1 | `Cache`、`CacheMore`、`CacheKey` | 多份响应的偏好排序 |
| 5 | Header Field Definitions | 32 | 5 | `Cache`（`cache_cfg` 的 `k_qualified`、`k_date_ci`、`k_mu`） | 注册表、存储介质、内容变换 |

**结论**：完整覆盖，排除项都是存储表示和实现选择。

## RFC 9113（HTTP/2）

| § | 标题 | 已形式化 | 有意近似 | 实现上限 | 有意排除 | 主要 Rocq 文件 | 说明 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 2 | Protocol Overview | 0 | 0 | 0 | 1 | | BCP 14 声明 |
| 3 | Starting HTTP/2 | 6 | 0 | 0 | 3 | `H2Frame`（连接前导） | 排除：ALPN 与 TLS 协商 |
| 4 | HTTP Frames | 11 | 0 | 1 | 0 | `H2Wire`、`H2Frame` | 上限：帧长 |
| 5 | Streams and Multiplexing | 28 | 0 | 0 | 16 | `H2State`、`H2ClosedSignal`、`H2Flow`、`H2Stream`、`H2Errata` | §5.1 closed 状态的第二个 MAY 以「对端已收到关闭信号」为输入建模（`H2ClosedSignal`：只会把接受改成连接错误，不改流状态）；排除：连接关闭与错误上报策略、扩展协商、调度 |
| 6 | Frame Definitions | 94 | 0 | 1 | 8 | `H2Frame`、`H2Settings`、`H2Flow`、`H2Push` | 排除：PING 调度、GOAWAY 的日志与关闭策略等 |
| 7 | Error Codes | 2 | 0 | 0 | 0 | `H2Frame` | |
| 8 | Expressing HTTP Semantics | 61 | 0 | 0 | 9 | `H2Msg`、`H2Resp`、`H2Push`、`H2Send`、`H2Enc`、`PushCache`、`Translate` | 排除：权威性判定、优先级调度、应用层接口、推送顺序 |
| 9 | Additional HTTP Requirements / Considerations | 0 | 0 | 0 | 25 | | 全部是 TLS 配置与连接复用 |
| 10 | Security Considerations | 3 | 0 | 1 | 9 | `H2Msg`、`H2Send` | 排除：压缩与机密性、资源限制、多租户 |

**结论**：范围内完整（原先唯一的永久近似，§5.1 的关闭信号，已以信号为输入建模）；§9（TLS 与复用）整节排除。CONNECT（§8.5）与扩展 CONNECT 见下面 RFC 8441 一节。

## RFC 7541（HPACK）

| § | 标题 | 已形式化 | 有意排除 | 主要 Rocq 文件 |
| --- | --- | --- | --- | --- |
| 1 | Introduction | 0 | 1 | |
| 2 | Compression Process Overview | 4 | 0 | `Hpack` |
| 3 | Header Block Decoding | 1 | 0 | `Hpack` |
| 4 | Dynamic Table Management | 3 | 0 | `Hpack` |
| 5 | Primitive Type Representations | 4 | 0 | `Hpack`、`HpackTables` |
| 6 | Binary Format | 6 | 0 | `Hpack`、`H2Enc` |
| 7 | Security Considerations | 2 | 0 | `Hpack` |

**结论**：完整覆盖。

## RFC 9114（HTTP/3）

| § | 标题 | 已形式化 | 有意近似 | 有意排除 | 主要 Rocq 文件 | 说明 |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | HTTP/3 Protocol Overview | 0 | 0 | 1 | | BCP 14 声明 |
| 3 | Connection Setup and Management | 0 | 0 | 19 | | 整节排除：端点发现与 Alt-Svc、QUIC 版本与 ALPN、连接复用 |
| 4 | Expressing HTTP Semantics | 62 | 1 | 19 | `H3Msg`、`H3Cancel`、`H3Abort`、`H3Push`、`Translate`、`EarlyResponse` | 中止流：HTTP/3 层要求 QUIC 中止哪些方向已建模（`H3Abort`，动作本身在 QUIC）；近似：服务器是否权威是部署事实；排除：CONNECT 的 TCP 侧、增量处理、重试 |
| 5 | Connection Closure | 3 | 0 | 14 | `H3Cancel` | 大部分排除：连接关闭与错误上报策略 |
| 6 | Stream Mapping and Usage | 22 | 0 | 5 | `H3Stream2`、`H3Wire` | 排除：QUIC 传输参数与配额 |
| 7 | HTTP Framing Layer | 55 | 2 | 2 | `H3Frame`、`H3Settings`、`H3Push`、`H3Abort` | CANCEL_PUSH 后中止发送资源、重置已打开的推送流已建模（`H3Abort`）；近似：是否记住服务器设置是存储策略，「长时间内不复用 push ID」没有时间窗口 |
| 8 | Error Handling | 3 | 0 | 0 | `H3Cancel`、`Schema` | |
| 9 | Extensions to HTTP/3 | 3 | 0 | 2 | `H3Settings`、`H3Frame` | 排除：扩展协商 |
| 10 | Security Considerations | 4 | 0 | 7 | `H3Msg`、`H3Send` | 排除：资源限制、压缩与机密性 |
| 11 | IANA Considerations | 0 | 0 | 16 | | 注册表 |

**结论**：HTTP 那一层接近完整（范围内 152/155）；连接建立（§3）和关闭（§5）基本没有翻译，因为本开发把 QUIC 当可信基（见 [`h2-h3-design.md`](h2-h3-design.md) §1）。原先 6 条永久近似里，3 条「动作在 QUIC 层」的已改为建模 HTTP/3 层发出的请求（`H3Abort`）；剩下 3 条是部署事实（#92 服务器对 origin 是否权威）、存储策略（#176 是否记住服务器设置，RFC 本身允许不存）和没有时间窗口的 SHOULD（#192 长时间内不复用 push ID），都不涉及报文边界。

## RFC 8441 / RFC 9220（扩展 CONNECT，H2/H3 上的 WebSocket）

这两份 RFC 不在生成的需求表里，下面逐条列出 BCP 14 句子（RFC 8441 §3–§5，RFC 9220 §3）。文件：`theories/H2Connect.v`。

| RFC § | 关键词 | 条款 | 状态 | Rocq |
| --- | --- | --- | --- | --- |
| 8441 §3 | MUST | SETTINGS_ENABLE_CONNECT_PROTOCOL 的值必须是 0 或 1 | 已形式化 | `ecp_value_ok` |
| 8441 §3 | MAY | 收到值 1 后客户端可以用扩展 CONNECT | 已形式化 | `ecp_enabled`；没收到时 `:protocol` 是未定义伪头部，请求畸形（`ex_ext_needs_setting`） |
| 8441 §3 | MUST NOT | 发送过 1 之后不得再发 0 | 已形式化 | `ecp_seq_ok`、`ecp_enabled_stays`、`ecp_withdrawn` |
| 8441 §4 | MAY | 请求可以带 `:protocol` | 已形式化 | `classify` 的 `KExt` 分支 |
| 8441 §4 | MUST | 带 `:protocol` 时必须带 `:scheme` 与 `:path` | 已形式化 | `classify`（经 `H2Msg.project`）、`classify_ext_shape` |
| 8441 §4 | MUST NOT | 服务器不得按 `:authority` 建立到该主机的隧道 | 已形式化 | 降级写成 `GET path` 加 Upgrade，不是 CONNECT（`ext_h1_not_connect`） |
| 8441 §5 | MUST | 发起 WebSocket 时 `:protocol` 必须是 `websocket` | 有意排除（范围外） | 协议名的取值属于应用语义；`ext_decide` 只看是否支持 |
| 8441 §5 | MUST | `wss` 用 `https`、`ws` 用 `http` | 有意排除（范围外） | URI 方案的映射，不影响分帧 |
| 8441 §5 | MUST NOT | 请求不得带 Connection 与 Upgrade | 已形式化 | `H2Msg.field_allowed`（连接专用字段）；降级时由翻译器加上（`ext_fields`） |
| 9220 §3 | SHOULD | 不支持的 `:protocol` 回 501 | 已形式化 | `ext_decide`、`ext_501_no_tunnel` |
| 9220 §3 | MAY | 用 problem details 给更多信息 | 有意排除（范围外） | 响应内容 |

另外，这一节把 RFC 9113 §8.5 的 CONNECT 与普通请求接到了一起：此前 `H2Msg.accept` 与 `H2Resp.project_connect` 各管一种形状，没有函数在两者之间选，于是带 `:path` 的 CONNECT 会被当成普通请求接受（`DowngradeUnchecked.ex_connect_path_smuggles`，严格后端也会被走私）。`classify` 让普通请求永远不是 CONNECT（`classify_req_not_connect`），该见证在任何消息 profile 下都被拒绝（`connect_path_rejected`、`connect_path_rejected_h3`）。降级方面：CONNECT 写成 `CONNECT authority HTTP/1.1`，任何后端 profile 都恰好读出这条 CONNECT，隧道从紧接着的字节开始（`connect_reads_one`）；扩展 CONNECT 写成 RFC 6455 握手，是 `ReqFwd.qser` 的写法，所以 `Tunnel.tunnel_agree` 对所有忠实后端成立（`ext_tunnel_agree`）；前端只在后端回 101 时向客户端报告隧道已建立（`ext_status_tunnel_iff`），直接把后端的 2xx 透传是不够的（`ext_passthrough_200_smuggles`）。

**结论**：影响报文边界与隧道起点的条款都已形式化；排除的是协议名与 URI 方案的取值、响应内容。WebSocket 帧本身与 CONNECT 的 TCP 侧不建模，它们只是字节。

## RFC 9204（QPACK）

| § | 标题 | 已形式化 | 实现上限 | 有意排除 | 主要 Rocq 文件 |
| --- | --- | --- | --- | --- | --- |
| 1 | Introduction | 0 | 0 | 1 | |
| 2 | Compression Process Overview | 12 | 0 | 2 | `Qpack`（排除的 2 条是 QUIC 流控死锁的规避） |
| 3 | Reference Tables | 9 | 0 | 0 | `Qpack` |
| 4 | Wire Format | 18 | 0 | 0 | `Qpack`、`H3Send` |
| 7 | Security Considerations | 3 | 2 | 0 | `Qpack` |

**结论**：完整覆盖。

---

## 这个「100%」没有说的事

1. **只数 BCP 14 句子。** 没有关键词的规范性内容（ABNF 定义、方法与状态码的定义性描述）不进表。其中 ABNF 已经整体建模（`Abnf.v`、`Grammar.v`），方法与状态码的定义性描述大多属于上面排除的应用语义。
2. **「已形式化」是人工标注，不是逐行链接到定理。** 状态写在 `scripts/rfc-reqs/classify*.py` 的表里，按阶段批量标注，注释写了对应的理论文件，但表格本身不给出每一行对应哪个定理。RFC 9110 有 20 行（§2.4、§5.1、§5.6.1.2、§5.6.3、§5.6.4、§6、§7.2、§8.6）是 S0 时按章节前缀整批标为已形式化，之后没有逐行细化；它们是 H1 解析核心（语法、列表、Content-Length），[`traceability.md`](traceability.md) 有对应的 Rocq 定义。
3. **「已形式化」不等于「和 RFC 一样紧」。** H1 请求规约 `Spec.Allowed` 的等待分支约束到头部收齐、行内死字节和 chunk 内容，头部收齐前的语义检查仍未约束（拒绝分支已收紧到 RFC 给出的状态码），单独的 `spec_resp` 仍把 101 当隧道（V8 残留）；拒绝带 Content-Length 的 trailer 字段（RFC 9110 §6.5.1）没有建模。详见 [`modeling-gaps.md`](modeling-gaps.md) 第 15 条。
4. **一部分排除项和已知攻击有关。** Expect 的等待时机（RFC 9110 §10.1.1）、客户端发内容时监视早响应（RFC 9112 §9.5）、不完整请求是否先回错误（§8）、流水线响应按序（§9.3.2）、TLS 不完整关闭（§9.8）都按「不移动报文边界」排除了，但它们正是 pause-based desync、早响应这类攻击的对象。[`modeling-gaps.md`](modeling-gaps.md) 第 16 条建议补 P0 时把它们移回范围内。
5. **相关 RFC。** 扩展 CONNECT（RFC 8441、RFC 9220，即 H2/H3 上的 WebSocket）已建模，见上面一节；H3 以「一条 QUIC 双向流上的有序字节流」为输入，RFC 9000 系列不在本开发之内。
6. **这里只讲 RFC 到规约的翻译。** 各实现（nginx、HAProxy、curl 等）对规约的精化与 C 代码的对接是另一回事，见 [`modeling-gaps.md`](modeling-gaps.md) 第 10–12 条；H2/H3 的实现侧只有 nginx 接收方的一部分。

7. **覆盖率衡量的是「条款是否经过形式化处理」，不是语义正确率。** 一条条款标为「已形式化」之后还要回答：RFC 原意是否理解对了（规范忠实度）、定义是否拥有判断它所需的全部状态（状态完整性）、定理的结论是否足以支持它（定理充分性）、局部结论在上层组合后是否仍然成立（组合性）。这几项没有进这张表。2026-12 的一次外部评审（基于 main `ece57b4`）在已标为「已形式化」的条款里找到了下面这些翻译偏差或适用范围问题，已按下表修订；它们说明这张表的「100%」不能当成「语义已逐条核对」。
8. **实现上限的分类。** H1 的「实现上限」行原先写「交给 profile 的上限字段」，但 H1 的 `Profile` 没有上限字段：`Spec.Allowed` 对任意输入都允许 413、414、431（`Ambiguity.allowed_reject_not_complete`）。现已改为「有意过度近似」的说明；依赖这些条款的结论只在接受分支上成立。H2/H3 的「实现上限」确实有参数（帧大小 `ok`、HPACK 的 `hp_cap`、gRPC 的 `lim`），分类不变。
9. **抽象参数。** QPACK 的 99 条静态表没有转写，是参数 `sget`：索引范围、字段数、逐项组合等性质成立，但「任意 QPACK 字节按标准静态表解出的具体字段」不在证明范围内。RFC 9204 的 42/42 指的是前者。`H3Msg.h3_accept_refines_h2` 是报文投影层的精化（同样的字段列表、数据和 trailer），不是协议层的「HTTP/3 精化 HTTP/2」。

### 2026-12 外部评审之后的修订

| 编号 | 条款 | 原来的问题 | 修订 | 相关定理 |
| --- | --- | --- | --- | --- |
| F01 | RFC 9204 §2.2.1（9204 表第 9、10 条） | `ric_verdict` 只比较 RIC 与 expected，把「不行使 MAY」写成「阻塞」 | 加入解码器的 Insert Count：阻塞只看 RIC 与 Insert Count，且与 profile 无关；能处理时 RIC 偏大是「报错 / 正常解码」 | `ric_blocks_iff`、`ric_block_profile_free`、`larger_insert_count_is_a_decision_point`、`ric_verdict_unblocks`、`Schema.observ_ric` |
| F02 | RFC 9113 §8.1.1、RFC 9110 §6.4.1（9113 表第 178 条） | 无内容响应只按状态码判断，`accept_resp` 没有请求方法 | `accept_resp` 带请求方法；无内容集合含 HEAD 的响应与 CONNECT 的 2xx；Content-Length 豁免与「不得带内容」分开 | `head_response_cl_exempt`、`head_response_no_content`、`method_matters_for_content_length`、`DowngradeAgree.up_translate_accepted` |
| F04 | RFC 9113 §8.1、§8.6；RFC 9114 §4.1、§4.5（9113 第 171、177 条，9114 第 27、35 条） | 带 END_STREAM 的 1xx 进入完成态；101 未区分；收到终响应头被当成收到完整响应 | 1xx 带 END_STREAM 畸形；101 不接受；DATA 带 END_STREAM，只有流结束才算完整，此前的 RST 会截断响应 | `interim_end_stream_is_malformed`、`switching_protocols_rejected`、`rst_keeps_complete`、`rst_before_end_stream_loses_it`、`interim_only_never_complete`、`H3Msg.h3_reset_before_end_loses_response` |
| F03 | gRPC 状态映射 | HTTP 状态非 200 时忽略 `grpc-status`；200 缺 `grpc-status` 记为协议错误 | `grpc-status` 优先；缺失时查表，200 得 UNKNOWN | `grpc_status_wins_trailers_only`、`grpc_status_wins_trailers`、`missing_status_uses_table` |
| F06 | gRPC Trailers-Only、响应压缩 | Trailers-Only 不查 Content-Type；响应方向不查 Compressed-Flag 与 `grpc-encoding` | 两条路径同样查 Content-Type；响应方向查压缩一致性；文法与客户端读法分开 | `non_grpc_ctype_synthesized`、`compressed_response_needs_encoding`、`conforming_response_reports_sent_status` |
| F05 | RFC 9113 §4.3、RFC 7541 | 上层定理只覆盖新连接上的 HPACK 空表；trailer 节用新表解码 | 加带连接压缩状态的 `pipeline_st`：trailer 在头部节留下的表上解码，畸形请求也推进状态；任意起始状态下 profile 无关 | `Hpack.pipeline_st_profile_free`、`run_st_profile_free`、`pipeline_st_malformed_keeps_state`、`Grpc.grpc_server_st_profile_free` |
| F08 | RFC 9114 §4.1（9114 表第 21 条）、§9 | `h3_one_request_per_stream` 只是输出形状；trailer 之后的未知类型帧被当成错误 | 三个及以上 HEADERS 是帧错误（H3_FRAME_UNEXPECTED）；trailer 之后的未知帧忽略。第二轮复审（R04）后补组合：第二个 HEADERS 要么造成帧错误，要么成为 trailer 节（`h3_second_headers_fate`），而 trailer 节里的伪头字段使报文畸形，所以任何解码器、任何 profile 都不接受带第二个请求的流（`h3_second_request_never_accepted`）。错误类型因此有两种：帧序列已错时是 H3_FRAME_UNEXPECTED，否则是畸形报文 | `H3Wire.h3_second_message_rejected`、`h3_three_headers_rejected`、`h3_assemble_headers`、`h3_second_headers_fate`、`H3Msg.h3_second_request_never_accepted`、`h3_unknown_after_trailer_ignored` |
| F07 | RFC 9112 §3、RFC 9110 §2.3、§4.1、§5.4、§15.5.14 | 分类写「profile 上限字段」，实际是过度近似 | 只改分类与说明（上面第 8 条） | `Ambiguity.allowed_reject_not_complete` |
| F09 | README 主定理 | `spec_sound`、`allowed_accept_iff`、`spec_resp_sound`、`nginx_fields_agree` 漏写前提 | 补上；`scripts/check-readme-theorems.py` 在 CI 里逐条对照源码 | |

### 独立用例对照（`validation/xcheck`）之后的修订

`docs/validation.md`「第四轮」用独立用例（h2spec 用例、RFC 9204 附录 B、gRPC 互操作用例）对照模型，报出的偏差逐条核实后分批修订。

| 编号 | 条款 | 原来的问题 | 修订 | 相关定理 |
| --- | --- | --- | --- | --- |
| X1 | RFC 9113 §6.2 | HEADERS 带 PRIORITY 标志时，5 个优先级字节被当成字段块的一部分交给 HPACK | `H2Wire.strip_headers`：先去 padding，再去优先级字节；不足 5 字节是连接错误 | `strip_headers_irrelevant`、`demo_prio_stripped`、`demo_prio_padded` |
| X2 | RFC 9113 §5.1 | CONTINUATION 被当成单独的帧走状态机，HEADERS 带 END_STREAM 后的 CONTINUATION 被判 STREAM_CLOSED | CONTINUATION 不引起状态转移（idle 流上仍是连接错误） | `H2State.continuation_no_transition`、`ex_headers_es_then_continuation` |
| — | RFC 9113 §5.1.1、§6.x | `conn_recv` 把 stream 0 当成 idle 流：连接级 WINDOW_UPDATE、SETTINGS、PING 得到 PROTOCOL_ERROR | stream 0 上的连接级帧不进流状态机；只属于流的帧在 stream 0 上是 PROTOCOL_ERROR（与 `H2Frame.frame_check` 一致） | `H2State.stream0_connection_frames`、`ex_stream0` |
| Q1/Q2 | RFC 9204 §2.2.3、§3.2.5、§3.2.6 | `dynamic_ref_ok` 以 Base 为上界，拒绝合法的 post-base 引用，也不查已逐出的条目 | 引用合法当且仅当 已逐出数 ≤ abs < 上界（字段行为 RIC，编码器指令为 Insert Count）；`field_ref_verdict` 从编码形式算 abs | `post_base_reference_ok`、`reference_at_or_above_ric_is_an_error`、`evicted_reference_in_a_field_line`、`post_base_like_b3` |
| Q4 | RFC 9204 §2.1.1、§3.2.2 | `eviction_ok` 把新条目也算进保留数，差一，允许逐出最后一个未确认条目 | 改为 未确认数 < 保留数 | `evicting_the_last_unacked_entry`、`kept_new_fits` |
| X3 | RFC 9113 §6.9.2 | 新流的窗口取 profile 的 `fp_init`，SETTINGS_INITIAL_WINDOW_SIZE 只平移表里已有的流 | 每组窗口记着当前初始窗口 `w_init`，`set_initial` 平移已有的流并替换它，新流从新值开始；`flow_frame` 把对端 SETTINGS 的初始窗口作用于发送方向 | `H2Flow.set_initial_moves_every_stream`、`new_stream_uses_current_initial`、`ex_new_stream_takes_setting` |
| X4 | RFC 9113 §5.2.1、§6.9、§6.9.1 | 接收与发送共用一组窗口，对端的 WINDOW_UPDATE 加到它自己 DATA 扣减的数上 | 分成 `fl_recv`（DATA 扣减）和 `fl_send`（WINDOW_UPDATE、对端 SETTINGS 调整），互不影响 | `H2Flow.data_moves_only_receive`、`window_update_moves_only_send`、`ex_connection`、`ex_credit_goes_to_send_side` |
| X5 | RFC 9113 §8.3.1、RFC 9114 §4.3.1 | 空 `:path` 只有 `PlSyntax` 档拒绝，`PlFieldValue`、`PlByteClass` 接受 | http/https 请求的空 `:path` 在与 profile 无关的 `project` 里拒绝；其他 scheme 不受影响 | `H2Msg.path_present`、`accepted_http_path_nonempty`、`ex_empty_path_loose`、`ex_empty_path_other_scheme` |
| X6 | RFC 7541 §4.2 | 动态表大小更新出现在字段块任何位置都接受 | 字段块里已经解出字段之后再出现大小更新是解码错误 | `Hpack.update_after_field_is_error`、`ex_update_at_end`、`ex_update_at_start` |
| X7 | RFC 7541 §5.2 | Huffman 填充是否校验是 profile 字段 `hp_pad` | 两条 MUST，去掉该字段，总是校验；HPACK 剩两个决策点 | `Hpack.hstring`、`huff_pad_irrelevant`、`hpack_adds_no_point` |
| X8 | RFC 9113 §6.1、§5.1 | lenient 在任何 closed 流上静默丢弃 DATA | 以「是否本端的 RST_STREAM 关的流」为输入：不是时 DATA 是 STREAM_CLOSED 流错误，是时仍按 §5.1 最小处理后丢弃 | `H2ClosedSignal.recv_step_closed_by`、`data_on_peer_closed_stream_is_an_error`、`closed_by_own_rst_is_recv_step`、`closed_by_only_rejects` |
| G2 | gRPC http-grpc-status-mapping.md、RFC 9113 §8.1 | gRPC 客户端读法沿用请求方向的 `assemble`，1xx 后再来的头部节判 malformed | `grpc_client` 按事件读整条流，跳过中间响应（101 除外） | `Grpc.grpc_client`、`interim_skipped`、`client_is_read_resp`、`ex_interim_then_trailers_only` |
| G3 | gRPC PROTOCOL-HTTP2.md「Errors」 | RST_STREAM 不映射到 gRPC 状态码 | 流结束前的 RST_STREAM 按文档的表给出状态（REFUSED_STREAM→UNAVAILABLE 等，其余→INTERNAL） | `Grpc.rst_to_grpc`、`rst_before_end_is_its_status`、`ex_rst_refused` |
| G6 | gRPC PROTOCOL-HTTP2.md | `grpc-message` 不做百分号解码（记为近似） | `grpc_message_text` 按百分号解码，非法序列原样保留（文档：MUST NOT error） | `Grpc.pct_decode`、`pct_decode_plain`、`ex_pct_decode` |
| R01 | gRPC PROTOCOL-HTTP2.md「Errors」 | `rst_to_grpc` 把 STREAM_CLOSED 也映射为 INTERNAL | 文档：STREAM_CLOSED「No mapping」。客户端结果分三种（`GStatus`、`GMalformed`、`GNoStatus`），STREAM_CLOSED 的复位得到 `GNoStatus` | `Grpc.stream_closed_has_no_status`、`rst_to_grpc_none_iff`、`rst_before_end_is_its_status`（只对有映射的码） |
| R02 | RFC 9113 §8.1、§8.6 | `grpc_client` 自己判断 1xx，101 不算中间响应，落进普通响应路径 | 每个头部节都经 `H2Resp.resp_headers`（`hstage`），H2 的响应状态机拒绝的，gRPC 客户端都判畸形 | `Grpc.client_follows_h2resp`、`client_rejects_101`、`interim_skipped`、`ex_101_rejected` |
| R03 | gRPC http-grpc-status-mapping.md、PROTOCOL-HTTP2.md | Content-Type 检查排在 `grpc-status` 之前，文档里没有这个顺序，却没说明是取舍 | 不改模型，在 `docs/grpc.md` 写明这是客户端兼容策略、两份文档各自说了什么、另一种读法只影响哪一类响应 | `Grpc.non_grpc_ctype_synthesized`、`grpc_status_wins_trailers_only`、`grpc_status_wins_trailers`（以 `grpc_ctype = true` 为前提） |
| R05 | RFC 9204 §2.1.2、§2.2、§4.5.1 | 「应有的 Required Insert Count = 最大引用 + 1」和阻塞判定在 xcheck 驱动里算，模型只比较两个数 | `Qpack.qsection_verdict`：对抽象的字段行（`qline`）先判阻塞，再逐行判引用，再由引用推出应有值与编码值比较 | `Qpack.qsection_blocked_iff`、`qsection_ok_refs`、`qsection_expected_above`、`qsection_expected_least`、`qsection_b2` |
| R06 | — | xcheck 报告没有区分「模型给的结论」和「驱动算的、驱动定的」 | `validation/xcheck/README.md` 的 QPACK 段分三类列出；CI 重跑四组用例（`scripts/check-xcheck.sh`） | — |

### 第三轮复审之后的修订

第三轮复审（fv-http `d78c08d`）沿新增定理的调用链检查模块之间的语义是否一致，提出 T01–T06。T01–T03 是 P1，T04–T06 是 P2。

| 编号 | 条款 | 原来的问题 | 修订 | 相关定理 |
| --- | --- | --- | --- | --- |
| T01 | RFC 9114 §7.1 | `H3Frame.h3_scan` 把「流正常结束而最后一帧不完整」判 H3_FRAME_ERROR，`H3Wire.h3_front` 却把它判成 `NOpen`（仍在等待），`H3Msg.h3_read` 用的是后者 | `h3asm` 增加 `NTrunc`（H3_FRAME_ERROR）与 `NIncomplete`（没有任何 HEADERS 就结束，§4.1 的 H3_REQUEST_INCOMPLETE）；`h3_front` 在 `ended` 时把截断判 `NTrunc`；证明两个入口的帧切分一致，截断语义一致 | `H3Wire.h3_front_trunc_iff`、`h3_front_ended_decides`、`h3_front_trunc_open`、`H3Frame.h3_frames_ok_is_scan`、`h3_frames_trunc_is_scan`、`h3_front_truncation_agrees`、`h3_front_trunc_is_frame_error`、`h3_front_trunc_iff_scan` |
| T02 | RFC 9114 §4.1、§4.1.2、§7.1 | `h3_read : option h2req` 把等待、帧错误、解码失败、畸形报文都合成 `None`；`h3_second_request_never_accepted` 只证明不接受；`h3_second_headers_fate` 附近的注释说「两种结局」，结论却有三支 | 新增 `h3_outcome`（`OWait`、`OFrameErr e`、`OIncomplete`、`ODecodeErr`、`OMalformed`、`OAccept q`），`h3_read` 是它的投影；流结束后必有结论；流结束时第二个请求是错误；注释改为「流结束时两种，未结束时多一种等待」并补对应定理 | `H3Msg.h3_read_is_projection`、`h3_outcome_progress`、`h3_outcome_wait_iff`、`h3_outcome_truncated`、`h3_second_request_is_error`、`h3_second_request_open`、`h3_outcome_malformed_is_message_error`、`H3Wire.h3_second_headers_fate_ended` |
| T03 | RFC 9113 §8.1.1、§8.2、§8.3 | `grpc_client` 只继承了 `H2Resp.resp_headers` 的阶段判定，trailer 里的伪头字段、响应里的请求伪头字段、字段规则、Content-Length 一致性都没有检查 | 取完整组合语义：`grpc_client` = `grpc_of_h2 ∘ h2_resp_stream`，后者按 HTTP/2 客户端读整条流，完整响应经 `H2Resp.accept_resp`（方法 POST）；读出状态蕴含 H2 合法 | `Grpc.grpc_client_factors`、`grpc_status_is_h2_valid`、`h2_resp_ok_valid`、`h2_malformed_is_grpc_malformed`、`client_rejects_pseudo_in_trailers`、`client_rejects_request_pseudo`、`ex_cl_mismatch_rejected`、`ex_connection_in_trailers_rejected` |
| T04 | gRPC PROTOCOL-HTTP2.md「Errors」 | `GNoStatus` 同时表示「流尚未结束」和「已以 STREAM_CLOSED 结束、无状态」 | 新增 `GPending`（`h2_resp_stream = HrOpen`）；`GNoStatus` 只剩 STREAM_CLOSED 复位；除 `GPending` 外的结果都是终局 | `Grpc.grpc_pending_iff`、`grpc_no_status_iff`、`grpc_pending_no_end`、`grpc_final_is_final`、`ex_pending_then_status` |
| T05 | RFC 9204 §2.1.2、§4.5.1.1 | 阻塞流数由 xcheck 驱动固定传 1；模型只比较给定数与上限 | 连接级等待表进模型：`block_section` 按流计数（同一流只算一次）并对照上限，`unblock` 按 Insert Count 与流内顺序放行；驱动只存字节。顺带发现并修了 `decode_insert_count` 偏离 §4.5.1.1 伪代码（以 TotalNumberOfInserts 而非 MaxValue 回绕，解不出会阻塞的 RIC；FullRange 被当成 0）| `Qpack.block_section_within_promise`、`same_stream_counts_once`、`new_stream_counts_one`、`one_stream_too_many`、`same_stream_within_promise`、`zero_promise_blocks_nothing`、`unblock_released`、`unblock_partition`、`unblock_count_le`、`unblock_keeps_unreached`、`insert_count_rfc_example`、`insert_count_ahead_of_inserts` |
| T06 | — | gRPC xcheck 用前缀匹配，`map/101` 允许两种结果而 Rocq 定理只允许 `GMalformed`；汇总只有一个通过数 | `map/101`、`resp/compressed-no-encoding` 收紧为单一结果；比较分整条相等、只比状态、多结果之一三档并分别计数；`validation/xcheck/README.md` 写明四组各自比较什么 | — |

### 第四轮复审之后的修订

第四轮复审（fv-http `e54c3b8`）的问题集中在抽象层之间的组合与验证精度，提出 U01–U05。

| 编号 | 条款 | 原来的问题 | 修订 | 相关定理 |
| --- | --- | --- | --- | --- |
| U01 | RFC 9204 §2.1.2、§2.2.1；RFC 9114 §4.1 | `h3_outcome` 的解码器只有「解出 / 失败」两种回答，QPACK 的「阻塞」表达不了；`h3_outcome_progress` 实际只对不会阻塞的解码器成立 | 三态解码器 `qdec`（`QdOk`、`QdBlocked`、`QdErr`）与 `h3_outcome_q`，新结果 `OBlocked`（等编码器流）与 `OWait`（等请求流字节）分开；原 `h3_outcome` 是不阻塞的特例 | `H3Msg.h3_outcome_is_q`、`h3_q_progress`、`h3_q_ended_outcomes`、`h3_q_blocked_why`、`h3_q_never_blocked`、`h3_q_final_stable`、`h3_q_unblocked_decides`、`Qpack.qsection_unblocks` |
| U02 | RFC 9204 §2.1.2 | 等待表内部的顺序已证，但新到字段节是否排队由驱动决定：本流已有字段节在等时，驱动会先解码新的字段节；`unblock_partition` 只是成员关系，不排除重复或丢失 | 调度进模型 `qsch_step`/`qsch_run`；对任意事件序列证明按流的顺序等式、全体的排列关系、交付时 RIC 已达到、承诺上限 | `Qpack.qsch_run_stream_order`、`qsch_run_permutation`、`qsch_run_delivered_prefix`、`qsch_run_delivered_reached`、`qsch_run_within_promise`、`unblock_from_stream`、`unblock_from_perm`、`qs_stream_order_kept` |
| U03 | — | `qpack_cases.py` 只记录每条输出的最后 220 个字符，`validation/xcheck/README.md` 却说记录整条输出 | 记录整条输出，只有终端显示可以截断 | — |
| U04 | — | 6 条 `/ric` 用例与普通用例调用同一个模型函数，是重复执行，却计入用例数 | 删去，QPACK 23 个不同场景；README 分列场景数与执行次数 | — |
| U05 | RFC 9113 §8 | `grpc_status_is_h2_valid` 的结论是「所选 profile 下 `accept_resp` 接受」，文档有时读成「符合 RFC 9113」 | 统一表述：对所选 H2 profile 成立；与 RFC 的关系依赖 profile 的符合性和 `accept_resp` 的忠实度 | `Grpc.grpc_status_is_h2_valid` |

### 第五轮复审之后：连接级精化与条件进度

第五轮复审认为逐条 RFC 修补已基本完成，剩下的是更高层的研究问题。这一轮做了其中三项，文件是新的 `theories/QpackH3.v`。

| 编号 | 问题 | 做了什么 | 相关定理 |
| --- | --- | --- | --- |
| 5.1 | `H3Msg.h3_q_final_stable` 依赖跨层假设 `dec_later`，没有从具体 QPACK 状态转移推出它的证明；而且需要区分「已解码并保存的结果」与「在新表上重新解码同样的字节」 | 两种读法分开证明。重新解码：表只向前走（`tbl_later`），同一字段节的结果不变或变成 QdErr，只在引用的条目被逐出时才变，并给出可达的反例，所以按这种读法 `dec_later` **不成立**。解码一次：解码器连接 `qconn` 在 `Qpack.qsch_step` 交付字段节时按当时的表解码并保存，H3 读的是保存的结果；对任意事件序列证明 `dec_later`，`h3_q_final_stable` 的前提由此成为定理 | `QpackH3.qdec_sec_later`、`qdec_sec_later_or_err`、`qdec_sec_changes_only_by_eviction`、`redecode_breaks_dec_later`、`qc_run_sched`、`qc_stored_vs_redecode`、`qc_dec_later`、`h3_qpack_final_stable` |
| 5.2 | 调度器只有 Safety 性质，缺「满足条件的等待字段节最终交付」 | 不变量：每个可达状态里，一个流等待的第一个字段节都被它自己的 RIC 卡住。推出：等待字段节的 RIC 都已达到时该流队列为空；之后的事件不带该流的新字段节、Insert Count 达到它等待的每个 RIC 时，该流队列为空；这样的事件总存在（有限次插入）。提升到 H3：流已结束、字段节都已到达连接、插入到位后，`h3_outcome_q` 既不是 OWait 也不是 OBlocked。前提写在定理里：可达性（从 `qsc0`/`qc0` 出发的运行）、事件不带该流新字段节、Insert Count 的界 | `QpackH3.qsch_run_head`、`qsch_stream_clear`、`qsch_run_clear`、`qsch_inserts_clear`、`h3_qpack_decides` |
| 5.3 | `qpack_cases.py` 没检查结果条数（`zip` 会在短的一侧停下）；H3 的 xcheck 只测 `h3_accept`，三态组合语义没有独立测试 | `qpack_cases.py`、`h3msg_cases.py` 加条数断言；新增 `h3q_cases.py`：请求流字节经 `H3Wire.h3_frames` 分帧，字段节交给 `QpackH3.qc_step`，结果由 `H3Msg.h3_outcome_q` 读出，16 条用例覆盖 ACCEPT、WAIT、BLOCKED、MALFORMED、DECODE_ERR、INCOMPLETE、两种帧错误 | — |

顺带修了驱动的一处偏差：`Set Dynamic Table Capacity` 以前只改容量、不逐出条目（RFC 9204 §3.2.3 要求逐出放不下的条目），现在调用模型的 `QpackH3.do_set_capacity`。QPACK 的 24 条用例结果逐字不变（没有一条在表非空时缩小容量）。

适用范围：H3 侧把字段节字节对应到连接上的哪个字段节（`bind`）是参数，`h3_qpack_decides` 要求它对应到本流已到达的字段节；编码后的 Required Insert Count 在到达时按当时的插入数解码一次（§4.5.1.1 本来就相对于到达时刻），模型里的字段节带的是解码后的值；Section Acknowledgment 在交付时发出，Insert Count Increment 是单独的事件；静态表仍是参数 `sget`。

### 第五轮复审之后：跨协议统一的观察结果理论

`theories/Observe.v` 把各层各自的结果类型（H1 的 `Spec.outcome`、H2 响应流的 `Grpc.h2rs`、gRPC 的 `Grpc.gout`、H3 的 `H3Msg.h3out`）放进同一个框架：读者的结果分三态（已决定、等本流输入、等其他流），行为良好（`WellBehaved`）指四条性质：已决定的结果随输入增长和环境推进都不变，不在等其他流的结果不随环境推进改变，流结束后不再等本流输入，观察相同则状态相同。由此推出的通用定理对每一层都成立：决定不会撤回、同一条流的两个前缀上的决定相同、结束时的结果就是任何更早的决定、结束后等其他流的状态一旦等待结束就已决定。四个实例都已证明（`Observe.all_layers_well_behaved`）。

各实例的「流结束后进度」依据不同：H2 响应流、gRPC、H3 是该层已有的定理（`Grpc.grpc_pending_no_end`、`H3Msg.h3_q_progress`）；H1 的 `Exec.spec` 没有输入结束标志，读者在输入结束时把 `ONeedMore` 报为不完整报文（RFC 9112 §8），这一条由定义成立。

做 H3 实例时发现一处帧层缺陷并已修正：`H3Wire.h3_front` 在完整帧已构成无效帧序列（例如 DATA 在 HEADERS 之前，RFC 9114 §4.1 要求 H3_FRAME_UNEXPECTED）之后，只要再跟半个帧，就把未结束的流报成「仍在等待」，把已结束的流报成 H3_FRAME_ERROR，已决定的结果退回了等待。修订后 `h3_front` 在截断时先看已完整的帧（`H3Wire.h3_done`），并证明帧层错误在流继续增长或结束后保持不变（`H3Wire.h3_front_err_app`）。受影响的定理：`h3_front_trunc_iff`、`h3_front_trunc_open`、`H3Msg.h3_outcome_truncated_open` 多了「已完整的帧不是无效序列」的前提，`H3Frame.h3_front_trunc_iff_scan` 的右边多了同一个条件；其他定理不变。xcheck 新增回归用例 `frame/data-first-then-partial`，修订前的模型给出 WAIT 与 H3_FRAME_ERROR。

## 总体判断

- **在仓库定下的范围内，翻译基本做完了。** RFC 9112、9110、9111、7541、9204 范围内 100%；RFC 9113 范围内 100%，RFC 9114 剩 3 条永久近似，都是模型陈述不了的条款，没有待做项。
- **按完整 RFC 算，差得最多的是 RFC 9110**：45% 的条目被排除，认证、内容协商、内容元数据、方法与状态码的应用语义、重定向都没有翻译。其次是 **RFC 9114**：35% 排除，连接建立与关闭两节几乎为空，另有 3 条永久近似。RFC 9113 排除了 25%，主要是 §9 的 TLS 与连接复用。
- **规约层还有收紧空间**：H1 的拒绝与等待分支比 RFC 宽（上面第 3 条），以及和攻击相关的排除项（第 4 条）。

## 怎样重新生成这些数字

三张基线表分别由 `scripts/rfc-reqs/build.sh`、`build-h2.sh`、`build-h3.sh` 生成。本文的章节数字按每行的「§」列取第一段（或前两段）聚合，状态按前缀归类：「已形式化」「生成侧」计为已形式化，「有意近似」「实现上限」「范围外」各自一类。基线表更新后，本文要相应更新。
