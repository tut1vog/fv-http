# HTTP 协议形式化 HF-III-E（HF131–HF140）：Expect 与提前响应

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-d-v1.md`](hf-iii-d-v1.md) 之后，对应 RFC 9110 §10.1.1、§15.2 与 RFC 9112 §9.3、§9.5。研究对象是一次交换在时间上的展开：客户端什么时候发送正文，服务器在收到头部之后可以做什么，临时响应与最终响应的先后，以及任何一方提前停止的情形。

本版按首次评审的整改 HF-F77–F82 修订（第 9 节对照）。两个 Rocq 文件共 114 条结论。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2241 -->共 2241 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFExpect.v` | HF131–HF140 | 一次交换两端的定时执行 `XStep`：两端的字节进度、响应的决定、写出与读取、停止与关闭；事件谓词；运行不变式；完成契约 `Settled`；合规入口 `CompliantXRun` |
| `theories/HFExpectEx.v` | HF132–HF140 | 具体字节上的运行、正反回归 |

HF140 是本报告与入口文档。任务与结论的对应：

| 任务 | 内容 | 主要结论 |
| --- | --- | --- |
| HF131 | 盘点 RFC 9110 §10.1.1、§15.2 与 RFC 9112 相关义务 | 第 1 节与第 6 节 |
| HF132 | 客户端 Expect 请求的生成与等待条件 | `CompliantXRun`、`compliant_waits`、`compliant_content`、`compliant_held`、`content_follows` |
| HF133 | 服务器收到头部后的响应决定 | `Due`、`Answered`、`owed_answered`、`other_interim_alone`、`due_kept`、`first_act`；`hints_then_continue` |
| HF134 | 100 Continue 的生成、接收与继续发送 | `X_interim`、`X_read`、`X_go`；`expect_timeline` |
| HF135 | 不等待 100 而继续发送的合法条件 | `X_timeout`、`readon_early`；`no_wait_readon` |
| HF136 | 多个临时响应与最终响应的时序 | `decided_group`、`received_decided`、`written_before`、`no_1xx_old`、`continue_first` |
| HF137 | 请求正文尚未完成时的最终响应 | `X_final` 与 `x_by`；`early_refusal` |
| HF138 | 客户端停止发送、继续发送与连接关闭 | `closing_kept`、`stop_kept`、`cshut_kept`、`Settled`；`refusal_settled` |
| HF139 | 服务器提前响应后的消费、排空与后续处理 | `next_kept`、`close_req_no_next`、`close_rsp_no_next`、`switch_no_next`、`stopped_never_next`、`planned_closes` |
| HF140 | 与 HF-III-B/C/D 组合，回归及 HS-D1、HS-D2 依赖检查 | `decided_one_group`、`sent_request`、`next_kept`；`compliant_e`；第 5 节 |

## 0. 结论

1. **同一条执行中的事件分开表示。** 状态 `xst` 记录客户端已写出的字节 `cw`、服务器已收到的字节 `sr`、服务器已决定的响应 `dec`（每条带它的文本）、服务器已写出的字节 `sw`、客户端已收到的字节 `cr`、已读取的字节 `cc` 与读出的响应 `got`，以及两端的停止与关闭。评审列出的事件都是状态上的谓词：`HeadSent`、`HeadIn`、`BodyBegun`、`BodySent`、`BodyIn`、`Decided`、`Begun`（开始写出）、`Written`、`Received`、`Stopped`、`Ended`。每一步只改变一件事。`expect_timeline` 给出一次运行，其中每个事件都在自己的一步成立，而前一步还不成立。
2. **事件的先后是定理。** 在每次运行上（`xrun_inv`）：收到的是写出的开头；收到头部之前不决定响应（`decided_head`）；读到的响应已经写完（`received_written`），写完的已开始写出（`written_begun`），开始写出的已决定（`begun_decided`）；响应按决定的顺序写出（`written_before`）。
3. **客户端读出的就是服务器决定的。** 第 i 条读出的响应与第 i 条决定的响应在 `rsp_sim` 的意义上相同，消费的字节正好是前 i 条的文本（`received_decided`）。决定的响应是不带 `close` 的 1xx 再接至多一条最终响应，有最终响应时就是 HF-III-D 的 `Wrote` 组（`decided_group`、`decided_one_group`）。
4. **100-continue 的义务（F77）。** 服务器一旦收到了带 100-continue 的 HTTP/1.1 请求的头部而头部之后还没有字节（`s_bare`），就欠一个回答（`Due`）。只有 100 或最终响应算回答（`Answered`），103 之类的其他 1xx 不算：欠回答时它越过头部（`s_go`）就一定已经决定了 100 或最终响应（`owed_answered`），只决定了其他 1xx 时它不能继续（`other_interim_alone`）。义务一旦成立就保持到运行结束，之后到达的正文不能解除它（`due_kept`）。头部与正文一起到达时，服务器可以不发 100 直接读取（`readon_early`、`no_wait_readon`，RFC 9110 §10.1.1 条目 209）。
5. **提前最终响应的依据（F78）。** 最终响应要由应用提供的决定关系 `x_by` 在已收到的字节上给出；欠回答且尚未回答时，它必须能只凭头部给出（`X_final`）。依据分三类：只凭头部（已收到的就是头部）、部分正文、完整请求。回归 `early_refusal` 中的 417 只凭头部给出，`expect_timeline` 中的 200 在完整请求之后给出。服务器第一次越过头部的动作就是 HF-II-D 源服务器的 `HeadAct`（`first_act`）。
6. **继续使用连接（F79）。** 服务器进入下一次交换（`X_next`）时：已读完请求、已写完响应（RFC 9112 §9.3），请求允许持久连接（HF-III-C 的 `ReqPersists`），响应组的连接结果是 `CKeep`（HF-III-D 的 `Wrote`）。由此证明没有响应带 `close`、没有 101（`next_kept`），反向用例是请求带 `close`、响应带 `close`、协议切换（`close_req_no_next`、`close_rsp_no_next`、`switch_no_next`，具体的 `close_request_no_next`、`refusal_no_next`）。
7. **合规入口（F80）。** `CompliantXRun` 把计划（`PlanOk`）、客户端可以发送的请求（`ClientReq`）、等待配置（`WaitOk`）与运行（`XRun`）合在一起。在它之上：等待的客户端带 100-continue（`compliant_waits`）；带 100-continue 的请求有内容，因而头部之后有字节（`compliant_content`、`content_follows`）；HTTP/1.1 时服务器欠回答（`compliant_owed`）；放弃等待之前不发送正文（`compliant_held`）。`compliant_e` 说明它非空。
8. **能做与必须做（F81）。** 每一步的条件只说某个动作**可以**发生。RFC 中「不无限等待」「100 之后必有最终响应」「留意错误响应」「看到关闭就关闭」这类进展义务，是执行结束时的状态应满足的条件，写成完成契约 `Settled`。任何有限前缀都可以延伸到满足契约的状态（`settle_any`），所以契约不排除任何合法前缀；`timeline_settled` 是两端都不关闭而满足契约的运行，`refusal_settled` 是计划关闭的运行。停止、关闭和「看到关闭后不再写」都跨步骤保持（`stop_kept`、`cshut_kept`、`sshut_kept`、`closing_kept`），客户端提前停止后服务器永远不会进入下一次交换（`stopped_never_next`）。
9. **1xx 的版本限制与 101（F82）。** 状态码类别 `is_1xx` 包括 101，执行意义上的 `interim` 不包括。HTTP/1.0 请求得不到任何 1xx，101 也不行（`no_1xx_old`）。请求同时带 Upgrade 与 100-continue 时，101 之前的位置上有 100，100 也先写出（`continue_first`）。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 盘点（HF131）

| 条款 | 内容 | 本阶段之前 | 本阶段 |
| --- | --- | --- | --- |
| RFC 9110 §10.1.1（条目 202、203、208、210、212、214） | 417、无内容不发 100-continue、HTTP/1.0 忽略、100 之后必须有最终响应、源服务器与代理收到头部后的选择 | HF-II-D 的 `HeadAct`、`continue_then` 等，不含时序 | 源服务器的部分进入执行：`X_interim`、`X_final`、`X_readon`、`first_act`；代理部分（214）仍是 `HeadAct` 的 `HA_forward` |
| RFC 9110 §10.1.1（条目 204、205、206、209、211、213） | 等待 100 的客户端必须发 Expect；不必等待；不应无限等待；已收到内容可以不发 100；提前响应应表明是否关闭；不得等内容再发 100 | 登记为「范围外：Expect 的等待时机」 | 全部进入执行或完成契约：第 6 节 |
| RFC 9110 §10.1.1（条目 207） | 收到 417 之后应去掉 100-continue 重发 | `HFAgent.retry_417`、`episode_417` | 不变；重发是新的一次交换 |
| RFC 9110 §10.1.1（条目 215） | 代理认为下一跳只支持 HTTP/1.0 时可以自己发 100 | `HeadAct` 的 `old` | 归 HF-III-F |
| RFC 9110 §15.2（条目 323–326） | 不向 HTTP/1.0 发 1xx；客户端能解析多个 1xx；可以忽略意外的 1xx；代理转发 1xx | HF-III-A 的 `ClientSays`、`HFRelay` | 323–325 进入执行；326 归 HF-III-F |
| RFC 9110 §7.8（条目 121） | 同时有 Upgrade 与 100-continue 时先发 100 再发 101 | 单条响应序列 | 进入执行（`continue_first`） |
| RFC 9112 §9.3（条目 100）、§9.6 | 服务器读完请求正文或在响应后关闭；带 close 时不再继续 | HF-III-C | 提前响应的情形：`next_kept` |
| RFC 9112 §9.5（条目 112、114、115） | 任何一方随时可以关闭；发送正文时留意错误响应；看到要关闭的错误响应应停止发送并关闭 | 112 已形式化；114、115 登记为「范围外」 | `X_cshut`、`X_sshut`；`read_any_time` 与 `Settled`；`closing_kept` 与 `Settled` |

复用的定义：`HFProxy.expects`，`HFRequestFields.Owed`、`WaitOk`、`HeadAct`，`HFClient.ClientReq`，`HFOctets.ReqOctets`、`RspOctets`、`req_kind`，`HFClientRead.ClientSays`，`HFDuplex.front_read`、`Wrote`，`HFPersist.ReqPersists`，`HFMulti.IText`、`itext_wrote`，`HFGiven.Starts`。

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 客户端写出的完整请求就是计划中的请求文本，满足 HF-III-A 的 `ReqOctets`（`sent_request`）；在 `CompliantXRun` 上它还是客户端可以发送的请求（`ClientReq`）。
- 服务器决定的每条响应都有严格文法下的文本；有最终响应时它们是 HF-III-D 的 `Wrote` 组（`decided_group`）；继续使用连接时这个组的连接结果是 `CKeep`（`next_kept`）。
- 客户端读出的响应与服务器决定的逐条相同，消费的正好是它们的文本（`received_decided`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 客户端等待 100，或者不等待 | `wt_waits`；`expect_timeline` 与 `no_wait_readon` |
| 等待一段时间后放弃 | `X_timeout`，SHOULD 级总可以执行（`wait_ends`） |
| 服务器先发 100，读完正文后再发最终响应 | `expect_timeline` |
| 服务器只看头部就发最终响应，不读正文 | `X_final`；`early_refusal` |
| 头部与正文一起到达时不发 100 | `X_readon`；`no_wait_readon` |
| 多个 1xx，包括 103 和没有被期待的 100 | `X_interim` 可以多次；`hints_then_continue` |
| 提前响应之后读完正文并保持连接，或者关闭 | `X_next` 与 `X_sshut` |
| 客户端在收到最终响应后继续发送正文，或者停止并关闭 | `X_write` 与 `X_stop`、`X_cshut` |
| 任何一方随时关闭，包括没有事先表明的关闭 | `X_cshut`、`X_sshut` 没有条件；`Abrupt` |
| 执行停在任何位置 | 每个有限前缀都是 `XRun`；`settle_any` |

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- 所有义务在一次运行中同时满足：`compliant_e` 说明 `expect_timeline` 的运行是 `CompliantXRun`，并且停在满足 `Settled` 的状态。
- 决定的响应组是 HF-III-D 的 `Wrote`，继续使用连接的条件是 HF-III-C 的 `ReqPersists`，客户端读取用的是 HF-III-A 的 `ClientSays`，请求文本是 HF-III-A 的 `ReqOctets`，服务器第一步是 HF-II-D 的 `HeadAct`（`first_act`）。
- 连接级的组合（把 `XStep` 放进 HF-III-C/D 的连接执行）登记为 HF-R4，见第 4 节。

## 3. 模型内回归

| 回归 | 说明 |
| --- | --- |
| `plan_e` | 具体的 POST（`Content-Length: 2`、`Expect: 100-continue`、正文 `xy`）满足 `PlanOk` |
| `expect_timeline` | 完整运行：头部写出、到达；决定 100、写出、读取；放下等待；正文分两次写出、到达；决定 200、写出、读取；服务器结束交换；客户端关闭、服务器关闭。每个事件在自己那一步成立 |
| `owed_no_readon` | 头部已到、没有正文时，服务器的每个继续的步骤都决定了 100 或最终响应 |
| `hints_then_continue` | 反例：只发 103 时服务器不能继续，此后的任何运行中继续都需要 103 之外的 100 或最终响应；正例：103 之后发 100 就可以继续 |
| `early_refusal`、`refusal_settled` | 只凭头部的 417（带 `close`）；客户端读到后不再发送正文；双方关闭；满足 `Settled`，是计划关闭 |
| `refusal_no_next`、`close_request_no_next` | 反例：决定了带 `close` 的 417、或者请求带 `close` 时，没有下一次交换 |
| `no_wait_readon` | 不等待的客户端一次发出完整请求，服务器在头部与正文一起到达时不发 100 直接继续 |
| `timeline_settled`、`compliant_e` | 两端都不关闭而满足完成契约；该运行是 `CompliantXRun` |

## 4. 已知限制

- **一次交换（HF-R4）。** `XStep` 描述连接上的一次交换，没有嵌入 HF-III-C 的 `SStep`、`KStep`：HF-III-C 的服务器只在读完整个请求后才回答，没有「只收到头部」的状态。按评审裁决，HF-R4 是 HF-M1-H1 验收前必须完成的集成任务，做法是扩充已有的连接状态，把现有执行保留为可嵌入的特例，不另建第四套执行定义。
- **自定界的响应。** 服务器决定的响应都是自定界的（`RspOctets`），客户端按连接未结束读取（`EOpen`）。以关闭定界的最终响应属于 HF-III-C/D 的连接语义。
- **没有时钟。** 「立即」「不无限等待」都没有时间量。安全性质在每个前缀上成立；进展义务是完成契约 `Settled`，是对执行环境与双方的外部假设，不是每次运行的定理（第 0 节第 8 条）。「等待正文」的界线放在状态上：服务器一旦拿到不带后续字节的头部就欠回答（HF-Q66）。
- **应用的决定。** `x_by` 由应用给出，模型不约束它；本阶段只要求欠回答时的最终响应只凭头部给出。这两条依据条件属于源服务器：HF-III-F 整改（HF-F83）在配置中加入 `x_relay`，转发的服务器（代理）不受它们约束，代理自己的响应依据写在 `HFProxyRun.P_local`；源服务器配置下 `XStep` 不变，`first_act` 加上源服务器前提。
- **代理。** 代理收到头部后的转发（条目 214）、自己发 100（条目 215）与转发 1xx（条目 326）归 HF-III-F；101 之后的协议归 HF-III-G。
- **HF-R2** 继续后移（见 [`hf-iii-d-v1.md`](hf-iii-d-v1.md) 第 0.1 节）。
- **HF-R3（HF-III-D 复审登记）：读最终响应与连接终止在同一步时的区间保持。** HF-III-D 的 `interval_kept` 要求起始状态客户端仍在读取且该组已完成；读最终响应的那一步就进入 `MClosed` 或 `MSwitched` 的组，可能没有这样的中间状态。需要补充自定界最终响应读完即关闭、读完即切换协议这两类的实际写出完成与消费区间保持；以关闭定界的响应保留已有例外。按评审裁决放到 HF-III-G，最迟 HF-III-H。

## 5. 对 HS 与 IV 的作用

| 依赖 | 现状 |
| --- | --- |
| HS-D1 Expect 字段列表语义 | 不变，仍是 HF-II-D 的 `ExpectField`、`expects_meant` |
| HS-D2 Expect 完整发送义务 | 发送时序：`X_write` 的等待条件、`compliant_held`；内容存在性：`compliant_content`；不无限等待：`Settled` 的契约条款与 `wait_ends`。HS 可以把客户端发送事件对应到 `X_write`、`X_go`、`X_timeout`，入口是 `CompliantXRun` |
| HS-D4 响应决策 | 提前决策：`X_final` 的 `x_by` 条件与 `first_act` |
| HS-D5 双向字节执行 | 提前响应仍等 HF-R4 |

按评审意见，HS 在 HF-R4 完成之前不把结论扩大为覆盖完整 Expect 与提前响应时序的保证。IV 可以把实现的「收到头部后」路径与 `X_interim`、`X_final`、`X_readon` 对照：只发 103 就开始读取正文、或者收到头部后等正文到达再决定不发 100 的实现，都在 `Due` 成立时违反 `owed_answered`。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中的编号（RFC 9110 与 RFC 9112 分别编号）。「覆盖（契约）」表示义务由完成契约 `Settled` 表达，安全部分在每个前缀上成立。

| RFC | 条目 | 状态 | Rocq 定义 | 说明 |
| --- | --- | --- | --- | --- |
| 9110 | 203 | 覆盖 | `compliant_content`、`HFRequestFields.expect_has_content` | |
| 9110 | 204 | 覆盖（MUST） | `compliant_waits`、`WaitOk` | 等待的客户端带 100-continue |
| 9110 | 205 | 覆盖（MAY） | `X_timeout`、`no_wait_readon` | 不必等待任何时长 |
| 9110 | 206 | 覆盖（契约，SHOULD NOT） | `Settled`、`wait_ends` | 能力在每一步；不无限等待是契约，见 HF-Q67 |
| 9110 | 208 | 覆盖 | `X_readon`（HTTP/1.0 不是 `Owed`）、`no_1xx_old` | |
| 9110 | 209 | 覆盖（MAY） | `X_readon`、`readon_early`、`no_wait_readon` | 头部与内容一起到达 |
| 9110 | 210 | 覆盖（契约） | `Settled` | 100 之后有最终响应，除非关闭 |
| 9110 | 211 | 覆盖（SHOULD） | `Planned`、`Abrupt`、`planned_closes`、`X_next` | 见 HF-Q68 |
| 9110 | 212 | 覆盖 | `Due`、`X_interim`、`X_final`、`first_act`；发出：`Settled` | 决定在每个前缀上；写出是契约 |
| 9110 | 213 | 覆盖（MUST NOT） | `owed_answered`、`other_interim_alone`、`due_kept` | 见 HF-Q66 |
| 9110 | 214、215 | 未覆盖 | `HeadAct` 的 `HA_forward`、`old` | HF-III-F |
| 9110 | 121 | 覆盖 | `continue_first` | |
| 9110 | 323 | 覆盖 | `no_1xx_old` | 包括 101 |
| 9110 | 324 | 覆盖 | `X_read`、`received_decided`、`hints_then_continue` | |
| 9110 | 325 | 覆盖（MAY） | `X_read` 不要求客户端对 1xx 做任何事 | |
| 9110 | 326 | 未覆盖 | — | HF-III-F |
| 9112 | 100 | 覆盖 | `next_kept`、`stopped_never_next` | 提前响应的情形 |
| 9112 | 112 | 覆盖（MAY） | `X_cshut`、`X_sshut` | |
| 9112 | 114 | 覆盖（契约，SHOULD） | `read_any_time`、`Settled` | 能读在每一步；读完是契约 |
| 9112 | 115 | 覆盖（SHOULD） | `closing_kept`；关闭：`Settled` | 停止发送在每个前缀上；关闭是契约，见 HF-Q69 |

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q66 | 「源服务器不得等到内容到达再发 100」怎样表达 | 首次评审未批准，本版修改，待复审。义务在服务器拿到不带后续字节的头部时成立（`Due`），只有 100 或最终响应解除它，其他 1xx 不解除；之后到达的内容不解除它（`due_kept`）。头部与内容一起到达时不成立，服务器可以直接读取（条目 209）。没有时间量：服务器可以暂时不动，但不能不回答就越过头部 |
| HF-Q67 | 「不应无限等待」怎样表达 | 有条件批准，本版按条件修改。放弃等待的能力是每一步的定理（`wait_ends`）；不无限等待是完成契约 `Settled` 的条款，是显式外部契约，不是每次运行的定理 |
| HF-Q68 | 「提前的最终响应应表明是否关闭」 | 有条件批准，本版按条件修改。表明的方式是最终响应中的 `close`（`Planned`）；带 `close` 时没有下一次交换，满足契约的服务器已关闭（`planned_closes`）；没有表明而关闭是 `Abrupt`，RFC 9112 §9.5 允许，两者分开 |
| HF-Q69 | 「看到要关闭的错误响应应停止发送并关闭」 | 有条件批准，本版按条件修改。停止发送在每个前缀上、跨步骤成立（`closing_kept`）；关闭是 `Settled` 的条款 |
| HF-Q70 | 请求没有 100-continue 时服务器能否发 100 | 已批准。允许，模型只禁止向 HTTP/1.0 发 1xx |

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 没有修改已有模块，只新增两个文件；本版改动的都是 HF-III-E 自己的定义：状态增加 `s_bare`，配置增加 `x_by`，`content` 改名 `follows` 并新增 `has_content`，`X_interim`、`X_final`、`X_readon`、`X_next` 的条件按第 9 节加强。HF-III-D 报告中 `retry_run_witness` 的措辞按复审意见修正 |
| 依赖影响 | HS、SD-II 与 IV 引用的已有模块不变；HS-D2 的入口是 `CompliantXRun`（第 5 节） |
| 适用范围 | 一次交换、源服务器、自定界响应（第 4 节） |
| 回归结果 | HF 的全部文件重新编译，`scripts/check-hf.sh` 通过 |

## 9. 首次评审整改对照

| 整改 | 做法 | 结论 |
| --- | --- | --- |
| HF-F77 其他临时响应不能解除 100-continue 义务 | 新增 `s_bare`、`Due`、`Answered`；`X_interim` 只有 100 才让服务器继续；`X_readon` 只在头部与内容一起到达时免除义务；`Begun` 区分决定与开始写出 | `owed_answered`、`other_interim_alone`、`due_kept`、`readon_early`、`written_begun`；`hints_then_continue`（正反） |
| HF-F78 提前最终响应的决定依据 | 配置 `x_by`；`X_final` 要求 `x_by` 在已收到的字节上成立，欠回答时只凭头部成立；三类依据按收到的字节区分 | `first_act`（HF-II-D `HeadAct`）；`early_refusal`（只凭头部的 417） |
| HF-F79 `X_next` 继承连接复用约束 | 增加 `ReqPersists false q` 与 `Wrote … CKeep` | `next_kept`、`close_req_no_next`、`close_rsp_no_next`、`switch_no_next`；`refusal_no_next`、`close_request_no_next` |
| HF-F80 统一的合规时序入口 | `CompliantXRun`；`follows`、`has_content` 与 `req_kind` 分开 | `compliant_waits`、`compliant_content`、`compliant_owed`、`compliant_held`、`content_follows`；`compliant_e` |
| HF-F81 区分可执行动作与进展义务 | 完成契约 `Settled`；跨步骤保持性质；条目 206、210、114、115 改为「覆盖（契约）」 | `settle_any`、`stop_kept`、`cshut_kept`、`sshut_kept`、`closing_kept`、`stopped_never_next`、`planned_closes`；`timeline_settled`、`refusal_settled` |
| HF-F82 101 的版本限制与追溯精度 | `is_1xx` 与 `interim` 分开；`X_final` 的 101 要求 HTTP/1.1；100 与 101 的位置顺序；删去报告中不存在的 `expect_run` | `no_1xx_old`、`continue_first`、`written_before` |
