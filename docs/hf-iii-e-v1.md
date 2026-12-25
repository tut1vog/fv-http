# HTTP 协议形式化 HF-III-E（HF131–HF140）：Expect 与提前响应

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-d-v1.md`](hf-iii-d-v1.md) 之后，对应 RFC 9110 §10.1.1、§15.2 与 RFC 9112 §9.3、§9.5。研究对象是一次交换在时间上的展开：客户端什么时候发送正文，服务器在收到头部之后可以做什么，临时响应与最终响应的先后，以及任何一方提前停止的情形。

新增两个 Rocq 文件，共 68 条结论。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFExpect HFExpectEx HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2195 -->共 2195 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFExpect.v` | HF131–HF140 | 一次交换两端的定时执行 `XStep`：两端的字节进度、响应的决定与读取、停止与关闭；事件谓词；运行不变式与各项义务的定理 |
| `theories/HFExpectEx.v` | HF132–HF140 | 具体字节上的完整运行与回归 |

HF140 是本报告与入口文档。任务与结论的对应：

| 任务 | 内容 | 主要结论 |
| --- | --- | --- |
| HF131 | 盘点 RFC 9110 §10.1.1、§15.2 与 RFC 9112 相关义务 | 第 1 节与第 6 节 |
| HF132 | 客户端 Expect 请求的生成与等待条件 | `X_write` 的等待条件、`held_until`；复用 HF-II-D 的 `WaitOk`、`expect_has_content` |
| HF133 | 服务器收到完整头部后的响应决定 | `X_interim`、`X_final`、`X_readon`，`owed_answered`、`owed_no_readon` |
| HF134 | 100 Continue 的生成、接收与继续发送 | `X_interim`、`X_read`、`X_go`；`expect_timeline` |
| HF135 | 不等待 100 而继续发送的合法条件 | `X_timeout`、`wait_ends`；`no_wait_readon` |
| HF136 | 多个临时响应与最终响应的时序 | `DecOk`、`decided_group`、`received_decided`、`no_interim_old`、`continue_before_switch` |
| HF137 | 请求正文尚未完成时的最终响应 | `X_final` 只要求头部已到达；`early_refusal` |
| HF138 | 客户端停止发送、继续发送与连接关闭 | `X_stop`、`X_cshut`、`closing_stops`、`read_any_time` |
| HF139 | 服务器提前响应后的消费、排空与后续处理 | `X_next`、`next_needs_all`、`stopped_no_next` |
| HF140 | 与 HF-III-B/C/D 组合，回归及 HS-D1、HS-D2 依赖检查 | `decided_one_group`、`received_decided`、`sent_request`；`expect_timeline`；第 5 节 |

## 0. 结论

1. **同一条执行中的事件分开表示。** 状态 `xst` 记录客户端已写出的字节 `cw`、服务器已收到的字节 `sr`、服务器已决定的响应 `dec`（每条带它的文本）、服务器已写出的字节 `sw`、客户端已收到的字节 `cr`、客户端已读取的字节 `cc` 与读出的响应 `got`，以及两端的停止与关闭。评审列出的事件都是状态上的谓词：头部发送完成 `HeadSent`、头部接收完成 `HeadIn`、正文开始发送 `BodyBegun`、正文发送完成 `BodySent`、正文接收完成 `BodyIn`、第 i 条响应已决定 `Decided`、已写出 `Written`、已收到并读取 `Received`，一方停止 `Stopped`，连接结束 `Ended`。每一步只改变一件事，所以它们可以在一次运行中依次出现。`expect_timeline` 给出这样一次运行：一个带 `Expect: 100-continue` 的 POST，上述每个事件都在自己的一步成立，而前一步还不成立。
2. **事件的先后是定理。** 在每次运行上（`xrun_inv`）：服务器收到的是客户端写出的开头，客户端收到的是服务器写出的开头；收到头部之前没有决定任何响应（`decided_head`）；收到完整请求，客户端就已发出完整请求（`body_in_sent`）；客户端读到的第 i 条响应已经完整写出（`received_written`），写出的一定已经决定（`written_decided`）。
3. **客户端读出的就是服务器决定的。** 客户端读出的第 i 条响应与服务器决定的第 i 条在 `rsp_sim` 的意义上相同（状态码、原因短语、字段、正文、trailer），它消费的字节正好是前 i 条的文本（`received_decided`）。这比 HF-III-D 的 `SentAs` 强，因为本模型中服务器的响应都自定界。
4. **决定的响应是 HF-III-D 的一组。** 决定的响应依次是不带 `close` 的 1xx，然后至多一条最终响应（`DecOk`）。有了最终响应，它们连同文本就是 HF-III-D 的 `Wrote` 组（`decided_group`、`decided_one_group`），可以直接放进 HF-III-C/D 的连接结论里。HTTP/1.0 的请求得不到 1xx（`no_interim_old`，RFC 9110 §15.2）；请求同时带 Upgrade 与 100-continue 时，101 之前一定有 100（`continue_before_switch`，RFC 9110 §7.8）。
5. **等待 100 的客户端。** 客户端选择等待时（`wt_waits`），在得到 100 或最终响应、或者自己放弃等待之前，只发送头部（`X_write` 的条件与 `held_until`）。是否等待、等多久由客户端决定：HF-II-D 的 `WaitOk` 要求等待的请求带 100-continue，带 100-continue 的请求有正文（`expect_has_content`）；在 SHOULD 级不永远等待，所以等待中的客户端总可以放弃（`wait_ends`）。不等待、或者放弃之后，可以不等 100 直接发送正文（`no_wait_readon`）。
6. **欠一个回答的服务器。** 请求带 100-continue、是 HTTP/1.1 且有正文时（HF-II-D 的 `Owed`），服务器收到头部后，只有在决定了 100 或最终响应之后才能继续，除非已经有正文到达（`X_readon` 的条件、`owed_answered`）。具体的回归 `owed_no_readon`：头部已到、没有正文时，服务器的每个继续的步骤都决定了一条响应。已经收到正文时，服务器可以不发 100（RFC 9110 §10.1.1，`no_wait_readon`）。
7. **提前的最终响应。** 服务器在收到头部后的任何时刻都可以决定最终响应，不论正文是否到达（`X_final`）。回归 `early_refusal`：服务器只根据头部决定 417 并带 `close`，客户端读到它，之后不再发送任何正文（SHOULD 级，`closing_stops`，RFC 9112 §9.5），双方关闭，正文从未发出。
8. **提前响应之后。** 服务器要继续使用连接（`X_next`），必须已经写完最终响应并读完整个请求（RFC 9112 §9.3）；因此客户端停止发送之后，服务器只能关闭（`next_needs_all`、`stopped_no_next`）。客户端在发送或等待时都可以读取响应（`read_any_time`），这是 RFC 9112 §9.5「发送正文时留意错误响应」的前提。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 盘点（HF131）

| 条款 | 内容 | 本阶段之前 | 本阶段 |
| --- | --- | --- | --- |
| RFC 9110 §10.1.1（条目 202、203、208、210、212、214） | 417、无正文不发 100-continue、HTTP/1.0 忽略、100 之后必须有最终响应、源服务器与代理收到头部后的选择 | HF-II-D 的 `HeadAct`、`continue_then` 等，不含时序 | 源服务器的部分放进执行：`X_interim`、`X_final`、`X_readon`；代理部分（214）仍是 `HeadAct` 的 `HA_forward` |
| RFC 9110 §10.1.1（条目 204、205、206、209、211、213） | 等待 100 的客户端必须发 Expect；不必等待；不应无限等待；已收到正文可以不发 100；提前响应应表明是否关闭；不得等正文再发 100 | 登记为「范围外：Expect 的等待时机」 | 全部进入执行：第 6 节 |
| RFC 9110 §10.1.1（条目 207） | 收到 417 之后应去掉 100-continue 重发 | `HFAgent.retry_417`、`episode_417` | 不变；重发是新的一次交换 |
| RFC 9110 §10.1.1（条目 215） | 代理认为下一跳只支持 HTTP/1.0 时可以自己发 100 | `HeadAct` 的 `old` | 归 HF-III-F |
| RFC 9110 §15.2（条目 323–326） | 不向 HTTP/1.0 发 1xx；客户端能解析多个 1xx；可以忽略意外的 1xx；代理转发 1xx | HF-III-A 的 `ClientSays`、`HFRelay` | 323、324 进入执行（`no_interim_old`、`X_read` 逐条读取）；326 归 HF-III-F |
| RFC 9110 §7.8（条目 121） | 同时有 Upgrade 与 100-continue 时先发 100 再发 101 | 已形式化（单条响应序列） | 进入执行（`continue_before_switch`） |
| RFC 9112 §9.3（条目 100） | 服务器读完请求正文或在响应后关闭 | HF-III-C | 提前响应的情形：`next_needs_all` |
| RFC 9112 §9.5（条目 112、114、115） | 任何一方随时可以关闭；发送正文时留意错误响应；看到要关闭的错误响应应停止发送并关闭 | 112 已形式化；114、115 登记为「范围外」 | `X_stop`、`X_cshut`、`X_sshut`；`read_any_time`；`closing_stops` |

已有可以直接复用的定义：`HFProxy.expects`（请求是否带 100-continue），`HFRequestFields.Owed`、`WaitOk`、`expect_has_content`，`HFOctets.ReqOctets`、`RspOctets`，`HFClientRead.ClientSays`，`HFDuplex.front_read`、`Wrote`，`HFMulti.IText`、`itext_wrote`，`HFGiven.Starts`。

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 客户端写出的完整请求就是计划中的请求文本，满足 HF-III-A 的 `ReqOctets`（`sent_request`），所以它也是 HF-III-C `K_start` 放到连接上的文本。
- 服务器决定的每条响应都有严格文法下的文本（`RspOctets rstrict`）；有最终响应时它们是 HF-III-D 的 `Wrote` 组（`decided_group`）。
- 客户端读出的响应与服务器决定的逐条相同，消费的正好是它们的文本（`received_decided`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 客户端等待 100，或者不等待 | `wt_waits`；`expect_timeline` 与 `no_wait_readon` |
| 等待一段时间后放弃 | `X_timeout`，在 SHOULD 级总是可以（`wait_ends`） |
| 服务器先发 100，读完正文后再发最终响应 | `expect_timeline` |
| 服务器只看头部就发最终响应，不读正文 | `X_final`；`early_refusal` |
| 已有正文到达时不发 100 | `X_readon` 的第二个条件；`no_wait_readon` |
| 多个 1xx，包括没有被期待的 100 | `X_interim` 可以多次；`X_read` 逐条读取 |
| 提前响应之后继续读完正文并保持连接，或者关闭 | `X_next` 与 `X_sshut` |
| 客户端在收到最终响应后继续发送正文，或者停止并关闭 | `X_write` 与 `X_stop`、`X_cshut` |
| 任何一方随时关闭 | `X_cshut`、`X_sshut` 没有条件 |

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- 所有义务在一次完整运行中同时满足：`expect_run` 与 `expect_timeline` 从初始状态出发，满足 SHOULD 级的全部条件。
- 决定的响应组就是 HF-III-D 的 `Wrote`，客户端读取用的是 HF-III-A 的 `ClientSays`，请求文本是 HF-III-A 的 `ReqOctets`，所以本阶段的一次交换与 HF-III-C/D 连接中一个位置上的交换使用同一组定义。
- 等待条件来自 HF-II-D 的 `WaitOk`，欠回答的条件来自 HF-II-D 的 `Owed`，两者在本阶段第一次有了时序含义。

## 3. 模型内回归

| 回归 | 说明 |
| --- | --- |
| `plan_e` | 具体的 POST（`Content-Length: 2`、`Expect: 100-continue`、正文 `xy`）满足 `PlanOk`：头部与正文的切分由执行解析器算出 |
| `expect_run`、`expect_timeline` | 完整运行：头部写出、到达；决定 100、写出、读取；放下等待；正文分两次写出、到达；决定 200、写出、读取；服务器结束交换；客户端关闭、服务器关闭。每个事件在自己那一步成立 |
| `owed_no_readon` | 头部已到、没有正文时，欠回答的服务器不能不回答就继续 |
| `early_refusal` | 只根据头部的 417（带 `close`），客户端读到后不再发送正文，双方关闭 |
| `no_wait_readon` | 不等待的客户端一次发出完整请求，服务器在正文已到的情况下不发 100 直接继续 |

## 4. 已知限制

- **一次交换。** `XStep` 描述连接上的一次交换，没有直接嵌入 HF-III-C 的 `SStep`、`KStep`：HF-III-C 的服务器只在读完整个请求后才回答（`W_take`、`W_answer`），没有「只收到头部」的状态。组合通过共同的定义完成（`Wrote`、`ReqOctets`、`ClientSays`），见第 2.3 节。把提前响应放进连接级执行，需要给 `SStep` 增加头部之后的状态，登记为 HF-R4，在 HF-III-H 集成时处理。
- **自定界的响应。** 服务器决定的响应都是自定界的（`RspOctets`），客户端按连接未结束读取（`EOpen`）。以关闭定界的最终响应属于 HF-III-C/D 的连接语义。
- **没有时钟。** 「立即」「不无限等待」都没有时间量：等待是客户端的状态，放弃是一步（`X_timeout`）；服务器「不等正文再发 100」写成它不回答就不能越过头部（HF-Q66）。交错执行允许任何一方暂时不动。
- **代理。** 代理收到头部后的转发（条目 214）、自己发 100（条目 215）与转发 1xx（条目 326）归 HF-III-F；101 之后的协议归 HF-III-G。
- **HF-R2** 继续后移（见 [`hf-iii-d-v1.md`](hf-iii-d-v1.md) 第 0.1 节）。
- **HF-R3（HF-III-D 复审登记）：读最终响应与连接终止在同一步时的区间保持。** HF-III-D 的 `interval_kept` 要求起始状态客户端仍在读取且该组已完成；读最终响应的那一步就进入 `MClosed` 或 `MSwitched` 的组，可能没有这样的中间状态，目前只有 `final_interval` 的单步描述。需要补充：自定界最终响应读完即关闭、读完即切换协议这两类的实际写出完成与消费区间保持；以关闭定界的响应保留已有例外。本阶段的模型是单次交换，没有触及 HF-III-D 的连接不变式，HF-R3 仍然开放，在 HF-III-G（协议切换）或 HF-III-H 中补齐。

## 5. 对 HS 与 IV 的作用

- **HS-D2（§10.1.1 的完整发送方义务：发送时序、内容存在性）**：现在有可引用的定义。发送时序是 `X_write` 的等待条件与 `held_until`；内容存在性是 HF-II-D 的 `expect_has_content`；不无限等待是 `wait_ends`。HS 需要把自己的客户端发送事件对应到 `XStep` 的 `X_write` 与 `X_go`、`X_timeout`。
- **HS-D1（Expect 字段的列表语义）**：本阶段没有改变。列表语义仍是 HF-II-D 的 `ExpectField`、`expects_meant`，执行中用 `expects` 判断。
- IV 可以把实现的「收到头部后」路径与 `X_interim`、`X_final`、`X_readon` 对照：欠回答却直接读取正文、不发 100 的实现，在没有正文到达时违反 `owed_answered`。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中的编号（RFC 9110 与 RFC 9112 分别编号）。

| RFC | 条目 | 状态 | Rocq 定义 | 说明 |
| --- | --- | --- | --- | --- |
| 9110 | 203 | 覆盖 | `HFRequestFields.expect_has_content` | 不变 |
| 9110 | 204 | 覆盖（MUST） | `X_write` 的等待条件、`WaitOk` | 等待的客户端带 100-continue |
| 9110 | 205 | 覆盖（MAY） | `X_timeout`、`no_wait_readon` | 不必等待任何时长 |
| 9110 | 206 | 覆盖（SHOULD NOT） | `WaitOk`、`wait_ends` | 没有时间量，见 HF-Q67 |
| 9110 | 208 | 覆盖 | `X_readon`（HTTP/1.0 不是 `Owed`）、`no_interim_old` | |
| 9110 | 209 | 覆盖（MAY） | `X_readon` 的第二个条件、`no_wait_readon` | |
| 9110 | 210 | 覆盖 | `X_next` 要求最终响应 | 连接提前关闭时不要求 |
| 9110 | 211 | 覆盖（SHOULD） | `close` 选项；`X_next` | 见 HF-Q68 |
| 9110 | 212 | 覆盖 | `X_interim`、`X_final`、`owed_answered` | 源服务器 |
| 9110 | 213 | 覆盖（MUST NOT） | `owed_answered`、`owed_no_readon` | 见 HF-Q66 |
| 9110 | 214、215 | 未覆盖 | `HeadAct` 的 `HA_forward`、`old` | HF-III-F |
| 9110 | 121 | 覆盖 | `continue_before_switch` | |
| 9110 | 323 | 覆盖 | `no_interim_old` | |
| 9110 | 324 | 覆盖 | `X_read`、`received_decided` | 逐条读取多个 1xx |
| 9110 | 325 | 覆盖（MAY） | `X_read` 不要求客户端对 1xx 做任何事 | |
| 9110 | 326 | 未覆盖 | — | HF-III-F |
| 9112 | 100 | 覆盖 | `next_needs_all`、`stopped_no_next` | 提前响应的情形 |
| 9112 | 112 | 覆盖（MAY） | `X_cshut`、`X_sshut` | |
| 9112 | 114 | 覆盖（SHOULD） | `read_any_time` | 读取不受发送状态限制 |
| 9112 | 115 | 覆盖（SHOULD） | `closing_stops`、`X_cshut` | 见 HF-Q69 |

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q66 | 「源服务器不得等到正文到达再发 100」怎样表达 | 待批准。服务器收到头部后越过头部（`s_go`）只有三种方式：决定 100 或其他 1xx、决定最终响应、在不欠回答或已有正文到达时继续读取（`X_readon`）。交错执行中服务器可以暂时不动，模型不表达「立即」 |
| HF-Q67 | 「不应无限等待」怎样表达 | 待批准。客户端是否放弃等待是一步 `X_timeout`，只要客户端不是永远等待（`wt_forever = false`）就总可以执行；SHOULD 级的 `WaitOk` 要求不永远等待。没有时间量 |
| HF-Q68 | 「提前的最终响应应表明是否关闭」 | 待批准。表明的方式是最终响应中的 `close` 选项；没有 `close` 时，服务器要保持连接就必须读完整个请求（`X_next` 的条件，即 RFC 9112 §9.3 的 MUST）。不额外禁止服务器关闭，因为 RFC 9112 §9.5 允许任何一方随时关闭 |
| HF-Q69 | 「看到要关闭的错误响应应立即停止发送并关闭」 | 待批准。SHOULD 级：读到带 `close` 的最终响应之后不再写出请求的任何字节（`X_write` 的条件、`closing_stops`）；关闭是始终可以执行的一步，不强制为下一步 |
| HF-Q70 | 请求没有 100-continue 时服务器能否发 100 | 待批准。允许：RFC 9110 §15.2.1 说这时客户端可以丢弃它，§15.2 要求客户端能解析意外的 1xx。模型只禁止向 HTTP/1.0 发 1xx |

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 没有修改已有定义，只新增文件。HF-III-D 报告中 `retry_run_witness` 的措辞按复审意见修正（「新连接已经启动第一个重试请求」） |
| 依赖影响 | HS、SD-II 与 IV 引用的模块都没有变化；HS-D2 现在有可引用的定义（第 5 节） |
| 适用范围 | 一次交换、源服务器、自定界响应（第 4 节） |
| 回归结果 | HF 的全部文件重新编译，`scripts/check-hf.sh` 通过 |
