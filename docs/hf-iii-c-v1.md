# HTTP 协议形式化 HF-III-C（HF111–HF120）：持久连接与连接的生命周期

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-b-v1.md`](hf-iii-b-v1.md) 之后，对应 RFC 9112 §9：一条连接上可以依次传送多条消息，两端各自在什么时候可以继续、什么时候必须停止并关闭。

新增六个 Rocq 文件，共 129 条结论（其中 29 条来自复审整改，见第 0.2 节）。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 1989 -->共 1989 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFPersist.v` | HF111、HF112 | §9.3 的持久判断，请求与响应、代理与非代理 |
| `theories/HFSeq.v` | HF113、HF114 | 一条字节流读作一串消息；出错之后怎样继续或停止 |
| `theories/HFServerConn.v` | HF115、HF116 | 服务器一侧的连接：读取、按次序回答、写出、关闭 |
| `theories/HFClientConn.v` | HF117、HF118 | 客户端一侧的连接：发送、读取、等待中的请求、关闭 |
| `theories/HFConn.v` | HF119 | 两端组成的连接；HF-III-A 的一次交换是其中的一种运行 |
| `theories/HFConnEx.v` | HF111–HF119 | 具体字节上的回归用例 |

HF120 是本报告与入口文档。

## 0. 结论

1. **连接是否持久。** `Persists` 按 §9.3 的四条规则给出判断。HTTP/1.1 及以后的版本与带 `close` 的消息只有一种结果；HTTP/1.0 的 `keep-alive` 由接收方决定是否采用。代理对 HTTP/1.0 客户端总是得到「不持久」（`proxy_10_closes`）。已有的 `Spec.persistent` 恰好是非代理接收方的情形（`persists_origin`、`persists_iff`）。
2. **持久是许可，不是义务。** 任何一端在任何时刻都可以关闭，包括一条消息写到一半时（`W_shut`、`K_close`）。
3. **一条字节流读作一串消息。** `Sequence` 的每一项是一条被接受或被拒绝的请求。任意两个合法的服务器读同一段字节，相同位置上的请求相同，也不会对边界有分歧，即使其中一个拒绝了另一个所接受的请求（`sequence_agree`）。
4. **第 i 项对应客户端发送的第 i 个请求。** 不论到达了多少字节，服务器接受的都是客户端在这个位置发送的请求，它在这个位置写出的响应也是给这个请求的（`sequence_sent`、`conn_requests`）。
5. **停止之后不再处理请求。** 服务器收到或发出 `close`，或者因其他原因停止后，不论再到达什么，都不会接受或拒绝新的请求（`server_shut`、`request_halts`、`close_said_closes`）。
6. **响应按请求的次序写出，不要求先回答再读取。** 服务器可以在回答之前继续读取后面的请求（`server_replies`、回归 `two_before_answer`）。
7. **客户端的义务。** 发送过 `close` 的请求是最后一个，读到它的最终响应后连接关闭（`close_sent_last`、`close_sent_closes`）；读到带 `close` 的响应后立即关闭，仍在等待的请求没有响应（`close_got_shut`、`client_waits`、回归 `second_unanswered`）。
8. **没有请求等待时到达的数据不会成为以后的响应**（`unasked_not_read`、回归 `unasked`）。
9. **不支持持久连接的服务器最多为一个请求选定响应组。** `no_persist_one` 说的是 `s_done ≤ 1`：`s_done` 是已经选定的响应组数，`W_answer`、`W_switch` 选定响应、把待写字节放进 `s_left` 时就增加，这组响应可以尚未写完。`s_done` 不限制此前已经读取的请求数量：在决定关闭之前，服务器仍可以读取后面的请求（HF-Q59），这些请求在记录 `s_log` 里，但得不到响应。客户端一侧是 `no_persist_client`。

10. **连接上的连续执行就是单次执行一个接一个。** 服务器对输入做的第 i 件事，是对剩余字节的一次单独读取：接受时就是只看这些字节的 `ServerSays`，拒绝时是在当时到达的字节上允许的拒绝；剩余字节恰好从客户端前 i 个请求的结尾开始；前 i 项按原样保留（`sequence_split`、`sequence_texts`、`conn_split`）。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 0.1 评审提出的五个问题

| 问题 | 回答 | 位置 |
| --- | --- | --- |
| 连接在什么条件下允许继续处理下一条消息？ | 接受一个请求之后，读取没有要求关闭（`c = false`）并且连接按 §9.3 持久（`MayGoOn`、`Persists`）；拒绝之后，被拒绝消息的结束位置已知（`Passed`）。收到或发出 `close`、或者因其他原因停止后不再处理（`server_shut`、`request_halts`、`close_said_closes`）。客户端只在双方都没有说过 `close`、也没有响应结束连接时发送下一个请求（`client_shut`） | `Sequence`、`Ends`、`K_start` |
| 上一次读取的剩余字节怎样成为下一次读取的输入？ | 读取的剩余部分就是下一次读取的全部输入，不多不少（`Q_take`、`Q_pass` 的 `r`）；到达更多字节不改变已读的项（`sequence_more`）；客户端一侧，每条响应都从上一条结束之处读起（`K_final`、`K_skip`、`ki_suffix`） | `Sequence`、`sequence_split` |
| 消息读取完成、应用接收和最终提交分别何时发生？ | 读取完成是 `W_take` 在记录中加上 `Took q`；应用接收正文可以更早，按 HF-III-B 的 `Serving`（`SV_give`），这一步在连接层没有单独建模，但每次读取都是单条消息的读取（`conn_split`），所以 HF-III-B 的结论逐条适用；最终提交属于应用（HF-Q57 的第四个概念），协议上可见的是 `W_answer` 写出它的响应 | `W_take`、`W_answer`、`HFIncr.Serving` |
| 未完整处理的消息在连接继续使用前需要满足什么条件？ | 被拒绝的消息必须读过（排空）：结束位置已知时进入 `Passing`，等它完整到达后再读下一条（`E_waits`、`Q_pass`）；结束位置未知时必须停止（`E_adrift`、`Halted`）。客户端拒绝的响应同样要读过（`RPassed`、`K_skip`），否则关闭 | `Passing`、`E_waits`、`K_skip` |
| 多次连续执行能否分解成已有的单次执行，并保持读取结果？ | 能。第 i 项是剩余字节上的单次读取，剩余字节从客户端前 i 个请求之后开始，前 i 项本身是一个在那里结束的序列（`sequence_split`、`sequence_texts`、`conn_split`）；反方向，单次读取接在序列之后仍是序列（`sequence_step`），一次交换 `Trip` 是连接的一种运行（`trip_conn`）。响应方向的逐组对应在 HF-III-D | `conn_split`、`trip_conn` |

## 0.2 复审整改（HF-F66–HF-F70）

| 编号 | 问题 | 整改 | 位置 |
| --- | --- | --- | --- |
| HF-F66 | 拒绝或排空之后继续读取，没有按角色适用 §9.3 | 新增 `PassedBy px`：被拒绝的消息读过之后，只有按接收方角色持久时才继续，`Q_pass`、`R1_refuse`、`R1_passed` 都改用它；`Passed` 仍是基础关系（`passed_by_passed`、`passed_by_origin`）。代理收到 HTTP/1.0 请求，不论接受、立即拒绝还是拒绝后排空，都不再读下一个（`proxy_10_not_passed`、`proxy_10_reads`、`proxy_10_first`）。回归：`proxy_takes_one`（接受）、`proxy_refuses_one`（拒绝）、`proxy_stops_reading`、`proxy_drain_stops`（排空），以及源服务器排空后继续读取 `origin_drains_on` | `HFSeq`、`HFConnEx` |
| HF-F67 | 输入结束后客户端仍可以发起新请求 | `K_start` 增加前提 `c_end = EOpen`。输入结束后，读取已缓冲的数据（`K_interim`、`K_final`、`K_skip`、`K_extra`）与写完已开始的请求（`K_write`）仍然允许，发起新请求不允许：请求列表不再增长（`kstep_ended`、`ended_no_start`）。服务器一侧，`W_end` 之后输入不再变化（`ended_input`）；处在 `Passing` 而被拒绝的消息读不完时，只能继续等待或停止，不会回到 `Reading`（`ended_passing`） | `HFClientConn`、`HFServerConn` |
| HF-F68 | 连接级 408 没有超时依据 | 配置增加 `k_late`：判断某段输入已经等得太久的前提，模型不需要时钟。`MayRefuse` 要求 408 满足 `k_late`。记录中的每个拒绝都对应一个 HF-III-B 的 `Judged`，408 的终止原因必定是 `HTimeout`（`log_judged`）；不允许超时的配置不会产生 `Refused 408` 拒绝记录（`never_late_408`）。`trip_conn` 为建立存在性对应采用 `k_late := fun _ => True`，所以这些定理本身不验证具体的超时事件是否真实发生。对方关闭、故障、本端放弃与超时分别是 `HPeer`、`HFault`、`HAbandon`、`HTimeout`（`halt_of`） | `HFServerConn` |
| HF-F69 | 无主数据的丢弃只在单步上证明 | 在 `KRun` 上跨步证明：从没有请求等待的时刻开始，一旦发起新请求，当时的输入只包含此后到达的字节，之前的无主数据已经丢弃（`unasked_dropped`，借助单步的 `kstep_in`）。分批到达是 `K_arrive` 追加，空行是 `U_blank`，主动丢弃是 `U_adrift`，二者经 `K_extra` 清空输入；关闭时 `c_mode` 变为 `MClosed`，不再有 `K_start`。之后的读取都从新输入开始，不会回到这些字节 | `HFClientConn` |
| HF-F70 | 对应关系与报告措辞 | (1) 两个读取者都读过前 n 项时，停在同一字节位置（`sequence_boundary`），第 n 项都从这里读起（`sequence_agree_at`）。(2) 实际运行中第 i 个拒绝的真实上下文：当时的连接状态 `e`、当时的输入 `x`、按 `AnswersFor` 的方法，并且 `x` 从前 i 项结束之处开始（`log_refused_at`），不再只依赖 `RefusedAt` 中的存在量词。(3) `no_persist_one` 的措辞改为第 0 节第 9 条 | `HFSeq`、`HFServerConn` |

终止原因（HF-III-B 的 HF-F65）与这里的步骤这样对应：`HPeer`、`HFault` 是对方或传输一侧的结束，是 `W_end`、`K_end` 带 `ending_of h`；`HAbandon`、`HTimeout` 是本端主动停止，是 `W_shut`、`K_close`，超时时还可以先写出 408。

## 1. 盘点

| 内容 | 已有定义 | 本阶段的处理 |
| --- | --- | --- |
| 非代理接收方的持久判断 | `Spec.persistent` | 直接使用，证明与 `Persists` 的关系 |
| 一条响应之后可否复用 | `HFClientRead.MayKeep` | 直接使用；它蕴含响应方向的持久（`kept_rsp`） |
| 第一条消息的判断与之后的连接 | `HFServerRead.ServerSays`、`ServerThen`，`HFClientRead.ClientSays` | 直接使用，作为每一步的条件 |
| 响应的写法 | `HFDuplex.Wrote` | 直接使用 |
| 连续读取的参考算法 | `Stream.stream` | 没有引用：它依赖 RFC 层以外的组合理论，而且遇到拒绝就停止，RFC 允许读过被拒绝的消息之后继续。改用关系 `Sequence`，并证明逐条应用 `Exec.spec` 是其中一种（`sequence_exists`） |
| 响应方向的连续读取 | `RStream.rstream`、`HFAssoc.Answers` | 使用 `Answers`，证明它的每种读法都是客户端的一种运行（`answers_run`） |
| 多次读取、停顿与路由 | `ConnState` | 描述的是具体的偏离行为，没有引用 |
| 自动重试 | `HFClient.MayRetry` | 不变；本阶段给出哪些请求没有最终响应 |
| 连接两端的状态 | RFC 层没有 | 新增 `sconn`、`cconn` |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 客户端写出的总是若干条严格文法的请求依次相接，最后一条可以没有写完（`client_texts`）。
- 服务器写出的总是若干组响应依次相接，每一组都是严格文法下对相应请求的响应（`server_replies`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 不等响应就发送下一个请求 | `K_start` 不要求没有等待中的请求 |
| 在回答之前读取后面的请求 | `W_take` 与 `W_answer` 是独立的步骤；`two_before_answer` |
| 拒绝一个请求之后继续使用连接 | `Q_pass`、回归 `refused_then_read` |
| 被拒绝的消息还没有完整到达时，先回答，再读过其余部分 | `Passing`、`E_waits` |
| 是否采用 HTTP/1.0 的 `keep-alive` | `P_10`、`P_other`、回归 `old_client` |
| 任何时刻关闭 | `W_shut`、`K_close` |
| 先关闭写方向，再继续读，最后完全关闭 | `WShut`、`WGone` |
| 不再发送请求，但继续读取响应 | `MQuiet` |
| 边写边读 | `K_write`、`W_write` 可以与其他步骤任意交错 |

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- HF-III-A 中服务器的每一种行为都能从新连接开始执行出来（`acts_run`），一次交换 `Trip` 也是如此（`trip_conn`），条件是交换之后没有属于其他消息的字节。
- 服务器不会停在无法继续的状态：等待回答的请求总能在满足 §9.3、§9.6 的全部 SHOULD 的同时得到回答（`server_goes_on`，见证是错误响应，不说明 RFC 9110 允许这样回答）；可以读取时，要么可以等待，要么能够产生新的一项，要么客户端已经结束（`server_reads_on`）。

## 3. 服务器一侧

`Sequence` 之后服务器处于三种状态之一：

| 状态 | 含义 |
| --- | --- |
| `Reading` | 下一条消息从剩余输入的开头读起 |
| `Passing` | 当前消息已被拒绝，要等它完整到达，才能读下一条 |
| `Halted` | 不再把任何字节读作请求 |

在接受一个请求之后，只有连接在它之后仍然持久时才能继续读取；在拒绝一个请求之后，只有它的结束位置已知时才能继续。这就是 §9.3「读完整个正文，否则关闭」的要求。结束位置未知时必须停止。

写方向依次经过 `WOpen`、`WLast`（写完当前响应后关闭）、`WShut`（写方向已关闭，仍可读取）、`WGone`。`WSwitched` 表示协议已经切换。`due_closes` 与 `close_said_closes` 说明：对结束连接的请求给出最终响应之后，或者写出带 `close` 的响应之后，服务器只能写完并关闭；切换协议时例外。

## 4. 客户端一侧

- 等待中的请求恰好是还没有最终响应的请求，按发送次序排列（`client_waits`）。
- 每条响应都是在它所属请求的方法下读出的（`client_owner`）。
- 只有双方都没有说过 `close`、也没有响应结束连接时，才能发送下一个请求（`client_shut`）。
- 连接关闭时仍在等待的请求没有最终响应。客户端不能由此知道服务器有没有处理它们；是否可以自动重试由 `HFClient.MayRetry` 规定。

## 5. 对 IV 所列需求的对应

`docs/iv-vi-c.md` 的 IV209 列出四项需求，这里只说明对应的位置，没有为它们收窄 RFC 允许的行为：

| 需求 | 位置 |
| --- | --- |
| 代理收到 HTTP/1.0 的 `keep-alive`；响应一侧的 `close` | `Persists`、`proxy_10_closes`、`MayKeep` |
| 收到或发出 `close` 之后的字节不作为请求处理 | `request_halts`、`close_said_closes`、`server_shut`、回归 `after_close` |
| 响应次序，不附带串行处理的要求 | `server_replies`、`server_reply`、回归 `two_before_answer` |
| 一段字节流读作一串消息，包括出错之后怎样停止 | `Sequence`、`sequence_agree`、`sequence_sent` |

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9112 的编号。

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 94 | 覆盖：等待中的请求按发送次序排列 | `c_wait`、`client_waits`、`HFAssoc.owner_spec` | 两端的逐条对应：HF-III-D |
| 95 | 覆盖；SHOULD 级只能关闭或丢弃空行 | `K_extra`、`unasked_not_read` | — |
| 96 | 由配置参数表示：不支持的一端每次都写 `close` | `k_persist`、`c_persist` | 是否支持由实现决定 |
| 97、98 | 覆盖 | `SaysAlways`、`no_persist_client`、`no_persist_one` | — |
| 99 | 覆盖 | `K_start`、`client_shut` | — |
| 100 | 覆盖 | `Reads1`、`Ends`、`due_closes` | — |
| 101 | 覆盖：每条响应都从上一条结束之处读起 | `K_final`、`K_skip` | — |
| 102 | 覆盖 | `proxy_10_closes`、`proxy_10_halts` | — |
| 103 | 覆盖 | `K_start` | — |
| 104 | 次序已覆盖；并行处理的条件未覆盖 | `server_replies` | HF-III-D |
| 105–107 | 未覆盖：流水线的重试与发送限制 | — | HF-III-D |
| 108、109 | 未覆盖：中间组件的流水线 | — | HF-III-F |
| 110、111、113 | 未覆盖：超时、监视关闭信号、尽量维持连接，都是运行策略 | — | 不属于协议执行语义 |
| 112 | 覆盖 | `W_shut`、`K_close` | — |
| 114、115 | 未覆盖：发送正文时收到错误响应 | — | HF-III-E |
| 116、119 | 覆盖：以一条响应结束连接时，SHOULD 级要求它带 `close` | `HFDuplex.Told`、`W_answer` | — |
| 117 | 覆盖 | `close_sent_last`、`close_sent_closes` | — |
| 118、121 | 覆盖 | `due_closes`、`close_said_closes` | — |
| 120、122 | 覆盖 | `server_shut`、`request_halts` | — |
| 123 | 覆盖 | `close_got_shut`、`closed_ends` | — |
| 124–131 | 只区分正常与异常结束 | `ending` | TLS 关闭警报的交换：外部契约 |

RFC 9112 的勘误在 HF-III-A 核对过，本阶段没有重新核对。

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q59 | 服务器在回答之前已经读取了后面的请求，之后才决定在较早的响应中写 `close`，是否违反 §9.6 | 不违反（已批准，HF-III-D 继承）。在决定关闭之前读取后面的请求：允许。是否已经开始处理它们：交给应用与流水线语义。发出 `close` 之后处理新请求：禁止。不能从 `Took` 推出应用已经提交，也不能从没有响应推出应用没有执行 |
| HF-Q60 | 没有请求等待时收到数据，而客户端没有遵守关闭的 SHOULD，之后能否继续发送 | 可以，但必须先丢弃这些数据。§9.2 的 MUST NOT 不允许把它们当作响应，包括之后请求的响应 |
| HF-Q61 | 不支持持久连接的服务器以 2xx 回答 CONNECT 时，是否也要写 `close` | 要（已批准，登记为解释决定）。§9.3 的 MUST 针对每条状态码不是 1xx 的响应，这里按字面理解（`W_switch`）；101 不在其内。写了 `close` 的 CONNECT 2xx 之后连接进入 `WSwitched`，`close` 不表示隧道立即结束；隧道的生命周期归 HF-III-G |

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 新增六个文件。复审整改修改了本阶段自己的定义：`Q_pass`、`R1_refuse`、`R1_passed` 改用 `PassedBy`；`scfg` 增加字段 `k_late`，`MayRefuse` 要求 408 满足它；`K_start` 增加前提 `c_end = EOpen`。之前阶段的定义没有变化 |
| 依赖影响 | HS、SD-II、IV 引用的模块都没有变化 |
| 适用范围 | 不变 |
| 回归结果 | HF 的全部文件编译通过，`scripts/check-hf.sh` 通过 |

**对 HS 的作用。** HS-D3（§9.3 的正式语义）可以引用 `Persists`、`Sequence` 与两端的连接状态。请求方向的逐条对应已经是定理（`conn_requests`）；响应方向的逐条对应还要等 HF-III-D，所以涉及多次交换中响应归属的结论还不能恢复。

## 9. 已知限制

- 多次交换中，客户端读出的第 i 组响应就是服务器写出的第 i 组，这一点还没有证明；HF-III-A 只证明了一次交换的情形。归 HF-III-D。
- 连接在每一端怎样结束是自由的：任何一端都可以在任何时刻看到正常或异常的结束，没有要求正常的结束必须来自对方的关闭。这样得到的结论更强，但不描述 TCP 重置造成的数据丢失。
- 服务器打算在空闲时关闭，与没有打算、之后才关闭，在模型中没有区别，所以这种情形没有 `close` 的 SHOULD。
- 服务器只在请求完整到达后回答，或者拒绝它；提前给出其他最终响应归 HF-III-E。
- 每个请求的整组响应在开始写时就已选定。写出可以分批进行，所以写出的字节不受影响，但模型不描述服务器在写中间响应时还没有决定最终响应。
- `WSwitched` 与 `MSwitched` 之后的字节归 HF-III-G。
- 「必须关闭」表示除了写完与关闭以外没有别的步骤；模型不描述多久之内关闭。
