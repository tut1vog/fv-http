# HTTP 协议形式化 HF-III-D（HF121–HF130）：多个请求与响应的关联

HF 的最终目标、验收标准与里程碑见 [`hf-goals.md`](hf-goals.md)。本阶段属于里程碑 HF-M1-H1，接在 [`hf-iii-c-v1.md`](hf-iii-c-v1.md) 之后，对应 RFC 9112 §9.3.1、§9.3.2 与 §9.2：一条连接上有多个请求时，每条响应属于哪个请求，客户端与服务器在流水线中各自可以做什么。

新增三个 Rocq 文件，共 138 条结论（其中 34 条来自复审遗留整改）。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCheck HFClient HFClientConn HFClientRead HFConditional HFConn HFConnEx HFContext HFDecode HFDuplex HFDuplexEx HFExact HFExchange HFField HFFlow HFFlowEx HFGenerate HFGiven HFIncr HFLookup HFMedia HFMessage HFMethod HFMulti HFMultiEx HFMultipart HFNegotiate HFNegotiated HFOctets HFOrigin HFPartial HFPercent HFPersist HFPipe HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFSend HFSeq HFServerConn HFServerRead HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits = 2127 -->共 2127 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFMulti.v` | HF121–HF125、HF129 | 两端组成的连接上，客户端读出的第 i 组响应就是服务器为第 i 个请求写出的那一组；每个完成的交换在两个方向上的分解；完成的部分不被之后的步骤改变 |
| `theories/HFPipe.v` | HF126–HF128 | 流水线：服务器的并行处理，客户端的发送节奏，连接失败后的重试 |
| `theories/HFMultiEx.v` | HF121–HF128 | 具体字节上的回归用例与模型内见证 |

HF130 是本报告与入口文档。任务与结论的对应：

| 任务 | 内容 | 主要结论 |
| --- | --- | --- |
| HF121 | 响应按请求分组 | `got_of`、`group_client` |
| HF122 | 客户端读取位置与服务器写出位置对应 | `MInv`、`Ahead`、`Later`，`server_step`、`client_step` |
| HF123 | 中间响应与最终响应的归属 | `got_add`、`conn_responses` 的第一部分 |
| HF124 | 客户端第 i 组等于服务器第 i 组 | `conn_responses` |
| HF125 | 与 `conn_split` 组合为两个方向上的逐交换分解 | `conn_exchange`、`conn_request_text`；响应的四个阶段 `Decided`、`Begun`、`Written`、`received_written` |
| HF126 | 流水线并行处理的条件与响应次序 | `MayProcess`、`serial_may`、`safe_may`、`unsafe_alone` |
| HF127 | 不幂等请求的流水线限制 | `Pace`、`no_pipe_after_unsafe`、`retried_second` |
| HF128 | 连接失败后未回答的请求与重试 | `RetryPlan`、`retry_waits`、`retry_once`、`retry_post`、`Resends`、`serial_resend` |
| HF129 | 关闭、中断与协议切换下已完成前缀的保持 | `completed_kept`、`kstep_owner` |

## 0. 结论

1. **响应按位置关联，并且两端一致。** 在一次连接运行中，客户端读出的每条响应 `(i, r')`，都对应服务器为第 i 项写出的某条响应 `r`，二者在 HF-III-A 的意义上相同（`SentAs`：状态码、原因短语、字段、正文开头一致）。在 `Steady` 与 `Framings` 下，对已经得到最终响应的每个请求，客户端读出的那一组与服务器为它写出的那一组条数相同，按次序逐项满足 `SentAs`，包括其中的 1xx（`conn_responses`）。`SentAs` 只要求读出的正文是写出正文的开头，不比较 trailer；以长度定界的响应正文相同，以关闭定界的可能只读到一部分。
2. **定理有两个前提，都写在陈述里。**
   - `Steady`：每一步之后，服务器已选定的响应组数不超过客户端已经登记的请求数。服务器在客户端发送请求之前就选定的响应（例如空闲连接上的 408）因此不在适用范围内，见第 4 节。
   - `Framings`：服务器拒绝的每一项，其响应按照客户端那个请求的方法是否为 HEAD 来分帧。服务器读到请求行时总是如此（`HFDuplex.refused_method`）；只有在请求行还没有读完就拒绝时，服务器不知道方法，这个前提才可能不成立。见第 3 节与 HF-Q62。
3. **证明的方法是两端共同的不变式。** 每一步之后，客户端尚未读取的字节恰好是服务器为当前请求写出的剩余响应，接着是之后各请求的完整响应（`MInv`、`Ahead`、`Later`）。服务器的每一步（`server_step`）与客户端的每一步（`client_step`）都保持它；客户端永远不会拒绝服务器写出的响应（`no_refuse`、`no_refuse_close`）。
4. **服务器可以并行处理，但只限于安全方法。** 处理次序是应用一侧的事件序列 `Schedule`；第 j 个请求在更早的第 i 个处理完之前开始，只有两者的方法都安全时才允许（`MayProcess`）。一次只处理一个、按次序处理总是允许的（`serial_may`）；全是安全方法时任何次序都允许（`safe_may`）；不安全的方法总是单独处理（`unsafe_alone`）。响应在线上的次序与处理次序无关，总是请求到达的次序（`HFServerConn.server_replies`）。
5. **客户端的发送节奏。** 为重试失败连接上未回答的请求而新开的连接上，第二个请求要等第一个的最终响应（MUST NOT，`retried_second`）；在 SHOULD 级，用户代理在一个方法不幂等的请求得到最终响应之前不继续发送，除非它能发现并恢复部分失败（`no_pipe_after_unsafe`）。不使用流水线总是满足这些规则（`serial_pace`），满足规则的运行仍是 HF-III-C 的客户端运行（`prun_krun`），所以 HF-III-C 与本阶段的全部结论适用。
6. **每个完成的交换在两个方向上分解（HF125）。** 客户端已经读到第 i 个请求的最终响应时：服务器为第 i 项读取的，是客户端前 i 个请求之后剩余字节上的一次单独读取；接受时读到的就是客户端发送的第 i 个请求；服务器为这一项写出第 i 组响应；客户端为第 i 个请求读出的恰好是这一组（`conn_exchange`）。没有完成的交换保持为前缀，`conn_responses` 只说已经读出的响应都是写出过的。
7. **已完成的部分不被之后的步骤改变（HF129）。** 之后的任何步骤，包括任何一端关闭、输入结束、协议切换，都只在记录、写出的响应组和发送的请求后面追加；客户端的当前请求位置只增不减，已完成请求读出的响应组不变（`completed_kept`）。所以已经完成的记录在之后每一时刻保持；在之后的状态上重新应用 `conn_exchange`，仍然需要那个状态满足 `Steady` 与 `Framings`。
8. **响应的四个阶段分开表示。** 已决定（`Decided`：`i < s_done`）、已开始写出（`Begun`）、已完整写出（`Written`）、客户端已完整收到（`i < c_owner`）。`s_done` 是已经选定的响应组数，不是完成的交换数：`W_answer` 把整组文本放进 `s_left` 时就计数，此时一个字节也没有写出（`decided_unwritten`）。服务器只在 `s_left` 为空时选定下一组，所以除最后一组外，选定的组都已写完。客户端收到的组一定已经选定（`received_decided`）；客户端仍在读取时，收到的组一定已经完整写出（`received_written`）。
9. **继承 HF-Q59 的区分。** 在决定关闭之前读取后面的请求是允许的（`W_take` 与 `W_answer` 独立）；是否已经开始处理它们交给应用与流水线语义（`Schedule`、`MayProcess`）；发出 `close` 之后不再处理新请求（`HFServerConn.close_said_closes`）。`Took` 只表示读取完成，不表示应用已经提交；没有响应也不表示应用没有执行，因此 `RetryPlan` 对不幂等的请求另有条件（`retry_post`）。
10. **重试。** 连接在收到全部响应之前关闭时，未回答的请求恰好是仍在等待的请求（`HFClientConn.client_waits`）。客户端只重试这些请求中允许自动重试的（RFC 9110 §9.2.2，`HFClient.MayRetry`），在 SHOULD 级重试其中每一个（`RetryPlan`）。重试的对象是原连接中的请求位置，内容相同的两个请求分别计算；本身已是自动重试的请求在 SHOULD 级不再重试（`retry_once`）。方法为 POST 的请求只有在客户端知道其语义幂等或它从未被应用时才能重试（`retry_post`）。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 0.1 完成交换的七项保证（HF130）

评审要求 `conn_exchange` 对第 i 个已完成的交换（`i < c_owner`）提供以下保证，可以由辅助定理共同给出。前提都是 `Steady` 与 `Framings`，例外另行注明。

| 编号 | 保证 | 位置 | 适用条件与例外 |
| --- | --- | --- | --- |
| A | 服务器读取的请求与客户端第 i 个请求对应 | `conn_exchange`（`req_sim q q'`）、`HFConn.conn_requests` | 第 i 项是拒绝时没有读出的请求，只有拒绝的上下文（`HFServerConn.log_refused_at`） |
| B | 请求的消费区间就是发送区间：前 i 个请求的文本之后紧接第 i 个的文本，服务器读完它正好停在其后 | `conn_exchange`（`Texts`、`ReadAt`）、`conn_request_text` | 拒绝时消费到哪里由 `PassedBy` 或停止决定（HF-III-C） |
| C | 服务器第 i 组响应写给这一项 | `conn_exchange`（`Replied`）、`HFServerConn.server_reply` | — |
| D | 客户端为第 i 个请求读出的中间响应与最终响应，按次序逐条对应服务器写出的整组 | `conn_exchange`（`Forall2 SentAs`）、`conn_responses` | — |
| E | 响应的消费区间与写出区间对应：客户端未读的字节恰好是当前组的剩余文本，接着是之后各组的完整文本 | `MInv`、`Ahead`、`Later`；`received_written` | 以关闭定界的响应（`Wrote` 的 `dd = true`）后面没有其他组，读到连接结束为止；客户端关闭之后不变式不再描述它，只有 `received_decided` |
| F | 后续执行不改变已完成的交换 | `completed_kept` | 对任何步骤成立，包括关闭、输入结束与协议切换 |
| G | 未完成的末尾、拒绝、关闭与协议切换的处理范围 | 未完成的交换只有 `conn_responses` 的第一部分（读出的都写出过）；`Decided`、`Begun`、`Written` 区分服务器一侧的阶段（`decided_unwritten`）；拒绝见 A、B；关闭与切换之后不再有新的交换（`HFServerConn.close_said_closes`、`HFClientConn.close_got_shut`），切换之后的字节归 HF-III-G | — |

**HF-R2（非阻塞后续义务）：连接执行到单次交换的投影。** 长期目标是 `JRun(C,S) ∧ CompletedAt(i) ⇒ ∃ T_i, Trip(T_i) ∧ Corresponds(C,S,i,T_i)`。按评审裁决暂缓，在以下情况之一出现时恢复：HS 需要直接复用以 `Trip` 为前提的定理；IV 需要把连接级证明投影到单次交换；HF-M1-H1 最终集成时发现 `conn_exchange` 不足以保证已有语义之间的一致性。如果 `conn_exchange` 已经足够，也可以最终以明确的语义对应证明处置。



## 0.2 评审整改（HF-F71–HF-F76）

| 编号 | 整改 | 位置 |
| --- | --- | --- |
| HF-F71 | 请求方向：服务器读取第 i 个请求时，正好取走客户端为它写出的文本，剩下的就是之后的字节（`conn_request_text`）。响应方向：每个已写完的组在服务器实际输出 `s_out` 中的位置，紧接在之前各组的文本之后（`written_out`）；正在写的最后一组，已写出的是它文本的开头，其余在 `s_left`（`last_out`）。拒绝时的消费由 HF-III-C 的 `PassedBy` 或停止决定；以关闭定界的响应后面没有其他组 | `HFMulti` |
| HF-F72 | 本行原写「`Begun` 改为直接引用实际输出」，但合入 main 的 `Begun` 仍是旧定义，没有引用 `s_out`：修改定义的脚本没有执行成功，报告却按已修改书写。复审指出后，定义在 HF-F72-R1 中实际修改，见第 0.3 节。客户端推进 `c_owner` 也可能是拒绝了响应（`K_skip`）；在 `Steady`、`Framings` 下已完成的请求都记录了响应（`received_recorded`） | `HFMulti` |
| HF-F73 | `RetryPlan` 改为按原连接中的请求位置：位置互不相同（`NoDup`），每个都在未回答的范围内（`retry_waits`），内容相同的两个请求是两个位置。RFC 9112 §9.3.1 没有规定重试的次序，计划不限定次序。回归：两个相同的 GET 各重试一次（`both_retried`），漏掉一个（`one_missed`）或重复一个（`twice_same`）都不是 SHOULD 级的计划 | `HFPipe`、`HFMultiEx` |
| HF-F74 | 每个位置的自动重试历史 `again` 传入 `MayRetry`：本身是自动重试的请求在 SHOULD 级不再重试（`retry_once`，RFC 9110 §9.2.2），回归 `retry_failed`。区分服务器明确关闭与连接失败（`Failed`、`failed_closed_differ`）。新连接上发送的是计划的开头（`Resends`）；等每个最终响应再发下一个的新连接满足 `Pace`（`serial_resend`），第二个请求等第一个的最终响应（`resend_second`） | `HFPipe`、`HFMultiEx` |
| HF-F75 | 四处措辞按评审修正（第 0 节第 1、2、7 条，第 4 节），并说明 `SentAs` 只比较正文开头、不比较 trailer | 本报告 |
| HF-F76 | 从 `jfresh` 开始的完整联合执行：客户端流水线发送两个 GET，服务器读取两个、各选定并写出一个 200，客户端读出两个；满足 `Steady` 与 `Framings`（`two_done`），两次 `conn_exchange` 都成立（`two_exchanges`），之后关闭仍保持（`two_closed`）。含 1xx 的交换、分批到达与第二项未完成的情形没有单独的联合见证，分别由 `HFDuplexEx.owners`、`decided_unwritten` 与 `completed_kept` 覆盖 | `HFMultiEx` |

## 0.3 复审遗留（HF-F71-R1、HF-F72-R1、HF-F74-R1）

| 编号 | 整改 | 位置 |
| --- | --- | --- |
| HF-F71-R1 | 新增不变式 `XInv`（`steady_xinv`）：客户端已消费的字节是已完成各组的文本 `V0`（`GTexts`：每组是服务器为该位置写出的组的一个自定界文本，`Wrote … false`），接上正在读的组中已读出的 1xx 的文本（`IText`）。由此得到三种情形的区间：已完成的组（`group_interval`）：客户端为第 i 组消费的字节 `w` 与服务器为它写出的字节在两边流中从同一位置 `v0` 开始、逐字节相同，`v0` 也是服务器 `Replies` 前缀给出的那段；正在读、尚未读到最终响应的组（`owner_interval`）：客户端只消费了已读出的 1xx 的文本；读最终响应的那一步（`final_interval`）：响应自定界时，消费的区间正好是该组的一个自定界文本；以关闭定界时，客户端取走已收到的全部字节，服务器的组文本是这些字节接上在途或未写出的 `bb`，以连接结束（`Wrote … true CClose`）。之后无论客户端关闭、协议切换还是服务器停止，已完成的区间都保持不变（`interval_kept`，由 `jrun_streams` 与 `completed_kept` 得到）。唯一性来自 `rsp_text_unique`、`octets_not_close`（自定界的文本与以关闭定界的文本不会同时是同一流的开头）、`wrote_unique`、`gtexts_unique`。不经过 `Trip` 组装 | `HFMulti` |
| HF-F72-R1 | `Begun` 的定义在 `theories/HFMulti.v` 中实际修改：已写完（`Written`），或者是最后选定的一组且 `s_out = v0 ++ x`，`x` 非空，`v0` 是之前各组的 `Replies` 文本，`x ++ s_left` 是本组的 `Replied` 文本。可达状态上的直接表述是 `begun_out`。客户端关闭或切换之后的写出完成保证：客户端仍在读取时已完成的组都已写完（`received_written`），`Written` 沿运行保持（`jrun_streams`），所以之后任何时刻都已写完（`interval_kept` 的最后一项）。为此 `read_case` 增加了服务器一侧每条响应的文本 | `HFMulti` |
| HF-F74-R1 | 新增两连接组合关系 `RetryRun`：旧连接从起点运行、已关闭，原因是失败或服务器明确关闭（`Failed`、`ServerClosed`）；`next` 是它的 `RetryPlan`；新连接从起点以 `retried = true` 按 `Pace` 运行（`PRun`）；新连接发送的请求是计划的开头（`Resends`）。在它上面：新连接的第 j 个请求就是旧连接中计划第 j 个位置上的那个请求，该位置在旧连接中未得到回答、可以重试（`retry_identity`）；新连接上不同的请求来自旧连接的不同位置，内容相同也一样（`retry_distinct`）；新连接的第二个请求只在第一个不再等待时发出（`retry_second`）。非空见证 `retry_run_witness`：两个相同的 GET 流水线发送后连接失败，计划重试两个位置，新连接已经启动第一个重试请求（它已登记在 `c_sent`，文本还在 `c_left`，尚未写出；HF-III-E 复审后修正措辞）。原来的 `resend_second` 保留为单步结论 | `HFPipe`、`HFMultiEx` |

## 1. 盘点

| 内容 | 已有定义 | 本阶段的处理 |
| --- | --- | --- |
| 两端组成的连接 | `HFConn.JStep`、`JRun` | 直接使用；`Steady` 是附加了前提的运行 |
| 服务器写出的响应 | `HFServerConn.s_said`、`server_replies`、`HFDuplex.Wrote` | 直接使用 |
| 客户端读出的响应 | `HFClientConn.c_got`、`c_owner` | 直接使用；`got_of i` 取出属于第 i 个请求的那些 |
| 单条响应的读取 | `HFDuplex.front_read`、`cut_read` | 直接使用，组合成 `read_case` |
| 请求方向的对应 | `HFConn.conn_requests`、`conn_split` | 直接使用，`group_client` 由它得到 |
| 请求次序的单向保证 | `HFAssoc.owner_spec` | 不变；本阶段给出两端的逐条对应 |
| 安全、幂等 | `HFMethod.classify`、`c_safe`、`c_idempotent` | 直接使用 |
| 自动重试 | `HFClient.MayRetry` | 直接使用 |
| 安全方法的应用语义 | `HFTurn.turn_safe` | 作为并行处理规则的依据；处理次序本身不改变协议字节，没有在这里组合 |
| 并行处理、发送节奏 | RFC 层没有 | 新增 `MayProcess`、`Pace`、`PStep`、`RetryPlan` |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 服务器写出的响应被客户端读出时，读到的就是写出的那一条，不会被拒绝（`no_refuse`），也不会错位（`conn_responses`）。客户端为每个完成的组消费的字节，正是服务器为它写出的字节（`group_interval`）。
- 满足节奏规则的客户端写出的字节仍是若干条严格文法的请求依次相接（`prun_krun` 与 `HFClientConn.client_texts`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 不等响应就发送下一个请求 | `K_start`；`conn_responses` 对任意交错成立 |
| 一个请求有多条 1xx 响应 | `got_of i` 是一组响应；`conn_responses` 逐条对应 |
| 服务器先读完多个请求再依次回答 | `W_take` 与 `W_answer` 独立；`server_step` 处理两者 |
| 安全方法的请求并行或乱序处理 | `MayProcess`、`safe_may`、回归 `gets_any_order` |
| 能够恢复部分失败的用户代理在不幂等的请求之后继续发送 | `Pace` 的 `recovers`、回归 `post_recovers` |
| 不重试，或者只重试一部分（MUST 级） | `RetryPlan` 在 SHOULD 级才要求全部 |
| 响应以关闭定界，或带 `close` 自定界 | `final_interval` 的两种情形 |

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- 规则都由「不使用流水线」满足：`serial_may`、`serial_pace`。
- 节奏规则只限制 `K_start` 的时机，满足它的运行是 `KRun`（`prun_krun`），因此 HF-III-C 的关闭义务、等待中的请求与本阶段的响应对应同时成立。
- 两连接组合 `RetryRun` 只把已有的 `KRun`、`RetryPlan`、`PRun` 与 `Resends` 并列，见证 `retry_run_witness` 说明它们能同时满足。
- 并行处理只涉及应用一侧的事件，服务器写出的字节不变，所以与 `server_replies` 的响应次序不冲突。

## 3. 模型内见证：按错误方法分帧的拒绝（HF-Q62）

服务器在读完请求行之前拒绝时，不知道请求的方法，按 HF-III-A 的 `AnswersFor` 把响应分帧为既不是 HEAD 也不是 CONNECT 的请求。回归 `blind_head` 给出具体字节：一条 414 响应带 `Content-Length: 38`，正文恰好是一条完整的 200 响应。

| 读法 | 结果 |
| --- | --- |
| 按 GET 读（服务器的分帧） | 一条 414，正文 38 字节，没有剩余（`blind_get`） |
| 按 HEAD 读（客户端发送的方法） | 一条没有正文的 414，剩下的 38 字节是一条完整的 200 响应，按下一个请求的方法读出（`blind_head`） |
| 414 带 `close` 时按 HEAD 读 | 客户端关闭连接，剩余字节不再读取（`blind_close_stops`） |

也就是说，客户端会把服务器拒绝时附带的正文当作下一个请求的响应。这需要三个条件同时成立：客户端在流水线中发送了 HEAD；服务器在读到 HEAD 之前就拒绝；拒绝的响应带正文、并且没有写 `close`。第三个条件只在 MUST 级允许：服务器拒绝时不知道请求的结束位置，必须停止（HF-III-C 的 `E_adrift`），而 §9.6 要求它在 SHOULD 级把 `close` 写在最后一条响应中（`HFDuplex.Told`）。这是一个供安全专家参考的线索：响应方向的错位出现在服务器不满足这条 SHOULD 的实现中。HF 没有在真实软件上验证它。

## 4. 已知限制

- 服务器在客户端登记请求之前选定的响应（例如空闲连接上的 408）不在 `conn_responses` 的适用范围内（`Steady`，HF-Q63）。这里要区分四个时间点：服务器选定并写出、字节在传输途中、到达客户端（`K_arrive`）、客户端读取。字节到达客户端时如果没有等待中的请求，客户端必须先丢弃它们或者关闭，才能发起新请求（`K_start`、`HFClientConn.unasked_dropped`），所以到达之后的 408 不会被算作之后请求的响应。仍在传输途中、在客户端发起请求之后才到达的 408，客户端无法从字节上与新请求的响应区分，这正是 `Steady` 排除的情形。
- `Framings` 是前提，不是定理，原因见第 3 节。
- `group_interval` 与 `received_written` 在客户端仍在读取（`reads`）的时刻给出，之后的时刻由 `interval_kept` 保持。客户端以 `close` 结束读取的那一组只有 `final_interval` 一步的描述；它之后的字节不属于任何组。
- 并行处理只规定了调度许可（`MayProcess`），没有证明交错处理后的应用状态等价于某个串行次序。
- 重试的条件 `MayRetry` 与「连接在服务器最后一条完整响应中没有明确关闭」（`ServerClosed`）是分开给出的；新连接是否为重试而开（`retried`）是外部事实。
- 中间组件的流水线（条目 108、109）归 HF-III-F。
- `conn_exchange` 给出完成的交换在两个方向上的对应，但还没有把它重新组装成 HF-III-A 的 `Trip` 记录（`HFDuplex.Trip`）。缺少的是两点：客户端对第 i 组的读取写成从第 i 组开头起的单独一次 `Answers`；服务器的第 i 项写成单独一次 `ServerActs`，包括 `Told` 与之后的 `next`。经评审裁决，本阶段以 `conn_exchange` 作为逐交换对应交付，`Trip` 的组装登记为 HF-R2（第 0.1 节）。

## 5. 对 HS 与 IV 的作用

- HS 证明「客户端看到的响应属于它发送的那个请求」时，可以直接引用 `conn_responses`，并且需要说明两个前提在所研究的部署中成立。
- `blind_head` 说明 `Framings` 不成立时的后果，是响应方向错位的模型内见证。
- IV 可以把实现的拒绝路径与 `AnswersFor` 对照：读完请求行之前就拒绝、带正文、不写 `close` 的实现落在第 3 节的情形里。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9112 的编号。

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 94 | 覆盖：两端逐条对应 | `conn_responses` | HF-III-C 的单向保证见 `client_waits` |
| 104 | 覆盖：安全方法才能并行；响应按请求次序 | `MayProcess`、`unsafe_alone`、`HFServerConn.server_replies` | 处理本身属于应用 |
| 105 | 覆盖（SHOULD） | `RetryPlan` | 能否自动重试由 RFC 9110 §9.2.2 决定 |
| 106 | 覆盖（MUST NOT） | `Pace`、`retried_second` | 连接是否为重试而开是外部事实 |
| 107 | 覆盖（SHOULD NOT） | `Pace`、`no_pipe_after_unsafe` | 能否恢复部分失败是外部事实 |
| 108、109 | 未覆盖 | — | HF-III-F |

RFC 9112 的勘误在 HF-III-A 核对过，本阶段没有重新核对。

## 7. 解释决定

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q62 | 服务器在读到方法之前拒绝，响应按什么方法分帧 | 已裁决。保留 `AnswersFor` 与 `Framings` 前提。方法未确定时发送无正文响应可以作为保守发送策略，但它是 HF 的加强约束，不登记为 RFC 原文的 SHOULD。第 3 节的回归只说明形式化模型中的后果，不据此推断具体实现或部署的行为 |
| HF-Q63 | 空闲连接上的 408 与之后发送的请求 | 已批准：不计入 `conn_responses`（`Steady`），不收窄 RFC 允许的服务器行为。到达客户端的 408 在发起新请求前必须丢弃（§9.2，`unasked_dropped`）；只有仍在传输途中的才无法区分，见第 4 节 |
| HF-Q64 | §9.3.2 的「in parallel」是否包括乱序但不重叠的处理 | 有条件批准。`MayProcess` 是 HF 的保守调度规则：第 j 个请求在第 i 个处理完之前开始，只限两者都是安全方法。把不重叠的逆序处理也算作并行是 HF 的解释决定，不宣称 RFC 禁止了所有不重叠的逆序处理，也不证明并行与串行的应用状态等价 |
| HF-Q65 | 「MUST NOT pipeline immediately after connection establishment」到什么时候为止 | 已批准：到第一个请求得到最终响应为止。模型中的判断依据是第一个请求不再等待（`c_wait = []`，`Pace` 的第一条）：客户端读到它的最终响应（`K_final`），或者拒绝了以最终状态码结束的响应（`K_skip`） |

## 8. 影响说明

| 项目 | 内容 |
| --- | --- |
| 定义变化 | 本阶段没有修改已有定义，只新增文件。合入的 HF-III-C 整改改变了 `K_start`（输入未结束）与 `scfg`（`k_late`），本阶段的证明已随之更新。复审遗留整改修改了本阶段新增的 `Begun`（HF-F72-R1），并让 `read_case` 多给出服务器一侧的响应文本；其他定义不变 |
| 依赖影响 | HS、SD-II 与 IV 引用的模块都没有变化 |
| 适用范围 | 不变 |
| 回归结果 | HF 的全部文件重新编译，`scripts/check-hf.sh` 通过 |

## HS-O52：分帧一致条件的局部版本

`HFMulti.group_client` 要求 `Framings k s`，`HFMulti.server_step_q` 对这一步之后的状态要求 `Framings k s'`，即日志中每个位置都分帧一致。证明实际只用到一个位置，现在把它单独陈述。原有定理的陈述都保留，由局部版本推出。没有改变 HF 的语义，也没有增加合规条件。

| 声明 | 前提 |
| --- | --- |
| `HFMulti.FramedAt i k s` | `Framings` 限制到位置 `i`，`HFMulti.framed_everywhere` 证明 `Framings` 等价于每个位置都成立 |
| `HFMulti.group_client_at` | 只要求被读取的位置 `i` |
| `HFMulti.server_step_at` | 仅当这一步增加了 `s_done` 时，要求 `FramedAt (s_done s) k s'` |

位置取回答之前的 `s_done s`，日志取回答之后的状态 `s'`。回答完成后 `s_done s'` 已经指向下一个位置，用它会检查错误的记录。不回答请求的步骤不需要任何分帧条件。

被回答的位置本身仍须一致，这个条件没有去掉。若服务器按 HEAD 为该位置定界，而客户端发送的是别的方法，这里的结论不适用。HS 需要的最后一个位置可以不一致的情形，要由 HS 自己处理。
