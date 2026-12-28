<!-- 往返执行 RT：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1496 -->
- **往返执行 RT-I：H2 客户端 → 代理 → H1 源站 → 回程的一次完整执行。** 转发关联、响应来源和处置由执行的事件与状态算出（`RTObs.observed_as`），不再手工给出，用冻结的 HCC-X v0.1 裁决。两次执行的字节、连接状态和逐跳观测都相同，裁决却一个是 Safe、一个是 Viol，区别只在代理内部的配对（`RTEx.same_octets`）。在任意执行中，关联冲突必然来自错误配对（`RTGen.assoc_mispaired`），正确配对的代理没有代理关联类冲突（`RTGen.paired_no_assoc`）。见 [`rt-i.md`](rt-i.md)。
- **往返执行 RT-II：正确代理的端到端一般安全。** 在同一个系统中，对任意数目的请求、任意字节切分和动作顺序：代理正确（`RTProxy.CorrectProxy`）时，任意时刻的两跳观测都良构且没有冲突（`RTRight.right_consistent`）；执行也结束（`RTProxy.CompleteExec`）、且请求目标满足 `RTRight.known_targets` 时，观测判 Safe（`RTRight.right_safe`）。前两个前提只谈执行的事件与状态，不提 HCC-X；第三个来自 HCC-X v0.1 表达目标身份的能力，去掉它结论不成立（`RTRightEx.two_slashes_gap`）。连接不中断，没有 Expect、重试、缓存和连接池，代理是抽象模型。见 [`rt-ii.md`](rt-ii.md)。
- **往返执行 RT-III-A：流中止与连接关闭。** 任一端可以在任意时刻重置 HTTP/2 流，源站可以在任意时刻关闭 HTTP/1.1 连接。正确代理（`RTAbortObs.CorrectAbort`）的任意执行仍然良构且没有冲突（`RTAbortObs.abort_consistent`），所以合法中止不会判为 Viol。十二次具体的合法中止中八次判 Safe，四次判 Gap；已证明三类使当前观察判 Gap 的充分原因：未完成的消息、读到而没有转发也没有答完的请求、已写出而未被读取的请求；RT-III-C 给出精确的原因。HTTP/2 一跳是帧层次的模型，没有与 RT-II 的字节层次建立精化关系。见 [`rt-iii-a.md`](rt-iii-a.md)。
- **往返执行 RT-III-B：未完成的消息与永久的 Gap。** 执行自身能说明每条消息已生成、写出、到达、读取到哪里（`RTStages.stages`），也能区分还没有写完与不会再写（`RTStages.cut_exactly`）。三类 Gap 原因单独都不使 Gap 永久，加上终止事实后才永久（`RTCut.cut_gap_stays`、`RTSettled.left_gap`、`RTCut.untaken_gap_stays`）。丢弃响应时流已经重置，每条上游响应至多有一个处置（`RTSettled.drop_in_time`、`RTSettled.one_fate`）。截断的请求、放弃的请求和从未读取的请求，用已检查的几种自然投影和 HCC-X v0.1 现有的条款都不能如实表达；这不是对任意编码的不可能性定理。见 [`rt-iii-b.md`](rt-iii-b.md)。
- **往返执行 RT-III-C：Gap 原因的穷尽。** 代理按动作条件运行且选择正确时，判 Safe 当且仅当执行已结束，且没有截断的消息、没有答完的请求、整条写出而未读取的请求和没有身份的目标（`RTOver.safe_exactly`）。所以结束后的 Gap 恰有这四类原因（`RTOver.over_gap`），并且不会再消失（`RTOver.over_gap_stays`）。错误归属不会因重置、丢弃或关闭而消失（`RTOver.wrong_stays`）。为 HCC-X 的后续版本给出五个条件：满足它们的版本，只能在已结束且有这四类原因之一的执行上把 Gap 改为 Safe（`RTOverEx.may_change`）。见 [`rt-iii-c.md`](rt-iii-c.md)。

<!-- entry roadmap-done 2297 -->
| 往返执行 RT-I | 已验收：三方系统，由执行算出的两跳观测，七次具体执行的裁决，对任意执行的配对结论 | `theories/RTSys.v`、`theories/RTObs.v`、`theories/RTEx.v`、`theories/RTGen.v`、[`rt-i.md`](rt-i.md) |
| 往返执行 RT-II | 已验收：正确代理的任意执行没有冲突；请求目标有身份时，结束的执行判 Safe；四个非空实例，反例不满足前提 | `theories/RTConv.v`、`theories/RTProxy.v`、`theories/RTWay.v`、`theories/RTHops.v`、`theories/RTRight.v`、`theories/RTRightEx.v`、[`rt-ii.md`](rt-ii.md) |
| 往返执行 RT-III-A | 已验收：带流重置与上游关闭的系统，任意执行没有冲突，十二次合法中止的裁决，三类已证明的 Gap 充分原因 | `theories/RTAbort.v`、`theories/RTAbortObs.v`、`theories/RTAbortEx.v`、[`rt-iii-a.md`](rt-iii-a.md) |
| 往返执行 RT-III-B | 已验收：消息的各个阶段与是否继续，放弃的时刻与唯一性，永久的 Gap，四条 Gap 见证的归因 | `theories/RTStages.v`、`theories/RTSettled.v`、`theories/RTCut.v`、`theories/RTCutEx.v`、[`rt-iii-b.md`](rt-iii-b.md) |
| 往返执行 RT-III-C | 已验收，RT-III 闭合：判 Safe 的充要条件，四类 Gap 原因的穷尽，交给 SD-II 的回归材料与五个条件 | `theories/RTOver.v`、`theories/RTOverEx.v`、[`rt-iii-c.md`](rt-iii-c.md) |

<!-- entry roadmap-coverage 2597 -->
| 往返执行 RT 的后续 | RT-IV 暂不启动，等 HCC-X 新候选或 HF-X 的公共终止接口，届时先迁移现有定理。范围之外：GOAWAY 与 HTTP/2 连接失败，Expect、重试、缓存、连接池和流式转发；四类 Gap 原因中哪些改为可表达，由 SD-II 决定（O-RT-3、4、5 与目标身份）；证明某个代理程序满足 `RTProxy.CorrectProxy` 或 `RTSettled.RightDesk` | [`rt-iii-c.md`](rt-iii-c.md) 第五节、第八节 |

<!-- entry limitations-scope 3796 -->

- **往返执行 RT**：一个客户端、一个代理、一条上游连接，没有 1xx、Expect、重试和缓存，两端是 REF 的程序。流重置与上游关闭只在 RT-III-A 的系统中，其 HTTP/2 一跳在帧的层次建模，没有证明它与字节层次的执行有精化关系；那里证明了没有冲突；按 `RTSettled.desk` 的条件运行时，判 Safe 的充要条件由 `RTOver.safe_exactly` 给出，合法结束的执行仍可能是 Gap。除流重置外没有其他结束 HTTP/2 消息的方式，没有 GOAWAY 和连接失败；也没有证明执行最终会结束。`RTAbortObs.CorrectAbort` 中丢弃响应的依据取自被观察的状态；按 `RTSettled.desk` 的条件运行时，才有丢弃时刻的依据和处置的唯一性。未完成的消息在 HCC-X v0.1 中没有找到如实的记录方式。在字节层次，一般 Safe 限于不中断的执行，以 `RTProxy.CorrectProxy` 与 `RTProxy.CompleteExec` 为前提，并排除以两个斜线开头的 OPTIONS 目标。`CorrectProxy` 是充分条件，不是合规代理的必要条件。观测只记录完整的消息，不能直接用于流式转发的代理。代理是模型，没有证明任何实现满足这些前提。

<!-- entry architecture-relations 7356 -->
| REF 与 HF 的执行 → HCC-X v0.1（RT） | 已证：HTTP/1.1 一跳是 HF 联合机器的运行（`RTSys.exec_h1`），事件符合状态中的数据（`RTSys.exec_facts`），两跳观测是执行的函数（`RTObs.observed_as`），正确代理的执行没有冲突；请求目标有身份时，结束的执行判 Safe（`RTRight.right_safe`），流重置与上游关闭时仍没有冲突（`RTAbortObs.abort_consistent`），判 Safe 的充要条件是执行已结束且没有四类缺口（`RTOver.safe_exactly`）；HCC-X v0.1 不变 | `theories/RTSys.v`、`theories/RTObs.v`、`theories/RTGen.v`、`theories/RTRight.v`、`theories/RTAbortObs.v`、`theories/RTOver.v` | 有中断时 HTTP/2 一跳在帧的层次；不含 GOAWAY 与 Expect；代理是抽象模型 |

<!-- entry theorems-lines 3896 -->

## 往返执行 RT

见 [`rt-i.md`](rt-i.md)、[`rt-ii.md`](rt-ii.md)、[`rt-iii-a.md`](rt-iii-a.md)、[`rt-iii-b.md`](rt-iii-b.md) 与 [`rt-iii-c.md`](rt-iii-c.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RTSys.exec_facts` | 事件都符合状态中的数据，每次转发、读取、写出和回答恰好有一个事件 | 任意执行 |
| `RTGen.source_found` | 代理读到的每条响应都有来源，即源站为同号请求写出的实例 | 任意执行 |
| `RTGen.assoc_mispaired`、`RTGen.mispaired_assoc` | 关联冲突来自错误配对；错误配对成为关联冲突 | 任意执行；后者要求响应已写给客户端 |
| `RTGen.paired_no_assoc` | 没有代理关联类冲突 | 代理把每条流自己请求的响应交还给它 |
| `RTEx.right_way_safe`、`RTEx.crossed_viol` | 正确配对判 Safe；响应互换判 Viol，而两跳各自 Safe | 具体执行 |
| `RTEx.same_octets` | 字节、连接状态和逐跳观测都相同的两次执行，裁决相反 | 具体执行 |
| `RTRightEx.no_judge_of_hops` | 只看两条连接双方状态和两跳观测的判定函数，分不出 Safe 与 Viol | 具体执行 |
| `RTRight.right_consistent` | 观测良构，没有任何一类冲突 | 任意执行的任意时刻，代理正确 |
| `RTRight.right_safe` | 观测判 Safe | 代理正确，执行结束，没有以两个斜线开头的 OPTIONS 目标 |
| `RTRight.partial_gap` | HTTP/2 连接上有未完成的消息时判 Gap | 任意执行，代理正确 |
| `RTRight.nothing_waits` | HTTP/1.1 连接上决定发送的消息都已发出、收到并读取 | 没有上游请求在等响应 |
| `RTRightEx.paired_not_right` | 响应配对正确不等于代理正确 | 具体执行 |
| `RTAbortObs.abort_consistent` | 观测良构，没有任何一类冲突 | 任意执行的任意时刻，流可被重置，上游可关闭，代理正确 |
| `RTAbortObs.unsent_disposed` | 登记为放弃的上游响应满足 HCC-X 对处置的要求 | 同上 |
| `RTAbortObs.cut_message_gap`、`RTAbortObs.unserved_gap`、`RTAbortObs.untaken_gap` | 判 Gap | 同上，且当前状态分别有未完成的消息、读到而没有转发也没有答完的请求、已写出而未被读取的请求 |
| `RTAbortEx.gateway_cannot_say` | 代理对请求记任何状态，都不能同时适用于源站读过与没有读过请求的两次关闭 | 具体执行 |
| `RTStages.stages`、`RTStages.stopped_stays` | 写出、到达、读取依次是前一阶段的开头；停止的消息不再增加 | 任意执行的任意时刻 |
| `RTStages.cut_exactly` | 消息不会再写，当且仅当写方见到流重置 | 任意执行，消息已开始、未结束 |
| `RTSettled.drop_in_time`、`RTSettled.used_once`、`RTSettled.one_fate` | 丢弃时流已重置；每条上游响应至多使用或丢弃一次，至多有一个处置 | 按 `RTSettled.desk` 的条件运行；后两条要求代理正确 |
| `RTCut.cut_gap_stays`、`RTSettled.left_gap`、`RTCut.unserved_gap_stays`、`RTCut.untaken_gap_stays` | 此后一直判 Gap | 分别有流重置、放弃动作或连接结束的事实，此后代理仍正确 |
| `RTCut.request_needs_fate`、`RTCut.untaken_needs_abort` | 观察不完整；完整就必须把写方记为 `Aborted` | 任意 HCC-X 观察，分别有没有去向的请求、写出而未读取且没有 408 的请求 |
| `RTOver.safe_exactly`、`RTOver.gap_exactly` | 判 Safe 当且仅当执行已结束且四类原因都不成立；否则判 Gap | 按 `RTSettled.desk` 的条件运行，代理正确 |
| `RTOver.over_gap_stays` | 结束后的 Gap 此后一直是 Gap | 同上，此后代理仍正确 |
| `RTOver.not_used_again` | 丢弃过的响应不再回传或替换 | 按 `RTSettled.desk` 的条件运行 |
| `RTOver.wrong_shows`、`RTOver.wrong_stays` | 错误归属的响应写完后判关联冲突，此后不消失 | 任意执行，不要求代理正确 |
| `RTOverEx.frozen_keeps`、`RTOverEx.may_change` | v0.1 满足五个条件；满足它们的版本只能在已结束且有四类原因之一的执行上把 Gap 改为 Safe | 按 `RTSettled.desk` 的条件运行，代理正确 |

<!-- entry guide-paths 8621 -->

### 往返执行

1. [`rt-i.md`](rt-i.md)：RT-I 报告。第三节列出每个证据字段的来源，第六节是限制。
2. 源码从 `theories/RTSys.v` 的 `move`、`event`、`step` 读起，再读 `theories/RTObs.v` 的 `observed_as`，然后是 `theories/RTEx.v` 的 `same_octets` 与 `theories/RTGen.v` 的 `paired_no_assoc`。
3. [`rt-ii.md`](rt-ii.md)：RT-II 报告。源码先读 `theories/RTProxy.v` 的 `CorrectProxy` 与 `CompleteExec`，再读 `theories/RTRight.v` 末尾的 `right_consistent`、`right_safe`，最后是 `theories/RTRightEx.v` 的实例与反例。
4. [`rt-iii-a.md`](rt-iii-a.md)：RT-III-A 报告。源码先读 `theories/RTAbort.v` 的 `acts`，再读 `theories/RTAbortObs.v` 的 `observed_cut`、`CorrectAbort` 与 `abort_consistent`，最后是 `theories/RTAbortEx.v` 开头的表。
5. [`rt-iii-b.md`](rt-iii-b.md)：RT-III-B 报告，先读第四节与第五节。源码先读 `theories/RTStages.v` 的 `cut_exactly`，再读 `theories/RTSettled.v` 的 `minds` 与 `drop_in_time`，最后是 `theories/RTCutEx.v` 的四条归因。
6. [`rt-iii-c.md`](rt-iii-c.md)：RT-III-C 报告，第七节列出每条主定理适用的执行域。源码先读 `theories/RTOver.v` 开头的 `Over` 与四类原因，再读 `safe_exactly`，最后是 `theories/RTOverEx.v` 开头的表与 `Keeps`。
