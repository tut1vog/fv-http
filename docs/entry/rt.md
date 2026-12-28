<!-- 往返执行 RT：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1496 -->
- **往返执行 RT-I：H2 客户端 → 代理 → H1 源站 → 回程的一次完整执行。** 转发关联、响应来源和处置由执行的事件与状态算出（`RTObs.observed_as`），不再手工给出，用冻结的 HCC-X v0.1 裁决。两次执行的字节、连接状态和逐跳观测都相同，裁决却一个是 Safe、一个是 Viol，区别只在代理内部的配对（`RTEx.same_octets`）。在任意执行中，关联冲突必然来自错误配对（`RTGen.assoc_mispaired`），正确配对的代理没有代理关联类冲突（`RTGen.paired_no_assoc`）。见 [`rt-i.md`](rt-i.md)。
- **往返执行 RT-II：正确代理的端到端一般安全。** 在同一个系统中，对任意数目的请求、任意字节切分和动作顺序：代理正确（`RTProxy.CorrectProxy`）时，任意时刻的两跳观测都良构且没有冲突（`RTRight.right_consistent`）；执行也结束（`RTProxy.CompleteExec`）、且请求目标满足 `RTRight.known_targets` 时，观测判 Safe（`RTRight.right_safe`）。前两个前提只谈执行的事件与状态，不提 HCC-X；第三个来自 HCC-X v0.1 表达目标身份的能力，去掉它结论不成立（`RTRightEx.two_slashes_gap`）。连接不中断，没有 Expect、重试、缓存和连接池，代理是抽象模型。见 [`rt-ii.md`](rt-ii.md)。

<!-- entry roadmap-done 2297 -->
| 往返执行 RT-I | 已验收：三方系统，由执行算出的两跳观测，七次具体执行的裁决，对任意执行的配对结论 | `theories/RTSys.v`、`theories/RTObs.v`、`theories/RTEx.v`、`theories/RTGen.v`、[`rt-i.md`](rt-i.md) |
| 往返执行 RT-II | 已验收：正确代理的任意执行没有冲突；请求目标有身份时，结束的执行判 Safe；四个非空实例，反例不满足前提 | `theories/RTConv.v`、`theories/RTProxy.v`、`theories/RTWay.v`、`theories/RTHops.v`、`theories/RTRight.v`、`theories/RTRightEx.v`、[`rt-ii.md`](rt-ii.md) |

<!-- entry roadmap-coverage 2597 -->
| 往返执行 RT 的后续 | 连接中断与流重置、Expect、重试、缓存和连接池；证明某个代理程序满足 `RTProxy.CorrectProxy` | [`rt-ii.md`](rt-ii.md) 第八节 |

<!-- entry limitations-scope 3796 -->

- **往返执行 RT**：一个客户端、一个代理、一条上游连接，连接不中断，没有流重置、1xx、Expect、重试和缓存，两端是 REF 的程序。一般 Safe 以 `RTProxy.CorrectProxy` 与 `RTProxy.CompleteExec` 为前提，并排除以两个斜线开头的 OPTIONS 目标。`CorrectProxy` 是充分条件，不是合规代理的必要条件。观测只记录完整的消息，不能直接用于流式转发的代理。代理是模型，没有证明任何实现满足这些前提。

<!-- entry architecture-relations 7356 -->
| REF 与 HF 的执行 → HCC-X v0.1（RT） | 已证：HTTP/1.1 一跳是 HF 联合机器的运行（`RTSys.exec_h1`），事件符合状态中的数据（`RTSys.exec_facts`），两跳观测是执行的函数（`RTObs.observed_as`），正确代理的执行没有冲突；请求目标有身份时，结束的执行判 Safe（`RTRight.right_safe`），HCC-X v0.1 不变 | `theories/RTSys.v`、`theories/RTObs.v`、`theories/RTGen.v`、`theories/RTRight.v` | 不含中断与 Expect；代理是抽象模型 |

<!-- entry theorems-lines 3896 -->

## 往返执行 RT

见 [`rt-i.md`](rt-i.md) 与 [`rt-ii.md`](rt-ii.md)。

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

<!-- entry guide-paths 8621 -->

### 往返执行

1. [`rt-i.md`](rt-i.md)：RT-I 报告。第三节列出每个证据字段的来源，第六节是限制。
2. 源码从 `theories/RTSys.v` 的 `move`、`event`、`step` 读起，再读 `theories/RTObs.v` 的 `observed_as`，然后是 `theories/RTEx.v` 的 `same_octets` 与 `theories/RTGen.v` 的 `paired_no_assoc`。
3. [`rt-ii.md`](rt-ii.md)：RT-II 报告。源码先读 `theories/RTProxy.v` 的 `CorrectProxy` 与 `CompleteExec`，再读 `theories/RTRight.v` 末尾的 `right_consistent`、`right_safe`，最后是 `theories/RTRightEx.v` 的实例与反例。
