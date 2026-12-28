# RT-II：正确代理的端到端一般安全证明

RT-I（[`rt-i.md`](rt-i.md)）构造了“HTTP/2 客户端 → 代理 → HTTP/1.1 源站 → 代理 → HTTP/2 客户端”的执行，但只在具体执行上得到 Safe。本轮证明：在同一个系统中，代理只要正确，它的任意执行在任意时刻都没有冲突，执行结束后都判 Safe。HCC-X v0.1 与 HCC v1 都没有改动。

## 一、结论

| 层次 | 定理 | 前提 | 结论 |
| --- | --- | --- | --- |
| 任意时刻 | `RTRight.right_consistent` | `Exec`、`CorrectProxy` | 观测良构（`TWF`），且没有 HCC-X 的任何一类冲突 |
| 执行结束 | `RTRight.right_safe` | 再加 `CompleteExec`，且客户端的目标属于 `known_targets` | 观测判 Safe（`TSafe`） |

两条定理对任意数目的客户端请求、任意的字节切分、任意的动作顺序成立。良构与无冲突分开陈述，因为非良构的观测同样满足“不是 Viol”。

两个前提只谈执行的事件和状态，不提 HCC-X，也不提它的任何条件。

## 二、什么叫正确的代理

`RTProxy.CorrectProxy` 有四个条件：

| 条件 | 含义 |
| --- | --- |
| `cp_relay` | 回传给一条流的响应，是这条流自己请求的响应 |
| `cp_replace` | 代理丢弃一条上游响应并自己回答某条流时，丢弃的正是这条流请求的响应 |
| `cp_once` | 同一个请求只向上游发送一次 |
| `cp_own` | 代理自己给出的回答是 4xx 或 5xx |

其余要求由系统的动作本身保证：响应转换后才能回传，能转换的请求不会由代理直接回答，一条流只回答一次（`RTSys.exec_facts`）。

第一个条件就是 RT-I 中 `RTGen.paired_no_assoc` 的前提 `RTProxy.Paired`。它比 `CorrectProxy` 弱：`RTRightEx.paired_not_right` 把同一个请求向上游发送两次，每次回传都配对正确，但代理不正确。源站处理了两次请求，第二条响应没有去处，HCC-X v0.1 对这次执行判 Gap。

正确性对执行的前段保持：一次执行正确，它的每个前段也正确（`RTProxy.right_before`）。

## 三、什么叫执行结束

`RTProxy.CompleteExec` 有五个条件：

| 条件 | 含义 |
| --- | --- |
| `ce_client` | 客户端程序已经结束，全部结果都已交给使用者 |
| `ce_settled` | 代理完整读到的每个请求都已有回答 |
| `ce_used` | 每个上游请求的响应都已被使用：回传，或被代理自己的回答替换 |
| `ce_sent` | 代理没有留着未发给客户端的字节 |
| `ce_awaits` | 没有上游请求还在等响应 |

它不要求代理正确：响应互换的执行同样满足它（`RTRightEx.crossed_not_right`）。所以“执行结束”推不出“代理正确”。

`right_safe` 的证明没有用到 `ce_sent`。保留它，是因为“结束”本来就应当包含这一条。

## 四、证明的组成

1. **HTTP/2 一跳。** 代理自产的回答不再固定后，REF-X 关于客户端和服务器的结论在任意正确代理上重新建立（`RTWay.exec_way`）。由此得到任意时刻良构且无冲突（`RTHops.hop_a_wf`、`RTHops.hop_a_consistent`），执行结束时完整（`RTRight.hop_a_complete`）。
2. **HTTP/1.1 一跳。** 由 RT-I 的 `RTGen.same_places` 得到良构、无冲突（`RTHops.hop_b_wf`、`RTHops.hop_b_consistent`）；每个上游请求都有响应后完整（`RTHops.hop_b_complete`）。
3. **转换。** REF 的请求转换和响应转换都保持 HCC-X 要求的语义（`RTConv.req_kept`、`RTConv.rsp_kept`）。响应一侧需要一个条件：源站的响应不含三个特定字段，见第六节的 O-RT-1。源站程序的响应满足它。
4. **回传、自产、替换分别处理。** 回传的响应找得到源站写出的实例；自产的回答记为自产；被替换的上游响应记为替换。三种情形都有明确的来源和处置（`RTRight.right_complete`）。

## 五、对评审意见的处理

| 编号 | 处理 |
| --- | --- |
| RT-F01 | `RTRightEx.hops_do_not_tell`、`RTRightEx.no_judge_of_hops`：只看两条连接双方状态和两跳观测的判定函数，不可能对一次 Safe 执行和一次 Viol 执行给出不同结果。范围限于已证明相等的那些内容，对时间、代理内部记录和其他证据不作结论 |
| RT-F02 | `Paired` 与 `CorrectProxy` 分开定义，`RTRightEx.paired_not_right` 说明前者更弱 |
| RT-F03 | `CompleteExec` 由执行状态独立定义，不含 `XTwo.TComplete`；`RTRight.right_complete` 证明它与 `CorrectProxy` 一起推出 `TComplete` |
| RT-F04 | 见下 |
| RT-F05 | `RTRightEx.in_pieces_instance`：每次最多 7 个字节的执行存在，客户端已结束，判 Safe |

**RT-F04：一条消息的五个阶段。** 事件和 HTTP/1.1 一跳的观测从“决定发送”开始计一条消息，区间可能还在发送缓冲中。五个阶段在状态中是分开的：

| 阶段 | 代理到源站 | 源站到代理 |
| --- | --- | --- |
| 已决定 | `EFwd` | `ESaid` |
| 等待发送 | `c_left` | `s_left` |
| 已发送 | `c_out` | `s_out` |
| 对端已收到 | `s_all` | `c_all` |
| 对端已作为消息读取 | `ETake` | `EGot` |

`RTRight.nothing_waits`：只要没有上游请求在等响应，两个方向上的五个阶段就重合，决定发送的每条消息都已发出、收到并按原来的边界读取。执行结束时这个条件成立。

另外修正了 RT-I 观测的一处缺陷（RT-F06，本轮自查发现）。原来的观测在消息头到达时就记下整条消息，请求体未到齐时，代理读到的请求与客户端写出的请求不同，合法执行的中途会被误判为 Viol。现在只记录完整的消息（`RTObs.wholes`），`RTRightEx.half_way` 是回归例子。RT-I 已有的裁决不受影响。

## 六、提交 SD-II 审查的事项

HCC-X v0.1 在两处与本系统的合法行为不一致。本轮没有修改安全定义，只给出见证。

- **O-RT-1：响应转换沿用了请求的字段表。** HCC-X v0.1 比较响应时，允许删除的逐跳字段取自请求一侧的表。代理依法删除响应中的 `Proxy-Authentication-Info`，会被判为转换改变了语义（`RTConv.auth_info_dropped`）。同类字段还有 `Proxy-Authenticate` 和 `Trailer`。
- **O-RT-2：以两个斜线开头的 OPTIONS 目标没有身份。** 客户端请求 `OPTIONS //x`，代理以 501 拒绝，执行正确且已结束，HCC-X v0.1 却判 Gap，因为它不能确定这个目标的身份（`RTRightEx.two_slashes_gap`）。`right_safe` 因此需要前提 `RTRight.known_targets`，它只排除这一种目标。

此外，RT-I 的 `RTGen.assoc_mispaired` 与 `RTGen.mispaired_assoc` 可以作为 HCC-X v0.1 关联冲突定义合理性的执行层证据：在本系统中，关联冲突必然来自错误配对；错误配对的响应写给客户端后必然成为关联冲突。

## 七、实例与反例

| 执行 | `CorrectProxy` | `CompleteExec` | 裁决 | 定理 |
| --- | --- | --- | --- | --- |
| 两条流，各得自己的响应 | 是 | 是 | Safe | `RTRightEx.right_way_instance` |
| 同上，每次最多 7 个字节 | 是 | 是 | Safe | `RTRightEx.in_pieces_instance` |
| 请求无法转换，代理回 501 | 是 | 是 | Safe | `RTRightEx.own_instance` |
| 上游响应无法转换，改回 502 | 是 | 是 | Safe | `RTRightEx.replaced_instance` |
| 两条响应互换 | 否 | 是 | Viol | `RTRightEx.crossed_not_right`、`RTEx.crossed_viol` |
| 两条流都用第一条响应回答 | 否 | 否 | Viol | `RTRightEx.doubled_not_right`、`RTEx.doubled_viol` |
| 同一请求向上游发送两次 | 否 | 否 | Gap | `RTRightEx.paired_not_right` |
| `OPTIONS //x`，代理回 501 | 是 | 是 | Gap | `RTRightEx.two_slashes_gap` |

前四行的 Safe 由 `right_safe` 得到，不是逐个计算的。

## 八、限制

- **RT-II-L1 没有中断。** 连接不会断开，没有流重置、GOAWAY 或放弃的上游响应。
- **RT-II-L2 消息范围。** 只有最终响应，没有 1xx 与 Expect。GET 与 POST 之外的方法由代理自己回答，带尾部的响应改回 502。
- **RT-II-L3 拓扑。** 一个客户端、一个代理、一条上游持久连接。没有连接池、重试、缓存或请求合并。
- **RT-II-L4 两端是 REF 的程序。** 客户端和源站不是任意的对端。结论不覆盖不合规的对端。
- **RT-II-L5 只是模型。** 代理是一个允许各种选择的抽象模型，`CorrectProxy` 是对它的选择的条件。本轮没有证明任何具体代理程序满足这个条件。

## 九、给审查者的线索

`CorrectProxy` 的四个条件可以直接当作审查代理实现的清单，尤其是后三个，它们不属于“响应配对”，容易漏查：替换上游响应时核对被丢弃的是哪条流的响应；重试或重入路径上，同一个请求是否可能发送两次；代理自己产生的回答是否可能被当作源站的成功响应。这是对审查重点的提示，不表示已知某个实现有这些问题。

所有定理不依赖公理。源码依次为 `theories/RTConv.v`、`theories/RTProxy.v`、`theories/RTWay.v`、`theories/RTHops.v`、`theories/RTRight.v`、`theories/RTRightEx.v`。
