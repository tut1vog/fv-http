# RT-III-A：流中止与连接关闭

RT-II（[`rt-ii.md`](rt-ii.md)）的执行没有中断。本轮（RT31–RT40）允许任一端在任意时刻重置 HTTP/2 流，允许源站在任意时刻关闭 HTTP/1.1 连接，并证明：在这个系统中，正确代理的任意执行仍然产生良构且无冲突的 HCC-X 观察。合法中止不会被判为 Viol。它可能判 Safe，也可能判 Gap；Gap 的三个原因见第五节。HCC-X v0.1、HCC v1 和 RT-I、RT-II 的定理陈述都没有改动。

## 一、结论

| 命题 | 判定 | 依据 |
| --- | --- | --- |
| 正确代理的任意执行，无论哪一端何时重置流、源站何时关闭连接，都良构且无冲突 | YES | `RTAbortObs.abort_consistent` |
| 合法中止必然判 Gap | NO | 八次具体执行判 Safe，见第四节 |
| 合法中止之后，两端都不再动作，必然判 Safe | NO | 三类一般原因，见第五节 |
| 流被重置后，被截断的消息以后可能补全 | NO | `RTAbort.cut_stays` |
| 中止会掩盖错误配对 | 有反例：中止之后的错误配对仍判 Viol | `RTAbortEx.misrouted_viol` |

第一条对任意数目的请求、任意的消息切分和动作顺序成立，不要求执行已经结束。

## 二、执行系统

源码 `theories/RTAbort.v`。

- **HTTP/1.1 一跳与代理的决定没有重写。** 转发、读取、回传、自产、替换仍是 `RTSys.step` 的动作。为此把 RT-II 的证明整理成不依赖 HTTP/2 一跳如何运行的形式（`RTSys.Reach`、`RTHops.Ends`），RT-II 的主定理由同一批引理得到。
- **HTTP/2 一跳在帧的层次建模**：HEADERS、DATA、RST_STREAM，每个方向先进先出。两端可以把消息切成任意几段，在任意位置停下。每一端的记录是 HF 的流状态审计，加上 HF 会话规则中 REF 程序不用的两步：自己发出重置；重置之后仍在途的帧被读到时丢弃。客户端的记录是 HF 会话的一次运行（`RTAbort.client_audit`）。
- **源站关闭连接**是一个单独的动作，可以发生在响应只写出一部分时。代理先读完已到的字节，再读到连接结束，此后不再使用这条连接。
- **代理因此新增三种选择**：重置下游流；连接结束而没有响应时自己回答（事件 `NFail`）；流已重置时丢弃已读到的响应（事件 `NDrop`）。

代理是否正确由 `RTAbortObs.CorrectAbort` 规定：

| 条件 | 含义 | 用在何处 |
| --- | --- | --- |
| `ca_choices` | RT-II 的 `CorrectProxy` | 第一层命题 |
| `ca_refuses` | 因连接关闭而给出的回答是 4xx 或 5xx | 第一层命题 |
| `ca_waits` | 只在该请求没有响应时才这样回答 | 只作为定义，本轮定理没有用到 |
| `ca_drops` | 只丢弃属于已重置的流、且为该流读到的响应 | `RTAbortObs.unsent_disposed` |

## 三、观测

源码 `theories/RTAbortObs.v`。消息实例和转发记录都沿用 RT-II 的 `RTObs.observed_as`，不删不改。新增的只有四项：

| 新增 | 来源 |
| --- | --- |
| 未结束的一侧记为 `Aborted` | 该端自己写出或读到了这条流的 RST_STREAM |
| 上游请求没有响应记为 `Aborted`；决定发送而没有写完的消息在写的一端记为 `Aborted` | 代理读到连接结束；写的一端还有未写出的字节 |
| 因连接关闭而给出的回答来源为 `Local` | `NFail` |
| 上游响应的处置为 `Abandoned` | 流已重置，且该响应没有回传或没有写完 |

`Abandoned` 有依据：`RTAbortObs.unsent_disposed` 证明，每条这样登记的上游响应都满足 HCC-X 对处置的要求，即它确由这条流的请求引起，且这条流在代理一侧已经中止。

## 四、具体执行

源码 `theories/RTAbortEx.v`。以下各次执行的代理都满足 `CorrectAbort`，裁决都已证明。

| 场景 | 裁决 | 定理 |
| --- | --- | --- |
| 交换完成后源站正常关闭 | Safe | `RTAbortEx.closed_after_safe` |
| 正常关闭后才读到第二个请求，代理回 503 | Safe | `RTAbortEx.closed_between_safe` |
| 请求只发出一半，客户端取消 | Gap（原因一） | `RTAbortEx.cancel_half_gap` |
| 代理读完请求，转发之前客户端取消 | Gap（原因二） | `RTAbortEx.cancel_unsent_gap` |
| 转发之后客户端取消，上游响应到达后被丢弃 | Safe | `RTAbortEx.cancel_sent_safe` |
| 上游响应已转换，未写出时客户端取消 | Safe | `RTAbortEx.cancel_settled_safe` |
| 客户端读到响应的一部分后取消 | Gap（原因一） | `RTAbortEx.cancel_reading_gap` |
| 响应已全部写出，客户端在读取之前取消 | Safe | `RTAbortEx.cancel_late_safe` |
| 源站读完请求，响应写出 10 个字节后关闭，代理回 502 | Safe | `RTAbortEx.closed_early_safe` |
| 源站读完请求，没有写出响应就关闭，代理重置下游流 | Safe | `RTAbortEx.closed_reset_safe` |
| 请求已全部写出，源站没有读取就关闭，代理回 502 | Gap（原因三） | `RTAbortEx.closed_untaken_gap` |
| 请求只写出一部分，源站关闭，代理回 502 | Safe | `RTAbortEx.closed_half_safe` |
| 客户端取消第一条流，代理把它的响应交给第二条流（错误代理） | Viol | `RTAbortEx.misrouted_viol` |

所以中止本身不造成 Gap。只要两端能说明每条完整消息的去向，裁决就是 Safe。

## 五、Gap 缺少的证据

三个原因都对任意执行成立，不限于上面的例子。

1. **被截断的消息没有记录的位置**（`RTAbortObs.cut_message_gap`）。HTTP/2 连接任一端、任一方向有未完成的消息时，该方向的记录标为不完整，裁决是 Gap。流重置后该端对这条流的记录不再增加（`RTAbort.cut_stays`），所以这个 Gap 是永久的。缺少的是“这条消息只写到或读到这里，此后不会继续”的记录。这是 RT-III-B 的题目。
2. **读到后放弃的请求没有处置**（`RTAbortObs.unserved_gap`）。HCC-X v0.1 要求代理读到的每个请求被转发，或由代理自己给出最终回答。流已重置时两者都可以不做，但只有响应有 `Abandoned` 这样的处置，请求没有。
3. **已写出而未被读取的请求**（`RTAbortObs.untaken_gap`）。HTTP/1.1 一跳要求这样的请求在写的一端记为 `Aborted`，或由连接自己的 408 解决。但代理不知道源站是否读取过：`RTAbortEx.gateway_cannot_say` 给出代理状态完全相同的两次执行，源站在一次中读了请求，在另一次中没有读。代理若记 `Aborted`，前一次变成冲突；若记其他状态，后一次不完整。缺少的是源站一侧“从未读取这个请求”的事实如何进入判定。

## 六、提交 SD-II 审查的事项

本轮没有修改安全定义，只给出见证。编号接 RT-II 的 O-RT-2。

- **O-RT-3：** 未完成且不再继续的消息，见原因一。先在 RT-III-B 研究观察接口，并与 IV 的生命周期材料对照，再决定是否提交。
- **O-RT-4：** 请求一侧没有放弃的处置，见原因二。
- **O-RT-5：** 连接关闭时已写出而未被读取的请求，见原因三。

## 七、限制

- **RT-III-A-L1 HTTP/2 一跳在帧的层次。** 不含字节、头部压缩、SETTINGS、流量控制和 GOAWAY。前四项只限制帧何时能发出，不改变消息内容；这一点是建模说明，没有与 RT-I 的字节层次执行建立定理联系。
- **RT-III-A-L2 完整的一般定理尚未证明。** Safe 只在八次具体执行上得到。“正确代理＋合法终止＋没有第五节三种情况时判 Safe”属于 RT-III-C。
- **RT-III-A-L3 源站先决定整条响应。** `serve` 一步读取请求并决定响应，源站在此后任意位置关闭。响应都有 Content-Length 或没有内容，不含以关闭连接作为结尾的响应。
- **RT-III-A-L4 拓扑不变。** 一个客户端、一个代理、一条上游连接。连接关闭后不再建立新连接，也不重试。没有 1xx、Expect、流式转发。
- **RT-III-A-L5 代理是模型。** 没有证明任何具体代理满足 `CorrectAbort`。它是充分条件，不是合规代理的必要条件。

## 八、给审查者的线索

审查处理中断的代理时，可以按以下几点核对。这是对审查重点的提示，不表示已知某个实现有这些问题。

- 流被重置后，它在上游的响应仍会到达。核对这条响应被丢弃，而不是交给下一条等待响应的流。
- 上游连接关闭时，代理无法从自己的状态判断请求是否已被处理。核对重发请求的条件。
- 连接关闭时已读到的不完整响应是否可能被当作完整响应回传。

所有定理不依赖公理。源码依次为 `theories/RTAbort.v`、`theories/RTAbortObs.v`、`theories/RTAbortEx.v`。
