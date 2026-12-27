# SD-II-T-I：跨版本 HCC 的首轮实际裁决

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 SD-II 研究方向调整（批准 SD-II-T，Cross-Version HCC）进行，叠加在 S-FINAL（`claude/sd-ii-sfinal`）之上。HCC v1 继续冻结，本轮不修改它。HS、IV 的目标不变。评审消息提到的 T01–T20 逐项清单、六个评审问题与 G1–G10 原文尚未取得；在取得之前，本轮只按评审第二节的 HF 入口与第三节的对照实例推进，不自拟这些编号的内容。下面暂用前几轮的五个问题。

## 五个问题

1. **本轮使统一的安全定义向前推进了什么？** 进行中。第一个结果是：只比较每条消息在自己的关联键（H2、H3 的流身份，H1 的位置）下的来源与归属，不比较键之间的次序，就能同时接受跨流逆序完成、拒绝同一批响应的错误归属（`XStream.h2_reverse_safe`、`XStream.h2_swapped_viol`）。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** 进行中。HTTP/1.1 的“全局顺序”在这个表示里不是额外的假设，而是 H1 的关联键本身（`XStream.h1_reverse_viol`）。
3. **本轮新增或保留了哪些严格历史解释？** 本轮不做历史回归；基线保持 HCC v1 的 14/47、9/24、12/20、非请求边界 6。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** T01–T20 清单原文；HF 入口与本轮观察的连接。
5. **下一轮是否可以进入下一个阶段？** 待本轮完成后由用户决定。

## 一、首个对照：多路复用连接上的响应归属（`theories/XStream.v`）

一跳两方。每条消息带关联键 `k`：HTTP/2、HTTP/3 上是流身份，HTTP/1.1 上是该消息在连接中的位置。观察 `XStream.xobs` 记录五样东西：

- `wq`、`rq`：客户端写出、服务器读到的请求，各带键与本方的视图。
- `wr`：服务器写出的响应，带它所回答的请求的键（H2、H3 上就是写出它的流）。
- `rr`：客户端自己的归属，即它把哪个响应当作键 `k` 的请求的回答。
- `cx`：没有响应就被取消的流。

`rr` 是客户端的记录，不是 HF 的 `HFH3Audit.paired` 或 `HFH2AuditSession.associated`。后两者在两端假设了同一个键，本观察则检查键（见第二节的风险）。

- 一致（`XStream.XCons`）：读到的每个请求都是同一键下写出的请求且视图一致；客户端归属给键 `k` 的每个响应都是服务器为 `k` 写出的响应且视图一致。不比较键之间的次序（`XStream.cons_perm`：写出与归属的任意重排都不改变一致性）。
- 完整（`XStream.XComplete`）：写出的请求都被读到，每个请求要么有归属的响应、要么被取消，视图都已记录。
- 错误归属（`XStream.Misattributed`）推出违反（`XStream.misattributed_viol`），因为每个键只有一个写出的响应（`XStream.key_unique`）。

评审第三节的对照实例：

| 实例 | 预期 | 结果 | 定理 |
| --- | --- | --- | --- |
| H1 正常流水线请求 | Safe | Safe | `XStream.h1_pipeline_safe` |
| H2 两条流按请求顺序完成 | Safe | Safe | `XStream.h2_inorder_safe` |
| H2 两条流逆序完成 | Safe | Safe | `XStream.h2_reverse_safe` |
| H3 两条请求流独立完成 | Safe | Safe | `XStream.h3_two_safe` |
| H2、H3 不同流上的响应被错误归属 | Viol | Viol | `XStream.h2_swapped_viol`、`XStream.h3_swapped_viol` |
| 合法的流取消 | Safe 或观察缺口 | Safe（取消记录在观察中）；未记录取消则为 Gap | `XStream.h2_cancel_safe`、`XStream.h2_missing_gap` |
| 缺失关键归属证据 | Gap | Gap | `XStream.h2_unrecorded_gap` |
| 合法的提前响应 | Safe 或观察缺口 | Gap，观察缺口是“部分读取的请求”：服务器没有读完请求就回答并取消，本观察只能记成未记录的请求视图 | `XStream.h2_early_gap` |
| 已知目标身份与未知目标身份并存 | 按独立事实判断 | 未做；HCC v1 上的结论见 S-FINAL（S3-5） | — |

最关键的一对是 `XStream.h2_reverse_safe` 与 `XStream.h2_swapped_viol`：两者写出同样的响应、次序也相同（`XStream.same_writes`），只在客户端的归属上不同。所以接受逆序完成没有丢掉归属完整性，拒绝错误归属也没有依赖全局顺序。

HTTP/1.1 的情形说明顺序在哪里：H1 的键就是位置，服务器把两个响应按相反次序写出，客户端按次序读，就是把每个响应归给了另一个请求（`XStream.h1_reverse_viol`）。H1 的“全局顺序假设”在这里正是它的关联方式，而不是共同安全要求的一部分。

## 二、HF 入口核查（进行中）

| 研究对象 | HF 入口 | 已核查的内容 |
| --- | --- | --- |
| H2 连接执行 | `HFH2AuditSession.run` | 客户端一侧、解压后的观察，两个方向共用一本流状态簿 |
| H2 完整交换 | `HFH2AuditSession.complete`、`session_exchange` | `associated`：请求与响应都按同一流身份 `i` 投影（`project i`） |
| H3 请求响应对应 | `HFH3Audit.paired` | `same_carrier`：`rid = id`，即响应流就是请求流 |
| H3 多事务执行 | `HFH3Audit.completed_set` | 每行都是 `paired`；`one_response` 给出每个请求一个响应 |

评审指出的两个风险在这里都成立：

- HF 的 H2 `complete` 与 H3 `paired` 都在定义里把响应放在请求的同一个流上。HF 保证的是“合规端点的投影按流身份对应”，不是“某个组件实际把哪个响应交给了哪个请求”。所以 HCC-X 必须把归属作为本方的记录（`rr`）独立检查，不能把 HF 的对应当作归属安全的依据。
- 由 HF 的执行导出 `xobs` 时，合规端点会得到一致的观察。违反只能来自不按流身份归属的组件，例如做协议转换的代理在两侧连接之间映射流。这正是 T-I 需要具体实例的地方。

## 限制

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| T1-1 | T01–T20 清单、六个评审问题与 G1–G10 原文尚未取得 | OPEN |
| T1-2 | `XStream` 的视图是抽象的；尚未从 HF 的 H2、H3 执行导出观察 | OPEN |
| T1-3 | “已知、未知目标并存”的对照未做；提前响应只到 Gap，部分读取的请求不在观察中 | OPEN |
| T1-4 | 只有一跳；转发事务一致（相邻通信之间的转发与回传）未表示 | OPEN |
