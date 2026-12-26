# SD-II-N 报告：消息来源、提前终止与响应归属（第三轮）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮研究的问题：如果一个 HTTP 组件还没读完就结束了当前观察，什么时候已经发生了安全违反，什么时候只是执行还没有结束？源码是 `theories/SNSource.v` 与 `theories/SNConn.v`（评审整改，第 10 节），登记是 `evidence/sd-ii-n/source.json`，检查程序是 `scripts/check-sd-ii-n3.py`。全部定理在全局上下文下闭合（Print Assumptions）。第二轮见 [`sd-ii-n-v2.md`](sd-ii-n-v2.md)，它的验收结果登记在那份报告的第 11.8 节。

## 0. 结论

1. **良构记录上，`R1p` 的违反恰好是两类边界事实（SD341）。** 记录良构（`WFrec`）指：每一方从头开始一个字节接一个字节地读或写（`Contig`），没有空消息（`NonEmptyReads`），不读没有写出的字节（`Within`）。在这样的记录上：
   - `R1p` 不成立，则读的起点落在某个写的内部（`SLHist.StartInside`，PH-01），或者某个读跨过了某个写的起点（`Straddles`）（`r1p_boundary`）；
   - 两者都使 `R1p` 不成立（`boundary_r1p`；`Straddles` 一半是 `straddles_p`）；
   - `SLHist.OneOverTwo`（PH-40）是 `Straddles` 的特例（`over_straddles`）。

   `SMCore.r1p_violation` 的四类违反（多出的读、起点不在边界、读进下一个消息、非末次读提前结束）在良构记录上都归结为这两类。这里建立的是消息边界完整性的违反，还没有建立安全授权失效或其他现实后果。
2. **缺少记录良构保证时，单凭 `R1p` 违反不足以推出消息边界失步（SDII-F102 修订）。** 五个具体记录（空读 `empty_spurious`、跳读 `skip_spurious`、读未写出的字节 `unwritten_spurious`、重复读 `twice_spurious`、重复写 `dup_spurious`）各破坏 `WFrec` 的一部分，使 `R1p` 不成立而没有边界事实。这不说明不良构记录都不是 Desync：一份记录可以既不良构又有边界事实（`SNConn.illformed_boundary`）。重复是记录采集错误还是组件真的处理了两次，本轮没有区分。
3. **非空读取是本轮定理的前提，适用范围有限（SD342-A，SDII-F101 修订）。** 在联合执行 `H1Exec` 上读至少取一个字节（`SMCore.h1_nonempty`），但 HF 的拒绝可以不消费任何字节（`SNConn.refuse_unconsumed`）。没有这个条件，第 1 点的刻画不成立（`empty_spurious`）。
4. **末次部分读取（SD342-B，SDII-F99、F100 修订）。** 初稿主张“读方决定继续读时违反已经确定”，这一结论撤回。HF 的读方处在 `Reading` 时只是**允许**继续读，随时可以停下（`SNConn.halt_anywhere`）。现在分三件事：
   - **已经发生的消息边界失步：** 后续的读确实从写的内部开始（`next_partial`）。`R1p` 准确描述了这一点，撤回“`R1p` 漏判”的说法；
   - **读方位置位于写方消息内部：** `SNConn.StartAt` 只是一个位置事实，由末次部分读取推出（`partial_unsafe`）。如果立即从这个位置进行下一次非空读取，就发生边界失步（`next_partial`）。它不包含连接处于 `Reading`、下一次读取确实可能发生、剩余输入能构成下一条消息等条件；读方停止读取时同样可以停在写方消息内部。这个事实与第一件事不同（`SNConn.unsafe_not_yet`）。是否存在 HF 允许的失步延续、连接是否已违反独立的后续使用安全保证，都没有证明（SDII-F105，第 11.2 节）；
   - **存在产生失步的可能延续：** 取决于读方所在位置之后的输入能否被 HF 作成一个条目，本轮没有一般结论。

   `cl_of` 只是对 `HFServerRead.next` 这个数据类型的分类，不是对连接状态的忠实观察（SDII-F100，第 10.2 节）。`R1d` 保留为实验候选，不替换 `R1p`。`SMCore.early_close` 的提前响应在关闭之前截断时，“观察到关闭”的标志会拒绝它（`cut_close`）；`R1p` 对每个截断都成立（`r1p_prefix`）。
5. **处理事件与字节消费需要分开表示（SDII-F101）。** HF 作出日志条目（取得或拒绝）与消费字节是不同的步骤：拒绝可以不消费字节就停止（`SNConn.refuse_unconsumed`），也可以先记条目、等后续字节到达再排出（`SNConn.drain_prefix`），在读取关系 `Reads1` 中，同一段字节可以一步拒绝并越过，也可以两步完成，日志与剩余输入相同（`SNConn.refuse_two_ways`）；第二种路径不是连接的执行步骤（`SNConn.two_ways_conn`）。从 `sfresh` 出发的完整连接运行上，两种行为都可达：拒绝不消费字节就停止（`SNConn.srun_refuse_unconsumed`），拒绝、等待更多字节、再排出（`SNConn.srun_refuse_wait_drain`）（SDII-F104，第 11.1 节）。在不消费字节的拒绝上，“每个条目一个非空区间”“区间是消费的字节”与非空读取不能同时成立（`SNConn.no_span_for`）。响应按日志条目归属，回答不消费输入（`SNConn.answer_by_entry`）。所以响应来源依赖处理事件，消息边界依赖消费区间。`drain_counted`、`refuse_counted` 只是人工构造的记录对照，没有解决这个表示问题。这是修改 DCore 底层事件表示的理由，用户已批准在 SD-II-O 中修改。
6. **`R7p` 由服务器顺序与客户端最终性推出（SD343）。** 在 `WF x` 下，请求和响应两侧的 `R1p`、服务器按读的顺序回答（`H1Joint.ServerOrder`，RFC 9112 §9.3）以及客户端与服务器对最终响应的判断一致（`H1Joint.ClientFinal`），推出 `R7p`（`r7p_of_parts`）。所以在同样的前提下，`R7p` 的违反蕴含这两者之一不成立（`r7p_parts`）。反方向不成立：客户端对最后一个已交付响应的最终性判断不同，可以没有任何错误交付（`SNConn.final_differs_ok`）。`WF` 与 `WFrec` 不是同一性质。
   - 孤立响应：服务器违反了顺序（`orphan_order`），或者记录漏掉了一次读；
   - 未归属响应：截断客户端读到的响应记录保持 `R7p`（`r7p_prefix`）。这只说明客户端响应观察的截断，不能推广到任意连接中断、关闭或丢弃；
   - 错误交付：客户端把临时响应当作最终响应时，第一个请求的最终响应交给了第二个请求（`interim_misread`）。按临时响应读，则没有问题（`interim_ok`）。
7. **历史对应保持。** PH-01、PH-09、PH-23、PH-40 由 `r1d_hist` 保持，PH-42 由 `SMCore.inversion_r7p` 保持。四项限定严格对应和一项条件性对应都没有退化。

## 1. 对照的执行定义（SD351）

| 本轮使用的 | 来源 | 用途 |
| --- | --- | --- |
| `HFServerRead.ServerThen`、`next` | HF-III-A | 读一条消息时的判断（第 10.2 节说明它与连接状态的关系） |
| `HFSeq.Sequence`、`Reads1`、`smode` | HF-III-C | 日志条目与字节消费：`Reading`、`Passing`、`Halted` |
| `HFServerConn`：`W_shut`、`server_shut`、`server_replies` | HF-III-C | 服务器可以在任意两个字节之间关闭；停止后不再读；按日志顺序回答 |
| `H1Joint.jexec`、`ServerOrder`、`ClientFinal` | SD-II 联合执行 | 事件记录与响应归属 |
| `SMCore.R1p`、`R1t`、`R7p`、`early_close`、`h1_nonempty` | SD-II-M | 本轮审查的条款 |
| `SLHist.StartInside`、`TwoInOne`、`OneOverTwo`、`Inversion` | SD-II-L | 历史事实 |

HF 执行到事件记录的映射本轮没有证明，登记为待证明义务（第 6 节）。本轮所有结论都建立在事件记录上。

## 2. `R1p` 的来源保证（SD341）

| 违反 | 含义 | 良构记录上 |
| --- | --- | --- |
| 读比写多 | 消息来源不存在 | `StartInside` 或 `Straddles` |
| 起点不在写的起点 | 区间不一致 | `StartInside` 或 `Straddles` |
| 读进入下一个消息 | 来源不唯一 | `Straddles` |
| 非末次读提前结束 | 区间不一致 | `StartInside`（下一次读从写的内部开始） |
| 同一段字节读两次、写两次 | 重复提交 | 良构记录上不出现（`twice_spurious`、`dup_spurious`）；是采集错误还是真实的重复处理，本轮未区分 |

`r1p_boundary` 的证明找出第一个不对齐的读。它前面的读都与写相同；顺序读写使它的起点就是对应写的起点；于是它要么读过了写的终点（跨过下一个写的起点：`Straddles`），要么提前结束且不是末次读（下一次读从写的内部开始：`StartInside`）。

**哪些违反有 Desync 意义（SD341-C）：** 良构记录上的每个 `R1p` 违反都是一个边界事实：读方与写方对消息边界的划分不同。`StartInside` 有历史单元 PH-01；`Straddles` 中 `OneOverTwo` 的部分有历史单元 PH-40，其余部分（读跨过一个写的起点但没有包含整个写）是结构上的边界事实，本轮没有历史单元。记录不良构时，单凭 `R1p` 违反不足以推出边界失步，但也不能断定没有失步（第 10.4 节）。

## 3. 末次部分读取（SD342）

| 情况 | `R1p` | `R1t`（观察到关闭） | `R1d`（读方决定） |
| --- | --- | --- | --- |
| 提前响应后关闭，关闭已观察到 | 成立 | 成立 | 成立 |
| 同上，关闭尚未观察到（截断） | 成立 | **不成立**（误判） | 成立（`cut_close`） |
| 读方处在 `Reading`，下一次读尚未发生 | 成立（准确：失步尚未发生） | 不成立 | 不成立（已归档的实验候选：读方位于写方消息内部） |
| 读方继续读，下一次读从写的内部开始 | 不成立 | 不成立 | 不成立 |

`cl_of`：`Stop` 与 `Switched` 不再读 HTTP/1.1 消息，取 `true`；`Next`、`Drain` 继续读；`Adrift` 可能继续读而没有任何字节被确定为消息起点，按继续读处理，取 `false`。

**回答本轮的问题（修订）：** 组件在读完之前结束观察时，只有当后续的读确实从写方消息内部开始，消息边界失步才已经发生，`R1p` 准确地描述这一点。读方站在写方消息内部、仍处在 `Reading`，是一种无法再安全继续读的连接状态，但不是已经发生的失步（`SNConn.unsafe_not_yet`）。`R1t` 用与协议无关的关闭标志判断，会误判截断的提前响应。这三者的区分见第 10.3 节。

## 4. 响应归属（SD343）

| 违反 | 问题 | 回答 | 定理 |
| --- | --- | --- | --- |
| 孤立响应 | 是否必然意味着不存在合法请求来源？ | 在 `ServerOrder` 下不会出现；出现时是服务器违反顺序，或记录漏掉了一次读 | `orphan_order`、`refuse_counted` |
| 未归属响应 | 是否可能只是正常丢弃、关闭或未完成交付？ | 客户端响应记录的截断不会产生；其他中断本轮未证明 | `r7p_prefix` |
| 错误交付 | 能否独立证明交给了错误的请求？ | `WF` 与两侧 `R1p` 下，`R7p` 的违反蕴含 `ServerOrder` 或 `ClientFinal` 不成立；反之不然 | `r7p_parts`、`interim_misread`、`SNConn.final_differs_ok` |

正常对照：临时响应 100 后接最终响应（`interim_ok`）；拒绝并回答 400（`refuse_counted`）；提前响应（`SMCore.early_legit`）。

## 5. 候选与历史回归

| 条款 | 本轮 |
| --- | --- |
| `R1p` | 继续作为消息边界核心候选：良构记录上刻画为两类边界事实，准确描述已经发生的边界事实 |
| `R1t` | 关闭标志没有协议对应，截断的提前响应被误判 |
| `R1d` | 实验候选，不替换 `R1p`：它刻画的可能是连接后续使用的安全，而不是已发生的失步 |
| `WFrec` | 本轮定理的限定前提，等待 HF 对应，不作为整个 DCore 的域 |
| `R7p` | 继续作为核心候选：在 `WF` 下由两侧 `R1p`、`ServerOrder` 与 `ClientFinal` 推出 |
| `ServerOrder`、`ClientFinal` | 独立的协议证明义务 |
| `DCore02`、`DCore02t` | 不改，保留回归 |

| 单元 | 依据 | 等级 |
| --- | --- | --- |
| PH-01、PH-09、PH-23（请求）、PH-40（响应） | `r1d_hist` | 限定严格历史对应 |
| PH-42 | `SMCore.inversion_r7p` | 条件性严格历史对应 |

基线：研究范围 47，定义层覆盖 21/47，Kettle 子集 16/24，限定严格历史对应 4，条件性 1。本轮没有新增，也没有退化。

## 6. 待证明义务

| 编号 | 任务 | 内容 |
| --- | --- | --- |
| O-N3-1 | SD352 | HF 执行到事件记录的映射：消费区间是读方消费的字节，包括排出的字节；第 10.1 节说明消费与条目要分开 |
| O-N3-2 | SD352 | 被拒绝的消息是一个处理事件（日志条目），未必有消费区间（第 10.1 节） |
| O-N3-3 | SD354 | 末次读之后读方的连接状态取自 HF 的 `HFSeq.smode`（第 10.2 节），不取自 `ServerThen` 的类型分类；客户端一侧（`HFClientRead`）同理 |
| O-N3-4 | SD357 | HF 服务器按日志顺序回答推出 `ServerOrder`；客户端对最终响应的判断推出 `ClientFinal` |
| O-SDIIO-1 | SD-II-O | 第二轮 `regen_unchecked`：后续线路承担重新生成字段的安全保证 |
| O-N3-5 | SD352-D、SD357-B | HF 的 `Idled` 条目不处理请求，但产生 408 响应：响应来源可以是连接级事件；`R7p` 不能要求每个响应都对应一个已读取的请求（第 11.3 节） |
| O-N3-6 | SD-II-O | 拒绝、等待更多字节、排出的完整连接见证已有（`srun_refuse_wait_drain`）；拒绝之后排出并继续读取下一条请求的连接运行尚未给出 |

HS-O44 涉及的协议语义修正继续由 HF 负责，本轮没有写协议义务。

## 7. 五个问题

1. **改善了哪项安全定义？** `R1p` 在良构记录上刻画为两类边界事实。`R1t` 的关闭标志被证明没有协议对应（`cut_close`）；`R1d` 是实验候选。
2. **哪种违反获得了新的独立安全意义？** 良构记录上 `R1p` 的每个违反都是读写双方对消息边界的不同划分（`r1p_boundary`），这是消息边界完整性的违反，还不是安全授权失效。`WF` 与两侧 `R1p` 下，`R7p` 的违反蕴含服务器顺序或客户端最终性的失败（`r7p_parts`）。
3. **哪些正常行为误判得到解决或被发现？** 截断的提前响应被 `R1t` 误判（`cut_close`）。HF 的拒绝可以不消费字节，“每条目一个非空消费区间”的记录表示不了它（`SNConn.no_span_for`）。临时响应与客户端响应记录的截断不被误判（`interim_ok`、`r7p_prefix`）。客户端最终性判断不同而没有错误交付（`SNConn.final_differs_ok`）。
4. **新增了哪些严格历史对应？** 没有。五项既有对应保持。
5. **HS 获得了哪些可以直接使用的成果？** `r7p_of_parts`：两侧 `R1p`、`ServerOrder`、`ClientFinal` 推出 `R7p`。`r1p_boundary`：良构记录上 `R1p` 等于没有两类边界事实，证明 `R1p` 只需排除这两类事实。

## 8. 局限

- 事件记录与 HF 执行的对应没有证明（第 6 节）。
- `Straddles` 中 `OneOverTwo` 之外的部分没有历史单元。
- 客户端一侧末次读的决定（`R1t` 的 `cc`）只说明了对称处理，没有单独的定理。
- SD353 没有复用 HS 的响应组区间；SD355 没有在 HF 执行中重建 `early_legit`。
- DCore v0.3 不冻结。

## 9. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD341-A `R1p` 四类违反的来源保证 | 完成：`r1p_boundary`、`boundary_r1p` |
| SD341-B 来源不存在、不唯一、区间不一致、重复提交 | 完成：第 2 节 |
| SD341-C 是否都有 Desync 意义 | 完成：良构记录上都是边界事实；不良构记录上不一定，可以同时有边界事实（第 10.4 节） |
| SD342-A 非空读取 | 完成：记录良构要求（`empty_spurious`） |
| SD342-B 末次部分读取必须关闭 | 完成：`R1t` 误判截断，`R1d` 不误判（`cut_close`） |
| SD342-C 结合 HF 比较 `R1p` 与 `R1t` | 部分完成：HF 的三种模式与条目的关系已证明（第 10.2 节）；HF 执行到记录的映射未证明 |
| SD343 响应归属 | 完成：第 4 节 |
| SD351 对照 HF、HS 的执行定义 | 完成：第 1 节 |
| SD352 请求来源区间与 HF 执行 | 部分完成：拒绝、排出与消费的 HF 对照（第 10.1 节）；映射本身未证明 |
| SD353 HS 响应组区间 | 未开始 |
| SD354 正常关闭、放弃和执行前缀 | 部分完成：记录层面的截断（`cut_open`、`cut_close`、`r1p_prefix`、`drain_counted`、`r7p_prefix`）；HF 执行到记录的关闭与放弃对应未完成 |
| SD355 重建 `early_legit` | 未开始 |
| SD357 HF 响应归属与 `R7p` | 部分完成：`r7p_of_parts`；义务 O-N3-4 |

## 10. 评审整改（SDII-F99 至 F103）

源码 `theories/SNConn.v`。读方是 HF 自己的 `HFSeq.Sequence` 与 `HFSeq.Reads1`，即服务器连接的读取部分（`HFServerConn` 的不变式 `si_reads`）。

### 10.1 F101：拒绝与消费区间

| HF 事件 | 消费字节 | 新增日志条目 | 本轮对照 |
| --- | --- | --- | --- |
| 正常读取（`R1_take`） | 是 | 是 | — |
| 拒绝并停止（`Q_stop`） | 否 | 是 | `refuse_unconsumed`（`bad_host`） |
| 拒绝并等待排出（`Q_passing`） | 否 | 是 | `drain_prefix`（`half_post`，正文只到达了两个字节） |
| 后续排出（`R1_passed`） | 是 | 否 | `drain_prefix` |
| 拒绝并立即越过（`R1_refuse` 且 `PassedBy`） | 是 | 是 | `refuse_two_ways` |

- `refuse_unconsumed`：在 `bad_host` 上，HF 拒绝并停止，日志有一个条目，消费了 0 个字节。这在 HF 的声明域内可达。
- `no_span_for`：于是不存在这样的记录：每个条目一个区间、区间从 0 开始连续、非空，并且只覆盖已消费的字节。不能靠给拒绝人为分配一个非空区间来解决。
- `drain_prefix`：`half_post` 被拒绝后处在 `Passing`，条目已作出，没有消费字节，结束位置未知；后续字节到达后排出（消费至少一个字节），不新增条目，回到 `Reading`。
- `refuse_two_ways`：`bad_host` 后接任意字节时，一步拒绝并越过，与先拒绝（`Passing`）再排出，得到相同的日志与剩余输入。两种事件结构消费相同，处理事件的时刻不同。
- `answer_by_entry`：服务器的一次回答针对日志中的第 `s_done` 个条目，不消费输入。

结论：响应来源依赖处理事件（日志条目），消息边界依赖消费区间，二者之间没有一一对应。事件记录应把“处理记录”（条目及其起点）与“消费区间”分开表示。`NonEmptyReads` 可以留给消费区间，不能要求每个处理事件都有非空区间。这是 DCore v0.3 修改底层事件表示的理由，具体表示留到下一轮。

### 10.2 F100：读方状态

| HF 状态 | 连接中的模式 | 是否产生条目 | 依据 |
| --- | --- | --- | --- |
| `Next r`（读完一条请求） | `Reading`：下一条消息从读方所在位置开始 | 下一步可以 | `entry_from_reading` |
| 读完头部、内容未读（HF-R4，#690 之后） | `Bodying q`：读完内容时作出条目（`R1_rest`） | 下一步可以 | `entry_from_reading`（结论为 `Reading` 或 `Bodying q`） |
| `Next x`（`ST_wait`，等待输入） | 不是 `Reads1` 的一步，状态不变 | 否 | `HFServerRead.ST_wait` |
| `Drain` | `Passing`：被拒绝的消息还没有全部到达 | 否 | `passing_no_entry`、`drain_prefix` |
| `Stop` | `Halted` | 否 | `HFSeq.halted_stays` |
| `Switched` | `Halted`（`W_switch`） | 否 | `HFServerConn.W_switch` |
| `Adrift` | `Halted`（`E_adrift`） | 否 | `HFServerConn.E_adrift` |

所以等待输入与完成一次消息提交要区分：只有 `Reads1` 中带条目的一步才是提交。`cl_of` 只按数据类型分类，把 `Next`（包括等待）、`Drain`、`Adrift` 都当作继续读，不是忠实的连接观察。应当用 `HFSeq.smode` 代替它，这一替换留到下一轮的事件表示中完成。

### 10.3 F99：继续读的三种含义

| 含义 | HF 中的对应 | 结论 |
| --- | --- | --- |
| 允许继续 | 模式为 `Reading` | 随时可以停下（`halt_anywhere`） |
| 决定继续 | HF 没有不同于“允许”的承诺状态 | — |
| 实际继续 | 下一步 `Reads1` 作出条目，条目从读方所在位置开始 | 若末次读提前结束，下一次非空读从写的内部开始（`next_partial`） |

- **已经发生的消息边界失步：** 只有实际继续读时才发生。`R1p` 准确描述它，撤回“`R1p` 漏判”。
- **读方位置位于写方消息内部：** 读方站在写方某条消息的内部（`StartAt`），由末次部分读取推出（`partial_unsafe`）。这只是位置事实，限定见第 11.2 节。`unsafe_not_yet`：`R1p` 成立、没有边界事实，而读方站在写方消息内部。`R1d` 若要成立为一项性质，应定位为连接后续使用安全；它已归档为实验候选（第 11.4 节）。
- **存在产生失步的可能延续：** 取决于读方位置之后的输入能否被 HF 作成条目，本轮没有一般结论。

“决定继续但随后关闭”的 HF 对照即 `halt_anywhere`：在 `Reading` 中直接进入 `Halted`，不作条目。

**来自 IV 的独立模型证据（IV306，随 PR #682 合入）。** HAProxy 读取下一个请求有明确的必要条件（`HapMode.goes_on`、`HapMany.conn_allowed`）；任何一项不满足就不再读（`HapMode.stops`）；而条件全部满足、响应也没有 `close` 时，它仍可能停止（`HapMode.stops_unsaid`），HTTP/1.0 的响应随后关闭也不写 `close`（`HapMode.old_unsaid`）。这说明读方是否继续读，与对端能观察到的信号是两回事，与 `halt_anywhere` 的方向一致。限制：`conn_allowed` 的结论依赖 `History`，而 `Conn` 不要求存在这样的 `History`（IV-F90）；函数模型由阅读源码得到（IV-O300-2）；`stops` 只说明给定条件下模型中没有 `Next`，`stops_unsaid` 是模式函数层的见证（IV-F91）。

### 10.4 F102：不良构记录

撤回“不良构记录都不属于 Desync”。`illformed_boundary`：一份记录有空读（不良构），同时有读起点落在写内部（边界事实），`R1p` 不成立。`SMCore.h1_nonempty` 只在联合执行 `H1Exec` 上成立。`WFrec` 是本轮定理的前提，不是整个 DCore 的域。记录采集错误、协议执行异常与真实的重复处理本轮没有区分。

### 10.5 F103：响应归属的方向

- `r7p_of_parts`、`r7p_parts` 的前提都包括 `WF x`。
- 反方向不成立：`final_differs_ok` 中，一个请求，服务器发出 100 与 200，客户端只读到 100 并把它当作最终响应。`ClientFinal` 不成立，`R7p` 成立，没有错误交付。
- `r7p_prefix` 只截断客户端读到的响应与最终性，其余记录不变。登记中“未归属响应只来自多出的最终响应”的说法撤回。

### 10.6 本轮没有完成的

- SD353（复用 HS 的响应组区间）、SD355（在 HF 中重建提前响应）、O-N3-4（HF 到 `ServerOrder` 的对应）、O-SDIIO-1：没有开始。
- 分开表示处理记录与消费区间的事件表示：只给出了理由，没有给出定义。

## 11. 第三轮复核整改（SDII-F104 至 F106）

用户复核接受 F99 至 F103 的整改（F99、F101 主要通过，F100、F103 通过，F102 证明通过），批准在下一阶段修改 DCore 的底层事件表示：消息写入记录、字节消费区间、消息处理记录、响应产生与交付记录分开保留，在它们之间建立有依据的对应；一个处理事件可以暂时没有消费区间，后续消费可以不增加处理条目。

### 11.1 F104：读取关系与完整连接

`refuse_unconsumed`、`drain_prefix`、`refuse_two_ways` 只用了 `HFSeq.Sequence` 与 `HFSeq.Reads1`。连接步骤 `HFServerConn.SStep` 在 `Reads1` 之外还有条件：

| 条件 | `Reads1` | `SStep`（`W_take`、`W_pass`） |
| --- | --- | --- |
| 写端仍打开 | 不要求 | `s_write = WOpen` |
| 拒绝后进入 `Passing` | 只要求拒绝成立（`RefusedAt`） | `E_waits` 还要求 `ServerThen ... Drain`，而 `ST_drain` 要求当前输入还不能越过 |
| 拒绝后 `Halted` 但不关闭 | 允许 | `E_adrift` 还要求 `ServerThen ... Adrift` |
| 拒绝的许可 | `RefusedAt`（某个前缀） | `MayRefuse`：在当前全部输入上 `ServerSays` 允许，响应按 `AnswersFor` 分帧，408 要求 `k_late`，请求已经开始 |
| 输入到达、结束 | 没有 | `W_arrive`、`W_end` |

所以：

- `refuse_two_ways` 的结论只限于 `Reads1`。第二种路径（先进入 `Passing`）不是连接的执行步骤：`two_ways_conn` 证明，`bad_host` 后接任意字节时，任何 `k_lv = Should` 的服务器连接都不能以 `Passing` 结束这次拒绝。
- `srun_refuse_unconsumed`：配置 `c0`（源服务器，无限制，`Should`，从不超时），从 `sfresh` 出发，`bad_host` 到达，服务器作出 `Refused 400` 条目，消费零字节，进入 `Halted`。
- `srun_refuse_wait_drain`：从 `sfresh` 出发，`half_post` 到达，服务器作出 `Refused 400` 条目并进入 `Passing`，此时消费零字节；随后剩余的请求体字节到达，日志不变；最后一步排出，回到 `Reading`，消费字节数为正，不增加条目。
- 拒绝之后排出并继续读取下一条请求的运行没有给出，登记为 O-N3-6。

### 11.2 F105：`StartAt` 的结论范围

| 层次 | 当前状态 |
| --- | --- |
| 读方位置位于写方消息内部 | 已证明（`partial_unsafe`、`unsafe_not_yet`） |
| 如果立即从该位置进行下一次非空消息读取，则边界失步 | 已证明（`next_partial`） |
| 存在 HF 允许的失步延续 | 未证明 |
| 当前连接已经违反独立的后续使用安全保证 | 未证明 |

`StartAt` 不包含：连接处于 `Reading`；下一次读取确实可能发生；剩余输入能构成下一条消息；当前消息已经结束处理。停止读取时，读方同样可以停在写方消息内部。报告中“已经形成不安全的后续读取状态”改为“读方位置位于写方消息内部”。本项不继续研究一般的延续理论。

### 11.3 F106：旧结论清理与 `Idled`

PR 正文与报告中已撤回的三条结论都已删去或改写：

- “`R1p` 漏判已确定但未显现的违反”：撤回（第 10.3 节）；
- “不良构记录的违反不是 Desync”：撤回（第 10.4 节，第 9 节 SD341-C）；
- “排出与拒绝必须计为读”：撤回，处理记录与消费区间分开表示（第 10.1 节）。

第 6 节 O-N3-3 改为取自 `HFSeq.smode`，与登记一致；第 9 节 SD354 改为部分完成。

新的协议依赖：HF 合入 main 后，`HFSeq.entry` 有三种条目。

| 条目 | 有请求处理对象 | 可能产生响应 |
| --- | --- | --- |
| `Took` | 是 | 是 |
| `Refused` | 是 | 是 |
| `Idled` | 否（`HFSeq.asked` 为 false） | 是，408（`HFServerConn.log_idled`） |

`Idled` 说明合法的 HTTP 响应可以来自连接级事件。下一版 `R7p` 如果继续要求每个响应都对应一个已读取的请求，就会在这样的正常行为上误判。登记为义务 O-N3-5，下一轮（SD352-D、SD357-B）完成实质研究。

同一轮登记的外部问题：

- **HS 的 408 交叉见证。** HS #687 的 `request_attrib_fails` 与 `idle_no_smuggling` 给出一条可达运行：`Steady`、`Framings`、`StrictAttrib`、`ExceptionAttrib` 成立，`RequestAttrib` 不成立，请求方向没有 SD 1.0 走私。它说明请求边界安全与响应的请求级归属可以分离。是否构成 SD-II 意义下的安全违反，由 SD-II-O 在 SD357-B 中独立判断，本轮不作结论。
- **协议归属完整性。** HF #686 的两条协议切换见证提出了第三个维度：双方是否把同一段字节交给同一个协议。登记为待评价的语义问题，不加入 DCore，不把这两条见证归类为请求走私。

### 11.4 `R7p` 与 `R1d` 的裁决

- `R7p` 继续保留。`final_differs_ok` 说明最终性判断一致与响应实际归属正确是两件事，`R7p` 有独立研究价值，不因可由其他协议条件推出而删除。
- `R1d` 停止作为主候选推进，归档为实验候选：`R1p` 描述已经发生的边界失步，`R1t` 混入了关闭观察与记录良构条件，`R1d` 的 `cl_of` 没有忠实的协议对应。只有在具体 HTTP 行为证明需要独立的连接继续使用安全性质时，才恢复这一方向。

### 11.5 阶段闭合

F104 至 F106 完成后，SD-II-N 阶段性闭合。SD348 的独立安全授权问题、具体内容转换语义等仍是开放项。DCore v0.3 不冻结。下一阶段 SD-II-O 第一轮转向 HF 正式执行上的事件表示与安全定义。
