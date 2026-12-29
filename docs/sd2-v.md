# SD-2.0-V：独立执行语义补全与 HTTP/1.1 实例审查

**状态：阶段验收通过；三项整改 SD2-F06 至 F08 已完成，见 [SD 2.0 的 HTTP/1.1 实例](sd2-h1.md)。SD 2.0 继续保持候选状态，不冻结：** 本文的结果是它的 HTTP/1.1 实例，统一核心还要经过 HTTP/2、HTTP/3 与跨版本组合的检验。

 主候选为评审批准的 `CoreD`，其中“完整写出后放弃”按 SD2-R07 修订，写作 `TRMend.CoreN`。`TRDown.Core2`、`TRStory.DownConsistent`、HF、HF-X、IV、`QARead` 与 `QAPair` 的定义都没有修改。

## 结论

| 问题 | 结果 | 依据 |
| --- | --- | --- |
| 写完再放弃，与正常关闭还有差别吗 | **没有。** 此刻和以后的判定都相同 | `TRMend.drop_verdict`、`TRMend.drop_core` |
| 修订后仍能识别原来的反例、仍不可撤销吗 | **都是** | `TRMendEx.still_caught`、`TRMend.mend_stays` |
| 不逐条写出时，何时有足够证据 | 每个请求自己的消息逐条写出就够；否则证据不足，不当作安全 | `TREach.covered_told`、`TREach.serial_covered`、`TRMendEx.not_covered` |
| 跳过响应、多余内容、零字节拒绝能表达吗 | **能。** 事件账目覆盖 `QARead.Run` 的全部执行，不再虚记消费 | `TRBook.v` |
| 上行四项都是独立的执行事实了吗 | **是。** 边界、归属、协议切换化为事件条件；响应结束对任意请求读取规则恒成立 | `TRBook.book_boundary`、`TRBook.book_hop`、`TREnds.level_exact`、`TREnds.run_grounded` |
| 完整代理执行接入了吗 | **接入了。** 任意代理程序、任意多条上行连接、任意交错与前缀 | `TRPairs.whole_safe`、`TRPairs.whole_right` |
| 真正转发上行内容时，两侧的错误仍然独立吗 | **在 `TRCut` 系统上是。** 下行全对时，上行多读一个八位组，客户端仍会得到依据别的请求生成的内容 | `TRForward.forwarded`、`TRForward.cut_through` |
| HTTP/1.1 实例完成了吗 | **接近完成**，还有三项整改 | 第九、十节 |

见证都是构造的抽象执行，不是对真实软件的结论。

## 一、主候选与适用域（SD2-41）

$$\mathrm{CoreD}(E)=\mathrm{Core2}(\mathrm{thin}\,E)\wedge\mathrm{Consistent}(E)$$

`Core2` 保留为代理与上行一侧的部分。`Consistent` 是修订后的 `DownConsistent`。

适用域：

- 一个代理，一条到客户端的 HTTP/1.1 连接，任意多条上行 HTTP/1.1 连接。
- 上行连接的请求读取规则可以替换，其余规则是 HF-X 的规则。
- 响应的结尾由它自己的八位组说明。以关闭连接结束的响应不在域内；离开 HTTP 之后的内容不归入任何消息。
- 不含缓存、重试的语义和多条下行连接。

`CoreD` 是“客户端归档正确”的充分条件，不是必要条件（`TRStoryEx.two_wrongs`）。

## 二、完整写出后放弃（SD2-42）

修订只有一处：放弃时，若打开的消息已经写完整，就按正常关闭理解（`TRMend.mend`）。是否完整由响应自己的读法判断，不取自客户端的说法（`TRMend.complete`）。

评审给出的六种情形：

| 情形 | 判定 | 依据 |
| --- | --- | --- |
| 完整写出、正确归档，随后放弃 | 不是 Desync | `TRMendEx.dropped_fine` |
| 完整写出、尚未归档，随后放弃 | 看后续归档；归对则不是 | `TRMendEx.dropped_fine` |
| 部分写出，客户端没有宣告完整 | 不是 Desync | `TRMendEx.part_fine` |
| 部分写出，客户端宣告完整 | Desync | `TRMendEx.part_claimed` |
| 放弃 A 后回答 B，B 的内容归入 A | Desync | `TRMendEx.into_next` |
| 已错位，随后放弃 | 仍是 Desync | `TRMendEx.too_late` |

三类回归：

1. 完整归档后，`Close` 与 `Abort` 的判定相同。核心部分见 `TRMend.drop_core`，它要求打开的是最终响应；下行部分见 `TRMend.drop_verdict`。
2. 放弃之后，后续响应正常归档（`TRMendEx.next_fine`）。
3. 原有反例仍被拒绝（`TRMendEx.still_caught`），后续事件不能挽回（`TRMendEx.caught_for_good`、`TRMend.mend_stays`）。

SD-2.0-IV 证明过的性质都保留：原来一致的仍然一致（`TRMend.strict_in`）；没有放弃时两者相同（`TRMend.mend_none`）；逐条写出时，不成立当且仅当任何后续都不能使两端一致（`TRMend.mend_can`）；充分性仍成立（`TRMend.new_right`）。

## 三、不逐条写出时的证据（SD2-43）

`Serial` 要求整条连接逐条写出。实际需要的更少：`TREach.Covered` 只要求**每个请求自己的**消息逐条写出，不同请求之间可以交错。

- `TREach.Each`：逐个请求检查一致性，加上八位组归属。它不可撤销（`TREach.each_stays`）。
- `TREach.covered_told`：`Covered` 与 `Each` 都成立时，客户端归档的每条响应都有定论：请求、种类、长度都与写方相同，并且写完整或只差登记。
- `TREach.serial_covered`、`TREach.serial_each`：逐条写出时，`Covered` 自动成立，`Each` 不增加要求。

于是有三种结果，不把后一种解释为安全：

| `Each` | `Covered` | 含义 |
| --- | --- | --- |
| 不成立 | 任意 | 失步 |
| 成立 | 成立 | 消息级对应已经确定 |
| 成立 | 不成立 | 没有发现八位组归错请求，但消息的种类与终点**证据不足** |

三种情形都有见证：`TRMendEx.mixed_covered`、`TRMendEx.overlap_covered`、`TRMendEx.not_covered`。

八位组级的充分性（`TRMend.new_right`、`TRPairs.whole_right`）不需要 `Covered`。只有断言消息的种类与终点也正确时才需要它。

## 四、事件账目（SD2-44、SD2-45）

`TRLine` 用八位组机器构造联合历史。那台机器没有“跳过响应”的动作，也无法记录没有消费内容的拒绝。`TRBook` 改为只从连接事件记账，不改已采用的历史。

**跳过与多余内容（SD2-F04）。** 被跳过的响应与被读取的响应受同样的归属检查；没有请求对应的多余内容有单独的来源记录，不归入任何响应。`TRSurplusEx.surplus_run` 给出一次含多余内容的执行，`TRSurplusEx.surplus_seen` 说明错误出在请求边界，不在客户端已读的那条响应。

**零字节拒绝（SD2-F05）。** 五件事分开记录：

| 事实 | 账目 |
| --- | --- |
| 已识别请求实例 | `bk_got` 中有一项，含起点 |
| 已检查内容 | 起点之后有已到达的输入 |
| 已消费内容 | 记录实际数量，可以是零 |
| 已拒绝 | 这一项没有标为完整读取 |
| 已作答 | 响应的八位组指明依据哪一项 |

没有输入时的拒绝不指向任何请求，两者能够区分（`TRMendEx.refusal_kept`）。

**旧结论没有因虚记的八位组而出错。** 在 `TRLine` 有历史的执行上，两种记法的边界与归属判定完全相同（`TRBook.book_boundary`、`TRBook.book_hop`）。

## 五、上行四项的独立含义（SD2-46、SD2-47）

| 核心条件 | 独立的执行事实 | 能否出错 |
| --- | --- | --- |
| 请求边界 | `TRBook.BoundaryB`：源站开始读取的每一段都从某个请求的开头开始，不越过它；当作完整请求时恰好到结尾 | 能 |
| 响应归属 `HopRight` | `TRBook.HopB`：代理当作某请求的响应取走的每个八位组，都是依据这个请求生成的 | 能 |
| 协议切换 | `TREnds.Level`：源站离开 HTTP，当且仅当代理为该请求读到的最终响应表示切换 | 改变请求读取规则后，没有保证 |
| 响应结束 | `TREnds.run_grounded`：代理宣告的结尾都有依据 | **不能**，对任意请求读取规则恒成立 |

`TREnds.level_exact` 说明 `Level` 恰好是原条件 `BadSwitch` 的否定。

`TRSafe.SafeE` 把这些事实与代理、客户端两侧的条件合在一起，不使用八位组机器。

- `TRSafe.safe_right`：它成立时，客户端没有归错来自源站的八位组。
- `TRSafe.safe_stays`：它不成立之后不会再成立。
- `TRSame.safe_core`：在 `TRLine` 能表达的单连接执行上，`SafeE` 与 `CoreD` **等价**。

所以 `SafeE` 是 `CoreD` 的事件形式，并且多覆盖跳过响应与零字节拒绝。

## 六、完整代理执行（SD2-48）

`QAPair.Pair` 是任意代理程序的组合执行，它的规则没有说响应会还给正确的请求。`TRPairs.tell` 把这种执行逐事件叙述为 SD 2.0 的历史：上行事件不变（`TRPairs.tell_wire`），下行八位组不变（`TRPairs.tell_octets`），前缀的叙述是叙述的前缀（`TRPairs.tell_front`）。

**`TRPairs.whole_safe`**：叙述满足 `SafeE`，当且仅当以下各项都成立。

1. 每条上行连接满足 `BoundaryB`、`HopB`、`Level`。
2. 代理写回的内容，取自为同一请求发出的上行请求的响应（`TRPairs.GivenBack`）。
3. 以最终响应写出的内容，也是作为最终响应读到的（`TRPairs.FinalToo`）。
4. 每个请求的响应生命周期正确。
5. 客户端的归档与写出一致。

**`TRPairs.whole_right`** 是端到端的结论：客户端归档的每个八位组都由代理为同一请求写出；若它来自读到的响应，那条响应依据的就是为这个请求发出的上行请求。

**下行连接。** 叙述使用代理给请求的编号。代理自己也可能读错请求边界，所以 `TRPairs.SafeW` 再要求下行连接满足同样的三项（`TRPairs.DownE`）。它同样不可撤销（`TRPairs.wholly_stays`）。

见证（`TRPairsEx.v`）：

| 执行 | 结果 |
| --- | --- |
| 两个请求走两条连接，还回正确的响应 | 全部条件成立（`good_safe`） |
| 两条连接，还回另一条响应 | 只有 `GivenBack` 不成立（`wrong_seen`） |
| 一条连接，还回另一条响应 | 只有 `GivenBack` 不成立（`cross_seen`） |

后两行说明，每条连接各自正确时，错误仍能只出在代理的选择上。

**与 QA 的连接。** `TRPairs` 直接引用 `QAPair.Pair` 及其投影定理 `QAPair.qa_pair_up`、`QAPair.qa_pair_down`、`QAPair.qa_pair_each`。`TRPairs.whole_cutting` 得到 `QABound.Cutting`；`TRPairs.whole_boundary` 再经 `QATold.boundary_up` 得到 `TRJoint.Boundary`。使用这些结果时有三项限制：

1. `QABound.Solid` 要求：取到请求时确实消费了内容，读取请求头时确实还有未读输入。
2. `QATold.Told_as` 只约束请求方向的动作和账目的有效性。
3. `QATold` 本身没有证明构造的历史满足 `Happened` 与 `Real`。这里不依赖这一点，因为 `TRPairs.tells` 直接证明叙述是 `TRSafe` 的执行。

请求内容是否读对（`QAPairEx.read_otherwise`）没有加入 SD 2.0。

## 七、转发上行内容时的错误组合（SD2-49）

`TRForward` 的代理原样转发源站响应的八位组。源站对每个请求取 $n$ 个八位组，$0<n\le 2|q|$，代理可还对也可还错（`TRForward.forwarded`）：

| 源站的长度 | 代理的归还 | `Consistent` | `CoreD` |
| --- | --- | --- | --- |
| 正确 | 正确 | 成立 | 成立 |
| 错误 | 正确 | 成立 | 不成立 |
| 正确 | 错误 | 不成立 | 不成立 |
| 错误 | 错误 | 不成立 | 不成立 |

第二行的一个实例是 `TRForward.cut_through`：源站多取一个八位组，之后转发与归档都没有错，客户端在第一个请求下得到的内容却也依据了第二个请求。只看下行发现不了它。

## 八、可信前提

| 前提 | 说明 |
| --- | --- |
| 上行连接是 HF-X 的执行，只替换请求读取规则 | 代理读取响应的规则没有放宽 |
| 代理写出的每一段登记了真实来源 | `QAPair.Pair` 中由执行规则给出；对真实实现是单独的义务 |
| 代理自产的内容不带来源 | 自产内容若暗含别的请求的信息，无法判断 |
| 仍在到达的响应不带来源 | `QAPair` 中，未读完就转发的响应没有响应编号，叙述为自产。这是**证据缺口**，不是安全 |
| 客户端按响应自己的八位组决定结尾 | 代理与客户端对同一段内容用不同读法时，由 `Consistent` 检查 |

**安全结论没有预先写进对应关系。** `TRPairs.tell` 对每个执行都有定义，包括出错的执行，归还错误的两个见证也能叙述。`QAPair.Pair` 不含归属条件。`TRSafe.Run_` 只要求来自上行的内容已经读到。

## 九、HTTP/1.1 实例的审查（SD2-50）

| 条件 | 状态 |
| --- | --- |
| 前缀安全的下游一致性，裁决已落实 | 完成 |
| 允许读取偏差的执行接入上行，含完整代理组合 | 完成 |
| `HopRight` 与协议切换有独立的执行含义 | 完成 |
| 跳过响应、多余内容、零字节拒绝可以表达 | 完成 |
| 证据不足不解释为安全 | 完成（第三节） |
| HTTP/2 上的归属来源（P3c） | 未完成，由 HS 线继续 |

这些条件都只在第一节的 HTTP/1.1 域内检验。它们不说明 `CoreD` 对其他版本也合适：HTTP/2、HTTP/3 可能要求改变定义本身，不只是扩大适用范围。所以 SD 2.0 不因本阶段而冻结。

HTTP/1.1 实例中仍开放的事项：

- 仍在到达的响应缺少来源，流式转发因此只有部分证据。
- `SafeE` 与 `CoreD` 的等价只在单条上行连接上证明；多条连接时使用 `SafeE`。
- 含 `XcSkip` 的执行由一般定理覆盖，没有给出具体执行。
- 下行由代理自己的规则读错请求边界时，只有一般定理，没有具体执行。
- 以关闭连接结束的响应、多条下行连接、缓存与重试。

**HTTP/2 的生命周期。** 评审已裁决：暂不修改 `Living`，也不增加“完成后再中止”的转换。`Living` 会不会拒绝合法的 HTTP/2 执行，目前没有成立的反例，留到 SD-2.0-VI 检验。最终响应完成之后的 `RST_STREAM` 优先理解为请求传输的中止，响应事务保持完成。`TRPairs.tell` 中，打开消息时登记的是响应种类，结束只由 `Close` 登记，前缀关系也保留，与 HS 线 F306 的要求一致。

## 十、裁决与整改

| 编号 | 事项 | 裁决 |
| --- | --- | --- |
| SD2-R08 | 以 `Covered` 与 `Each` 作为消息级结论的证据条件 | 批准 |
| SD2-R09 | 以 `SafeE`（完整代理用 `SafeW`）作为正式执行形式 | 批准，保留适用域的区别：等价只在单条上行连接上 |
| SD2-R10 | 是否冻结 | **不冻结**，SD 2.0 继续为候选 |

| 整改 | 问题 |
| --- | --- |
| SD2-F06 | 第三节的证据不足只写在文档里，`SafeE` 与 `SafeW` 本身没有包含 `Each` 与 `Covered` |
| SD2-F07 | 未读完就转发的响应与代理自产的响应都没有来源，归属检查对两者都不触发 |
| SD2-F08 | `TRPairs.whole_right` 没有直接写出“归档的编号就是写出的编号”，也没有把位置与所指的响应对应起来 |

三项整改都已完成，见 [`sd2-h1.md`](sd2-h1.md)。`SafeW` 成立**不应**理解为完整的安全结论；安全结论引用 `TRWhole.Secure`。

## 十一、任务与文件

| 编号 | 结果 | 依据 |
| --- | --- | --- |
| SD2-41 | 主候选与适用域 | `theories/TRMend.v`、`theories/TRSame.v` |
| SD2-42 | 放弃的判定修订，三类回归 | `theories/TRMend.v`、`theories/TRMendEx.v` |
| SD2-43 | 按请求的证据条件 | `theories/TREach.v`、`theories/TRMendEx.v` |
| SD2-44 | 跳过响应与多余内容 | `theories/TRBook.v`、`theories/TRSafe.v`、`theories/TRSurplusEx.v` |
| SD2-45 | 零字节拒绝如实记账 | `theories/TRBook.v`、`theories/TRMendEx.v` |
| SD2-46 | `HopRight` 的事件条件 | `theories/TRBook.v` |
| SD2-47 | 协议切换与响应结束 | `theories/TREnds.v` |
| SD2-48 | 完整代理组合执行 | `theories/TRPairs.v`、`theories/TRPairsEx.v` |
| SD2-49 | 实际转发时的错误组合 | `theories/TRForward.v` |
| SD2-50 | HTTP/1.1 实例接近完成；SD 2.0 不冻结 | 第九、十节 |
