# SD 2.0 的定义

**状态：SD 2.0 的正式定义，冻结记录见 [`sd2-freeze.md`](sd2-freeze.md)。** 本文只汇总定义与各概念的边界，不增加条件。适用范围、可信前提与证明强度见 [`sd2-scope.md`](sd2-scope.md)。

## 一、六个概念

| 概念 | 回答的问题 | 对象 | 定义 |
| --- | --- | --- | --- |
| Desync | 通信是否已经失步 | 已生效的行为 | `TRDesync.Desync`；加入无来源消费后为 `TRUnits.Desync_u` |
| Core | 各方已作出的通信解释是否相容 | 事实集合 | `TRCommon.Core` |
| Known | 已转交的响应，来源是否都已确定 | 事实集合 | `TRCommon.Known` |
| Justified | 作出承诺的那一刻，承诺者是否有依据 | 带次序的执行 | `TRJustOne.Justified1`、`TRJustVia2.Justified2`、`TRJust.Justified3`、`TRWhose.Justified_o` |
| Integrity | 内容及其转换是否保持完整 | 转换的输入与输出 | `TRSync.Integrity` |
| Conform | 是否遵守协议规则 | 一方的行为与规范 | 没有统一定义，由 HF 各版本的规则给出 |

Desync 与 Core 是同一个问题的两面，分别独立定义：前者是判断对错的标准，后者是可用于证明的条件。发现两者不一致时，按独立的通信事实修订，不为保留 Core 而改动 Desync。

## 二、Desync

失步是已经发生的事，属于下列四类之一（全文见 [`sd2-desync.md`](sd2-desync.md)）：

| 类别 | 含义 |
| --- | --- |
| 报文 | 对方把一条已产生的消息从中间切开、并入别的内容、提前或越过它的结束，或把已放弃的消息当作完整；或把不属于任何报文的单位当作报文的一部分 |
| 消费 | 为一个请求产生的响应中的单位，被当作另一个请求的响应 |
| 归属 | 响应被用于答复不是它来源的请求，在同一连接上或经过代理；或没有为任何请求产生的响应被用作答复 |
| 状态 | 同一条消息之后，两端对事务是否结束、连接是否离开 HTTP 的处理不同 |

不属于失步的：单纯等待；没有依据但事后恰好正确；来源未知；内容被改动而边界、归属与状态一致；仅仅违反协议规则；一个事务有两个最终响应，而双方的理解完全相同。

判断不要求有人察觉，也不要求造成危害。

## 三、Core：五项条件

| 条件 | 内容 |
| --- | --- |
| `k_line` | 对同一段内容的声明，说的是同一条消息：起点、去向、是否最终、范围都相容 |
| `k_answer` | 对一个请求的响应，归给这个请求所属的事务 |
| `k_cross` | 代理给出的响应，由答复相应上游请求的响应制成；没有为任何请求产生的响应不用作答复 |
| `k_stray` | 没有为任何请求产生的响应，不被归给任何事务 |
| `k_out` | 两端对哪条最终消息使连接离开 HTTP 看法一致 |

Core 不成立一经出现，执行继续也不会消失（`TRCommon.conflict_stays`、`TRPrefix.nine_stays`）。

**`Life` 不在其中。** `TRCommon.Life` 说一个事务在一条线上只有一个最终响应，是独立性质。抽象事实可以满足五项而违反它（`TRLife.twice_life`），那不是失步（`TRTwice.twice_calm`）。

**复用。** 缓存复用或请求合并使一条响应有权答复别的请求时，两边都以授权关系为参数：`TRDesync.Desync_` 与 `TRCommon.Core_`。授权须来自给出这种权利的规则，不能取自代理自己的登记。现有执行没有这类情形，此时它们就是 `Desync` 与 `Core`（`TRDesync.lent_none`、`TRCommon.owed_none`）。

## 四、Known

`Known` 说：代理转交的每条响应，都已知它答复哪个上游请求，并已知那个请求为谁发出，或是代理自己发出。

- Core 不成立是“已有矛盾”，`Known` 不成立是“所知不足”。来源未知不等于失步。
- 两者都成立时，沿**已登记的**制作关系可以逐跳追溯归属（`TRCommon.core_through`）：设 `m` 登记为答复请求 `q`（`Answers m q`），并经由登记的 `Relays` 逐跳由 `r` 制成（`Down_from m r`），则存在请求 `q'`，`r` 登记为答复 `q'`，而 `q'` 沿登记的转发关系来自 `q`（`Up_from q q'`）。只有 Core 时得不到这个结论。
- 这个定理只谈登记的关系，不证明登记属实。程序声明的来源是否就是它实际取用的来源，由 IV 对具体实现证明。
- 区分“已知没有请求”与“不知道有没有请求”：前者用作答复是失步，后者只是 `Known` 不成立。

## 五、Justified

`Justified` 只问承诺作出时的依据，目前覆盖两类承诺：

| 承诺 | 依据 |
| --- | --- |
| 宣告消息完整 | 当时已得知它的结束 |
| 代理为某个请求给出响应 | 按给出之前的记录，这条响应属于那个请求 |

- 依据取决于先后次序，不能由事实集合判断：两次执行事实相同，一次有依据，一次没有（`TRJust.lucky_two`）。因此它不能并入 Core。
- 没有依据的承诺，后来的事件不能补救（`TRSecure.unjust_stays_b`）。
- 有依据不等于正确：代理按自己的规则归属，而规则与服务端实际答复不符时，依据成立，Core 仍可不成立（`TRWhoseStream.idle1_grounded`、`TRLinkedEx.idle_passed`）。
- 用于实现时，依据须在实际作出决定的时刻检查（`TRWhose.Decided_o`）。
- 连接复用与协议切换的依据没有定义。

## 六、Integrity

`Integrity` 说内容按读到的样子转述：长度等描述与内容相符，状态、字段与内容得到保持，转换得到允许。它不问消息属于谁。

- 内容被截短，而双方对结束位置看法一致，是完整性问题，不是失步（`TRVia3Ex.short3_in_step`）。
- 改动若使边界、归属或状态产生分歧，由该分歧构成失步，与内容是否正确无关。
- `TRSync.Integrity` 定义在较早的联合历史上，覆盖 HTTP/1.1 两跳。九种版本组合上没有统一的 `Integrity`，也没有相应定理。

## 七、Conform

`Conform` 说一方遵守协议规范。它是相对于规则的概念，由 HF 线对各版本给出，例如 HTTP/3 的长度规则 `HFH3Message.length_ok`；SD 不另行定义统一的 `Conform`。

- 违规不必然失步：声明的长度与内容不符，Core 仍可成立（`TRVia3Ex.length_cut`）。
- 不违规也可能失步：源站在空闲超时时发出的 408，与请求在途中相遇而被当作答复（`TRKindEx.idle_astray`）。
- 执行可达，即存在 `BRun`，不表示它符合 RFC。

## 八、相互关系

| 关系 | 状态 | 依据 |
| --- | --- | --- |
| Core ⇔ 没有 Desync | 在已列明的执行域内已证 | `TRFreePair.nine_units_core` |
| Core 的具体违反 ⇔ 具体 Desync | 同上 | `TRFreePair.nine_units` |
| Core 与 Known ⇒ 沿登记的制作与答复关系，归属逐跳一致 | 对任意事实集合已证；不含登记的真实性 | `TRCommon.core_through` |
| Core 与 Known ⇏ Justified | 有可达见证 | `TRJustEx.hush_in_step`、`TRJustEx.hush_groundless` |
| 归属的依据 ⇏ Core | 有可达见证 | `TRWhoseStream.idle1_grounded`、`TRLinkedEx.idle_passed` |
| 两类依据同时成立 ⇏ Core | 未决，没有见证，也没有排除 | [`sd2-origin.md`](sd2-origin.md) |
| Core ⇏ Integrity | 有可达见证 | `TRVia3Ex.short3_in_step` |
| Core ⇏ Conform | 有可达见证 | `TRVia3Ex.length_cut` |
| Conform ⇏ 没有 Desync | 有可达见证，两端用 HF 的标准规则 | `TRKindEx.idle_astray` |

## 九、两种用途不能混用

| 用途 | 条件 | 不成立时能说什么 |
| --- | --- | --- |
| 描述：是否已经失步 | Core | 已失步（证明强度见 [`sd2-scope.md`](sd2-scope.md)） |
| 预防：是否应当避免 | Core、Known 与 Justified 三者合取；`TRSecure.Secure_b` 是它在较早事实提取上的形式，状态见下 | 可能只是来源不明或依据不足，**不能**说已失步 |

`InStep`、`Known` 或 `Justified` 不成立时，都不能直接写作“失步”。

**`Secure_b` 的状态（SD2-F55）。** `TRSecure.Secure_b` 是基于较早事实提取建立的研究性质，尚未完成与 SD 2.0 最终事实提取的对应，**不属于本次冻结的安全保证**。名称与已有证明保留。

- 它的事实提取不含 HTTP/1.1 的边界承诺，HTTP/2 一侧让读者采用写者对帧的认定，也不含无来源消费；它与 `TRFreePair.nine_facts` 之间没有定理。
- **迁移完成之前，任何研究线都不能单独引用 `Secure_b` 作为不存在 SD 2.0 失步的依据。** 要得到这个结论，须直接证明最终事实提取上的 Core，再用 `TRFreePair.nine_units_core`；或对实现事实证明 `TRTwice.Backed` 与加入无来源消费后的 `Core (With_units P Took Unsent)`，再用 `TRHistMade.five_enough_u`。IV 的接入以 Core 为证明目标。
- 冻结之后可以在统一的事实提取上建立下面的条件。它目前只是计划，没有对应的 Rocq 定义：

```text
Secure_2.0(e) := Core(FinalFacts(e)) ∧ Known(FinalFacts(e)) ∧ Justified(e)
```
