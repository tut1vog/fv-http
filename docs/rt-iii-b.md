# RT-III-B：未完成的消息与永久的 Gap

RT-III-A（[`rt-iii-a.md`](rt-iii-a.md)）证明合法中止不会判 Viol，并给出三类使当前观察判 Gap 的充分原因。本轮（RT41–RT50）从执行本身说明每条消息进行到哪一步、是否还会继续，再对四条 Gap 见证逐条回答：缺的是执行的证据、投影的记录，还是 HCC-X 的表达位置。HCC-X v0.1、HCC v1、RT-I、RT-II 的定理和 RT-III-A 的执行系统都没有改动。本轮已由用户验收；缺口原因的穷尽见 [`rt-iii-c.md`](rt-iii-c.md)。

## 一、结论

| 问题 | 判定 | 依据 |
| --- | --- | --- |
| 执行能否说明每条消息已生成、写出、到达、读取到哪里 | YES | `RTStages.stages` |
| 执行能否区分“还没有写完”与“不会再写” | YES，写方见到流重置是充要条件 | `RTStages.cut_exactly` |
| 三类 Gap 原因出现之后，Gap 必然永久 | NO，三类各有一次后来判 Safe 的执行 | `RTCutEx.asking_recovers`、`RTCutEx.unsent_recovers`、`RTCutEx.untaken_recovers` |
| 加上第四节的终止事实之后，Gap 永久 | YES，这些是已证明的充分终止条件；永久的 Gap 是否必有这样的事实，没有证明 | 第四节 |
| `CorrectAbort` 说明丢弃响应时流已经重置 | NO，有反例 | `RTCutEx.dropped_early` |
| 按第三节的条件运行时，丢弃响应时流已经重置 | YES | `RTSettled.drop_in_time` |
| 按第三节的条件运行时，一条上游响应至多有一个处置 | YES | `RTSettled.used_once`、`RTSettled.one_fate` |
| 截断的消息可以在 HCC-X v0.1 中如实记录 | 截断的请求：已检查的三种写法都不能；截断的响应：可以记录中止，没有找到记录读到多少的方式 | 第五节 |
| 三类 Gap 原因穷尽全部 Gap | 本轮 OPEN；RT-III-C 已回答：加上目标身份共四类，在动作条件下穷尽 | `RTOver.over_gap` |

## 二、一条消息的各个阶段（RT41–RT45）

源码 `theories/RTStages.v`。以下各项都由执行的状态读出，不经过 HCC-X 的观察。阶段的名称与含义沿用 HF-X-II 对 HTTP/1.1 字节的四个阶段（[`hf-x-ii-v1.md`](hf-x-ii-v1.md) 第五节），这里给出 HTTP/2 帧层次的定义。

| 事实 | 由谁提供 | 定义 |
| --- | --- | --- |
| 已生成：写方决定要写的全部内容 | 写方 | `RTStages.Generated` |
| 已写出 | 写方 | `RTStages.written` |
| 已到达 | 读方 | `RTStages.arrived` |
| 已读取：读方实际采用的部分 | 读方 | `RTStages.read` |
| 不会继续 | 该端自己 | `RTStages.stopped`：已到结尾，或该端写出或读到了重置 |

对任意执行、任意时刻成立：

- **各阶段依次是前一阶段的开头**（`RTStages.stages`）。写出的内容恰好是已到达的部分加上在途的部分。读方自己重置流之后，帧仍会到达但不再被读取，所以“到达”与“读取”确实不同。
- **停止的消息不再增加**（`RTStages.stopped_stays`），在写方和读方都成立。
- **没有停止的消息可以继续**（`RTStages.can_go_on`）。已开始、未结束、未停止的消息，下一个动作就能再写一段。因此，已开始而未结束的消息不会再写，当且仅当写方写出或读到了这条流的重置（`RTStages.cut_exactly`）。这条充要条件只针对本线的帧层次系统，它没有其他结束 HTTP/2 消息的方式；加入 GOAWAY 或连接失败后必须重新检查。
- **HTTP/1.1 一跳**：到达的字节是写出字节的开头（`RTStages.octet_stages`）。源站关闭后状态不再变化（`RTStages.origin_stays`），所以“这个请求没有被读取，以后也不会”是源站状态中的事实（`RTStages.never_taken`）。代理读到连接结束后不再写出（`RTStages.gateway_stays`）。

模型中代理读完整条请求才转发，“已读取”不等于“已处理”。源站的 `serve` 把读取与决定响应合为一步，所以本模型没有“已读取、未处理”的状态。

## 三、放弃的时刻与唯一性（RT-F12、RT-F13）

源码 `theories/RTSettled.v`。评审提出的两个问题，答案都是原定义不能保证：

| 问题 | 反例 |
| --- | --- |
| 先丢弃响应，流后来才重置 | `RTCutEx.dropped_early`：丢弃时 `CorrectAbort` 不成立，结束时成立。所以 `CorrectAbort` 对执行前缀不保持 |
| 同一条响应丢弃两次 | `RTCutEx.dropped_twice` |
| 同一条响应既放弃又替换 | `RTCutEx.dropped_and_replaced` |

本轮在 RT-III-A 的系统外加一份记录（`RTSettled.desk`），每个动作执行时检查：丢弃响应时流已经重置，响应属于该流的请求，且没有丢弃过；丢弃后的响应不再使用。另加一个动作 `Leave`：代理放弃一条已读到、未转发、未答完、且流已重置的请求，此后不再转发它。

- 它的每次执行都是 RT-III-A 的执行（`RTSettled.desk_run`）。十二次合法中止都满足这些条件（`RTCutEx.twelve_at_the_desk`）。
- **丢弃发生的那个时刻，流已经重置**（`RTSettled.drop_in_time`）。`ca_drops` 因此成为定理，不再是前提（`RTSettled.desk_correct`），主定理照样成立（`RTSettled.desk_consistent`）。
- **每条上游响应的回传、替换、丢弃合计至多一次**（`RTSettled.used_once`）。观察中每条响应至多有一种处置，已完整回传的响应没有其他处置（`RTSettled.one_fate`）。

## 四、哪些 Gap 是永久的（RT46–RT50）

评审要求区分的三种说法，现在各有依据：

| 原因 | 当前为 Gap，后来判 Safe | 使 Gap 永久的事实 | 永久性 |
| --- | --- | --- | --- |
| 未完成的消息 | `RTCutEx.asking_recovers`：请求写到一半，继续写完 | 有这部分消息的一端见到流重置 | `RTCut.cut_gap_stays` |
| 读到而没有转发、没有答完的请求 | `RTCutEx.unsent_recovers`：流已重置，代理仍转发请求，再丢弃响应 | 代理放弃了它；或流已重置且上游连接已结束 | `RTSettled.left_gap`、`RTCut.unserved_gap_stays` |
| 已写出而未被读取的请求 | `RTCutEx.untaken_recovers`：源站随后读取 | 代理读到连接结束 | `RTCut.untaken_gap_stays` |

“永久”指此后任何仍满足正确性条件的延伸都判 Gap。第二行说明仅有流重置不足以使 Gap 永久。

## 五、四条见证逐条归因

四类归因是：①执行缺少证据；②投影遗漏了已有证据；③HCC-X 没有表达位置；④完整性条件拒绝了合法且一致的历史。

本节的“没有表达位置”指：已检查的几种自然投影，以及 HCC-X 现有的条款，都不足以如实表达。它不是对任意编码的一般不可能性定理。

| 见证 | ① | ② | ③ | ④ | 回答 |
| --- | --- | --- | --- | --- | --- |
| `cancel_half_gap` | 否 | 是 | **是** | 是 | 执行能完整描述截断的请求，HCC-X v0.1 不能 |
| `cancel_reading_gap` | 否 | **是** | 只有读到多少没有位置 | 否 | 响应的中止可以表达，这个 Gap 来自本线自己的完整标志 |
| `cancel_unsent_gap` | **是** | 否 | 是 | 加上放弃动作后，是 | RT-III-A 的执行没有放弃的事实；补上之后仍没有位置 |
| `closed_untaken_gap` | 否 | 是 | **是** | **是** | 源站状态足以证明请求永久未被读取 |

### 1. 截断的请求

执行中的证据充分：两端各有什么、为什么不再继续，都是定理（`RTCut.cuts_true`）。困难在记录的方式。三种写法都有问题：

| 写法 | 结果 |
| --- | --- |
| 记为消息，内容未知 | 任何这样的观察都不完整（`RTCut.part_unknown`） |
| 记为消息，内容是已有的部分 | 记录不能表明结尾缺失（`RTCutEx.view_forgets_end`）。两端的部分不同时，合法执行变成 Viol（`RTCutEx.part_as_whole`） |
| 不记录，但声明该方向完整 | 判 Safe，但与什么都没有发送的执行观察相同（`RTCutEx.half_forgotten`） |

第三种写法不会把合法执行判为冲突（`RTCut.over_consistent`），仍可能继续的消息也仍判 Gap（`RTCut.over_open_gap`）。但它靠遗漏事实得到 Safe，**不作为本线的观察采用**。

### 2. 截断的响应

请求完整时，这次交换在 HCC-X 中有位置：客户端一侧的响应状态是 `Aborted`，代理写出的响应实例也在记录中。把“流已重置的部分消息”计为已说明之后，裁决是 Safe，且中止仍可见（`RTCutEx.reading_over`）。没有记录的只有客户端读到了多少。`observed_cut` 没有改动，是否采用这个标志与 O-RT-3 一并决定。

### 3. 放弃的请求

RT-III-A 的状态分不出“代理还没有动作”与“代理不会再动作”，`unsent_recovers` 正是前者。`Leave` 补上了这个事实，放弃后的 Gap 是永久的（`RTCutEx.left_for_good`）。HCC-X 仍没有位置：只要请求既没有转发，代理也没有为它写出响应，无论处置、标志和其他字段怎么填，观察都不完整（`RTCut.request_needs_fate`）。

### 4. 从未读取的请求

代理已全部写出，源站已关闭且没有读取，两者同时成立，并由各自的状态证明。HCC-X 只在写方记 `Aborted` 或连接有自己的 408 时才算完整（`RTCut.untaken_needs_abort`，对任意观察成立）。`RTCutEx.untaken_if_aborted` 说明代价：代理如实记为 `Ended` 时不完整；把代理的记录改成与其状态不符的 `Aborted`，同一跳就判 Safe。

## 六、提交 SD-II 的事项

- **O-RT-3（本轮提出正式需求）：未完成消息的记录。** 见证是第五节第 1、2 项。需要的是一条与消息实例分开的记录：流、方向、哪一端、已有的内容、不再继续的依据。`RTCut.cuts` 是一个候选：它的每一项都由执行支持且不再改变（`RTCut.cuts_true`），在已说明的方向上没有遗漏（`RTCut.cuts_all`）。负面对照是：仍可能继续的消息必须保持 Gap；部分内容不能当作完整消息；不能靠不记录得到 Safe。
- **O-RT-4（已提交，补充证据）：** `RTSettled.Leave` 给出由流重置支持的放弃动作，`RTSettled.left_stays` 说明它与转发和响应的事实一致。区分依据是：没有放弃动作的同一状态仍可恢复。
- **O-RT-5（已提交，补充证据）：** 源站一侧的证据是 `RTStages.never_taken`。只有代理一侧的证据时仍应保留 Gap（`RTAbortEx.gateway_cannot_say`）。

## 七、与 IV 的生命周期结果对照

IV 的 `HccXSafeWit.closed_stays_gap`（见 [`iv-x-d3b2c.md`](iv-x-d3b2c.md)）说明：nginx 带着未读完的正文关闭后，域内的后续状态都是 Gap。它与本轮的共同点和区别如下。两条研究线的见证分别保留，没有建立定理联系。

| | IV | RT-III-B |
| --- | --- | --- |
| 连接 | HTTP/1.1，HAProxy 到 nginx 的函数模型 | HTTP/2 帧层次，与 HTTP/1.1 上游 |
| 共同点 | 消息没有读完，读方已确定不再读取，Gap 永久 | 同左 |
| 原因 | HCC-X 的 HTTP/1.1 形式有未完成读取的位置，但有它就不完整 | HTTP/2 一跳没有未完成消息的位置；HTTP/1.1 一跳的请求完全没有被读取 |
| 响应 | 请求没有读完时，响应已经写出 | 模型中读完请求才有响应 |

两边都需要把“消息不完整”与“关于消息的证据不完整”分开。O-RT-3 应与 IV 的提前关闭问题联合审查。

## 八、限制

- **RT-III-B-L1** RT-III-A 的 L1、L3、L4、L5 仍然适用。HTTP/2 一跳在帧的层次，没有与字节层次建立精化关系；源站的读取与决定响应是一步。
- **RT-III-B-L2** `can_go_on` 说的是写方有一个可用的动作，不是活性：没有证明消息最终会写完或到达。
- **RT-III-B-L3** 永久性只覆盖第四节列出的充分条件，没有证明永久的 Gap 必有这些事实。原因的穷尽见 [`rt-iii-c.md`](rt-iii-c.md)。
- **RT-III-B-L4** `Leave` 是模型中的动作，没有证明任何实现记录它。
- **RT-III-B-L5** `cuts` 没有接入任何裁决。它是候选记录，不是新的安全定义；`observed_over` 只用于归因。
- **RT-III-B-L6** 与 HF-X-II 只有阶段名称和含义的对应，没有引用它的定理。

## 九、给审查者的线索

以下是审查重点的提示，不表示已知某个实现有这些问题。

- 流重置后仍会有帧到达。核对这些帧只用于连接状态，不会补进已经放弃的消息。
- 下游流已重置而请求尚未转发时，核对代理是否还会转发，以及随后到达的响应归属于谁。
- 核对丢弃响应的代码在丢弃之前就确认了流已重置，并且同一条响应不会再被使用。

所有定理不依赖公理。源码依次为 `theories/RTStages.v`、`theories/RTSettled.v`、`theories/RTCut.v`、`theories/RTCutEx.v`。
