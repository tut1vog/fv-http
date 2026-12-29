# SD-2.0-VI：审计 HTTP/1.1 特有的假设，提取统一核心

**状态：阶段验收通过（2026-12-29），`TRCommon.Core` 为主候选，不冻结。** 本文审计 `CoreD`、`SafeE`、`SafeW` 中哪些条件只属于 HTTP/1.1，并给出一个不含任何版本概念的核心 `TRCommon.Core`。SD 2.0 仍为候选。原有定义（包括 `TRDown.Living`）都没有修改，本文的核心写在新文件中。

## 一、结论

1. **统一核心可以完全不提 HTTP/1.1。** `theories/TRCommon.v` 不引用本项目的任何其他文件，其中没有 FIFO、没有编号、没有八位组，也没有流编号。
2. **HTTP/1.1 单条连接上，统一核心等于现有三项条件再加一项。** 新增的是“两端对响应的边界一致”（`TRNumber.hop_safe`）。`SafeE` 没有直接要求它，这是审计发现的差别（第四节）。
3. **带代理的完整 HTTP/1.1 执行也对接上了。** 现有条件加上响应边界一致，推出统一核心（`TRAcross.safe_core`）；反过来，统一核心推出每条连接上的条件（`TRAcross.core_wires`）。
4. **HTTP/2 的初步检验没有发现误拒。** HF-X 的 HTTP/2 执行，任意交错与重置，都满足统一核心（`TRStreams.streams_core`）。这只是检验，不是 HTTP/2 实例。
5. **HTTP/1.1 接口有一处可靠性问题，已找到可达反例并给出修正。** 代理自己的请求用普通编号表示，与客户端编号相同时，错误归属会得到 `Secure`（`TRActualEx.borrowed_secure`）。独立的来源类型 `TROrigin.Origin` 消除了它。
6. **确定归属不需要读完响应。** 事实层面的安全条件 `TRActual.Fair` 在明确的条件下与“没有事实失步”等价（`TRFound.fair_is`）。它识别出 `early_unsettled` 中的错误归属，并接受对应的正确流式执行（第五节）。
7. **跨版本组合可以有一个一般定理。** 逐条连接满足核心，加上两项跨连接条件，推出整体满足核心（`TRCommon.hops_core`）。反方向（`TRCommon.core_hops`）另要求：任何单条连接的事实都不含制作关系 `Relays`，制作关系只由代理给出。各条连接可以是不同版本。

## 二、统一核心说什么

每个方向上的内容排成一条**线**，由**单位**组成。HTTP/1.1 的一条连接每个方向一条线，单位是八位组；有流的协议，每个流每个方向一条线。一条消息是线上的一段。

核心只谈两类事实：两端对消息作出的**声明**（从哪里开始，到哪里为止，是否完整，是否最终，属于哪个事务），以及消息的**来历**（响应是答哪个请求的，消息由什么制成）。核心要求它们互不矛盾：

| 条件 | 含义 | 对应的目标 |
| --- | --- | --- |
| `k_line` | 有共同单位的两个声明，说的是同一条消息 | 消息实例与边界一致 |
| `k_answer` | 答某请求的响应，归于该请求的事务 | 实际归属 |
| `k_stray` | 不答任何请求的响应，不能被当作回答 | 实际归属 |
| `k_cross` | 由某响应制成的响应，交给发出那个上行请求的原请求；已知没有请求的响应，不得制成答复 | 跨跳事务关联 |
| `k_life` | 一个事务的最终响应是它的最后一条 | 生命周期一致 |
| `k_out` | 两端对“之后是否离开 HTTP”看法一致 | 协议状态一致 |

**修订（用户 2026-12-29 裁决）。** 上表的 `k_life` 已移出核心，作为独立性质 `TRCommon.Life` 保留，核心现在为五项，见 [`sd2-x.md`](sd2-x.md) 第十一节。本文以下仍按当时的六项叙述。

**修订（SD-2.0-X-B2）。** 原来还有一项 `k_kind`（最终响应只能由最终响应制成）。它不表示事务失步，已移出核心，作为独立检查 `TRCommon.Kinds` 保留；`k_cross` 的后半句是同时补上的。理由与反例见 [`sd2-x.md`](sd2-x.md) 第二节。

由此证明了三件事：

- **不可修复。** 核心一旦不成立，增加任何事实都不能使它成立（`TRCommon.conflict_stays`）。
- **消息声明可以共同满足。** 线上的声明互不矛盾，当且仅当存在同一套消息，使所有声明都为真（`TRCommon.core_common`）。它只对应 `k_line` 一项。**六项条件整体是否等价于存在一条合法的联合事务历史，尚未证明。**
- **`k_life` 只看同一条线。** 它保证同一事务在同一条线上的最终性。跨流、跨连接的重复提交是否被排除，还需要事务身份的映射及其他条件，留给 SD-2.0-VII 检验（SD2-F26）。
- **端到端归属。** 经过任意多个代理，响应来自对本请求所发请求的回答（`TRCommon.core_through`）。它另外要求来历已知（`Known`）。**没有矛盾不等于证据足够**，这一点与 HTTP/1.1 实例的 `Unsettled` 相同。

## 三、逐项审计

| 现有条件 | 只属于 HTTP/1.1 的部分 | 统一核心中的说法 |
| --- | --- | --- |
| `BoundaryB` 请求边界 | 位置是同一条字节流中的偏移 | 线与单位，由各版本给出 |
| `HopB` 响应归属 | 第 `n` 个响应归第 `n` 个请求（FIFO） | 客户端声明事务；响应的来历给出它答的是哪个请求 |
| `Level` 协议切换 | 按编号比较两端计数；切换作用于整条连接 | 比较两端对同一条响应的看法（`k_out`） |
| `EndAt` 响应结束 | 长度、分块、关闭三种结束方式 | 声明是否完整；由各版本决定依据 |
| `Living` 生命周期 | `Abort` 不区分请求方向与响应方向 | 按消息分别声明，见第六节 |
| `Serial`、放弃位置 | 整条连接上逐条写出；放弃之后全部作废 | 不出现；流之间没有次序 |
| `GivenBack` | 代理按读到的次序给请求编号 | 请求所在的位置；编号到位置的对应见 `TRStand` |
| `FinalToo` | 只凭状态码判断是否最终 | 由两端声明，并按来历比较 |

**编号可以去掉，不只是换一种写法。** HTTP/1.1 的响应不写明答哪个请求，两端只能各自计数。在响应边界一致、客户端没有丢弃内容时，两端的计数在读到的每条响应上都相同（`TRNumber.same_number`），`Level` 与统一核心的说法等价（`TRNumber.level_out`）。所以 FIFO 是 HTTP/1.1 得到归属的方法，不是归属的定义。

## 四、新发现：响应边界是单独的一项

`TREndsEx` 给出一次执行：客户端发出 HEAD；服务端读取的请求边界完全正确，但按 GET 理解，于是写出三个八位组的正文；客户端认为响应没有正文，在头部之后就停止读取。

- 请求边界、响应归属、协议状态三项都成立（`TREndsEx.three_hold`）。
- 两端对响应在哪里结束看法不同（`TREndsEx.ends_differ`），统一核心不成立（`TREndsEx.core_sees`）。

三个多余的八位组此时留在客户端的缓冲区里，还没有被归给任何请求。现有条件看的是归档的内容，所以此刻没有报告。按 Desync 的定义，两端已经作出的消息分界已经不能同时为真。

**这是 HTTP/1.1 原定义的缺口，不是统一抽象造成的。** 依据有两点。第一，核心比较的只是执行中的两个实际事件：服务端写出的响应区间，与客户端读取的响应区间；抽象没有添加任何事实，也没有丢失信息。第二，除去这一项，两者在单条连接上完全等价（`TRNumber.hop_safe`），所以差别恰好只有它。原定义把“响应何时结束”只当作客户端自己的依据是否成立（`EndAt`），没有与服务端写出的终点对照。

这次执行使用了被替换的请求读取规则，不是 HF-X 的标准执行，也不说明任何真实软件会这样做。它说明的是：请求边界正确，不足以保证响应边界一致，还需要两端对请求方法的理解相同。

## 五、来源身份与事实失步（SD2-F11 至 F18）

**原则：完整读取可以是确定事务来源的充分证据，但不应成为确定事务来源的必要条件。从执行到安全定义的映射，必须保留所有能够改变安全结论的事实。**

### 5.1 `own` 没有与客户端编号隔离（F11、F12）

**这是一处可靠性问题，有可达的反例。** HTTP/1.1 接口用一个自然数 `own` 表示“代理自己的请求”，对它没有任何限制，它可以等于客户端的某个请求编号。

`TRActualEx.borrowed` 是一次可达的执行：代理自己向上游发出一个请求，再把收到的响应交给客户端的请求 0。

| `own` 取值 | 接口的结论 | 依据 |
| --- | --- | --- |
| 0 | `Secure` | `TRActualEx.borrowed_secure` |
| 0 以外的任何值 | `Desync` | `TRActualEx.borrowed_seen` |

从执行事实看，这次执行归属错误，并且是事实失步（`TRActualEx.borrowed_wrong`、`TRActualEx.borrowed_actual`）。所以旧接口在没有附加条件时不可靠。`face_right` 也没有因此变假，它的结论是编号相等，而编号相等在这里不表示同一个事务。

修正方法是独立的类型 `TROrigin.Origin`：来源或是代理自己（`ProxyOwn`），或是某个客户端请求（`ClientRequest i`）。查不到来源时结果是 `None`，不会退化成 `ProxyOwn`；模型的任何执行中，发出的每个请求都查得到来源（`TROrigin.origin_known`）。

旧编号接口的适用条件：`own` 不等于任何已生成响应所属的编号（`TROrigin.Apart`），并且响应都读完才使用。此时它与新说法等价（`TROrigin.old_back`）。`TRActual.secure_actual` 一直带有这个条件（`Fresh`）；`TRFace` 的公开陈述没有带。

### 5.2 三件事分开（F13）

| 事实 | 定义 | 何时确定 |
| --- | --- | --- |
| 响应属于哪个事务 | `TROrigin.Caused` | 响应开始时，不需要读完 |
| 是哪一条响应 | `TROrigin.instance_of`：连接与起点 | 响应开始时 |
| 是否已经读完 | `TROrigin.complete` | 读完时 |

一条响应至多属于一个来源（`TROrigin.caused_one`）。

### 5.3 事实上的安全条件

`TRActual.Actual` 收集执行中发生的全部事实，核心不成立就是 `ActualDesync`。`TRActual.Fair` 是对应的条件：每条连接的边界、归属、响应终点与协议状态正确；每条响应都由为本请求发出的上行请求引起；最终响应由最终响应制成。它不含 `own`，也不要求读完。

| 方向 | 定理 | 条件 |
| --- | --- | --- |
| 接受的都安全 | `TRActual.fair_core`：`Fair` 推出没有事实失步 | 无附加条件 |
| 拒绝的都失步 | `TRFound.core_fair`：没有事实失步推出 `Fair` | 上行没有丢弃内容；`TRFound.Placed` |
| 两者合起来 | `TRFound.fair_is` | 同上 |
| 旧结论可信 | `TRActual.secure_actual`：`Secure` 推出没有事实失步 | `TRAcross.Agreed`：每条连接响应边界一致且没有丢弃内容；`TRAcross.Fresh`：`own` 与所用编号隔离，且状态码不小于 100 |

`Placed` 要求：交付所依据的响应，以及它所交付的请求，都已经被读到，并且代理持有的其他请求不在同一位置。

### 5.4 早期转发的错误归属（F14、F15）

错误归属有独立的定义，不引用 `Core`、`Fair` 或任何判定器。`TRCause.Wrongly_filed`：客户端归入请求 `i` 的某个八位组，属于一条由其他来源引起的响应。

- `Fair` 的执行没有错误归属（`TRCause.fair_not_wrong`，要求下行没有丢弃内容）。
- 错误归属一定是事实失步（`TRCause.wrong_actual`，要求各连接没有丢弃内容，且 `Placed`）。

| 执行 | 旧接口 | 修订后 |
| --- | --- | --- |
| 未读完就转给错误的请求（`TRWholeEx.early`） | `Unsettled` | 错误归属、事实失步，不满足 `Fair`（`TRActualEx.early_wrong`、`TRActualEx.early_actual`、`TRActualEx.early_unfair`） |
| 未读完就转给正确的请求（`TRActualEx.prompt`） | 不是 `Secure`（`TRActualEx.prompt_unread`） | 满足 `Fair`，没有失步，没有错误归属（`TRActualEx.prompt_fair`） |

所以 `early` 的 `Unsettled` 是**接口表达能力不足**，不是真正不可区分：执行中一直有区分两者的事实。`TRCheck.fairb_right` 给出一个可以计算的充分检查；检查不通过不表示失步。

### 5.5 实际失步、可检测失步与证据不足（F16）

`TRObserve` 对任意执行集合、任意观察方式定义：与观察 `O` 相符的可达执行构成 `Γ(O)`；`Certified` 指其中没有失步，`Detected` 指其中全部失步，`Unsettled` 指两者都不是。

- `Γ(O)` 非空时三者互斥（`TRObserve.answers_apart`），前两种结论对产生该观察的执行都成立（`TRObserve.certified_sound`、`TRObserve.detected_sound`）。
- 有两次执行观察相同而结论不同，则观察必为 `Unsettled`，并且任何判定器都无法改变（`TRObserve.blind_unsettled`、`TRObserve.blind_judge`）。反过来，`Unsettled` 只能来自这样的一对（`TRObserve.settled_or`，以双重否定陈述，要求失步与否二者必居其一）。
- 看到更多，已有的确定结论不会丢失（`TRObserve.finer`）。
- 完整执行可见时，没有任何执行是 `Unsettled`（`TRObserve.whole_settled`）。

最后一条说明，旧接口的 `TRWhole.Unsettled` 不是这里的 `Unsettled`，因为它是对完整执行给出的。真正不可区分的例子是只看连接上的八位组：还对与还错的两次执行完全相同（`TRActualEx.wire_unsettled`）。

### 5.6 端到端归属的因果形式（F17）

`TRFace.face_right` 的归属是编号相等，隔离性不成立时没有因果含义。`TRCause.fair_right` 以来源身份陈述，只要求 `Fair` 与下行没有丢弃内容：客户端为请求 `i` 读取的每一段，恰好是一条响应的整个区间，内容相同，写在客户端第 `i` 个请求所在的位置；这条响应或由代理声明为自产、替代，或由 `ClientRequest i` 引起的上行响应制成。它不要求上行响应已经读完。

### 5.7 对照现有回归（F18）

| 执行或情形 | 旧结论 | 现在 | 仍未决的原因 |
| --- | --- | --- | --- |
| `TRWholeEx.early` | `Unsettled` | 失步 | |
| `TRActualEx.prompt` | 不是 `Secure` | 安全 | |
| `TRActualEx.borrowed`，`own = 0` | `Secure`（错误） | 失步 | |
| 还对的执行 `HFXPairEx.tale 0` | `Secure` | 安全（`TRActualEx.tale_fair`） | |
| 还错的执行 `HFXPairEx.tale 1` | `Desync` | 失步（`TRActualEx.crossed_actual`） | |
| 客户端丢弃过内容（`Straight` 不成立） | `Unsettled` | 没有转为确定结论 | 丢弃后的归档位置还没有事实层面的对应；属于表达能力不足，未证明不可区分 |
| 跳过响应（`XcSkip`） | 一般定理覆盖 | 不变 | 仍缺具体见证，OPEN |
| `Living`、`Consistent` 不成立 | `Desync` | 未证明是事实失步 | `Consistent` 依赖外部给定的读法 `ref`，读法给错时会误报 |

### 5.8 三个问题

| 修改 | 可靠性 | 识别能力 | 证据效率 |
| --- | --- | --- | --- |
| `Origin` 取代 `own` | 消除一类错误的 `Secure` | `borrowed` 由 `Secure` 变为失步 | 不需要新的证据，来源本来就登记在执行中 |
| 归属与读取完成性分开 | `fair_core` 不减弱 | `early` 由 `Unsettled` 变为失步 | 不再要求读完，`prompt` 变为安全 |
| `Fair` 与 `ActualDesync` | 双向，条件见 5.3 | 不靠扩大 `Unsettled` 换取可靠性 | 响应开始时即可确定 |

**旧接口 `TRFace` 没有修改**，它对上述执行仍给出旧结论。旧接口的 `Secure` 要与 `Agreed`、`Fresh` 同时成立，才推出没有事实失步（`TRActual.secure_actual`）；事实层面的结论应引用 [`TRPublic`](sd2-vi-2.md)。

## 六、`Living` 与 HTTP/2 的提前响应

RFC 9113 §8.1 允许服务端在请求传完之前写出完整的最终响应，再以 `NO_ERROR` 重置流。检验结果：

- 这次执行满足统一核心，两端都认为响应完整（`TRStreams.early_fine`）。
- 如果把这个重置登记为“放弃事务”，`Living` 就没有相应的阶段（`TRStreams.as_given_up`）。
- 如果客户端因此把已完整的响应当作残缺，统一核心不成立（`TRStreams.dropped_answer`）。这符合规范：客户端不得因此丢弃响应。

所以问题在于**登记方式**：这个重置停止的是请求方向的传输，不是对响应的放弃。这不能说明 `Living` 本身误拒合法的 HTTP/2 执行，也没有理由增加 `Finished → Stopped`。本阶段没有修改 `Living`。

## 七、适用条件

| 定理 | 条件 |
| --- | --- |
| `TRHop.hop_is` | 一条 HTTP/1.1 连接，请求读取规则满足 `QABound.Solid` |
| `TRNumber.hop_safe` | 另要求客户端没有丢弃多余内容 |
| `TRAcross.safe_core` | 一条下游、任意多条上游连接；每条连接响应边界一致且没有丢弃内容；代理自己的请求编号不与事务编号重复；状态码不小于 100；下行读取规则满足 `TRStand.Stops` |
| `TRActual.fair_core` | 一条下游、任意多条上游连接；上下行读取规则满足 `QABound.Solid`，下行另满足 `TRStand.Stops`；不涉及 `own`，也不要求读完 |
| `TRActual.secure_actual` | 与 `safe_core` 相同 |
| `TRFound.fair_is` | 与 `fair_core` 相同，另要求上行没有丢弃内容，且满足 `TRFound.Placed` |
| `TRCause.fair_right` | `Fair`，且下行没有丢弃内容 |
| `TRStreams.streams_core` | HF-X 的 HTTP/2 单条连接执行 |

`TRStand.Stops` 要求：读取规则越过的内容，只能是一个被拒绝的请求的剩余部分。标准规则满足它（`TRStand.stops_std`）。

## 八、没有证明的内容

- **标准 HF-X 执行不总满足响应边界一致（SD2-F21、F25）。** 本文写成时，`TRHop.Wire` 登记的是生成的长度，会误报关闭定界的截断响应 `HFXOctetsEx.cut_short`。现已改为比较实际作出的承诺，误报消除（`TRCommitEx.cut_fine`）；修订后标准执行仍有真实的不一致（`TRBlindEx.blind_ends`）。见 [`sd2-vi-2.md`](sd2-vi-2.md) 第二、三节。
- 响应边界不一致之后，现有条件是否总会在下一次读取时报告错误。
- 完整代理上，统一核心能否反过来推出下行的 `Living` 与 `Consistent`。目前恢复的 HTTP/1.1 结论到每条连接的四项条件、`GivenBack` 与 `FinalToo` 为止（`TRFound.fair_old`）。
- 客户端丢弃过内容的执行，还没有事实层面的确定结论。
- 对任意可达执行，`Fair` 的完整判定算法。现有的 `TRCheck.fairb_right` 只是充分检查。
- `TRFound.Placed` 在所有执行上是否成立。反向结论已有不需要它的形式（`TRPublic.public_is`）。
- `own` 取任一固定值时，请求足够多的执行是否都有同样的反例。只证明了 `own = 0` 的情形；一般可用的条件是 `Apart`。
- 代理声明为自产或替代的内容，事实层面也只按声明记录，其真实来源没有独立验证。
- HTTP/2 的检验不含代理、CONNECT 与离开 HTTP，也没有接入响应的真实来源（P3c）。F308 仍然开放。
- HTTP/3 还没有检验。`k_line` 假定同一条线上的单位有次序，这一点在 HTTP/3 的每个流内应当成立，留给 SD-2.0-VIII。
- 这里没有对任何真实软件下结论。

## 九、裁决与登记的问题

1. 是否采用 `TRCommon.Core` 作为 SD 2.0 三层结构中的第一层。已批准作为主候选，继续用 HTTP/2 与 HTTP/3 检验；不冻结。
2. 是否把“响应边界一致”补进 HTTP/1.1 实例的 `Secure`。已裁决补入；以修订后的 `Ends_` 放在 `TRActual.InStep` 中。
3. 是否让 HTTP/1.1 的公开接口改用 `Origin` 与 `Fair`。已批准迁移；新接口是 `TRPublic`，待评审，不是稳定基线。

登记的后续整改，结果见 [`sd2-vi-2.md`](sd2-vi-2.md)：

| 编号 | 内容 |
| --- | --- |
| F19 至 F24 | 审计 `Placed`；迁移公开接口；响应边界一致性；事实提取与 `Known`；自产与替代的可信边界；正反回归 |
| F25（P0） | 区分生成终点、通信承诺的终点与接收方确认的终点；补入 `cut_short` 回归 |
| F26 | 收紧统一核心各定理的公开解释（本文已改）；审计 `k_life` 的作用域（转入 SD-2.0-VII） |
| F27 | 补齐旧公开接口安全保证的全部前提 |
