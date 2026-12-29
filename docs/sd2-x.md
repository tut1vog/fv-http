# SD-2.0-X：独立验证

**状态：进行中，SD 2.0 保持候选。** 本阶段不再扩充候选定义，只检验它，并按独立的通信事实修订。这里没有对任何真实软件下结论。

`V(e)` 指执行 `e` 的事实违反核心 `TRCommon.Core`；`D(e)` 指独立于核心定义的实际失步。

| 命题 | 内容 | 状态 |
| --- | --- | --- |
| A 历史覆盖 | 有独立依据的历史失步都满足 `V` | 由另一条线进行 |
| B 违反可靠性 | `V(e)` 推出 `D(e)` | 已知误判都已修订；对第三节列出的执行域，核心的每一种具体违反都直接构造出具体的失步（SD2-F52，见第五节） |
| C 安全充分性 | `D(e)` 推出 `V(e)` | 已知两处漏判都已修订；对同样的执行域已证明 |

三个版本的九种代理组合都在 B、C 的结论之内（第九节、第十二节）。正式定义见 [`sd2-definition.md`](sd2-definition.md)，适用范围与证明强度见 [`sd2-scope.md`](sd2-scope.md)。

`Core` 是描述性的失步定义。`Core ∧ Known ∧ Justified` 是预防性条件：违反它可能只是来源不完整或依据不足，不能据此说发生了失步。

## 一、F45：先宣告完整，后得知结束

**结论：原来的定义在这里误判。** 原因在 HTTP/3 的事实提取，不在核心条件。已修订事实提取。

执行 `TRFin.late3` 与正常执行 `TRVia3Ex.replies3` 只差两个事件的先后：服务端写完响应并结束流，客户端读完全部内容，先宣告响应完整，再得知流已结束。

| 检查 | 结果 | 定理 |
| --- | --- | --- |
| 完整代理执行可达 | 是 | `TRFin.late3_run` |
| 传输事件、两条上游连接、代理的选择与给出 | 与正常执行逐项相同 | `TRFin.late3_same` |
| 宣告时已读到的八位组 | 等于服务端写出的全部 | `TRFin.late3_not` |
| 响应归属 | 正确 | `TRFin.late3_not`（`InStep3`） |
| 宣告时服务端是否已结束 | 是，`Wrong_done` 不成立 | `TRFin.late3_not` |
| 宣告时是否有依据 | 否，`Justified3` 不成立 | `TRFin.late3_not` |
| 协议状态 | 没有重置、取消或切换；传输状态由相同的传输事件决定，与正常执行相同 | `TRFin.late3_same` |
| 原来的事实提取 | 核心不成立 | `TRFin.placed_out` |
| 修订后的事实提取 | 核心成立，来历已知 | `TRFin.late3_right` |

对任意 HTTP/3 连接执行，交换这样相邻的两个事件，传输事件都逐个不变，执行仍可达（`TRFin.noticed_late`）。所以凡是由发送、读取、结束、重置和归属决定的错误，两条执行要么都有，要么都没有。

### 误判的原因

原来的提取让流的结束另占一个位置：写方登记到 11，还没有得知结束的读方登记到 10，两项完整声明冲突。这个差别只表示读方是否得知结束，不表示消息边界不同。它把依据写成了边界。

### 修订

完整的消息到最后一个八位组为止，两端都不再计入结束。得知与否由 `Justified3` 单独检查。

| 情形 | 核心 | 依据 | 定理 |
| --- | --- | --- | --- |
| 得知结束后宣告 | 成立 | 有 | `TRConn3.conn3_core`、`TRJust.just_core` |
| 全部读完、对端已结束，尚未得知就宣告 | 成立 | 没有 | `TRFin.over_core`、`TRFin.late3_right` |
| 对端尚未结束就宣告，此后恰好在那里结束 | 成立 | 没有 | `TRJustEx.then_right` |
| 宣告后对端继续写出这条响应 | 不成立 | 没有 | `TRJustEx.then_ended`、`TRConn3.short3_out` |
| 宣告后对端未结束就重置 | 不成立 | 没有 | `TRJustEx.then_ended`、`TRConn3.early3_out` |

帧的切分不同此后不再计入，见第二节。修订后，两端读法一致时核心成立的充要条件是：每项过早的宣告都恰好说中，也没有被对端放弃（`TRJust.core3_is`）。

**第三种情形，用户已裁决：不算失步，只算缺乏依据。** 宣告时没有依据，后来的事件可以确认边界一致，不能追溯地使它获得依据。`Justified` 保留为独立的预防性性质，不并入核心。

受影响的已有定理：`TRConn3.early3_out` 现在只涉及重置；`TRJust.ended_same` 不再成立，由 `TRJust.given_same` 代替；`TRJustEx.four_ways` 的第四种组合改用继续写出内容的执行。其余结论保持。

## 二、审查结果与修订（X-B、X-B2）

`D(e)` 的定义见 [`sd2-desync.md`](sd2-desync.md)。它按行为陈述，不引用核心。用户已批准下面三项修订，均已实施。

| 发现 | 类型 | 修订 | 改动位置 |
| --- | --- | --- | --- |
| 源站写出 103 与 200，代理取用 103，却给出最终响应（`TRKindEx.turned_kind`） | 误判 | 从核心删去 `k_kind` | 核心 |
| HTTP/3 两端对帧的切分不同，消息的起点、终点、完整与种类都一致（`TRDesyncThree.cuts_apart`） | 误判 | 帧的登记不再是失步事实 | HTTP/3 事实提取 |
| 源站空闲超时的 408，被代理当作对某个请求的答复给出（`TRKindEx.idle_astray`） | 漏判 | `k_cross` 补一句：已知没有请求的响应，不得制成答复 | 核心 |
| HTTP/3 服务端先写完响应，客户端之后才写请求，并把它读作答复（`TRDesyncThree.ahead1_astray`） | 漏判 | 开始写响应时没有读到请求的，登记为没有请求的响应 | HTTP/3 事实提取 |
| 读取方已承诺的消息长度与实际不符，但还在等待（PH-06） | 漏判 | 承诺登记为一条完整声明，由现有 `k_line` 判断 | HTTP/1.1 事实提取，请求方向 |

核心现在有五项：`k_line`、`k_answer`、`k_cross`、`k_stray`、`k_out`。`k_life` 已按用户 2026-12-29 的裁决移出，见第十一节。项数与划分不是固定结构，以后仍可按独立的通信事实修订。

- **删去 `k_kind` 的理由。** 那条执行两侧连接的边界与状态一致，响应也取自为该请求产生的响应；错的是内容转换，不是事务解释。独立的检查 `TRCommon.Kinds` 保留，它仍能识别这条执行。
- **加强 `k_cross` 只针对已知没有请求的响应。** 两种来源事实都没有时，不能得出违反（`TRCommon.unknown_free`）。
- **合法复用的位置。** `TRCommon.Core_` 以授权关系 `May r q` 为参数，与 `D(e)` 的 `Desync_` 对应；没有授权时它就是 `Core`（`TRCommon.owed_none`）。现有执行语义没有缓存与请求合并。
- **帧的事实没有删去。** `TRConn3.Cuts3` 保留每一帧的范围，供其他检查使用；上面第二条执行在它上面仍可识别（`TRExact3.recut_right`）。
- **HTTP/3 上先于请求的响应。** 它在核心层面由 `k_stray` 与 `k_cross` 判断，没有新增分量（`TRExact3.ahead1_seen`）。遵守 QUIC 的客户端若尚未创建该流，这种情形不会发生（RFC 9000 第 19.8 节）；执行语义没有打开流的动作，所以没有排除它。

**“符合协议但仍归属失步”。** 空闲 408 与请求在途中相遇时，两端都可以遵守各自的规则，结果仍是归属失步。这里只证明了该执行在 HF 的代理执行 `BRun` 中可达；`BRun` 不等于全部 RFC 要求，所以不能据此说它完全合规。这一结果由 HS 线另行登记。

## 三、核心与失步等价的范围

| 执行域 | 前提 | 定理 |
| --- | --- | --- |
| HTTP/1.1 单条连接，不含承诺 | 读取规则满足 `Solid` | `TRDesync.core_is_no_desync` |
| HTTP/1.1 单条连接，含请求方向的承诺 | 同上 | `TRPledge.pledged_core` |
| HTTP/3 单条连接 | 同一段头部只解码出一种结果；宣告完整后不在该流上再读；写出的帧不为空 | `TRExact3.exact3` |
| HTTP/1.1 单条连接，来源取自生成事件，任意次序作答，含承诺 | 读写与作答规则满足 `Plain_`，见第四节 | `TRMade.formal_exact` |
| 上游为任意次序作答的 HTTP/1.1，下游为 HTTP/1.1 或 HTTP/3 的代理 | 上游规则满足 `Plain_` 与 `Telling`；下游的前提同最后一行 | `TRMadeVia.made_exact` |
| 两侧都是 HTTP/1.1 的代理，修订核心与承诺同时采用 | 下游读取规则满足 `Solid`、`Moves`、`Stops`，上游读取规则满足 `Solid`；任意代理程序 | `TRKindEx.joint_exact` |
| 同上，HF-X 的标准规则 | 无额外前提 | `TRKindEx.revised_exact` |
| 下游与上游各为 HTTP/1.1 或 HTTP/3，共四种组合，HTTP/1.1 一侧用标准规则 | HTTP/3 一侧满足上面单条连接的三项；下游为 HTTP/3 时，代理给出的每条响应都对应一个请求 | `TRDesyncPair.four_exact` |

- **证明强度。** 表中的结论都是“核心成立当且仅当没有失步”，即 `Core ⇔ ¬Desync`。证明不使用排中律，由此直接得到的是 `¬Core ⇒ ¬¬Desync`（`TRDesync.violation_real`），不是 `¬Core ⇒ Desync`。接受排中律或 `Desync` 可判定时两者相同，这里两者都没有证明，也没有假定。含边界承诺时尤其不能预先假定可判定：承诺量化了任意读取规则下未来可能的执行。反方向没有这个问题：有失步时核心不成立，是直接的结论。
- **两项修订的联合等价（SD2-F49）** 由 `TRKindEx.joint_exact` 给出，不再是两条分开的结论。
- **这些前提不预设安全。** `Solid` 要求成功读取请求时有消费进展，读取头部时输入非空；`Moves` 与 `Stops` 约束读取规则如何前进与停止；HTTP/3 的三项都只说一端自身。没有一项说两端边界、归属或状态一致。
- **“给出的响应都有对应请求”在 HTTP/1.1 下游不是前提。** 它在每个执行中都成立（`TRKindEx.labelled_all`、`TRDesyncPair.one_labelled`）。HTTP/3 下游仍需要它：它排除代理在流上还没有读到请求任何内容时就给出响应（`TRDesyncPair.three_labelled`）。
- **承诺只由读取方决定（SD2-F48）。** 终点的唯一性须对任何客户端、对服务端看来相同的任何历史都成立；只因当前客户端恰好写完而剩下一个终点，不算承诺（`TRPledge.fenced_free`）。上面的等价在这个更严格的定义下证明。
- **承诺依赖读取规则。** 核心在这里对读取规则与事件一起求值；只看事件列表不能判断（`TRPledge.same_events`）。与 HF 对接时，输入是完整的差分执行：五条基本读取规则、头部规则、两端配置与事件历史。

### 九种版本组合的复验（SD2-F50）

修订后，下列结果全部重新通过，陈述见 [`sd2-ix.md`](sd2-ix.md) 与 [`sd2-origin.md`](sd2-origin.md)。

| 结果 | 变化 |
| --- | --- |
| 归属的充要条件、错误识别与因果归属（`TRBackKinds.pairs_is`、`pairs_exact`、`pairs_wrong`、`pairs_twice`、`pairs_right`） | HTTP/1.1 改用含承诺的提取，HTTP/3 改用新的提取。`pairs_exact` 现在也报告已知没有请求的响应 |
| 每种组合的正反可达执行（`TRBackEx.nine_played`、`TRSecure.nine_secure`、`TRNineEx.nine_fine`、`TRNineEx.nine_bad`） | 结论不变 |
| HTTP/2、HTTP/3 的空闲 408（`TRVia2Idle.idle2_stray`、`TRVia3Idle.idle3_stray`）与 `TRLinkedEx.idle_passed` | 原来是“核心成立，来源未知”，现在核心不成立：执行中已知它没有请求 |
| HTTP/3 上游，响应先于请求被给出（`TRWhoseEx.ahead_astray`） | 原来是“核心成立且来历已知，但给出时没有依据”，现在核心不成立 |
| HTTP/2 或 HTTP/3 上游，一致时代理给出响应的当时已有归属依据（`TRWhoseEx.step_grounds`） | 新增。HTTP/1.1 上游不在其中，它的归属规则与连接事实没有一般对应 |

### 等待阶段（PH-06）

用户裁决：单纯等待不构成失步，已形成不相容的边界承诺才构成。见 [`sd2-desync.md`](sd2-desync.md) 第四节。历史见证中的读取规则若从不取走请求，就没有承诺，不能据此认定漏判。

## 四、响应来源改用生成事件（SD2-F51）

以前 HTTP/1.1 的来源由写出次序推出：第 i 个写出的答复就算第 i 个请求的答复。服务端打乱次序时，来源随之登记错，PH-42 因而漏判。现在来源只取自生成事件 `HXOrder.Made`，执行为完整保存的 `HXOrder.oexec`，并接入边界承诺。正式的事实与行为为 `TRMade.Sourced_` 与 `TRMade.deeds_o`。

| 要求 | 结果 | 定理 |
| --- | --- | --- |
| `Answers` 与 `Stray` 取自 `Made`，客户端的归属取自读取事件 | 响应写在第几轮不参与来源的提取 | `TRHistOrder.Sourced`、`TRHistOrder.deeds_s` |
| 按次序作答时，新旧提取等价 | 两种提取的事实与行为逐项相同，承诺也相同 | `TRMade.in_order_same`、`TRMade.in_order_deeds`、`TRMade.same_rule` |
| 允许乱序时重新验证 | 任意次序规则下，核心成立当且仅当没有失步 | `TRMade.sourced_exact`、`TRMade.formal_exact`、`TRMade.oexec_exact` |
| 提前响应不丢失 | 尚无日志项时，来源取服务端正在读取的请求起点；读完后日志中的起点与它相同 | `TRHistOrder.source_kept`、`TRMade.early_same` |
| 来源的前缀保持 | 已确认的归属在执行延长后仍成立，且仍是唯一的来源，也不会变成“没有请求” | `TRMade.source_kept_on`、`TRMade.source_one`、`TRMade.source_settled` |
| PH-42 在正式接口中的判定 | 核心不成立，是归属失步；按写出次序提取时核心成立 | `TRMadeVia.crossed_formal` |
| 永久回归 | 按写出次序提取会漏判，保留为反例 | `TRHistOrder.place_blind` |

- **范围。** 任意头部规则、任意次序规则、任意两端配置。读写与作答规则须满足 `TRMade.Plain_`：请求、响应与取走的内容不为空，读取头部时输入非空。HF 的标准规则满足它（`TRMade.plain_std`）。新旧等价、前缀保持与唯一性另需 `TRMade.Telling`，只约束服务端的读取：停止后不再取走内容，没有请求的日志项不占内容，拒绝或跳过时确有输入或不再继续（`TRMade.telling_std`）。这些前提都不涉及归属与边界一致。
- **代理的上游一侧。** 可按任意次序作答的 HTTP/1.1 服务端是合格的上游（`TRMadeVia.up_made`），下游为 HTTP/1.1 或 HTTP/3 时，整个执行的核心成立当且仅当没有失步（`TRMadeVia.made_exact`，前提同第三节）。PH-42 出现在代理后面时，无论代理怎样处理那条响应，整个执行的核心都不成立（`TRMadeVia.crossed_behind`），这样的执行存在（`TRMadeVia.crossed_reached`）。
- **没有覆盖的。** 代理的下游一侧仍按次序作答。承诺的定义对 `loosen` 后的作答规则求值，即后续中允许服务端给出任何答复；它与按标准作答规则求值的 `TRPledge.Pledged` 是否相同没有证明，`TRMade.same_rule` 中的承诺用的是后者。
- **证明强度。** 具体的违反与具体的失步已互相构造（`TRBreach.formal_breach`），见第五节。

## 五、违反与失步互相构造（SD2-F52）

`TRBreach.Breach` 逐项列出违反核心的具体事实：同一位置的两个声明不合、响应归属不同的请求、转交了没有请求的或为别的请求产生的响应，等等。对任何事实集合，核心成立当且仅当没有这样的违反（`TRBreach.breach_free`）。

| 执行域 | 结论 | 证明强度 | 定理 |
| --- | --- | --- | --- |
| HTTP/1.1 单条连接，任意读取规则与次序规则，含承诺 | 具体违反 ⇔ 具体失步 | 构造性 | `TRBreach.breach_exact`、`TRBreach.wire_breach`、`TRBreach.formal_breach` |
| HTTP/3 单条连接 | 同上，前提见第六节 | 构造性 | `TRBreach3.breach3_exact` |
| 代理，两侧各为 HTTP/1.1 或 HTTP/3 | 同上 | 构造性 | `TRBreachVia.breach_whole`、`TRBreachVia.whole_breach`、`TRBreachPair.four_breach` |
| 从“核心不成立”得到具体违反 | 事实可列举时成立 | 需要前提 | `TRBreach.listed_core`、`TRBreach.formal_real` |

- **最后一行为什么需要前提。** `¬Core` 只说不可能没有违反。要找出是哪一个，必须能逐一检查事实。HTTP/1.1 上的读写事件都可列举；另有两类事实没有假定可判定：响应的可能边界要判定响应语法，请求的边界承诺对任意读取规则下的所有后续执行作量化。`TRBreach.formal_real` 把这两项写成前提，HTTP/3 与代理上没有给出对应的定理。
- **因此可以回答的。** 违反的种类决定失步的种类：边界声明不合得到报文、归属或状态失步，归属不同得到归属失步，转交错误得到代理的归属失步。五项之外的 `Life` 不再是违反的一种，见第十一节。
- **范围（部分完成）。** “具体违反 ⇔ 具体失步”已对上表各域证明。从“核心不成立”得到具体违反，目前只有 HTTP/1.1 的 `formal_real`；其余各域未证，不影响核心与失步的等价。

## 六、HTTP/3 前提的逐项审计（SD2-F53）

| 移除的前提 | 等价是否仍成立 | 失败的性质 | 能否由更基础的规则推出 |
| --- | --- | --- | --- |
| `One_way`：一段头部只解出一个结果 | 否，`TRWay3.twice_out` | 核心不成立而没有失步，是 D 漏掉的行为，见下 | 不需要它：可换成 `TRWay3.All_put` |
| `Done_then`：宣告完整后不再读 | 否，`TRWay3.after_out` | 同上 | 能：先得知结束才宣告，且不读空帧（`TRWay3.done_from`）；也可换成 `TRWay3.All_put` |
| `Full_frames`：写出的帧不为空 | 否，`TRWay3.empty_out` | 核心成立而有状态失步，是事实提取不足：零长度的报文没有位置可供比较 | 能：写出的内容符合帧格式即可（`TRWay3.full_from`） |
| `Given_labelled`：代理给出的响应确为该请求产生 | 对原来的 D 只证明了保留前提的情形，没有给出可达反例 | D 在内部不一致：同一条响应既记为没有请求，又记为转交给该请求 | 改用 `TRBreachVia.Told` 后不需要；已按裁决采用，见第八节 |

- **前两项的反例都在一种情形里。** 只要写出的帧都属于报文、头部的含义由写方给出（`TRWay3.All_put`），读方无论怎样自相矛盾，都会与写方的报文冲突，直接得到失步（`TRBreach3.self_put`、`TRWay3.exact_all`）。反例只出现在读方把写方**没有当作报文写出的内容**读成报文时。
- **宣告完整后继续读取。** 读的是写出的报文时，过早宣告本身就是报文失步，不需要 `Done_then` 来排除。
- **方向。** 从失步得到违反只用到 `Full_frames`；另两项只在从违反得到失步时用到。

### 核心与 D 都不反映的执行

`TRWay3.ghost_unseen`：服务端只写未知类型的帧，客户端把同样的八位组读成一条完整的响应，并当作自己请求的答复。三项前提全部满足，执行可达，而核心成立，原来的 D 也不报：两边都只比较“写出的报文”与“读到的报文”，写方这里没有报文。裁决与修订见第七节。

## 七、无来源消费（SD2-F54）

**裁决。** 参与方把对端从未作为报文写出的单位，实际当作 HTTP 报文的一部分来消费，属于失步，归入报文实例一类。读到无效数据而没有形成 HTTP 解释，不算；读到的内容值被改动，通常属于内容完整性。

单位指有传输位置的八位组，不按内容值比较。定义为 `TRUnits.D_unsourced`：某一端在一个事务的报文里取用了某个单位，而它的对端没有把这个单位放进任何报文。修订后的 D 是 `TRUnits.Desync_u`：原有四类不变，报文实例一类加上它。

| 情形 | 判定 | 依据 |
| --- | --- | --- |
| 对端完全没有写过的八位组 | 执行中不出现，由传输契约保证 | HF-X 的 `HFXH2Free.read_octets`、`HFXH3Free.read_octets` |
| 对端写了，但不在任何报文里，读方当作报文 | 失步 | `TRUnits3.ghost_out`（HTTP/3）、`TRUnits2.ghost2_out`（HTTP/2） |
| 单位相同，读方得到的内容值不同 | 不因此失步，判定与读对时相同 | `TRUnits3.misread_same`、`TRUnits3.other_text` |
| 把响应归到另一条流 | 单位有来源；是归属失步，不是这一类 | `TRUnits2.refiled_sourced` |
| 代理转换、解压、自产内容 | 每条连接只与本连接写出的单位比较；跨连接的来源由 `Passed`、`Behalf` 判断 | 定义如此 |
| HTTP/1.1 连接上客户端读到的内容 | 都有来源 | `TRUnits1.sourced1` |

**见证。** HTTP/3：客户端发出请求；服务端在同一条流上写一个未知类型的帧，共 10 个八位组，然后结束流；客户端把这 10 个八位组读作 HEADERS 与 DATA，得到一条完整响应，用来答复自己的请求。HTTP/2 的见证相同，只写一个八位组。二者都是模型中的执行，不表示任何真实软件会这样。

**核心能否表达。** `k_line` 不能：它比较两个声明怎样划分报文，而“这里没有报文”不是一种划分。`k_stray` 能：对端没有放进报文的单位登记为 `Stray`，读方把它归入某个事务就是违反。所以核心的条件不变，只增加事实（`TRUnits.With_units`）。加入之后，违反与失步互相构造，核心成立当且仅当没有失步（`TRUnits.units_exact`、`TRUnits.units_core`；HTTP/3 为 `TRUnits3.src3_exact`，前提同第六节；HTTP/2 为 `TRUnits2.src2_exact`，没有前提）。

**经过代理。** 每条连接上，读者取用的单位只与同一条连接上对端写出的单位比较，代理按自己的写法转交已收到的报文不受影响。整个执行有无来源消费，当且仅当某条连接上有（`TRUnitsPair.unsourced_split`）。HTTP/1.1 与 HTTP/3 的四种组合上，加入这类事实后，违反与失步仍互相构造，核心成立当且仅当没有失步（`TRUnitsPair.four_units`、`TRUnitsPair.four_units_core`；前提与 `TRBreachPair.four_breach`、`TRDesyncPair.four_exact` 相同）。HTTP/1.1 一侧不登记这类单位，因为那里取用的内容都有来源。可达的见证：代理用 HTTP/3 发出一个自己的请求，把服务端没有写在任何报文里的八位组当作响应；各连接上原有的失步定义都不报，新的定义报失步，核心不成立（`TRUnitsPair.behind_out`）。这个见证没有把该响应转交给客户端。

**不可修复。** 消费的当时，单位是否有来源就已确定，后来写出的内容不改变它（`TRUnits3.unsourced_then`、`TRUnits2.unsourced2_then`）；执行延长后失步仍在，核心仍不成立（`TRUnits3.unsourced_stays`、`TRUnits2.unsourced2_stays`）。在 HTTP/3 上，没有无来源消费，当且仅当每个被取用的单位在取用时已由对端写在报文里（`TRUnits3.all_sourced`），与裁决给出的条件一致。两端对帧的认定一致时没有无来源消费（`TRUnits3.sound_sourced`、`TRUnits2.same_sourced`）。

## 八、响应先于请求（SD2-F53）

**裁决。** 响应产生时没有对应请求，登记为 `Stray`，这本身不是失步；到达而没有归入事务，也不是。客户端把它用作答复，或代理把它用来答复下游请求，才是归属失步。随后出现在同一条流上的请求不能补上来源。

| 要求 | 结果（HTTP/3） | 定理 |
| --- | --- | --- |
| 仅生成或到达时不产生归属失步 | 两端其余行为合规时，核心成立当且仅当这种响应没有被使用；见证中请求已到、响应已到、首帧已读，仍无失步 | `TRAhead3.unused_fine`、`TRAhead3.held_fine` |
| 首次使用时两边同时识别 | 使用前核心成立且无失步，使用的那一步起核心不成立且有归属失步 | `TRAhead3.first_use`、`TRAhead3.taken_astray` |
| 不可修复 | 任何后续都保持归属失步 | `TRAhead3.attributed_stays` |
| 合法的提前响应 | 服务端读到请求的一部分后作答，请求内容仍在途中：核心成立，无失步；此后来源不变 | `TRAhead3.early_fine`、`TRAhead3.asked_stays` |
| 后来的请求不追溯改变来源 | 登记为没有请求的响应一直如此 | `TRConn3.unasked_stays` |

- **为什么首帧已读仍不算使用。** 客户端尚未解出头部时，不知道这是哪一种报文，执行里也没有把它归入事务的事件。解出头部的那一步才是第一次使用。
- **代理。** 只有上游响应确实答复过某个请求时，才登记为它所转交的请求产生（`TRBreachVia.Told`）。没有请求的响应被转交时，按 `DA_passed_none` 判归属失步，可达见证为 `TRKindEx.idle_astray`。具体违反与失步的对应因此不再需要前提 `Given_labelled`（`TRBreachPair.four_breach`）。其他定理是否需要它，见第九节末的表。

## 九、HTTP/2 单条连接的反向验证（SD2-F46）

HF-X 的 `HFXH2Free.IRun` 允许两端各自认定每个帧是什么、属于哪条流。在它的任意事件序列上，具体违反与具体失步互相构造，核心成立当且仅当没有失步，没有其他前提（`TRFreeRun.free_exact`、`TRFreeRun.free_core`）。

| 情形 | 结论 | 定理 |
| --- | --- | --- |
| 两端对帧的认定一致，且没有响应先于请求 | 核心成立 | `TRFreeRun.free_same` |
| 客户端把响应归到另一条流 | 归属失步 | `TRFreeRun.refiled_out` |
| 客户端把响应的部分内容归到另一条流 | 报文失步 | `TRFreeRun.parted_out` |
| 客户端把两个帧读作一个，报文相同 | 核心成立，没有失步 | `TRFreeRun.recut2_fine` |

后三行的见证用占位的八位组，不是帧的线上格式；这套执行的步骤不检查格式。第四行说明帧切分不同本身不是失步。

**代理两侧。** 原来的 HTTP/2 前端与后端（`HFXH2Front`、`HFXBackH2`）让读者直接采用写者对帧的认定，单条连接上的核心因此总成立，不能用来检验反向。现在两侧都可以换成上面的自由执行（`TRFreeSide.down_free`、`TRFreeSide.up_free`）：

- 代理手中的请求，是它自己在某条流上读到的内容，不要求客户端写过这样的请求。
- 代理给出的响应与它实际写出的帧之间的关系，用任意关系 `Fit` 表示，结论对每个 `Fit` 成立。
- 这两侧本身没有前提（`dw_Good`、`uw_Good` 恒真）。

| 结论 | 范围 | 定理 |
| --- | --- | --- |
| 具体违反与具体失步互相构造 | HTTP/1.1、HTTP/2、HTTP/3 的九种组合；HTTP/3 一侧仍要求 `Good3` | `TRFreePair.nine_breach` |
| 核心成立当且仅当没有失步 | 同上 | `TRFreePair.nine_core` |
| 加入无来源消费后，前两项仍成立 | 同上 | `TRFreePair.nine_units`、`TRFreePair.nine_units_core` |

**哪些定理仍需要 `Given_labelled`。** 它说代理给出的响应都确为某个请求产生。是否需要它，取决于代理的转交行为怎样登记：

| 定理 | 转交行为的登记 | 是否需要 |
| --- | --- | --- |
| 具体违反 ⇔ 具体失步（`TRBreachPair.four_breach`、`TRFreePair.nine_breach`） | `told_all`：没有请求的响应不登记为转交给某个请求 | 不需要 |
| 核心 ⇔ 没有失步（`TRBreachCore.sides_told_core`、`TRFreePair.nine_core`、`TRFreePair.nine_units_core`） | 同上 | 不需要 |
| 核心 ⇔ 没有失步，较早的形式（`TRDesyncPair.sides_exact`、`TRDesyncPair.four_exact`） | `deeds_all`：一律登记 | 下游为 HTTP/3 时需要 |
| 同上，加入无来源消费（`TRUnitsPair.four_units_core`） | `told_all` | 陈述中仍要求，因为证明经过 `sides_exact`，不是登记方式所致。已由 `TRFreePair.nine_units_core` 取代 |

最终结论请引用 `TRFreePair.nine_units` 与 `TRFreePair.nine_units_core`。

**见证（`TRFreeOver.crossed_over`）。** 代理两侧都是 HTTP/2。

1. 客户端在流 1、流 3 各发一个请求，代理向服务端同样发出。
2. 服务端在流 1 作答，代理把这条响应读在流 3 上。
3. 代理把它当作流 3 请求的响应交给客户端，客户端读完。

客户端一侧的连接本身没有问题，但整个执行的核心不成立，是归属失步。原来的后端没有这样的执行。

## 十、`k_cross` 的独立必要性

客户端发出两个请求，代理分别在两条上游连接上转发，两条响应都正确读完；代理把第二个请求的响应交给第一个请求。这个执行可达，其余四项核心条件全部成立，只有 `k_cross` 不成立，而按 D 它是归属失步（`TRCrossOnly.crossed_only`、`TRCrossOnly.crossed_which`）。

交回正确响应的执行，所有连接上的事件与它完全相同，核心成立且没有失步（`TRCrossOnly.crossed_else`）。一般地，每条连接各自满足核心时，整体上其余四项必成立，与 HTTP 版本无关（`TRCrossOnly.cross_alone`）。所以这种错误只能由 `k_cross` 识别。

## 十一、五项核心：`k_life` 移出（用户裁决，2026-12-29）

`Life` 说：同一方在同一条线上，一个事务得到最终响应之后，不再有内容归给它。它现在是独立的性质 `TRCommon.Life`，不属于核心；`TRCommon.Core_six` 是核心加上它。

**移出的依据。** 在现有的每一种事实提取上，两者说的是同一件事：

| 事实提取 | 定理 | 前提 |
| --- | --- | --- |
| HTTP/1.1，来源取自生成事件，含边界承诺 | `TRFive.six1` | 可达执行，任意规则与次序 |
| HTTP/2，两端各自认定帧，含无来源消费 | `TRFive.six2` | 无，任意事件序列 |
| HTTP/3，含无来源消费 | `TRFive.six3` | 读到的帧不为空（`TRLife.Read_some`） |
| 任意连接加上无来源消费 | `TRFive.six_units` | 该连接上 `k_line` 推出 `Life` |
| 九种代理组合，含无来源消费 | `TRFiveVia.six_nine` | HTTP/3 一侧读到的帧不为空 |
| 上游按任意次序作答 | `TRFiveVia.six_made` | 下游连接上 `k_line` 推出 `Life` |

核心与失步的等价本身不需要“读到的帧不为空”，它只用于比较五项与六项。

**保留的反例。** 脱离执行时，五项推不出 `Life`（`TRLife.twice_life`）：一个请求有两个最终响应，两端对边界与去向完全一致。这组抽象事实不是失步（`TRTwice.twice_calm`）。

**表达能力的限制。** 在 HTTP/2 与 HTTP/3 上，同一条流的最终头部之后的内容都算作同一条响应，所以现有提取不能表达一条流上的多个最终响应。上面的等价因此不是说协议排除了这种情形。今后若扩展执行语义并发现独立的生命周期失步，要重新评审是否恢复这一项。

## 十二、九种版本组合：对应与全部前提

客户端、一个代理、任意多条上游连接的可达执行（`HFXBack.BRun`）。下游与上游各为 HTTP/1.1、HTTP/2、HTTP/3，九种组合由同一组定理给出：

- `TRFreePair.nine_breach`：核心的具体违反 ⇔ 具体失步，构造性。
- `TRFreePair.nine_core`：核心成立 ⇔ 没有失步。
- `TRFreePair.nine_units`、`TRFreePair.nine_units_core`：加上无来源消费后，同样两项。

前提按一侧列出，一种组合的前提就是它两侧前提之和：

| 版本 | 作下游 | 作上游 |
| --- | --- | --- |
| HTTP/1.1 | 代理的读取规则满足 `Solid`（取走请求必消耗内容）、`Moves`（读取只向前）、`Stops`（不跳过还没有到的内容） | 源站的读取规则满足 `Solid` |
| HTTP/2 | 无；代理给出的响应与写出的帧之间的关系 `Fit` 任意 | 无 |
| HTTP/3 | `Good3` | 每条上游连接 `Good3` |

`Good3` 是三项：`One_way`，同一个头部段没有两种解读；`Done_then`，接收方宣告消息完整之后，不再从该流的相应方向读取新的帧；`Full_frames`，写出的帧不为空。三项逐一移除，等价都不成立（第六节），其中 `Done_then` 与 `Full_frames` 可由更基础的规则推出，`One_way` 可换成 `TRWay3.All_put`。

**结论不包括的。**

- 从“核心不成立”构造具体违反。
- 一个代理同时使用几种上游版本。
- HTTP/1.1 一侧的响应来源：这组定理用按次序作答的读法。来源取自生成事件、任意次序作答的上游是另一条定理（`TRPrefix.made_told`），下游还没有对应的形式。
- 响应方向与 HTTP/3 的边界承诺。
- 转发内容是否正确，以及 HTTP/2 帧的线上格式。

## 十三、事实提取的审计

对象是九种组合所用的提取 `TRDesyncPair.facts_all`，以及加上无来源消费的 `TRFreePair.nine_facts`。

### 前缀保持

执行继续时，已有的事实原样保留。每条声明说的都是“到某一时刻为止是这样”，这个时刻不会改变；消息变长时，另外多出一条更长的声明。

| 结论 | 范围与前提 | 定理 |
| --- | --- | --- |
| 单条连接的事实只增不减 | HTTP/1.1、HTTP/2、HTTP/3，任意事件序列 | `TRPrefix.wire_keeps`、`TRPrefix.free_more`、`TRPrefix.conn3_more` |
| 代理整体的事实只增不减，含无来源消费 | 九种组合，可达执行 | `TRPrefix.nine_more`、`TRPrefix.units_more` |
| 按任意次序作答的上游也保持 | HTTP/1.1，来源取自生成事件 | `TRPrefix.made_keeps_up` |
| 具体违反与核心不成立，一经出现就保持 | 九种组合，可达执行 | `TRPrefix.nine_stays` |
| 按独立定义的失步，一经出现就保持 | 同上；HTTP/3 一侧要求 `Good3` | `TRPrefix.desync_stays` |

### 忠实性

问题是每条事实是否对应已经发生的通信。

| 事实 | 依据 | 结论 |
| --- | --- | --- |
| HTTP/2、HTTP/3 的消息声明 | 写出或读入的八位组 | 不超出这一方已写出或已读入的部分（`TRMoved.free_real`、`TRMoved.conn3_real`）；HTTP/2 上读方不超出写方已写出的部分（`TRMoved.free_written`） |
| HTTP/1.1 的响应读取 | 客户端的读取事件 | 不超出已写出的部分（`TRMoved.file_real`） |
| HTTP/1.1 的写出 | 开始写请求、生成响应 | **是承诺，不是已写出的部分。** 请求从开始写时就登记整条；有长度的响应可以比已写出的多登记一个八位组 |
| 请求的边界承诺 | `TRPledge.Pledged` | 对服务端可见历史相同的所有执行，终点唯一 |
| 响应来源，HTTP/2 与 HTTP/3 | 服务端开始写响应时，在该流上读到了什么 | 有来源则当时已读到请求，没有来源则当时什么都没有读到（`TRMoved.free_source`、`TRMoved.conn3_source`） |
| 响应来源，HTTP/1.1 | 九种组合里按响应的位置取得 | 只在按次序作答时与生成事件一致（`TRMade.same_with`）；任意次序作答时须用 `TRMade.Sourced_` |
| 代理的转交与代发 | 代理的记录事件 | 直接取自执行，不由内容推出 |

由此有三点要注意：

- **HTTP/1.1 的写出声明会早于实际发送。** 需要“已发送”的下游研究不能从这类声明推出发送事实。
- **九种组合中的 HTTP/1.1 上游只覆盖按次序作答的服务端。** 乱序作答的上游由 `TRPrefix.made_told` 单独处理，下游可以是任一版本，不要求 `Given_labelled`。
- **长度为零的消息没有位置**，提取不能表达它们的边界（第六节 `Full_frames`）。

这里没有证明事实提取完整反映了协议的全部规定，也没有证明见证中的执行会在某个软件上出现。

## 十四、尚未完成

- HTTP/2 自由执行不检查八位组是否是合法的帧，见证不是线上格式；转发的内容是否正确不在核心之内。
- 代理下游一侧为乱序作答的 HTTP/1.1。
- 响应方向与 HTTP/3 的承诺。
- HTTP/3 与代理上从“核心不成立”直接判定出具体违反的条件；HTTP/2 的对应结论。
- 混用上游版本的代理。
- 五项条件各自的必要性见证，在同一个执行域与最终事实提取上重新锁定（X-A）。
- HTTP/2、HTTP/3 同一条流上出现多个最终响应的表达能力（第十一节）。
