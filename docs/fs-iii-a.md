# FS-III-A　HTTP/3 的连接合规与多解释（FS43–FS52）

**状态：已闭合（2027-01-01）。** 评审为 A−，裁决是三项整改后闭合，FS-F11 至 FS-F13 已整改，见[第十节](#fs-f11-13)。消息部分见 [FS-III-B](fs-iii-b.md)。 登记为 [FS-S6](research-goals.md#fs-work) 的连接部分，依据是 [FS-I-A 的十项裁决](fs-i-a.md#rulings)，其中 D8 维持不变。冻结的 SD 与 HF 都没有改动，总裁决不变。

**本阶段得到什么**

1. HTTP/3 有了客户端与服务器各自的合规入口（`FSH3Local.EndConf`），只看一端自己的事件，并且对执行的每个开头都成立（`FSH3Conf.conf_front`）。原有的 `HSH3Fit.H3Fit` 要求两端都已读到 SETTINGS，更早中断的连接不在其中（`FSH3Runs.unread_conf`）。
2. 两端分别合规，就能推出双方对单元和字段的理解一致，不需要关于 SETTINGS 的附加前提（`FSH3Conf.conf_consistent`）。
3. 服务器何时可以作答的四种候选已接入联合执行，并且严格嵌套（`FSH3Runs.timing_chain`）。
4. “提前响应不依赖未收到的内容”写成了两条执行之间的比较（`FSH3Early.Independent`）。它**不能**写成单条执行的性质（`FSH3Peek.no_trace_property`），所以不在合规定义里，要对服务器单独证明。单次连接“来自某个独立的服务器”总是成立，不增加任何信息（`FSH3Serve.conf_served`）。
5. 合规不蕴含事务归属：同一条合规连接上，来源或使用任一项出错都会失步（`FSH3Use.conf21_open`）。
6. 发现 SD 2.1 与 G-字节、G-流之间的一处不相容：请求流上只到达了未知类型的帧时，服务器即使在正确的流上、为正确的请求作答，只要客户端使用了这个响应的字节，SD 2.1 仍判为失步（`FSH3Use.ahead_astray`）。G-读取与 G-解码没有这个问题（`FSH3Use.read_fine`）。

## 一、盘点：原来有什么，缺什么（FS43）

| 层次 | 已有定义 | 内容 |
| --- | --- | --- |
| QUIC 流上的字节 | `HFXH3Free.XRun` | 写出、到达、读取、QPACK 操作、FIN、RESET、STOP_SENDING、放弃连接、关闭。双方各自陈述读写的含义 |
| 加上消息声明 | `HFXH3End.CRun` | 得知流结束（`CEnd`），宣布消息完整（`CDone`） |
| 加上响应来源 | `HXMade3.MRun` | 每个响应为哪个请求而作，每一帧属于哪个响应 |
| 加上客户端使用 | `TRMade3.WRun` | 每个字节用于哪个请求 |
| 两端的角色 | `HFXBudget.H3Budgeted`、`HSH3Fit.H3Fit` | QPACK 两个方向的义务、单一控制流、SETTINGS 的取值 |

| 缺口 | 本阶段的处理 |
| --- | --- |
| `H3Fit` 对执行的开头不封闭 | 已补：`EndConf` 对每个开头都成立 |
| 流的方向与编号没有检查（HSD-H3-09：服务器发起双向流） | 已补 |
| 帧与流的搭配、SETTINGS 的位置与次数、关键流不得关闭、GOAWAY | 已补 |
| 应用处理不是事件 | 已补：`FSH3Stage.SApply`，见第四节 |
| FIN、RESET、STOP_SENDING 没有到达事件；流的创建只能从字节到达看出来 | **仍是缺口**。只用空的 STREAM 帧或 RESET 打开的流不算打开，这使 G-流比 QUIC 允许的略窄 |
| 一次写出就是一个完整的帧 | **仍是缺口**。只写出半个帧的客户端无法表示；只到达半个帧可以表示 |
| 何时可以宣布消息完整（HSD-H3-G5） | 没有写进连接合规；裁决后由 [FS-III-B](fs-iii-b.md#g5) 的正式入口加入 |
| 消息中帧的次序与消息格式（HSD-H3-08） | 已由 [FS-III-B](fs-iii-b.md#二消息合规fs54) 处理 |
| 服务器推送、CONNECT、0-RTT、错误码 | 不在范围内 |

## 二、连接执行与来源执行（FS44）

| 方向 | 结论 |
| --- | --- |
| 来源 → 连接 | 每次来源执行之下都有一条连接（`FSH3Src.down_`） |
| 连接 → 来源 | 每条连接都可以配上任何来源登记，响应帧也可以任意归组（`FSH3Src.up_`、`FSH3Use.conf21_onto`） |
| 合规 | 只由连接决定，同一连接上的全部来源执行同时合规或同时不合规（`FSH3Src.conf_fibre`） |

所以这是一个满射，不是一一对应。投影丢失五件事：帧属于哪个响应，响应为谁而作，何时生成，哪些响应没有写出任何内容，以及客户端怎样使用字节。这些信息确实影响裁决：同一条连接上有的来源执行没有失步，有的有（`FSH3Use.conf21_open`）。

反过来，连接能说明来源的哪一部分也已确定。一条在 G-字节 下合规的连接，在 G-读取 下也合规，当且仅当存在一种来源登记，使每个响应都为本流的请求而作，并且生成于读到该请求之后（`FSH3Src.read_iff`）。

## 三、每一端的合规（FS45、FS49）

`FSH3Local.EndConf v r cfg w` 判断端 `w`。`v` 是规范等级，`r` 是作答时刻的读法（只约束服务器，`FSH3Local.client_any`），`cfg` 是两端各自宣告的 QPACK 上限。

| 内容 | 条文 | 等级 |
| --- | --- | --- |
| 各类流由谁打开、编号范围；服务器不打开双向流 | [9000 §2.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-2.1)、[9114 §6.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-6.1) | MUST |
| 服务器不在还没有打开的请求流上发送 | 9000 §3.2、§19.8 | MUST |
| 只有一条控制流，首帧是 SETTINGS，之后不再出现 | 9114 §6.2.1、§7.2.4 | MUST |
| 本端先写出自己的 SETTINGS，再写消息帧 | 9114 §7.2.4.2 | 模型细化，见下文 |
| SETTINGS 没有重复或禁用的标识符；发送方遵守读到的取值 | 9114 §7.2.4，[9204 §5](https://www.rfc-editor.org/rfc/rfc9204.html#section-5) | MUST |
| 帧只出现在允许的流上，读到不允许的帧不继续处理 | 9114 §7.2 表 1 | MUST |
| 控制流与两条 QPACK 流不关闭、不重置、不要求对端停止 | 9114 §6.2.1，9204 §4.2 | MUST |
| GOAWAY 的标识符种类正确、不增大；客户端读到后不再开始新请求 | 9114 §5.2 | MUST |
| QPACK 两个方向的全部义务；读到 SETTINGS 之前只用静态表 | 9204 §2.1、§2.2、§3.2.3 | MUST |
| 放弃一条流后不再读它的字段块（HSD-H3-04） | 9204 §2.2.2.2 | 条文含义，没有关键词 |
| 主动关闭前先发送 GOAWAY | 9114 §3.3、§5.2 | **SHOULD** |

SHOULD 等级**只检查表中最后一项**，不代表满足了 HTTP/3 的全部 SHOULD。

`FSH3Conf.Conf` 只由两部分组成：它是一次传输执行，并且两端各自合规。由此得到：

- **保守。** 两端都读到 SETTINGS 之后，它就是一次 `H3Fit`，原有定理可以直接使用（`FSH3Conf.conf_fit`）。
- **一致。** 读到的单元就是写出的单元，解码得到的字段就是对端要表达的字段（`FSH3Conf.conf_consistent`、`FSH3Conf.conf_sound`）。
- **可以混合。** 两端可以采用不同的规范等级（`FSH3Conf.conf_mix`）。

**连接合规不是消息合规。** 这里不检查消息内帧的次序、伪头部、`content-length` 与内容长度。

<a id="settings-order"></a>**SETTINGS 与消息帧的先后（FS-F12）。** 两件事要分开：

| 事件 | 模型的要求 | 依据 |
| --- | --- | --- |
| 本端**写出**自己的 SETTINGS | 先于本端写出的任何消息帧 | 条文没有直接规定两条流之间的写出次序，见下 |
| **收到**对端的 SETTINGS | 没有要求。没有读到时只能按初始值编码 | 9114 §7.2.4.2：应当用初始值发送消息，不必等待 |

到达的次序也没有限制。`FSH3Order.crossed_conf` 是一条合规连接：两个请求与两个响应全部读完之后，双方控制流的字节才到达。

- **细化的依据。** 9114 §7.2.4.2 要求设置“在传输层准备好发送数据时立即发送”，§3.2 与 §6.2.1 要求在连接开始时打开控制流并发送 SETTINGS。能写出消息帧，说明传输层已经可以发送；§6.2 又要求双方至少允许三条单向流，所以控制流不会因为流的数量上限而打不开。
- **它仍是一种较强的读法。** 流量控制额度只有 SHOULD，“立即”也没有排定两条流的次序。因此登记为**执行域限制**。
- **去掉的恰好是什么。** `Conf_ false` 是不带这项条件的合规。`Conf` 恰好等于 `Conf_ false` 加上两端的 `Sets_first`（`FSH3Order.sets_exact`）。客户端先写请求再写 SETTINGS 的完整连接 `late_` 只属于前者（`FSH3Order.late_conf`）。
- **对已有结论没有影响。** 一致性、`conf_fit`、`conf21_verdict`、`read_iff`、`read_fine` 与各读法的分离，现在都对两个域同时证明。包含关系在两个域中相同（`FSH3Order.order_exact`）。存在性的见证都在较窄的域中，所以在较宽的域中也成立。
- **为什么保留。** 去掉之后，从不发送 SETTINGS 的连接也会算合规（`FSH3Order.never_conf`），这违反 §3.2。

## 四、作答的时刻（FS46、FS47、FS50）

| 候选 | 服务器写出消息帧之前必须发生 | 分类（D8） |
| --- | --- | --- |
| G-流（`StreamG`） | 该流或编号更高的请求流上有字节到达 | Unresolved |
| G-字节（`ByteG`） | 该流上至少到达一个字节 | Admissible |
| G-读取（`ReadG`） | 读到该流上的一个 HEADERS 或 DATA 帧 | Policy |
| G-解码（`DecodeG`） | 解码了该流的头部 | Policy |

连接上的时刻有四个，`FSH3Stage.SRun` 再加上第五个：把请求交给应用。应用只能拿到已经解码的字段，这对应 [9110 §5.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.3)。

- **先后关系由执行规则推出。** 已交给应用 ⇒ 已解码 ⇒ 已读取 ⇒ 已到达 ⇒ 流已打开（`FSH3Stage.applied_decoded`、`FSH3Stage.moments_nest`）。其中没有引用 HTTP/2 的任何事实。
- **五个时刻互不相同。** 每相邻两个之间都有合规的执行停在前一个（`FSH3Peek.moments_apart`）。
- **作答不以应用处理为前提。** 最窄的读法下，也有两个响应完整写出而应用什么都没有收到的执行（`FSH3Peek.answered_unapplied`）。
- **执行集合的关系完全确定。** 一种选择的执行都属于另一种，当且仅当等级要求不更高、读法不更窄（`FSH3Runs.conf_exact`；不看配置时为 `FSH3Runs.conf_exact_sets`）。分离用的执行满足 SHOULD 等级，并且无论两端宣告什么上限，都不属于更窄的读法（`FSH3Runs.timing_apart`）。

与 HTTP/2 不同：在 HTTP/3 上，G-流与 G-字节允许服务器在不知道请求方法时作答。只有 G-解码 要求作答前已解码本流的头部；读到的方法是否就是客户端发出的方法，留给 FS-III-B 按 HTTP/3 自己的规则证明。

## 五、提前响应的独立性（FS48）

**怎样定义。** `FSH3Early.seen` 是服务器的局部可见历史，按次序包含各流上到达的字节、得知的流结束，以及服务器自己的动作。客户端写了什么、还有什么没到达，都不在里面。一个服务器是执行的集合（`FSH3Early.Server`）。`FSH3Early.Independent` 要求：两次执行的可见历史相同时，服务器接下来可以做的动作相同。

| 要求 | 结果 |
| --- | --- |
| 服务器具有相同的局部可见历史 | 它决定了传输层服务器一侧的全部状态、响应表和解码结果（`FSH3Early.known_`），因此也决定哪些动作可行（`FSH3Early.acts_local`）、哪些动作合规（`FSH3Early.duty_blind`） |
| 固定外部输入、应用状态与策略选择 | 独立的服务器恰好是由“可见历史与动作之间的一个关系”给出的服务器（`FSH3Early.independent_iff`）。应用状态与策略在这个关系里，比较两次执行时它保持不变 |
| 未收到的部分可以不同 | 已写出而未到达：`FSH3Early.not_come_blind`。尚未写出：`FSH3Early.not_sent_blind` |
| 响应决定不依赖这些差异 | 上面两条对之后的任意一串服务器动作都成立。策略确定时，两次执行在服务器看来的第一处差别必定是到达的输入（`FSH3Early.first_difference`） |

**不是空话。** `FSH3Peek.early_pair` 是两条合规连接：客户端发出不同的请求，都只到达相同的前五个字节，服务器在两边都作答。`FSH3Peek.peeks` 是偷看未到达内容的服务器：它满足服务器的全部基本条件，但在一条执行中作答，在另一条中不能，所以不独立（`FSH3Peek.peeks_dependent`）。

**不能写成单条执行的条件。** 偷看的服务器的每一次执行，也都是某个独立服务器的执行。因此没有任何执行性质能恰好挑出独立的服务器（`FSH3Peek.no_trace_property`）。[9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1) 的这项要求是对**服务器**的义务，DELTA 要对实现模型单独证明它，不能从 `Conf` 得到。

<a id="three-layers"></a>**“合规执行”的三个层次（FS-F13）。**

| 层次 | 定义 | 说的是什么 |
| --- | --- | --- |
| 单次连接满足已建模的连接规则 | `FSH3Conf.Conf` | 一条连接 |
| 服务器满足提前响应的独立性，并且每个动作都合规 | `FSH3Serve.Good` | 一个服务器的全部执行 |
| 连接还满足消息语义 | `FSH3Entry.MessageConf21`（[FS-III-B](fs-iii-b.md)） | 一条连接 |

第二层不能当作对单次连接的筛选：每条合规连接，带任何来源登记，都由某个满足 `Good` 的服务器产生，而且这个服务器从不需要选择（`FSH3Serve.conf_served`）。因此 SK 使用这项义务时要先取定一个满足 `Good` 的服务器，再对它的全部执行下结论。

`Independent` 是本项目对 9114 §4.1 的形式化解释，它与条文的对应由人工论证，不是定理。

**没有覆盖的部分**

1. 应用状态与策略没有自己的语法，只作为固定的关系出现。应用从别处得知未到达内容的情形不在模型内。
2. 对端的 RESET 与 STOP_SENDING 没有到达事件，因此不在可见历史里。
3. 结论是可能性意义上的，不涉及时序和概率。

## 六、非空性（FS51）

| 执行 | 内容 | 适用的选择 |
| --- | --- | --- |
| `FSH3Runs.full_` | 双方 SETTINGS、两个请求、次序相反的两个响应、双方 GOAWAY、双方关闭 | 全部等级与读法（`FSH3Runs.there_is`） |
| 它的每个开头 | 部分执行 | 同上（`FSH3Conf.conf_front`） |
| 只写出 SETTINGS，谁都没有读 | 最早的部分执行，不属于任何 `H3Fit` | 同上（`FSH3Runs.unread_conf`） |
| `FSH3Runs.refuse_` | 一端因错误放弃连接 | 同上（`FSH3Runs.refuse_conf`） |
| `FSH3Runs.open_`、`come_`、`got_` | 三种提前响应 | 分别为 G-流、G-字节、G-读取（`FSH3Runs.mark_conf`） |

这些见证都宣告动态表容量为 0。使用动态表的执行仍有原来的 `HSH3Fit.fit_t`，但没有证明它满足新增的各项检查。

## 七、接到 SD 2.1（FS52）

`FSH3Use.Conf21` 是连接合规的 `WRun`。在它上面，SD 2.1 的失步就是 `Astray`，**前提是没有人在得知流结束之前宣布消息完整**（`FSH3Use.conf21_verdict`）。这项前提不在合规之内：有合规的执行违反它（`FSH3Use.hasty_conf`）。协议要求的是较弱的 `Read_out`（HSD-H3-G5，2027-01-01 裁决为 Required），见 [FS-III-B](fs-iii-b.md#g5)。

**SD 2.1 与读法的边界。** SD 2.1 承认一个来源，要求响应生成时客户端已经在该流上写出 HEADERS 或 DATA 帧。

| 情形 | 结果 |
| --- | --- |
| 来源满足这个时间条件（`Timely`），属于本流，客户端按流使用 | 四种读法下都没有失步（`FSH3Use.timely_fine`、`FSH3Use.given21`） |
| G-读取、G-解码 | 总能找到这样的来源登记（`FSH3Use.read_fine`） |
| G-字节、G-流 | 不一定。客户端可以先发送未知类型的帧，这是协议允许的。服务器此时作答，而客户端**实际使用了**这个响应的字节时，对每一种来源登记都是失步（`FSH3Use.ahead_astray`、`FSH3Use.ahead_there`）。没有使用就没有这个结论 |

最后一种情形中，响应在正确的流上，登记的来源和客户端的使用都正确，线路上也没有歧义。判为失步，是因为 SD 2.1 把“客户端已写出消息帧”当作请求存在的标志。这与 [FS-S10-A](fs-s10-a.md) 处理的 HEAD 问题属于同一类：定义与被允许的读法不相容，不是协议的失步缺陷。**SD 2.1 继续冻结，这里不作修改。** 用户已裁决在 SD 2.2 正式发布之前修正，由 [FS-S10](research-goals.md#fs-work) 承接（R5，FS-S10-D）。在此之前，在 G-字节 下判 NO 的候选若依赖这一点，不能当作协议缺陷。

**这条连接可以来自独立的服务器（FS-F13）。** 存在一个满足 `Good`、且从不需要选择的服务器，它产生这条连接，来源与使用都正确，而 SD 2.1 判为失步（`FSH3Serve.ahead_served`）。无论客户端随后写出什么，这个服务器都作出相同的响应；随后写出两个不同请求的两种情形都已给出（`FSH3Serve.ahead_twice`）。所以偏差不是服务器偷看未到达的内容造成的。这里没有检查消息语义，响应对两个请求是否都合适不在结论之内。

**SK 的用法**

| 形式 | 定义 |
| --- | --- |
| 固定一种读法 | `FSH3Use.Within`、`FSH3Use.Within21` |
| 正式读法 | `FSH3Use.Formal`，沿用 `FSInterp.ruled`。在 D8 下只有 G-字节（`FSH3Use.formal_is`、`FSH3Use.all_formal21`） |
| 正式读法加上两种策略 | `FSH3Use.Settled`、`FSH3Use.all_settled21`：等价于只证明 G-字节。策略是服务器的选择，不是对条文的解释 |
| 未决的 G-流 | 要单独说明 |
| 附加条件另行陈述 | `FSH3Use.Given21`；现有实例是 `FSH3Use.given21` |

DELTA 分别证明每一端合规后，用 `FSH3Conf.ends_conf` 合成。

## 八、四个问题

**获得了什么新的 HTTP 安全知识。** 第一，“提前响应不依赖未收到的内容”是服务器的性质，不是流量的性质。只看一条连接，原则上无法判断服务器是否遵守它。第二，HTTP/3 连接合规仍不足以保证响应归属，缺的是端点内部的来源与使用。第三，允许未知帧先行，使 SD 2.1 在 G-字节 下把一类合规且无歧义的执行判为失步。

**适用于哪些现实软件。** 结论说的是 HTTP/3 直连的两端，不涉及具体软件、版本或配置。要用到某个实现上，需要证明它的一端满足 `EndConf`；涉及提前响应时，还要证明 `Independent`。

**哪些经过证明，哪些依赖其他依据。** 写明定理名的结论都由 Rocq 证明，没有公理。条文与定义的对应依靠人工审查，读法的分类来自用户裁决。没有做实验，也没有审查实现源码。

**未证明的假设会不会改变结论。** 有四处：

1. HSD-H3-G5 已裁决，`Read_out` 为 Required。带这项义务的入口是 `FSH3Full.FullMessageConf21`，其上的判定不需要附加前提；本文的 `Conf21` 不变。
2. G-流若改判为 Admissible，正式读法就有两种，`all_formal21` 要改为对 G-流 证明。本阶段的定理已经覆盖它。
3. 本端 SETTINGS 先于消息帧是执行域限制。去掉它，本文的结论仍然成立（[第三节](#settings-order)）。
4. 推送、CONNECT、0-RTT 与错误码没有进入模型，本文对使用它们的连接没有结论。

## 九、对现有登记的影响

- FS-S6 的连接部分完成。消息格式、方法、关联与复用由 [FS-III-B](fs-iii-b.md)（FS53–FS60）交付。
- HSD-H3-09 已由 `EndConf` 检查。HSD-H3-08 与 HSD-H3-G5 由 [FS-III-B](fs-iii-b.md) 处理。HSD-H3-G4 部分完成：有 GOAWAY 的编号规则，没有拒绝请求的语义。
- HSD-H3-C1 现在有了判断所需的定义与见证。SK-Q6 在 `BL-H3/1` 上的裁决由 SK 作出，本文不改动。

## 十、评审整改（FS-F11 至 FS-F13）<a id="fs-f11-13"></a>

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| FS-F11 | `Formal` 把两种 Policy 也算作正式读法 | 改为 `FSInterp.ruled`，只剩 G-字节（`FSH3Use.formal_is`）。原来的三种读法另设为 `FSH3Use.Settled` |
| FS-F12 | 本端 SETTINGS 先于消息帧的依据没有说明 | 登记为执行域限制，写明细化依据，并证明去掉它不影响结论（[第三节](#settings-order)，`theories/FSH3Order.v`） |
| FS-F13 | “合规执行”的层次没有分开，`ahead_` 是否来自独立的服务器不清楚 | 分为三层（[第五节](#three-layers)）；`ahead_` 可以来自独立的服务器（`FSH3Serve.ahead_served`）；`ahead_astray` 写明以实际使用字节为前提 |

复核命令：`dune build theories/FSH3Order.vo theories/FSH3Serve.vo theories/FSH3Peek.vo`。
