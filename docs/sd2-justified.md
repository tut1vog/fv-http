# SD-2.0：作出承诺时是否有依据（SD2-F34 至 F37）

**状态：评审通过（2026-12-29）。** `Core ∧ Known ∧ Justified` 正式采用为正向安全主候选；当时 `TRCommon.Core`、`Known`、`TRGate` 与 `TRConn3` 都没有修改，核心后来的修订见 [`sd2-x.md`](sd2-x.md)。SD 2.0 保持候选。依据性质按承诺的类别命名；这里完成的只有**消息完成**一类，记为 J_end，下文的 `Justified` 都指它。这里没有对任何真实软件下结论。

> **SD2-F45 之后的修订。** HTTP/3 的事实提取不再让流的结束另占一个位置（见 [`sd2-x.md`](sd2-x.md)）。因此“过早宣告，而发送方恰好在那里结束”不再违反核心，只是没有依据（`TRJustEx.then_right`）。下文涉及这一情形的表述已相应修改。

## 一、结论

1. **原来的正向候选不够强。** 有一条可达的完整代理执行：两端读法一致，来源关系非空，核心成立，来历已知，而客户端在没有得知结束时就宣告响应完整（`TRJustEx.apart3`、`TRJustEx.hush_in_step`）。所以 `Core ∧ Known` 不推出每项承诺都有依据。
2. **这种宣告可能永远不被核心发现。** 服务端已离开连接时，此后无论发生什么，只要新的宣告都有依据，核心一直成立（`TRJustEx.never_told`）。
3. **加入 `Justified` 后，在作出宣告的那一刻就能识别**，此后的任何事件都不能补救（`TRJust.unjust_stays`、`TRJustVia.unjust3_stays`）。
4. **核心与 J_end 互不蕴含。** 四种组合都有可达的完整代理执行（`TRJustEx.four_ways`）。这不说明核心与将来包含归属等依据的完整 `Justified` 相互独立：例如响应互换的执行有 J_end，未必有归属的依据。
5. **正确的流式转发不受影响。** HTTP/1.1 的标准执行中，`Secure1` 恰好等于原有的 `InStep`（`TRJustVia.secure1_is`），没有读完就转发的正确执行仍然安全（`TRJustOneEx.regress1`）。

## 二、三个性质

| 性质 | 回答的问题 | 对象 |
| --- | --- | --- |
| `Core` | 已经作出的通信解释是否相容 | 事实的集合，没有时间 |
| `Known` | 需要的来源是否已经确定 | 同上 |
| `Justified` | 每项完整性承诺作出时，承诺者是否有依据 | 执行，按时刻检查 |

候选为三者的合取：HTTP/3 下游是 `TRJustVia.Secure3`，HTTP/1.1 是 `TRJustVia.Secure1`。失步仍定义为核心不成立；没有依据是另一件事。

为什么不把依据写进核心：事实没有时间。两次抽象执行的事实完全相同，一次先猜对、写方后来恰好在那里结束，一次等到结束才宣告；前者没有依据，后者有（`TRJust.lucky_two`）。所以只看事实的任何条件都不能区分它们。这一点与 HTTP 版本无关；`TRJust.open_two` 给出同样与版本无关的缺口。

## 三、F34：一致但没有依据的执行

执行 `TRJustEx.hush`：服务端写出字段段，客户端读到并解码，随即宣告完整，此后没有事件。它就是 `hurried []`。

| 要求 | 结果 | 定理 |
| --- | --- | --- |
| 可达，两端读法一致 | 是，完整代理执行 | `TRJustEx.hush_run`、`TRJustEx.hush_alike` |
| `Core` | 成立 | `TRJustEx.hush_in_step` |
| `Known` | 成立，且确有一条转交关系与对应的答复关系，不是空真 | `TRJustEx.hush_in_step` |
| `Prompted`、`Justified3` | 都不成立 | `TRJustEx.hush_groundless` |
| 独立的错误定义：宣告时发送方没有结束这个方向 | 属于错误 | `TRJust.Wrong_done`、`TRJustEx.hush_groundless` |

**核心何时发现过早的宣告。** 两端读法一致时有充要条件：核心成立，当且仅当每项过早的宣告都恰好说中：发送方始终没有再写出这条消息的内容，也没有未结束就重置（`TRJust.core3_is`、`TRJust.Unmet`）。因此，核心只找出事后证明有错的过早宣告；说中的那些没有依据，但不是失步。发送方以重置放弃时，核心能找出全部已形成事实的过早宣告（`TRJust.given_same`）。

**两个候选的比较**（HTTP/3，两端读法一致）：

| 执行 | 独立判定为错误宣告 | `Core ∧ Known` | 再加 `Justified` |
| --- | --- | --- | --- |
| 过早宣告，此后没有事件 | 是 | 接受 | 拒绝 |
| 过早宣告，服务端离开连接 | 是 | 一直接受 | 拒绝 |
| 过早宣告，随后继续写出响应，或重置 | 是 | 拒绝，在后一动作时 | 拒绝，在宣告时 |
| 过早宣告，发送方随后恰好在那里结束 | 宣告时是，消息边界最终一致 | 接受（`TRJustEx.then_right`） | 拒绝，在宣告时 |
| 过早宣告，从未解码 | 是 | 接受，服务端结束后也接受（`TRJustEx.never_decoded`） | 拒绝 |
| 得知结束后宣告，响应归属正确 | 否 | 接受 | 接受 |
| 得知结束后宣告，两条响应互换 | 否（错在归属） | 拒绝 | 拒绝 |

## 四、F35：不借用后来的信息

`TRConn3` 的事实按整条执行中的解码结果识别消息。检查结论是：**这用来恢复事实是合适的，不能用来证明依据。** 因此没有把那里的 `xs t` 改成 `xs t1`，而是分成三部分：

| 部分 | 定义 | 取自 |
| --- | --- | --- |
| 作出的承诺 | 事件 `CDone` 本身 | 不需要识别出消息，所以不会丢失 |
| 当时的依据 | `TRJust.Evidence3` | 只取宣告之前的事件 |
| 事后恢复的事实 | `TRJust.Late_says`，也就是 `TRConn3.Conn3` 登记的事实 | 整条执行 |

四个问题的答复：

1. **声明时尚未解码的执行存在。** 得知结束、宣告完整、然后才解码：`Prompted` 与核心都成立，`Justified3` 不成立（`TRJustEx.late_run`、`TRJustEx.late_apart`）。
2. **原来的事实提取确实使用了后来的字段。** 同一前缀接两种不同的后续解码，会恢复出不同的解释：一次是最终响应，一次是临时响应（`TRJustEx.two_futures`）。两次的依据判定相同，都是没有。第二种后续的解码与发送方所写不符，它不满足两端读法一致。
3. **若把事实限制到当时，会丢失识别矛盾所用的声明。** 有一条执行，核心不成立，而宣告时按已有的解码说不出任何完整消息（`TRJustEx.kept_late`）；限制之后，不能再通过这条声明建立冲突。这里没有定义只用前缀的整套替代规则，也没有证明它的核心成立。
4. **有依据时两者没有差别。** 两端读法一致且宣告有依据时，事后恢复的与当时能说的完全相同（`TRJust.late_same`）。

### 事实提取的原则

各版本统一采用：

| 对象 | 能否使用未来的信息 |
| --- | --- |
| 实际发生的承诺事件 | 否 |
| 承诺当时的依据，以及对它的判断 | 否 |
| 事后恢复消息实例及归属 | 可以，但不得当作当时的知识 |

### 为什么不改 `TRConn3` 就足够

`N_read` 与 `N_done` 只用来恢复事实，供核心检查矛盾；它们不再承担“当时有依据”的证明，那一项由 `Justified3` 单独检查，且只看前缀。具体有三条理由：

- **不会漏掉没有依据的宣告。** `Justified3` 对每个 `CDone` 事件都检查，不经过 `N_done`，所以解码早晚不影响是否受检（`TRJustEx.late_apart`、`TRJustEx.never_decoded`）。
- **不会把后来的信息当成依据。** 依据只由宣告者在宣告之前的视图决定（`TRJust.evidence_own`），后续事件不能改变它（`TRJust.just_prefix`、`TRJust.unjust_stays`）。
- **限制会丢失事实。** 使用后来的解码只会多恢复声明（`TRJust.late_more`）。限制到前缀后，`TRJustEx.kept_late` 的那次宣告不再形成声明，而现有证明正是通过它建立矛盾。

代价是：单独引用 `Core` 的结论时，不能说事实中的每条声明在当时都有依据；要这样说，须同时引用 `Justified3`。`N_read` 登记的部分消息与临时响应也是如此，目前没有对它们单独要求依据。HF 的 `HFXBack` 在代理取用上游响应时已只用前缀；两套语义在解码时刻上的对应留到 SD-2.0-IX 接入时证明。

`CDone` 的含义由此明确：它承诺已有一条完整的最终消息，不只是传输已经结束。得知结束而没有解码时，只能支持后者（`TRJustEx.undecoded_open`）。

HTTP/1.1 与 HTTP/2 没有这个问题：声明所用的字段就在作出声明的那个读取动作里。

## 五、F36：依据是什么

### 各版本的规则

| 承诺 | 依据 | 定义 |
| --- | --- | --- |
| HTTP/3 最终消息完整 | 已得知对端结束；读到的字段段都已解码；其中有最终消息 | `TRJust.Justified3` |
| HTTP/1.1 响应完整 | 手上的字节是自定界的完整响应；或是以关闭定界的响应，且已得知连接结束 | `TRJustOne.Grounds_c` |
| HTTP/1.1 请求完整 | 手上的字节按服务端自己的规则是一条完整请求 | `TRJustOne.Grounds_s` |
| HTTP/2 消息完整 | 已读到带结束标志的帧；结束就在所读的帧中，没有别的宣告动作 | `TRJustTwo.flagged` |

### 三个限制的落实

**相容的历史不由待证的性质筛选。** `TRJust.Supports` 的定义是：在所有与承诺者的局部视图（`TRJust.View`）相同的执行中，声称的事实都成立；并要求这样的执行存在，不会空真。“相容”只要求传输契约 `CRun`，不提核心、来历或依据本身。

在这个定义下，HTTP/3 的规则不是随意选的：对任意执行，“对端已结束且全部读完”在所有相容的历史中成立，**当且仅当**读方已得知结束（`TRJust.supports_end`）。没有得知结束时，去掉对端的结束动作仍是一条合法执行，而读方的视图不变。

再加上两端切分与解码一致这一通信契约，`Evidence3` 推出：在所有相容的历史中，发送方确实写完了那条最终消息（`TRJust.evidence_supports`）。这个契约只在 HTTP/3 的这一条定理中使用，写在定理里，不藏在定义中。

**依据是局部的，不等于全局正确。** 依据只由承诺者自己的事件决定（`TRJust.evidence_own`、`TRJustOne.client_own`、`TRJustOne.server_own`）。双方都有依据而全局失步是可达的：

- HTTP/1.1：服务端在不知道请求方法时按带内容作答，客户端按自己的 HEAD 请求认定响应到字段段为止。双方都按自己的规则读写，依据都成立，核心不成立（`TRJustOneEx.blind_grounds`，执行取自 `TRBlindEx.blind_ends`，即 HS291 描述的情形）。
- HTTP/3：两条响应互换，两端的完整性判断都有依据（`TRJustEx.four_ways`）。

**没有建立通用的知识逻辑。** HTTP/1.1 与 HTTP/2 只用具体规则，没有给出与 HTTP/3 同样的全称定理；HTTP/1.1 另证明了自定界响应与后续字节无关（`TRJustOne.self_ended`），以关闭定界的响应会随后续字节变长（`TRJustOne.open_ended`）。

### 三个版本的证明强度不同

| 版本 | 已有 | 尚缺 |
| --- | --- | --- |
| HTTP/1.1 | 具体依据规则、局部性、标准执行满足 | 一般的 `Supports` 对应 |
| HTTP/2 | 结束标志与读写的关联；`Secure2` 接口（`TRJustVia2.secure2_is`，见 [`sd2-origin.md`](sd2-origin.md)） | 一般的 `Supports` 对应 |
| HTTP/3 | 局部依据、全称解释、独立错误与可达反例 | 其他类别的承诺 |

### 标准执行

HF 的 HTTP/1.1 执行总有依据（`TRJustOne.just1_run`），因为那里的读取动作本来就要求按规则读；换成实现自己的读取规则后，这个结论不能直接沿用。双方按相同的请求方法分帧时，还能推出服务端当时确实已写完或已关闭（`TRJustOne.just1_ended`）。HTTP/2 的执行中，读方认为完整的消息，写方当时已完整写出（`TRJustTwo.ended2`）。所以这项加强在 HTTP/3 下游才会排除执行，因为只有那里宣告完整是一个不受限制的独立动作。

HTTP/1.1 规则也确实有内容：有一个事件序列，客户端在关闭之前就把以关闭定界的响应当作完整。它不是 HF 的执行；核心成立，服务端后来关闭之后仍成立，而依据始终没有（`TRJustOneEx.bare_early_open`）。

## 六、F37：不可修复与兼容

| 要求 | 定理 |
| --- | --- |
| 无依据的既成承诺不能被后续事件修复 | `TRJust.unjust_stays`、`TRJustVia.unjust3_stays`、`TRJustOne.just1_prefix` |
| `Secure⁺` 推出核心 | `TRJustVia.secure3_core` |
| `Secure⁺` 排除独立定义的错误归属 | `TRJustVia.secure3_filed`、`TRJustVia.secure1_filed` |
| `Secure⁺` 排除独立定义的过早宣告，且宣告的消息确实在那里 | `TRJustVia.secure3_excludes` |
| 充要条件：`Secure3` 等于 `InStep3` 加依据，不再需要 `Prompted` | `TRJustVia.secure3_is` |

前提：错误归属的两条要求上行客户端没有丢弃内容；`secure1_filed` 要求每条连接都如此；`secure3_is` 与 `secure3_excludes` 另要求两端读法一致，后者要求在**每个前缀**上都一致，引用时必须写明。

历史回归：

| 执行 | 依据 | 结论 | 定理 |
| --- | --- | --- | --- |
| `prompt`（未读完就转发，归属正确） | 有 | 安全 | `TRJustOneEx.regress1` |
| `early`、`borrowed` | 有 | 不安全，错在归属 | 同上 |
| `cut_short`（关闭定界，被截断） | 有 | 核心成立 | `TRJustOneEx.cut_grounds` |
| `blind_ends` | 有 | 核心不成立 | `TRJustOneEx.blind_grounds` |
| `early_through`（HTTP/2 提前响应后重置） | 有，见 `TRJustTwo.ended2` | 原有结论 `TRVia2Ex.early_through` 不变 | 依据由一般定理给出，没有单独的回归定理 |
| `both3_right`、`short3_run` | 有 | 安全 | `TRJustEx.regress3` |
| `both3_wrong` | 有 | 不安全，错在归属 | `TRJustEx.regress3`、`TRJustEx.four_ways` |
| `hurry3_out` 的两种后续：继续写出响应，或重置 | 没有 | 不满足加强条件，核心也不成立 | `TRJustEx.then_ended`、`TRJustEx.regress3` |

任何一条都不要求读完整条响应。

## 七、分类的更正

[`sd2-viii.md`](sd2-viii.md) 曾把“尚未得知流结束就宣告完整”直接列为失步。现在分为两种：

| 情形 | 失步 | 没有依据 |
| --- | --- | --- |
| 过早宣告，尚无矛盾 | 否（已证明） | 是 |
| 过早宣告，发送方随后继续写、结束或重置 | 是 | 是 |

## 八、适用范围与没有证明的内容

- **只覆盖消息完整这一类承诺。** 响应归属与开始转发的依据在下一阶段定义，见 [`sd2-origin.md`](sd2-origin.md)；连接复用、协议切换的依据仍没有定义。
- 这里的 `Secure1` 与 `Secure3` 只覆盖 HTTP/1.1 上游。九种组合的统一条件是 `TRSecure.Secure_b`，HTTP/2 下游的 `Secure2` 见 `theories/TRJustVia2.v`，两者都在 [`sd2-origin.md`](sd2-origin.md)。
- `TRJust.Fits` 允许发送方把同样的字节写成不同的字段，因为执行中字段是发送方的记录。所以 `undecoded_open` 说明的是没有解码就没有记录，不是说 QPACK 本身有歧义。
- 重置、放弃、离开 HTTP 等其他承诺沿用原有事实，没有要求依据。
- `Justified` 不判断内容是否完整交付，也不判断是否合规。
- 旧候选与三个版本的核心定理不变；没有研究线因此需要修改已有证明。

## 九、任务对照

| 编号 | 结果 |
| --- | --- |
| SD2-F34 | 完成：可达、核心与来历已知成立而没有依据；单连接充要条件；代理执行见证 |
| SD2-F35 | 完成：承诺、依据、恢复的事实分开；事实提取不改 |
| SD2-F36 | 三个版本的消息完成条件完成；其他承诺未做 |
| SD2-F37 | 完成：不可修复、排除独立错误、历史回归 |
| `CEnd`、`CDone` 迁移到 HF-X | 并入 SD2-F32 后续，由 HF 线实施 |

文件：`theories/TRJust.v`、`theories/TRJustOne.v`、`theories/TRJustTwo.v`、`theories/TRJustVia.v`、`theories/TRJustEx.v`、`theories/TRJustOneEx.v`。
