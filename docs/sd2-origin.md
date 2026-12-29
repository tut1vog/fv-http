# SD-2.0：归属的依据与统一的安全条件（SD2-F38 至 F41）

> **状态（SD2-F55，2026-12-29）。** 本文的 `TRSecure.Secure_b` 建立在较早的事实提取上，不属于 SD 2.0 冻结的安全保证。迁移完成之前，不能单独引用它说明不存在 SD 2.0 失步；这个结论须直接证明最终事实提取 `TRFreePair.nine_facts` 上的核心。见 [`sd2-definition.md`](sd2-definition.md) 第九节。

**状态：代码完成，待验收。** SD 2.0 保持候选。本文已按 SD-2.0-X-B2 修订后的核心与 HTTP/3 提取更新。这里没有对任何真实软件下结论。

前一阶段（[`sd2-justified.md`](sd2-justified.md)）完成了消息完成的依据 J_end。这里增加**响应归属的依据** J_origin，并把两者接到九种版本组合上。

## 一、结论

1. **事后能恢复来源，不等于使用时已有依据。** 上游是 HTTP/3 时，无论客户端用哪个版本，都有可达的完整代理执行：服务端在请求之前写出响应，代理给出它之后才发出请求。事后每条响应都能对上一个请求，而代理给出时没有归属的依据，此后的任何事件都不能补上（`TRWhoseEx.ahead_astray`）。按修订后的提取，这些响应不是为任何请求产生的，所以这条执行也是归属失步，核心不成立。
2. **上游是 HTTP/1.1 或 HTTP/2 时没有这种情形。** 响应可见之前它的请求必已发出，所以代理在给出之前，按自己的归属规则总有一条请求记录可用（`TRWhose.asked_first`、`TRWhoseKinds.first1`、`TRWhoseKinds.first2`）。剩下要检查的是有没有按这条记录给出，以及规则是否与实际相符。后一项在 HTTP/2 上已证明，在 HTTP/1.1 上没有一般证明，所以这不等于代理总能知道实际来源。
3. **流式转发仍然允许。** 归属的依据不提响应读了多少。只读到头部就转发的正确执行有依据，互换的执行在给出的那一刻就被拒绝（`TRWhoseStream.stream_right`、`TRWhoseStream.stream_wrong`）。
4. **九种组合有了同一个条件** `TRSecure.Secure_b`：核心成立、来历已知，两侧连接的消息完成与每条响应的归属都有依据。每种组合都有满足它的可达执行，也有连接事件完全相同而不满足它的可达执行（`TRSecure.nine_secure`）。

## 二、F38：归属的依据

### 定义

代理把手中的响应给出，作为对客户端某个请求的答复，这就是一项归属承诺。它当时能依靠的只有自己的记录：在那条连接上发过哪些请求，每个请求由什么制成，以及它自己认定响应对应哪个请求的规则。

| 名称 | 含义 | 定义 |
| --- | --- | --- |
| 归属规则 `Takes` | HTTP/1.1：第 n 条响应对应第 n 个请求；HTTP/2、HTTP/3：对应同一条流的请求 | `TRWhoseKinds.Takes1`、`TRWhoseKinds.Takes_` |
| `Whose t h o` | 按到 `t` 为止的记录，响应 `h` 对应一个已经发出、来源为 `o` 的请求 | `TRWhose.Whose` |
| J_origin | 每次给出手中的响应时，按**那一刻之前**的记录，它属于被答复的那个请求 | `TRWhose.Justified_o` |

- 依据只看之前的记录，已经得到的不会失去（`TRWhose.whose_more`），来源不会有两个（`TRWhose.whose_one`）。
- 没有依据的给出，后续事件不能补救（`TRWhose.unjust_o_stays`）。
- 给出时有依据，同一条响应此后写出的内容仍属于同一来源（`TRWhose.just_o_lasts`）。

### 与 `Known` 的关系

| 方向 | 结果 |
| --- | --- |
| 核心、来历已知 ⇒ J_origin | HTTP/2 与 HTTP/3 上游：对已经在下行形成答复声明的响应成立（`TRWhoseEx.step_grounds`）；HTTP/3 上游另要求两端读法一致。HTTP/1.1 上游：没有一般证明，因为归属规则与连接事实的对应没有证明 |
| J_origin ⇒ 一致，且来历已知 | 需要两侧连接各自一致、最终性成立，并且归属规则与服务端实际答复的请求相符（`TRWhose.just_o_step`）。HTTP/2 上这种相符总成立（`TRWhoseKinds.true2`），HTTP/3 上要求两端读法一致（`TRWhoseKinds.true3`） |

**响应先于请求的见证。** 服务端在还没有请求的流上先写出响应，代理读到并给出，然后才在那条流上发出请求。请求恰好是为它所给的那个客户端请求而发的，所以事后一切相符；而给出的那一刻，代理的记录里没有任何请求与它对应。把同样两条连接改为先发请求再给出响应，六种记录逐项相同，只有相互的先后不同（`TRWhoseEx.same_all`），所以只看这六种记录的条件不能区分两者；要看响应开始写出时有没有读到请求。这在 HF-X 的 HTTP/3 传输契约下可达；它是否合规另行判断，这里不下结论。

**依据不保证规则正确。** 代理按 HTTP/1.1 的次序认定归属，而服务端在没有请求时就写出了响应：代理每次给出都有依据，但响应不是为任何请求产生的，不满足 `InStep`，修订后的核心也不成立（`TRWhoseStream.idle1_grounded`、`TRLinkedEx.idle_passed`）。局部有依据不等于全局正确，所以来历已知不能省去。

**四种组合的更正。** 上一阶段用响应互换的执行说明 J_end 不推出核心。加上 J_origin 后，归属给错的那种执行在给出时就被拒绝（`TRWhoseStream.played_none`），所以它不再能说明完整的 `Justified` 不推出核心。J_end 与 J_origin 都成立时是否仍可能违反核心，这里没有定理；候选见证是 `TRJustOneEx.blind_grounds` 的执行，它的 J_origin 尚未检查。反方向已有答案：核心成立且来历已知不推出 J_end；是否推出 J_origin 见上表。

## 三、F39：流式转发

没有增加 `Read_whole`。依据只问已经给出的部分属于谁。

| 执行 | 归属的依据 | 一致 | 定理 |
| --- | --- | --- | --- |
| `prompt`：未读完就转发，归属正确 | 有 | 是 | `TRWhoseStream.stream1`，其中也证明它不满足 `Read_whole` |
| 归属正确的完整转发 `tale 0` | 有 | 是 | 同上 |
| `early`、互换 `tale 1`、`borrowed`：归属错误 | 没有 | 否 | 同上 |
| HTTP/2 上游，两条流都只读到头部，各给对 | 有 | 是 | `TRWhoseStream.stream_right`，客户端为任意版本 |
| HTTP/3 上游，同上 | 有 | 是 | 同上 |
| HTTP/2、HTTP/3 上游，两条流互换 | 没有，任何后续都不能补上 | 否，核心不成立 | `TRWhoseStream.stream_wrong`，客户端为任意版本 |

HTTP/1.1 上游的归属依据另有可计算的检查，与定义等价（`TRWhoseStream.check1_right`）。

## 四、F40：HTTP/2 下游

`TRJustVia2.Secure2` 与 `TRJustVia.Secure1`、`TRJustVia.Secure3` 形式相同，上游都是 HTTP/1.1。

| 性质 | 定理 |
| --- | --- |
| 推出核心 | `TRJustVia2.secure2_core` |
| 上行没有丢弃内容时，恰好等于 `InStep2` | `TRJustVia2.secure2_is` |
| 排除独立定义的错误归属 | `TRJustVia2.secure2_filed` |
| 读方认为完整的消息，写方当时已经完整写出 | `TRJustVia2.secure2_whole` |

### 哪些由执行规则保证，哪些要检查

| 依据 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| 消息完成 J_end | HF 的标准读取规则保证（`TRJustOne.just1_run`） | 帧的结束标志保证，对任意事件序列都成立（`TRJustVia2.just2_all`） | **要检查**：宣告完整是独立的动作 |
| 上游响应在给出时，按归属规则已有请求记录可用 | 执行规则保证 | 执行规则保证 | **要检查** |
| 给对了请求 | **要检查** | **要检查** | **要检查** |

前两行对九种组合的一般陈述是 `TRSecure.ends_ruled` 与 `TRSecure.origins_ruled`。HTTP/1.1 一格依赖标准读取规则，不能沿用到 IV 换成实现自己的读取规则之后；那里要重新证明或检查。

## 五、F41：与 IX、IV 对接

### 与 IX：九种组合的统一条件

`TRSecure.Secure_b` 直接建立在 HF-X 的多版本代理执行 `HFXBack.BRun` 与 IX 的定理上，没有另建模型。上游是 HTTP/3 时使用 HF-X 带有得知结束与宣告完整两个动作的接口（`HFXBackH3Done.h3_done_back`），因为那里过早宣告的可能是代理自己。

| 性质 | 定理 |
| --- | --- |
| 恰好等于两侧一致、响应取用正确，再加上依据 | `TRSecure.secure_is` |
| 没有依据的执行，任何后续都不能使它满足条件 | `TRSecure.unjust_stays_b` |
| 不会把答复别的请求的响应给出 | `TRSecure.secure_filed` |
| 每次给出时，代理自己的记录已说明响应属于被答复的请求 | `TRSecure.secure_when` |
| 九种组合各有正反可达执行，反例与正例的连接事件逐个相同 | `TRSecure.nine_secure` |

最后一项说明，只看连接上的事件不能判定这个条件，代理的来源记录是必需的输入。

### 与 IV：需要提供什么

SD 不建立实现模型。对接时双方各负其责：

| 要回答的问题 | 由谁提供 | 形式 |
| --- | --- | --- |
| 程序给出响应时所标的来源，是不是它实际取用的来源 | IV | 程序的运行与 `BRun` 记录的对应；声明的来源等于实际来源 |
| 程序认定归属所用的规则 | IV | `TRWhose.Takes_ok` 的两条性质：记录增多不改变已有的认定；一条响应不对应两个请求 |
| 这个规则与服务端实际答复的请求是否相符 | IV，按读取规则 | `TRWhose.True_to` |
| 作出决定的实际时刻，对应到 `BRun` 的哪个前缀 | IV | `ca_made` 所指的位置 |
| 这些来源事实在决定的那一刻是否已经可用 | SD | `TRWhose.Decided_o`；决定与给出同时发生时就是 `TRWhose.Justified_o` |

**依据要在实际作出决定的时刻检查。** 实现作出决定的时刻不晚于 `BRun` 登记给出事件的时刻，而且可能更早，例如 HAProxy 可以在前一个响应还没有写完时生成下一个（IV-O436）。这段时间里得到的信息不能算作决定的依据。因此：

- 对接时用实现自己的决定时刻，在 IV 的联合执行中是 `ca_made`，不用 HF-X 的生成事件；
- 以 `TRWhose.Decided_o` 陈述：到决定那一刻为止的记录中，响应已在手中，并已能说明它属于被答复的请求；
- 它推出登记时刻有依据（`TRWhose.decided_grounds`），反方向没有保证：依据可以在决定之后才出现。只在登记时刻检查 `TRWhose.Justified_o`，可能放过这样的执行。

IV 的目标因此是三项同时成立：实现到 `BRun` 的对应忠实（包括声明的来源等于实际来源）、投影后的执行满足 `Secure_b`、每次决定满足 `Decided_o`。要说明没有 SD 2.0 失步，还须证明投影后的执行在 `TRFreePair.nine_facts` 上满足核心，这是 IV 接入的首要目标；`Secure_b` 不能代替它。只证明投影后的 `Secure_b`，不能说具体实现的决策机制安全。

`TRWhose.Justified_o` 与 `TRSecure.Secure_b` 本身谈的是 `BRun` 中的给出事件；用于实现时须另加决定时刻的这一项。

上表的来源、规则与相符三项满足后，`TRWhose.just_o_step` 直接给出一致、核心成立与来历已知；它还要求两侧连接各自一致与最终性。

IV-XII-B 已在给定的执行历史中证明，HAProxy 生成的每个标有来源的最终响应，由更早的一步读入，编号与记录相同（见 [`iv-xii-b.md`](iv-xii-b.md) 的 IV956）。这是第一项所需的材料；那里的运行与 `BRun` 的对应尚未建立，所以目前**没有**任何一个实现得到 `Secure_b`。

## 六、没有证明的内容

- HTTP/1.1 上游的 `True_to` 与 `Told_by` 没有一般证明。现有结论只有具体执行与可计算的检查。
- HF-X 在给出响应时登记一次来源，后续内容沿用它。若实现中途更换内容的来源，这里的记录不能表达，要由 IV 的对应排除。
- 归属的依据只问代理。客户端把响应归给自己的哪个请求，由核心与两侧连接的条件处理。
- 每条上游连接使用同一版本；同一代理混用上游版本只有 IX 的一般定理，没有 `Secure_b`。
- 连接复用与协议切换的依据没有定义。
- J_end 与 J_origin 都成立而核心不成立的执行，没有给出见证，也没有排除。
- 没有证明 J_origin 是最弱的条件，也没有给出与 `TRJust.supports_end` 相当的全称解释。

## 七、任务对照

| 编号 | 结果 |
| --- | --- |
| SD2-F38 | 完成：定义、不可修复、与 `Known` 的两个方向、HTTP/3 可达反例 |
| SD2-F39 | 完成：不要求读完；`prompt`、`early`、`borrowed` 与 HTTP/2、HTTP/3 跨流回归 |
| SD2-F40 | 完成：`Secure2` 与三个版本的责任划分 |
| SD2-F41 | IX 一侧完成：九种组合的统一条件。IV 一侧给出所需的接口，实例未做 |

文件：`theories/TRWhose.v`、`theories/TRWhoseKinds.v`、`theories/TRWhoseEx.v`、`theories/TRWhoseStream.v`、`theories/TRJustVia2.v`、`theories/TRSecure.v`。
