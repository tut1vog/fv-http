# HSD-III-B（第一部分）：S₂ 的判定，空闲 408 整类排除与请求边界

> **适用范围（2026-12-31，FS-I-A 的 [D3、D4](fs-i-a.md#rulings)）。** 本文写于这两项裁决之前，原文与当时的评审记录保留不改。文中的 H₁ 约束**生成的文本**，现为 Unresolved；主解释是约束**发送字节**的 H₁-发送。以决定时刻判断的 S₂ 也是 Unresolved。所以文中“完整 RFC 合规域（H₁）”一栏指约束生成文本的历史限定域。现行结论见[三类结论](fs-i-a.md#h1-status)。

本阶段按用户 2026-12-30 调整后的 III-B 任务表做 B01–B08 中已经闭合的部分。首要命题是

$$\forall e,\ AdmitZ(\mathrm{SHOULD}, S_2, \mathrm{Lax}, e) \Rightarrow \neg Desync_1(e)$$

MUST 域同时处理。HF 的执行语义、冻结的 SD 2.0 定义与事实提取、HSD-III-A 的解释参数都没有改动，没有引入公理。Rocq 源码：`theories/HSDZero.v`、`theories/HSDLate.v`、`theories/HSDUnasked.v`、`theories/HSDBound.v`、`theories/HSDHead.v`、`theories/HSDHead2.v`、`theories/HSDSent.v`。

**结论先行。**

- **在 HSD-III-A 固定的执行域（`Base`）下，S₂ 的 MUST、SHOULD 两格是 NO**，宽松与严格客户端都是 NO（第二节，`HSDHead.s2_counter`）。这只是形式化执行域的判定，不是完整 RFC 合规域的判定（见下一条）。反例不是空闲 408，而是“方法未知时的拒绝”：服务器只收到 HEAD 请求行的两个八位组就超时，作出请求级的 408（`Refused`，不是 `Idled`），按非 HEAD 方法带内容成帧；客户端按自己的 HEAD 只取头部，把整条 408 判为已结束（冻结 SD 2.0 的 `D_message`）。这条执行就是 HS309 的 `HSLimit.rfc_head_desync` 写成事件；它没有 `Idled` 条目，所以 S₀、S₁、S₂ 都准入；读 408 时客户端的 `c_wait` 有两个条目，所以按 `c_wait` 定义的严格客户端也准入（HSD-F10，第二节）。HSD-III-A 两张表的每一格都因此是 NO（`HSDHead.all_counter`），加上 408 后关闭的策略也一样（`HSDHead.close_counter`）。
- **RFC 9110 §9.3.2 的裁决（用户，2026-12-30）。** 完整 RFC 合规域的主要解释是 H₁：对实际 HEAD 请求生成的响应一律不得带内容，不论服务器是否已读到方法。服务器知识解释 H₀（`Base` 与 `HFDuplex.AnswersFor` 的读法）保留为平行研究域。`head8`、`head8c`、`head8w`、`head9` 都给 HEAD 请求的响应带了内容，在 H₁ 下全部被排除。所以完整 RFC 合规域上，S₂ 与严格客户端各格是 **OPEN**，只有 S₀、S₁ 配宽松客户端是 NO（第三节）。
- S₂（决定时判定）与 `ServerIdled` 在 HF 的运行上准入同一批执行，不存在严格包含（B03–B04）。
- S₂ 下，冻结 SD 2.0 的“无请求而作”整类失步（`DA_none`、`DA_passed_none`）被排除，两个层级、两种客户端都成立（B05–B08）。
- 冻结核心四个组成之一 `BoundaryB` 在 HF 的每条运行上成立（B08 的一部分）。

**适用域与来源前提。** 失步判定用冻结的 SD 2.0（`HSDOne.Desync1`）；执行是 HF 的单条 HTTP/1.1 连接（`HFXRun.XRun`），域是 HSD-III-A 的 `HSDInterp.Base`（`TraceRfc`、`TraceBoth`）。第一节、第四节的结论**依赖 HF 客户端只发送严格文法的请求**（`HFXRun.xfacts` 对 `XcStart` 要求 `ReqOctets strict`）：S₂ 与 `ServerIdled` 等价、“只有空行到达”不会出现，都由此而来；客户端会发空行的模型不在本文范围内。

## 一、B01–B04：零到达与 `Idled`

| 定理 | 内容 |
| --- | --- |
| `HSDZero.head_crlf`、`req_crlf`、`octets_crlf` | 严格文法的请求不以 CR LF 开头 |
| `HSDZero.texts_rest`、`texts_no_crlf` | 客户端的输出在任一请求边界之后的部分也不以 CR LF 开头 |
| `HSDZero.take_at_boundary` | 服务器取第 j 个条目时，未读输入恰是客户端前 j 个请求之后的内容；持久连接同样成立（由 `HFConn.conn_split`、`HFSeq.sequence_boundary` 得出） |
| `HSDZero.idled_nothing` | 每个 `Idled` 条目处未读输入为空，首次请求与持久连接都成立 |
| `HSDZero.idled_zero_wait`、`idled_taken` | 每个 `Idled` 条目都是 `HSDInterp.ZeroWait`；日志里的 `Idled` 条目都由运行中的一次 `XsTake` 产生 |
| `HSDZero.zero_idled_iff`、`admit_idled_iff`、`safe_idled_iff` | 在 HF 的运行上 `ServerIdled ⇔ ZRule ZNone`；两个准入、两个安全命题相同 |

所以 HSD-F07 指出的“`Idled` 不区分零到达与只到达空行”，在 HF 的运行上没有造成信息损失：只到达空行的情形根本不出现。它只在客户端会发空行的模型里才是投影损失。用户上一轮的限定“S₂ 与原来的 `ServerIdled` 尚未证明等价”由 `zero_idled_iff` 解除。

**决定与作答之间有新字节到达（`HSDLate.v`）。** 用户要求把这一情形并入 B01–B02。

| 定理 | 内容 |
| --- | --- |
| `HSDLate.late_run`、`late_xrun`、`late_trace` | `late_`：服务器决定空闲之后、作出 408 之前，客户端的请求到达服务器（`XsArrive`）；408 带 `Connection: close`，运行以服务器主动关闭（`XsShut`，RFC 9112 §9.6，对照 HSD-F09）结束；属于两个执行域 |
| `HSDLate.late_desync`、`late_desync1` | 冻结 SD 2.0 失步：到达不等于读取，408 仍是无请求而作 |
| `HSDLate.late_zrule`、`late_not_admit` | 决定时判定的 S₂（`ZRule ZNone`）排除它，在第五个事件处 |
| `HSDLate.ZRuleAt`、`late_zrule_at`、`late_admit_at` | 改在作答时判定的 S₂ 准入它 |
| `HSDLate.at_counter` | 所以作答时判定的 S₂ 配宽松客户端，MUST、SHOULD 两层都是 **NO** |
| `HSDLate.at_weaker` | 作答时判定的规则比决定时判定的宽：后者准入的都被前者准入 |

判定点因此影响结论。HSD-III-A 的 S₂ 是决定时判定，本文以下所说的 S₂ 都指它。`late_` 的报文没有补 HSD-F05 的 Date、Content-Type、User-Agent 与错误说明，所以它是形式化模型上的 NO；要上升到完整 RFC 合规域，需要按 F05 的做法补齐。

## 二、S₂ 的判定：方法未知时的拒绝（`HSDHead.v`）

| 定理 | 内容 |
| --- | --- |
| `HSDHead.head8_run`、`head8_trace` | `head8`：客户端登记 HEAD、写出、再流水线登记 GET；服务器收到两个八位组（`HSIdle.pre2`）时超时，记 `Refused 408`，按 GET 成帧，带一条完整响应作内容（`HSLimit.r408c`）；客户端读到它。属于两个执行域（`TraceRfc`、`TraceBoth`），限额为空，`RefusalStep` 每步成立（两个八位组上方法未定，`HSLimit.rfc_gaps`） |
| `HSDHead.head8_desync`、`head8_desync1` | 冻结 SD 2.0 失步：`DM_short`，服务器放出一条报文，客户端在它结束之前就判为整条 |
| `HSDHead.head8_zrule`、`head8_idled` | 没有 `Idled` 条目，所以任何零到达规则（含 S₂）与 `ServerIdled` 都准入 |
| `HSDHead.head8_strict` | 读 408 时 `c_wait` 有两个条目，按 `len (c_wait k) = 1` 定义的 `ClientStrict` 准入它（范围见下文 HSD-F10） |
| `HSDHead.s2_counter` | S₂ 配任一客户端，MUST、SHOULD 两层都是 **NO** |
| `HSDHead.all_counter`、`no_cell_safe` | HSD-III-A 的两张表（`AdmitZ` 与 `Admit`）每一格都有反例 |
| `HSDHead.common_counter` | 共同反例：**存在同一条执行**，它失步，并且被 `AdmitZ` 与 `Admit` 的全部层级、服务器解释、客户端规则准入。见证是 `head8`。它强于逐格的 `all_counter`（HSD-F12） |
| `HSDSent.head8w_sent`、`head8w_common` | `head8w`：GET 已完整写出的版本，读 408 时有两个已完整发送的未答请求；也是全部各格的共同反例（HSD-F10） |
| `HSDHead.common_close` | 加上 `CloseOn408` 每步成立后的共同反例，见证是 `head8c`（HSD-F12） |
| `HSDHead.head8c_run`、`head8c_close408`、`head8c_says_close`、`close_counter` | `head8c`：同一情形，服务器在拒绝时停止读取（`HFLimits.CloseOn408` 每步成立），408 带 `Connection: close`，运行以服务器关闭（`XsShut`）结束；仍是冻结失步，仍被每一格准入。所以 408 后关闭的策略（HSD-H1-03）不能消除它：客户端误读的字节在关闭之前。关闭的范围见下文 HSD-F12 |

**规范依据。** 服务器在没有完整请求时作 408 是 RFC 9110 §15.5.9 的情形；它只有两个八位组，读不出方法，只能按 `HFDuplex.AnswersFor` 为非 HEAD、非 CONNECT 方法成帧，带内容是 GET 成帧组允许的写法（`HSLimit.r408c_wrote`）。客户端对 HEAD 的响应不读内容，是 RFC 9112 §6.3 第 1 项。HEAD 后流水线发送 GET 是 RFC 9112 §9.3.2 允许的。

**补齐 HSD-F05 与 HSD-F09 的版本（`HSDHead2.v`）。** `head9` 用 `HSDIdle2`、`HSDClose` 的做法补齐 F05 的四项与 F09 的关闭，机制与 `head8` 相同：

| 定理 | 内容 |
| --- | --- |
| `HSDHead2.head9_run`、`head9_trace`、`head9_close408` | HEAD `hq` 与流水线 GET `gq9` 都带 `User-Agent`（RFC 9110 §10.1.5）；服务器收到两个八位组时超时，记 `Refused 408` 并停止读取；408 `r9` 带 `Date`（§6.6.1）、`Connection: close`、`Content-Type: text/plain; charset=utf-8`（§8.3），内容是 194 字节的错误说明，写明这是暂时状态、可在新连接上重发（§15.5）。之后按 RFC 9112 §9.6 关闭：服务器写出 408 后结束写方向（`XsShut`），客户端看到结束、不再发送（GET 一直未写出），HEAD 的其余部分到达但不被读取，客户端结束到达，服务器关闭（`XsGone`）。属于两个执行域，`CloseOn408` 每步成立 |
| `HSDHead2.head9_desync1`、`head9_not_core` | 冻结失步（`DM_short`），核心不成立 |
| `HSDHead2.head9_admitz`、`head9_admit`、`s2_counter9` | III-A 的每种解释都准入，含 S₂ 与严格客户端 |
| `HSDHead2.head9_fields`、`head9_end` | 四项义务在报文上的位置；结束时两端都已关闭，服务器只有一个条目、没有读取任何请求 |
| `HSDHead2.head9_verdict` | 以上全部 |

模型不能说明的与 F05 相同：`Date` 的值是否就是响应时刻、服务器是否有时钟，正文的文字是否说明了错误（`head9_fields` 只指出是哪些字节）。`head9` 的请求仍是 HEAD，408 仍带内容，所以它在 H₁ 下与 `head8` 一样被排除，**不改变完整 RFC 合规域的判定**。

**这个 NO 的确切含义与限制。**

- 它否定的是 `AdmitZ(L, S₂, C, e) ⇒ ¬Desync₁(e)`，L 为 MUST 或 SHOULD，C 为宽松或严格，`AdmitZ` 取 HSD-III-A 固定的 `Base`。用户调整后的首要命题因此在这个执行域下是 NO；它不是 HTTP/1.1 标准本身的定论。
- 解释点是 RFC 9110 §9.3.2，原句是 “The HEAD method is identical to GET except that the server MUST NOT send content in the response.”。原文没有写“服务器已识别出方法”这一条件；RFC 9112 §6.3 同样规定 HEAD 的响应在头部结束处终止；RFC 9112 §8 允许在请求不完整时发送错误响应，但没有豁免这条限制。用户据此裁决（HF-O51d）：

| 解释 | 含义 | 裁决 |
| --- | --- | --- |
| H₀ | 只在服务器能识别 HEAD 时适用禁止内容的义务 | 保留为解释候选，与现有 HF 相容 |
| H₁ | 对实际 HEAD 请求生成的响应都适用 | **主要的 RFC 合规解释** |
| H₂ | 方法未确定时，采用能保证上述义务的保守发送策略 | 可执行性研究，暂不作为规范原文 |

  H₁ 是本项目的规范解释裁决，不表示 IETF 已经解决这个争议。`AnswersFor` 与 H₀ 的执行语义都不改。
- **归档范围。** `head8`、`head8c`、`head8w`、`head9` 只支持形式化执行域（`Base`，即 H₀）上的结论。前三条的 408 没有 Date、Content-Type 与错误说明，请求也没有 User-Agent；`head9` 补齐了这些（HSD-F05）以及 F09 的关闭。但它们都违反 H₁，所以都不能归档到完整 RFC 合规域，补齐报文字段不改变这一点。
- **严格客户端的计数（HSD-F10）。** `ClientStrict` 用 `len (c_wait k) = 1` 计数，而 `HFXRun` 在 `XcStart` 时就把请求放进 `c_wait`。`head8`、`head8c`、`head9` 里的 GET 只登记了，一个字节也没有写出。所以 `head8_strict` 等定理证明的是**基于 `c_wait` 的策略准入**，不说明“恰有一个已发送的未答请求时不使用 408”这类策略也被证伪：若只数已开始发送的请求，这几条执行在读 408 时恰有一个。

  `HSDSent.head8w` 去掉了这个差别：它是 `head8` 加上一步，GET 在服务器取用之前就完整写出。读 408 时两个请求都已登记、已开始发送、已完整发送，都没有收到响应（`HSDSent.head8w_sent`），所以按这三种状态中的哪一种计数都是两个。它同样失步，并被 III-A 的全部解释组合准入（`HSDSent.head8w_common`）。因此在形式化域上，严格各格的 NO 不依赖 `c_wait` 的计数方式。按其他状态计数的策略没有另行写成定义，这一步是由 `head8w_sent` 的计数推出的；规范上哪些请求应算作未答（RFC 9112 §9.2 只要求按发送次序维护列表），仍需与 HF-Y 的 `K_start` 发送范围审计协调。`head8w` 也给 HEAD 的响应带内容，在 H₁ 下同样被排除。
- **关闭的范围（HSD-F12）。** `head8c` 证明了服务器主动关闭：停止读取，408 带 `Connection: close`，以 `XsShut` 结束写方向。它的事件序列到 `XsShut` 为止，没有 `XcEnd`、`XsEnd`、`XsGone`，所以没有证明双端完整关闭，强度低于 #1028 的 `closed_`（客户端看到结束、余下字节到达但不读取、客户端结束到达、`XsGone`）。`head9` 有这些步骤（`head9_end`）。两者的差别不影响形式化域上的 NO。
- 失步发生在客户端的第一次读取，与之后连接是否继续无关；`head8c` 说明关闭不改变结论。

## 三、判定表

两个域分别归档。每格同时适用于 MUST 和 SHOULD；“严格”指按 `c_wait` 计数的 `ClientStrict`；形式化域的 NO 在按已发送请求计数时也成立（`HSDSent.head8w`，HSD-F10）。

| 服务器解释 | 客户端 | III-A 形式化域（`Base`，H₀） | 完整 RFC 合规域（H₁） |
| --- | --- | --- | --- |
| S₀ | 宽松 | **NO** | **NO** |
| S₁ | 宽松 | **NO** | **NO** |
| S₂ | 宽松 | **NO** | **OPEN** |
| S₀ | 严格 | **NO** | **OPEN** |
| S₁ | 严格 | **NO** | **OPEN** |
| S₂ | 严格 | **NO** | **OPEN** |

**形式化域的依据。** S₀、S₁ 宽松是 HSD-III-A 的 `stray_zcounter`；其余各格是 `HSDHead.all_counter`。`head8` 同时是全部各格的反例（`HSDHead.common_counter`）。加上 408 后关闭的策略，各格仍为 NO（`HSDHead.close_counter`），也有共同反例（`HSDHead.common_close`）。S₂ 改为作答时判定、配宽松客户端时也是 NO（`HSDLate.at_counter`）。S₂ 与严格客户端的 NO 不来自空闲 408，而来自方法未知时的拒绝；空闲 408 一类在 S₂ 下整体排除（第四节）。

**完整 RFC 合规域的依据。** 两个 NO 来自 #1028 已验收的完整空闲 408 见证（`HSDClose.closed_`），它的请求是 GET，不受 §9.3.2 裁决影响。其余四行是 OPEN：本文的 HEAD 见证违反 H₁，包括字段完整的 `head9`；`late_` 缺 F05 的字段，也不属于决定时判定的 S₂。OPEN 不表示安全。

## 四、B05–B08：无请求而作整类排除（`HSDUnasked.v`）

冻结的 SD 2.0 在服务器作出响应时“没有站在任何请求上”时，给出 `Made_unasked`（`TRDesync.H_unasked`：`TRBook` 账目里该响应的字节标为 `Some None`）。它在失步里有两种用法：`DA_none`（客户端把这种响应的字节用作答复）与 `DA_passed_none`（需要中介的 `Passed`，单条 HTTP/1.1 连接没有）。原反例 `TRNeed.stray_` 正是 `DA_none`。

| 定理 | 内容 |
| --- | --- |
| `HSDUnasked.BI`、`bi_server`、`run_bi` | B05：`TRBook` 的账目与服务器状态一致，位置、已到达字节、条目一一对应；账目上没有请求的条目必是 `Idled`，不是读到零字节的请求，也不是拒绝（拒绝要求请求已开始，`HFSeq.RefusedAt`） |
| `HSDUnasked.unasked_idled` | B05–B06 一般刻画：每条 HF 运行上，标为 `Some None` 的响应字节都来自为一个 `Idled` 条目作出的 `XsAnswer` 或 `XsSwitch` |
| `HSDUnasked.idled_not_tunnel`、`switch_not_idled` | 408 不是协议切换，所以 `XsSwitch` 从不为 `Idled` 条目作出 |
| `HSDUnasked.idled_no_back`、`idled_no_unasked`、`idled_no_da_none` | B07：`ServerIdled` 下没有 `Some None` 字节，冻结行为里没有 `Made_unasked`，因而没有 `DA_none`、`DA_passed_none` |
| `HSDUnasked.znone_no_unasked`、`admitz_no_unasked` | B07–B08：对 S₂（`ZRule ZNone`）同样成立，两个层级，客户端宽松或严格 |

这是用户要求优先完成的“整类失步排除定理”：在 S₂ 下，空闲 408 这一类归属失步被整体排除，不只是排除了原见证。

## 五、B08 的一部分：请求边界（`HSDBound.v`）

`TRHop.hop_is`：HTTP/1.1 上冻结核心成立，当且仅当 `BoundaryB`、`HopB`、`Ends_`、`Out_` 四项都成立。本文证明第一项在 HF 的每条运行上成立，不需要任何解释参数。

| 定理 | 内容 |
| --- | --- |
| `HSDBound.run_texts` | 客户端已写与待写的字节，恰是它的各个请求文本依次相接，每个都属于严格文法 |
| `HSDBound.seq_cut` | 服务器按条目读过的输入，恰好结束在客户端前若干个请求的末尾，每个条目一个请求 |
| `HSDBound.boundary_here` | 服务器在读取状态时，未读输入是客户端下一个请求起的内容，下一个请求的起点就是服务器的位置 |
| `HSDBound.at_mode` | 账目“站在请求之内”（`bk_at`）时，服务器不在读新请求 |
| `HSDBound.run_boundary` | `BoundaryB`：账目记下的每个请求都从客户端某个请求的起点开始，记为完整取走的恰是该请求的全部文本 |

## 六、H₁ 域上剩下的证明义务

下一阶段的首要命题是 $\forall e,\ Base_{\mathrm{SHOULD}}(e) \land S_2(e) \land H_1(e) \Rightarrow \neg Desync_{2.0}(e)$，MUST 域同步处理。`head8` 等见证不在 H₁ 域里。第四节的结论对 `Base` 中满足 S₂ 的每条执行成立，第五节对 HF 的每条运行成立，所以加上 H₁ 后仍然成立。

**三个条件不能互相替换（HSD-F11）。**

| 条件 | 含义 | 现有的联系 |
| --- | --- | --- |
| H₁ | 实际 HEAD 请求的响应没有内容 | 还没有形式定义 |
| F：`HFMulti.Framings` | 两端对响应的成帧依据一致 | 在 HF 的运行上与 `HSRefuse.HeadKnown` 等价（`HSRefuse.head_known_iff`） |
| E：`TRHop.Ends_` | 两端实际确定的响应字节边界一致 | `HeadKnown` 加 `Straight_` 足以得到它（`HSBlind.head_known_ends`）；逆命题没有证 |

H₁ 与 F、E 之间的关系都**没有证明**。H₁ 只说没有内容，`HeadKnown` 要求按 HEAD 成帧，后者看来更强（`docs/hf-o51-v1.md` 0.1 节前的说明）。因此先独立定义 H₁，再证明它与另外两者的关系，不把结论所需的边界一致写进合规域的定义（B12、B14）。

| 义务 | 现有工具 | 困难 |
| --- | --- | --- |
| `Ends_`（两端对响应边界一致） | `TRStandard.ends_standard`：需要 `HFMulti.Framings` 与 `TRNumber.Straight_` | `Framings` 要求**每个**日志条目的 HEAD 成帧都与客户端一致。在 S₂ 运行上它不成立：`Idled` 条目的成帧方法不可能是 HEAD（`HFDuplex.AnswersFor`），客户端对应的请求却可能是 HEAD。这个条目在 S₂ 下从不作答，不构成失步，但现有引理用不上。做法：先证“除未作答的 `Idled` 条目外处处一致”（拒绝条目由 `RefusalStep` 的方法固定得到），再把 `TRStandard`、`HFMulti` 中用到的引理改写成这个较弱的版本 |
| `Straight_`（客户端不丢弃字节） | — | 需要证明 S₂ 下服务器写出的响应不超过客户端的未答请求 |
| `HopB`（响应字节归属） | `TRNumber.same_number` | 需要 `Ends_`、`Straight_`，以及账目条目与客户端请求编号的对应（`run_boundary` 的加强） |
| `Out_`（离开 HTTP 一致） | `TRNumber.level_out`、`TREnds.level_exact` | 需要 `Ends_`、`Straight_` |
| 边界承诺（`TRPledge.Bound_in`） | `TRPledge.core_with` | `pledge_right` 要求所有运行满足核心，不能直接用。不得为了得到 YES 而收窄冻结 SD 2.0 所量化的续行集合；如果确实需要限制续行，要证明限制前后的关系，并把新命题单独归档（B19） |

按现有工具，S₂ 的 `Ends_` 需要“已作答条目的成帧与客户端一致”。H₁ 能否推出它尚未证明（B14）；未作答的 `Idled` 条目怎样处理是 B15。这些完成后，H₁ 域上的 S₂ 才能给出 YES 或 NO。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDHead HSDHead2 HSDIdle HSDIdle2 HSDInterp HSDLate HSDOne HSDSent HSDTwo HSDUnasked HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3337 -->
