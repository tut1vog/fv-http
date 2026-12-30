# HSD-III-B（第一部分）：S₂ 下的空闲 408 整类排除与请求边界

本阶段按用户 2026-12-30 调整后的 III-B 任务表做 B01–B08 中已经闭合的部分。首要命题是

$$\forall e,\ AdmitZ(\mathrm{SHOULD}, S_2, \mathrm{Lax}, e) \Rightarrow \neg Desync_1(e)$$

MUST 域同时处理。HF 的执行语义、冻结的 SD 2.0 定义与事实提取、HSD-III-A 的解释参数都没有改动，没有引入公理。Rocq 源码：`theories/HSDZero.v`、`theories/HSDLate.v`、`theories/HSDUnasked.v`、`theories/HSDBound.v`。

**结论先行。**

- S₂（决定时判定）与 `ServerIdled` 在 HF 的运行上准入同一批执行，不存在严格包含（B03–B04）。
- S₂ 下，冻结 SD 2.0 的“无请求而作”整类失步（`DA_none`、`DA_passed_none`）被排除，两个层级、两种客户端都成立（B05–B08）。
- 冻结核心四个组成之一 `BoundaryB` 在 HF 的每条运行上成立（B08 的一部分）。
- **S₂ 的 MUST、SHOULD 两格仍为 OPEN。** 冻结定义里的报文、消耗、`DA_other`、状态四类失步还没有排除；剩下的义务见第五节，在叠加分支上继续。

**适用域与来源前提。** 失步判定用冻结的 SD 2.0（`HSDOne.Desync1`）；执行是 HF 的单条 HTTP/1.1 连接（`HFXRun.XRun`），域是 HSD-III-A 的 `HSDInterp.Base`（`TraceRfc`、`TraceBoth`）。第一节、第三节的结论**依赖 HF 客户端只发送严格文法的请求**（`HFXRun.xfacts` 对 `XcStart` 要求 `ReqOctets strict`）：S₂ 与 `ServerIdled` 等价、“只有空行到达”不会出现，都由此而来；客户端会发空行的模型不在本文范围内。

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

## 二、两张表的变化

| 服务器解释 | 客户端 | MUST | SHOULD | 依据 |
| --- | --- | --- | --- | --- |
| S₀ | 宽松 | NO | NO | HSD-III-A，`stray_zcounter` |
| S₁ | 宽松 | NO | NO | HSD-III-A，`stray_zcounter` |
| S₂（决定时判定） | 宽松 | OPEN | OPEN | 本文排除了无请求而作整类（第三节），其余四类未排除 |
| S₂（作答时判定） | 宽松 | **NO** | **NO** | 本文 `at_counter` |
| S₀、S₁、S₂ | 严格 | OPEN | OPEN | 未变 |

## 三、B05–B08：无请求而作整类排除（`HSDUnasked.v`）

冻结的 SD 2.0 在服务器作出响应时“没有站在任何请求上”时，给出 `Made_unasked`（`TRDesync.H_unasked`：`TRBook` 账目里该响应的字节标为 `Some None`）。它在失步里有两种用法：`DA_none`（客户端把这种响应的字节用作答复）与 `DA_passed_none`（需要中介的 `Passed`，单条 HTTP/1.1 连接没有）。原反例 `TRNeed.stray_` 正是 `DA_none`。

| 定理 | 内容 |
| --- | --- |
| `HSDUnasked.BI`、`bi_server`、`run_bi` | B05：`TRBook` 的账目与服务器状态一致，位置、已到达字节、条目一一对应；账目上没有请求的条目必是 `Idled`，不是读到零字节的请求，也不是拒绝（拒绝要求请求已开始，`HFSeq.RefusedAt`） |
| `HSDUnasked.unasked_idled` | B05–B06 一般刻画：每条 HF 运行上，标为 `Some None` 的响应字节都来自为一个 `Idled` 条目作出的 `XsAnswer` 或 `XsSwitch` |
| `HSDUnasked.idled_not_tunnel`、`switch_not_idled` | 408 不是协议切换，所以 `XsSwitch` 从不为 `Idled` 条目作出 |
| `HSDUnasked.idled_no_back`、`idled_no_unasked`、`idled_no_da_none` | B07：`ServerIdled` 下没有 `Some None` 字节，冻结行为里没有 `Made_unasked`，因而没有 `DA_none`、`DA_passed_none` |
| `HSDUnasked.znone_no_unasked`、`admitz_no_unasked` | B07–B08：对 S₂（`ZRule ZNone`）同样成立，两个层级，客户端宽松或严格 |

这是用户要求优先完成的“整类失步排除定理”：在 S₂ 下，空闲 408 这一类归属失步被整体排除，不只是排除了原见证。

## 四、B08 的一部分：请求边界（`HSDBound.v`）

`TRHop.hop_is`：HTTP/1.1 上冻结核心成立，当且仅当 `BoundaryB`、`HopB`、`Ends_`、`Out_` 四项都成立。本文证明第一项在 HF 的每条运行上成立，不需要任何解释参数。

| 定理 | 内容 |
| --- | --- |
| `HSDBound.run_texts` | 客户端已写与待写的字节，恰是它的各个请求文本依次相接，每个都属于严格文法 |
| `HSDBound.seq_cut` | 服务器按条目读过的输入，恰好结束在客户端前若干个请求的末尾，每个条目一个请求 |
| `HSDBound.boundary_here` | 服务器在读取状态时，未读输入是客户端下一个请求起的内容，下一个请求的起点就是服务器的位置 |
| `HSDBound.at_mode` | 账目“站在请求之内”（`bk_at`）时，服务器不在读新请求 |
| `HSDBound.run_boundary` | `BoundaryB`：账目记下的每个请求都从客户端某个请求的起点开始，记为完整取走的恰是该请求的全部文本 |

## 五、剩下的证明义务

| 义务 | 现有工具 | 困难 |
| --- | --- | --- |
| `Ends_`（两端对响应边界一致） | `TRStandard.ends_standard`：需要 `HFMulti.Framings` 与 `TRNumber.Straight_` | `Framings` 要求**每个**日志条目的 HEAD 成帧都与客户端一致。在 S₂ 运行上它不成立：`Idled` 条目的成帧方法不可能是 HEAD（`HFDuplex.AnswersFor`），客户端对应的请求却可能是 HEAD。这个条目在 S₂ 下从不作答，不构成失步，但现有引理用不上。做法：先证“除未作答的 `Idled` 条目外处处一致”（拒绝条目由 `RefusalStep` 的方法固定得到），再把 `TRStandard`、`HFMulti` 中用到的引理改写成这个较弱的版本 |
| `Straight_`（客户端不丢弃字节） | — | 需要证明 S₂ 下服务器写出的响应不超过客户端的未答请求 |
| `HopB`（响应字节归属） | `TRNumber.same_number` | 需要 `Ends_`、`Straight_`，以及账目条目与客户端请求编号的对应（`run_boundary` 的加强） |
| `Out_`（离开 HTTP 一致） | `TRNumber.level_out`、`TREnds.level_exact` | 需要 `Ends_`、`Straight_` |
| 边界承诺（`TRPledge.Bound_in`） | `TRPledge.core_with` | `pledge_right` 要求所有运行满足核心，不能直接用；需要把承诺的续行限制在 S₂ 内 |

这些完成后，S₂ 的 SHOULD 格才能给出 YES 或 NO。
