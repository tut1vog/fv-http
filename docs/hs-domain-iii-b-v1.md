# HSD-III-B（第一部分）：S₂ 的判定，空闲 408 整类排除与请求边界

本阶段按用户 2026-12-30 调整后的 III-B 任务表做 B01–B08 中已经闭合的部分。首要命题是

$$\forall e,\ AdmitZ(\mathrm{SHOULD}, S_2, \mathrm{Lax}, e) \Rightarrow \neg Desync_1(e)$$

MUST 域同时处理。HF 的执行语义、冻结的 SD 2.0 定义与事实提取、HSD-III-A 的解释参数都没有改动，没有引入公理。Rocq 源码：`theories/HSDZero.v`、`theories/HSDLate.v`、`theories/HSDUnasked.v`、`theories/HSDBound.v`、`theories/HSDHead.v`、`theories/HSDHead2.v`。

**结论先行。**

- **在 HSD-III-A 固定的执行域（`Base`）下，S₂ 的 MUST、SHOULD 两格是 NO**，宽松与严格客户端都是 NO（第二节，`HSDHead.s2_counter`）。这不是标准级定论：它依赖下一条的 §9.3.2 解读，该解读待用户裁决。反例不是空闲 408，而是“方法未知时的拒绝”：服务器只收到 HEAD 请求行的两个八位组就超时，作出请求级的 408（`Refused`，不是 `Idled`），按非 HEAD 方法带内容成帧；客户端按自己的 HEAD 只取头部，把整条 408 判为已结束（冻结 SD 2.0 的 `D_message`）。这条执行就是 HS309 的 `HSLimit.rfc_head_desync` 写成事件；它没有 `Idled` 条目，所以 S₀、S₁、S₂ 都准入；读 408 时客户端有两个未答请求，所以严格客户端也准入。HSD-III-A 两张表的每一格都因此是 NO（`HSDHead.all_counter`），加上 408 后关闭的策略也一样（`HSDHead.close_counter`）。
- 这个 NO 依赖一个解释点（**待用户裁决**）：RFC 9110 §9.3.2 “服务器 MUST NOT 在 HEAD 的响应里发送内容”是否约束服务器尚未读到方法的响应（HF-O51d，未定）。`Base` 按服务器所知的内容理解它（`HFDuplex.AnswersFor`）。若按联合执行理解，这条执行违反该 MUST，不在 MUST 域里，S₂ 的问题在加上这条义务的域上重新打开（第六节）。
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
| `HSDHead.head8_strict` | 读 408 时客户端有两个未答请求，严格客户端也准入 |
| `HSDHead.s2_counter` | S₂ 配任一客户端，MUST、SHOULD 两层都是 **NO** |
| `HSDHead.all_counter`、`no_cell_safe` | HSD-III-A 的两张表（`AdmitZ` 与 `Admit`）每一格都有反例 |
| `HSDHead.head8c_run`、`head8c_close408`、`head8c_says_close`、`close_counter` | `head8c`：同一情形，服务器在拒绝时停止读取（`HFLimits.CloseOn408` 每步成立），408 带 `Connection: close`，运行以服务器关闭（`XsShut`）结束（对照 HSD-F09）；仍是冻结失步，仍被每一格准入。所以 408 后关闭的策略（HSD-H1-03）不能消除它：客户端误读的字节在关闭之前 |

**规范依据。** 服务器在没有完整请求时作 408 是 RFC 9110 §15.5.9 的情形；它只有两个八位组，读不出方法，只能按 `HFDuplex.AnswersFor` 为非 HEAD、非 CONNECT 方法成帧，带内容是 GET 成帧组允许的写法（`HSLimit.r408c_wrote`）。客户端对 HEAD 的响应不读内容，是 RFC 9112 §6.3 第 1 项。HEAD 后流水线发送 GET 是 RFC 9112 §9.3.2 允许的。

**补齐 HSD-F05 与 HSD-F09 的版本（`HSDHead2.v`）。** `head9` 用 `HSDIdle2`、`HSDClose` 的做法补齐 F05 的四项与 F09 的关闭，机制与 `head8` 相同：

| 定理 | 内容 |
| --- | --- |
| `HSDHead2.head9_run`、`head9_trace`、`head9_close408` | HEAD `hq` 与流水线 GET `gq9` 都带 `User-Agent`（RFC 9110 §10.1.5）；服务器收到两个八位组时超时，记 `Refused 408` 并停止读取；408 `r9` 带 `Date`（§6.6.1）、`Connection: close`、`Content-Type: text/plain; charset=utf-8`（§8.3），内容是 194 字节的错误说明，写明这是暂时状态、可在新连接上重发（§15.5）。之后按 RFC 9112 §9.6 关闭：服务器写出 408 后结束写方向（`XsShut`），客户端看到结束、不再发送（GET 一直未写出），HEAD 的其余部分到达但不被读取，客户端结束到达，服务器关闭（`XsGone`）。属于两个执行域，`CloseOn408` 每步成立 |
| `HSDHead2.head9_desync1`、`head9_not_core` | 冻结失步（`DM_short`），核心不成立 |
| `HSDHead2.head9_admitz`、`head9_admit`、`s2_counter9` | III-A 的每种解释都准入，含 S₂ 与严格客户端 |
| `HSDHead2.head9_fields`、`head9_end` | 四项义务在报文上的位置；结束时两端都已关闭，服务器只有一个条目、没有读取任何请求 |
| `HSDHead2.head9_verdict` | 以上全部 |

模型不能说明的与 F05 相同：`Date` 的值是否就是响应时刻、服务器是否有时钟，正文的文字是否说明了错误（`head9_fields` 只指出是哪些字节）。§9.3.2 的解读仍待用户裁决。

**这个 NO 的确切含义与限制。**

- 它否定的是 `AdmitZ(L, S₂, C, e) ⇒ ¬Desync₁(e)`，L 为 MUST 或 SHOULD，C 为宽松或严格，`AdmitZ` 取 HSD-III-A 固定的 `Base`。用户调整后的首要命题因此在这个执行域下是 NO；§9.3.2 的解读待用户裁决，裁决之前不能写成 HTTP/1.1 标准本身的定论。
- 解释点是 RFC 9110 §9.3.2，原句是 “The HEAD method is identical to GET except that the server MUST NOT send content in the response.”。条文没有说明服务器尚未读到方法时是否受此约束。按服务器所知理解（`Base` 的读法），这里没有违反义务；按联合执行理解，服务器对一个 HEAD 请求发了内容，违反 MUST，执行不在 MUST 域里。HF 把这个问题登记为 HF-O51d，HS-VI-C（`HSBlind.head_known_ends`）已证明：联合执行上的 HEAD 成帧条件 `HSRefuse.HeadKnown` 加上客户端不丢弃，足以得到 `Ends_`。
- **归档范围。** `head8`、`head8c` 的 408 没有 Date、Content-Type 与错误说明，请求也没有 User-Agent，所以这两条见证只支持形式化执行域（`Base`）上的结论，不能归档到完整 RFC 合规域。`head9` 补齐了这些（HSD-F05）以及 F09 的关闭，结论不变；它能否归档到完整 RFC 合规域，还取决于用户对 §9.3.2 的裁决。
- 失步发生在客户端的第一次读取，与之后连接是否继续无关；`head8c` 说明关闭不改变结论。

## 三、两张表的变化

| 服务器解释 | 客户端 | MUST | SHOULD | 依据 |
| --- | --- | --- | --- | --- |
| S₀ | 宽松 | NO | NO | HSD-III-A，`stray_zcounter`；本文 `head8` 也是 |
| S₁ | 宽松 | NO | NO | 同上 |
| S₂（决定时判定） | 宽松 | **NO** | **NO** | 本文 `s2_counter`（`Base` 下；§9.3.2 解读待裁决） |
| S₂（作答时判定） | 宽松 | **NO** | **NO** | 本文 `at_counter`；`head8` 也是 |
| S₀、S₁、S₂ | 严格 | **NO** | **NO** | 本文 `all_counter`（`head8` 读 408 时有两个未答请求） |
| 以上各格，加 408 后关闭 | 两种 | **NO** | **NO** | 本文 `close_counter` |

本表各格都在 HSD-III-A 固定的 `Base` 下；按联合执行理解 §9.3.2 时，S₂ 与严格客户端各格不由本文决定（第六节），该解读待用户裁决。空闲 408 一类（第四节）在 S₂ 下整体排除；表中 S₂ 与严格客户端的 NO 来自另一类，即方法未知时的拒绝。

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

## 六、按联合执行理解 §9.3.2 时剩下的证明义务

若把 §9.3.2 读成联合执行上的义务（服务器为客户端的 HEAD 作的响应不带内容），`head8` 不在 MUST 域里，S₂ 的问题在“`Base` 加上这条义务”的域上重新打开。那个域上的判定还需要下面几项。第四、五节的结论在那个域上照样成立。

| 义务 | 现有工具 | 困难 |
| --- | --- | --- |
| `Ends_`（两端对响应边界一致） | `TRStandard.ends_standard`：需要 `HFMulti.Framings` 与 `TRNumber.Straight_` | `Framings` 要求**每个**日志条目的 HEAD 成帧都与客户端一致。在 S₂ 运行上它不成立：`Idled` 条目的成帧方法不可能是 HEAD（`HFDuplex.AnswersFor`），客户端对应的请求却可能是 HEAD。这个条目在 S₂ 下从不作答，不构成失步，但现有引理用不上。做法：先证“除未作答的 `Idled` 条目外处处一致”（拒绝条目由 `RefusalStep` 的方法固定得到），再把 `TRStandard`、`HFMulti` 中用到的引理改写成这个较弱的版本 |
| `Straight_`（客户端不丢弃字节） | — | 需要证明 S₂ 下服务器写出的响应不超过客户端的未答请求 |
| `HopB`（响应字节归属） | `TRNumber.same_number` | 需要 `Ends_`、`Straight_`，以及账目条目与客户端请求编号的对应（`run_boundary` 的加强） |
| `Out_`（离开 HTTP 一致） | `TRNumber.level_out`、`TREnds.level_exact` | 需要 `Ends_`、`Straight_` |
| 边界承诺（`TRPledge.Bound_in`） | `TRPledge.core_with` | `pledge_right` 要求所有运行满足核心，不能直接用；需要把承诺的续行限制在 S₂ 内 |

在那个域上，S₂ 的 `Ends_` 正好需要“已作答条目的成帧与客户端一致”，也就是这条义务在冻结模型里的写法；未作答的 `Idled` 条目不受它约束。这些完成后，那个域上的 S₂ 才能给出 YES 或 NO。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDHead HSDHead2 HSDIdle HSDInterp HSDLate HSDOne HSDTwo HSDUnasked HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3259 -->
