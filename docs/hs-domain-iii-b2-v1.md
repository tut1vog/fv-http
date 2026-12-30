# HSD-III-B（第二部分）：S₂ 在 H₁ 下的判定（待用户评审）

**状态：待用户评审。** 本文的判定在评审通过前不写入正式判定表；评审期间 PR 1045 的内容固定。S₀、S₁ 配严格客户端的格子不在本 PR，放到后续 PR。

本阶段按用户 2026-12-30 的任务表做 B11–B20 与 F13–F16。主命题是

$$\forall e,\ Base_L(e) \wedge S_2(e) \wedge H_{1,sem}(e) \wedge H_{1,wire}(e) \Rightarrow \neg Desync_{2.0}(e),\quad L \in \{\mathrm{MUST}, \mathrm{SHOULD}\}$$

HF 的执行语义、冻结的 SD 2.0（`Desync1`、`deeds1` 的构造子、`DM_short`、续行集）、HSD-III-A 的解释参数、`HFDuplex.AnswersFor`、H₀ 的执行语义都没有改动，没有引入公理。Rocq 源码：`theories/HSDSent.v`（第二部分新增的定义与定理）、`HSDPledge.v`、`HSDH1.v`、`HSDEnds.v`、`HSDWire.v`、`HSDEndsH.v`、`HSDH1Frame.v`、`HSDStraight.v`、`HSDHop.v`、`HSDOut.v`、`HSDVerdict.v`。

**结论先行。**

- **在完整 RFC 合规域（H₁）上，S₂ 的每一格都是 YES，待评审**：MUST 与 SHOULD 两层，宽松与严格客户端（`HSDVerdict.s2_h1_safe`）。每一格都有执行，不是空真（`HSDVerdict.s2_h1_cells`，见证 `HSDH1.head8z`）。
- 证明没有用到层级，也没有用到客户端的选择：只要一条 HF 运行、S₂、H₁ 三项（`HSDVerdict.s2_h1_run`）。所以这个 YES 不依赖 SHOULD 级义务。
- S₀、S₁ 配宽松客户端仍是 NO（`HSDH1.h1_lax_counter`）；S₀、S₁ 配严格客户端仍为 OPEN，本 PR 不处理。
- III-A 的形式化执行域（H₀）上各格仍是 NO（第一部分，`HSDHead.all_counter`），H₀ 保留为平行研究域。

## 一、这个 YES 依赖的范围与前提

下面每一项都是 `s2_h1_safe` 的前提或模型边界。任一项改变，结论都要重新证明。

| 前提 | 在模型中是什么 | 说明 |
| --- | --- | --- |
| 执行模型 | HF 的单条 HTTP/1.1 连接 `HFXRun.XRun`，服务器按 `QARead.std` 读取 | HF 对 RFC 的过度近似（例如超限判断是外部契约 `HFLimits.LimitExceeded`，见 HF-O51）原样保留。结论只对 HF 准入的执行成立 |
| 客户端只发严格文法的请求 | `HFXRun.xfacts` 对 `XcStart` 要求 `ReqOctets strict` | 用于 S₂ 与 `ServerIdled` 等价（`HSDZero.zero_idled_iff`）、请求边界（`HSDBound.run_boundary`）、请求编号（`HSDHop.run_ni`）。发送不合文法字节的客户端不在域内 |
| 拓扑 | 一个客户端、一个源服务器、一条连接，没有中介 | 冻结 SD 2.0 的中介事实（`Passed` 等）不出现。多跳、多连接不在本结论内 |
| 失步的定义 | 冻结 SD 2.0 的 `HSDOne.Desync1`，含边界承诺 | 承诺不增加失步（`HSDPledge.pledges_add_none`），续行集没有收窄 |
| S₂ 的判定时刻 | `HSDInterp.ZRule ZNone`：在服务器**决定**空闲（`Idled` 条目产生）时判定零到达 | 改在**作答**时判定的 S₂（`HSDLate.ZRuleAt`）两层都是 NO（`HSDLate.at_counter`）。本文的 YES 只属于决定时判定的 S₂ |
| H₁-sem | `HSDH1.H1sem`：组号为 i 的每个响应实例，若客户端第 i 个请求是 HEAD，则响应没有内容（RFC 9110 §9.3.2） | 请求按组号与客户端同号的请求对应（RFC 9112 §9.3 的顺序关联）。只看服务器的响应实例，不看客户端读到的位置 |
| H₁-wire | `HSDH1.H1wire`：同一条件下，服务器为该响应写出的文本恰在它自己的头部结束处结束（`WireHead`，RFC 9112 §6.3 第 1 项） | 只读 `ri_text` 与 `ri_rsp` 的字段，不用客户端的读取终点、`Ends_`、`Framings`、`Core`、`Desync1`，不限制之后的响应（F13–F16，第二节） |
| 层级与客户端 | 未使用 | `Base` 只用于取出 `XRun` |

**仍由人工审查、没有形式化的 RFC 义务。** 这些义务不进入定理，YES 也不依赖它们：
- `Date`、`Content-Type`、`User-Agent` 与 4xx 错误说明的内容义务（HSD-F05）；模型不能说明 `Date` 的值是否为响应时刻、正文是否说明了错误。
- 408 之后的关闭方式与双端完整关闭（HSD-F09、F12），以及客户端收到 408 后的重发（RFC 9110 §15.5.9，MAY，未模拟）。
- 超限判断本身（`LimitExceeded` 是外部契约），请求行 8000 字节的处理能力（`LineSupport`，不在默认条件内）。
- H₁ 是本项目的解释裁决（用户，2026-12-30），不表示 IETF 已解决 §9.3.2 的争议。

## 二、H₁ 的形式化（B12–B13、F13–F16）

| 定理 | 内容 |
| --- | --- |
| `HSDH1.H1sem`、`H1wire`、`H1`、`AdmitH1` | 两项义务与准入 |
| `HSDH1.head8_not_h1`、`head8c_not_h1`、`head8w_not_h1` | 第一部分的 HEAD 见证都不满足 H₁-sem |
| `HSDH1.head8z_admit`、`h1_domain` | 408 带 `Content-Length: 0` 的 HEAD 执行属于每一格；`AdmitH1` 包含于 `AdmitZ` |
| `HSDH1.head8k_admit`、`head8k_not_wire`、`sem_counter` | 空分块 408：满足 H₁-sem、不满足 H₁-wire，并且失步。所以只有内容义务的 H₁ 不够，用户据此把 H₁ 拆为两项，`head8k` 被完整 RFC 合规域排除 |
| `HSDH1.head_octets_wire`、`wire_keeps_head`、`wire_keeps_fields` | F15：H₁-wire 不限制状态码与字段，只限制写出的文本 |
| `HSDH1.framings_h1`、`head_known_h1`、`sem_not_wire` | F16：`Framings` ⇒ H₁；两项义务互不蕴含 |

## 三、成帧接口与 `Ends_`（B14、B17）

用户要求：H₁ 推不出现有证明所需的成帧条件时，先检查接口是否要求过强。检查的结果是接口过强，有两处。

- `TRStandard.ends_standard` 要求日志**每个**条目满足 `Framings`，但只在已作答条目上用到它（`HSDEnds.ends_answered`，只要求 `FramingsG`）。
- 即使只看已作答条目，`head8z`（客户端发 HEAD、服务器按 GET 成帧、没有内容）也不满足 `FramingsG`，而两端读到的字节相同（`HSDH1.h1_not_framings`）。`HSDWire.wire_as_head`：没有内容、在自身头部结束、不是 101 的响应，逐字节也是 HEAD 的响应。据此 `HSDEndsH.FramingsH` 允许这种情形，`HSDEndsH.ends_h` 由 `FramingsH` 与 `Straight_` 得出 `Ends_`。

`HSDH1Frame.h1_framings`：在 HF 的每条运行上 H₁ ⇒ `FramingsH`，不需要 S₂ 或层级。`h1_ends`：H₁ ∧ `Straight_` ⇒ `Ends_`。

## 四、`Straight_`（B15–B16）

| 定理 | 内容 |
| --- | --- |
| `HSDStraight.gens_sent` | S₂ 下服务器给出的每个响应都属于客户端已发出的请求：日志里超出客户端请求的条目只能是 `Idled`（`HSRefuse.conn_log_extra`），S₂ 不为它作答，它也不能以切换作答（`idle_no_tunnel`）；提前响应属于头部已读的请求（`bodying_sent`） |
| `HSDStraight.after_count` | 两端边界一致时，放在客户端已读位置之后的响应，编号不小于客户端的计数 |
| `HSDStraight.extra_none`、`s2_straight` | 所以客户端不等待任何请求时，输入里没有剩余字节；对运行归纳，每个前缀的 `Ends_` 由 `ends_h` 给出 |
| `HSDStraight.h1_s2_ends` | S₂ ∧ H₁ ⇒ `Straight_` ∧ `Ends_` |

B15（未作答的 `Idled` 条目）在这里处理：它们不产生响应，所以不进入 `gens_sent`，也不移动客户端的计数。

## 五、`HopB` 与 `Out_`（B18）

| 定理 | 内容 |
| --- | --- |
| `HSDHop.NIb`、`run_ni` | `TRBook` 的账目与客户端编号一致：第 j 个条目指向第 j 个账目请求，它的位置就是客户端第 j 个请求的位置；读头部时账目多一项 |
| `HSDHop.run_back` | S₂ 下每个响应的标签是客户端同号请求的位置 |
| `HSDHop.s2_hop` | S₂ ∧ `Ends_` ∧ `Straight_` ⇒ `HopB` |
| `HSDOut.give_tunnel` | 服务器恰在按客户端方法成帧为 tunnel 的最终响应处离开 HTTP；按服务器自己的方法成帧时，客户端请求是 HEAD，响应不是 101，也不是切换 |
| `HSDOut.s2_out` | `FramingsH` ∧ `Ends_` ∧ `Straight_` ⇒ `Out_`：客户端读到同一状态码，于是在同一响应切换；它也不会跳过一个分帧正确的最终响应（`Response.rprofile_le_strict_floor`） |

## 六、判定（B19–B20）

| 定理 | 内容 |
| --- | --- |
| `HSDPledge.pledge_core`、`pledges_add_none`、`core_desync1` | B19：HF 运行上边界承诺不增加失步；`Core (Wire t)` ⇒ ¬`Desync1` |
| `HSDVerdict.s2_h1_core` | HF 运行 ∧ `ServerIdled` ∧ H₁ ⇒ `Core (Wire t)`，经 `TRHop.hop_is` 的四项：`BoundaryB`（`HSDBound.run_boundary`）、`HopB`、`Ends_`、`Out_` |
| `HSDVerdict.s2_h1_safe` | 主命题：`AdmitH1 L ZNone cx c d t` ⇒ ¬`D c d t`，任意 L、cx |
| `HSDVerdict.s2_h1_cells`、`s2_h1_run` | 每格非空；只需运行、S₂、H₁ |

**判定表（完整 RFC 合规域，H₁；待评审）。**

| 服务器 | 宽松客户端 MUST | 宽松客户端 SHOULD | 严格客户端 MUST | 严格客户端 SHOULD |
| --- | --- | --- | --- | --- |
| S₀ | NO | NO | OPEN | OPEN |
| S₁ | NO | NO | OPEN | OPEN |
| S₂（决定时判定） | **YES** | **YES** | **YES** | **YES** |

形式化执行域（H₀）的表不变：每格 NO（第一部分）。

## 七、F10：按发送状态计数

`HSDSent.sent_waits`、`UseFinal408Sent`、`ClientStrictSent` 把严格客户端按已发送的请求计数写成定义（第一部分只说明了这种计数方式，没有写成定义）。`head8w_strict_sent`、`head8w_both_counts`：`head8w` 在两种计数下都是严格客户端的执行，并且失步，所以形式化域上严格各格的 NO 不依赖计数方式。

## 八、仍然 OPEN

- S₀、S₁ 配严格客户端（后续 PR）。
- 多跳、多连接、HTTP/2、HTTP/3 上 S₂ 的对应命题。
- 作答时判定的 S₂ 是 NO，不是 OPEN；只有决定时判定的 S₂ 是 YES。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDInterp HSDLate HSDOne HSDOut HSDPledge HSDSent HSDStraight HSDTwo HSDUnasked HSDVerdict HSDWire HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3393 -->
