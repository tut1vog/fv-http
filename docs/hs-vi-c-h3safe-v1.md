# HS-VI-C／HS670：四条 HTTP/3 执行的安全判定（第一份二值结论）

本轮一个文件：`theories/HSH3Safe.v`。HS669-C-2 把 HS 的执行接到了冻结的 `TRUnits3.src3_core`，这一轮回答它留下的那个问题：**到底有没有失步。**

**结论（四条具体执行）**

| 连接 | 执行 | `Core (Src3 c)` | `Desync3 c` | 定理 |
|---|---|---|---|---|
| `HSH3Core.fit_c` | HS660 正常请求／响应 | **YES** | **NO** | `HSH3Safe.fit_verdict` |
| `HSH3Core.part_c` | HS669-C-1 分阶段（A／B／C） | **YES** | **NO** | `HSH3Safe.part_verdict` |
| `HSH3Core.mix_c` | HS661 两流反序完成 | **YES** | **NO** | `HSH3Safe.mix_verdict` |
| `HSH3Core.cut_c` | HS666 合法取消 | **YES** | **NO** | `HSH3Safe.cut_verdict` |

**这属于哪一层执行域**：用户列的四层里，这是**第四层**——当前实际接入的四条具体执行，每条都是 `HSH3Fit.H3Fit` 意义下的合规执行，且各自配了本轮选定的声明扩展。**本文件没有任何关于整个 `H3Fit` 的结论，更没有关于 HTTP 标准的结论。** 推广到第二层（双端合规的全部执行）与用户定下的三种执行域，是后续工作。**待用户评审。**

## 一、判定怎么来的：全部走冻结定义

冻结的 `TRUnits3.src3_core` 说 `Core (Src3 c) ⟺ ~ Desync3 c`，而 `TRUnits.desync_u_is` 把 `Desync3` 拆成两件事：连接事实层面的 `TRDesync.Desync (deeds3 c)`，以及单元层面的**无来源消费** `TRUnits.D_unsourced`。本轮两边都证。

### 连接事实层面

`TRConn3.conn3_core` 给出 `Core (Conn3 c)`，要四项：`HFXH3End.CRun`、两端的 `TRConn3.Sound3`、`HFXH3End.Prompted`、`TRConn3.In_turn`。

- `HSH3Safe.sound3_from_fit`：**执行域直接给出 `Sound3`**——一致性来自 `HSH3Fit.fit_consistent_both`，「不写空单元」来自 HS669-C-2 的 `HSH3Core.out_says_nonempty`（F358）；
- `Prompted` 由 HS669-C-2 的构造给出（声明排在全部字节事件之后）；
- `In_turn`（没有哪个响应在它的请求到达之前开始）由 `TRConn3.in_turn` 的布尔判据 `turnb` 在每条执行上验算。

再经 `TRExact3.exact3`（要 `CRun`、`One_way`、`Done_then`、`Full_frames`，四项 HS669-C-2 都有）得到 `~ Desync (deeds3 c)`。

### 单元层面：没有无来源消费

`HSH3Safe.no_unsourced` 是本轮的一般性结果：

> 只要连接是一条 `CRun` 且两端 `Sound3`，就**不存在**被读方当作消息一部分、而写方没有放进任何消息的字节。

证明只用了 `TRConn3.read_part`——在每条通道上，读方听到的单元是写方所说单元的**前缀**——再加 `TRUnits3.in_message_app` 与 `TRUnits3.in_message_low`。**这一条对任何合规连接都成立，不限于这四条执行。**

### 合起来

`HSH3Safe.verdict_from_domain`：

> `xs c = t`、`CRun c s`、`H3Fit t s₁ …`、`Prompted c`、`In_turn c`、`Done_then c`、`One_way c` ⇒ `Core (Src3 c) ∧ ~ Desync3 c`。

四条执行各自代入即得上表。

## 二、A／B／C 三阶段与提前声明

- **C 阶段**：声明是有依据的——传输层已经通知读方那条通道结束且已读完（`HSH3Core.stage_c_end_notice`），`part_c` 的声明正是这种，判定见 `HSH3Safe.part_verdict`（YES／NO）。
- **A、B 阶段**：没有有依据的声明可用（`HSH3Core.stage_b_no_end_notice`），那里的任何声明都是**提前声明**。本轮把它对前提的影响写清楚：
  - `HSH3Safe.part_early`：读方在 B 阶段宣告完整、然后继续读那条通道。`HSH3Safe.part_early_run` 说它是一条合法连接且字节不变；
  - `HSH3Safe.part_early_not_prompted`：它不满足 `Prompted`，所以 `TRConn3.conn3_core` 不适用；
  - `HSH3Safe.part_early_not_done_then`：因为读方继续读了同一条通道，它连 `TRExact3.Done_then` 也不满足，所以**冻结的 `src3_core` 等价式本身也不适用**。

**所以提前声明的判定本轮给不出**：它既不在 `conn3_core` 的前提里，也不在 `src3_core` 的前提里，要判定必须直接处理 `TRDesyncThree.deeds3`（`TRExact3.ahead1_seen` 对「为无请求而生成的响应」就是这么做的）。**本轮如实登记为 OPEN**，这也是四条执行的判定没有覆盖的那一类。

## 三、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336 保留历史登记：

- `∀e∈D, Safe`：**OPEN**（本轮判定的是四条具体执行，不是域）。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 四、本轮**没有**建立什么

- **不是域级结论**：四条执行判为安全，不能推到 `H3Fit` 的全部执行，更不能推到标准。推广要么对任意域内执行证明 `In_turn` 与 `Prompted` 类前提（前者未必成立：`TRExact3.ahead1_seen` 给出 `In_turn` 失败时核心不成立的执行），要么另走路线。
- **提前声明未判定**（第二节），`Prompted` 与 `Done_then` 之外的声明放置一概未判定。
- **声明仍是附加构造**（F359）：判定的是「这条执行配上这组声明」的连接，不是「参与方实际声明了什么」。
- `In_turn` 只说响应开始时请求已到，**不说响应确实是为那个请求生成的**：归属仍在模型之外（F311、F312，HS671）。
- 畸形消息、1xx、trailer 的执行仍不在域里；取消之外的重置、`GOAWAY`、推送也都没有执行。

## 五、下一轮

HS671：事务来源与流号归属——`TRConn3.Conn3` 的 `N_for`／`N_none` 按 `(i, false)`／`(i, true)` 的流号配对给出 `Answers`，只附 `TRConn3.Unasked_at` 一个时序条件。要分别回答：响应是否在请求所属的流上传输、响应产生前是否已收到请求、响应是否确实为该请求生成。第三项不能引用前两项，若 HF-X 缺少生成来源，登记为 HF 的表达能力缺口。另外把 HS670 的判定从四条执行推向用户定下的三种执行域。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3040 -->
