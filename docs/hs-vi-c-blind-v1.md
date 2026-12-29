# HS-VI-C 交叉验证：SD-2.0 的盲拒执行与 HS 的分帧条件

本文回答用户在 PR 941 评审第三节提出的要求：把 `TRBlindEx.blind_ends` 作为交叉验证材料，确认它与 HS291、`HSRefuse.HeadKnown`、`HSIdle.BodyAgrees` 之间的数学关系。结论全部在 Rocq 内，文件是 `theories/HSBlind.v`（15 条）。结论只针对形式化协议模型，不是对任何软件的判断。

## 1. 两条线看的是同一条执行

`TRBlindEx.blind` 是 HS291 的那条执行（`HSIdle.head_desync_run`）在 SD-2.0 事件模型里的写法：客户端发 HEAD，服务器只读到两个八位组就用 414 拒绝，而且在还不知道方法的情况下按带正文的方法分帧，客户端按自己发出的 HEAD 定界。`TRBlindEx.blind_ends` 在它上面读出：请求边界（`TRBook.BoundaryB`）、八位组的归属（`TRBook.HopB`）、协议状态（`TRHop.Out_`）、客户端没有丢弃内容（`TRNumber.Straight_`）四项都成立，只有响应的结束（`TRHop.Ends_`）不成立，统一核心随之不成立。

`HSBlind.blind_at_hs291` 把这件事钉死：`replay blind = (dk5, ds4)`，也就是说 SD-2.0 这条执行到达的状态，正是 HS291 那条执行走到第九步转换时的状态（`HSIdle.head_desync_run` 一共十次转换，原注释写的十一步已按 F323 改正）（客户端刚读完 414、还没读那条被夹带的响应）。所以这不是第二条见证，而是同一条。

## 2. HS → SD-2.0：分帧条件足以给出响应的结束

- `HSBlind.xrun_jrun`：带事件的执行也是 HF 连接对的执行（`QARead.run_embeds` 加 `QARead.run_hf`），所以 HS 的条件可以问它的状态。
- `HSBlind.head_known_framings`：`HeadKnown` 在这种执行的状态上给出 `HFMulti.Framings`（走 `HSRefuse.conn_framings`）。这是**单向**的；`HSIdle.framings_body_rule` 证的等价是 `Framings` 与 `HSIdle.BodyAgrees` 之间的，本轮没有证 `HeadKnown` 与 `BodyAgrees` 等价（F322）。
- `HSBlind.head_known_ends`：**`HeadKnown` ∧ `Straight_` ⇒ `Ends_`**（走 `TRStandard.ends_standard`）。`HSBlind.body_agrees_ends` 是同一条用 `HSIdle.BodyAgrees` 写的版本（两者由 `HSIdle.framings_body_rule` 等价）。
- `HSBlind.head_known_core`：再加上 SD-2.0 自己的三项事实（`BoundaryB`、`HopB`、`TREnds.Level`），由 `TRNumber.hop_safe` 得到**整个统一核心** `TRCommon.Core (TRHop.Wire t)`。

这四条都不要求任何一端的合规等级（`obeys`），也不要求执行域里只有一个代理：前提只有标准执行 `HFXRun.XRun`、`Straight_` 与 HS 的局部条件。

## 3. SD-2.0 → HS：`blind_ends` 反过来推出 HS291 的三条否定

`HSBlind.blind_without_head_known` 只用 `blind_ends`，在它的状态上推出 `~ Framings`、`~ BodyAgrees`、`~ HeadKnown`。换句话说，SD-2.0 在自己的模型里读出的那次失步，必然伴随 HS 的分帧条件不成立——这是第 2 节那条蕴含的逆否。

`HSBlind.hs291_conditions` 说明这三个条件只读「客户端发出的请求」与「服务器的日志」，`dk5` 与 `dk6` 在这两项上相同，所以 HS291 报告的那三条（在 `dk6` 上）与 `blind_ends` 否定的那三条（在 `dk5` 上）是同一批命题；`HSBlind.hs291_from_blind` 把它们在 `dk6` 上写出来。

## 4. 两边合起来说什么

`HSBlind.four_facts_not_enough` 与 `HSBlind.core_not_from_four`：SD-2.0 的三项事实加上 `Straight_`，**不足以**给出 `Ends_`，也不足以给出统一核心。`HSBlind.head_known_is_enough` 把两面写在一条命题里。要准确说清本轮证到哪：证了 `HeadKnown ∧ Straight_ ⇒ Ends_`，也证了 `BoundaryB ∧ HopB ∧ Out_ ∧ Straight_ ⇏ Ends_`；**没有证** `Ends_ ∧ Straight_ ⇒ HeadKnown`。所以 `HeadKnown` 的定性是**已证明有效的充分条件之一**，不是那四项「所缺的那一项」（F322）。

这对两条线各有一句话的意义。对 SD-2.0：它的四项事实之外还需要别的条件，而 HS 现成的局部条件就足够，不必另造。对 HS：`HeadKnown` 不只是 HS 自己归属定理的前提，它在另一套独立的安全定义上也是可用的充分条件——这是该条件第一次被另一条线的判据检验。

## 5. 非空性（F318）

`HSBlind.short_ends`：`HFXOctetsEx.short` 那条普通交换（一条 GET，响应按关闭定界、只写了一部分）满足 `HeadKnown`、`Framings`、`BodyAgrees` 与 `Straight_`，因而满足 `Ends_`。所以第 2 节的充分条件不是空真的。按 F318 的要求，这条见证跟随的是本轮实际加强到的执行域（标准执行 ∧ `Straight_` ∧ `HeadKnown`），不是更弱的域。

## 6. 本域的三项固定报告

执行域：`HFXRun.XRun c d t b`（标准读取规则）∧ `Straight_ t`。

- `∀e∈D, Safe`：**OPEN**。本轮没有在这个域上陈述 HS 的安全判据；`Ends_` 与 `Core` 是 SD-2.0 的候选判据，不是 HS 的最终命题。
- `∀e∈D, ¬Viol`：**OPEN**。同上。
- `∃e∈D, Gap`：**OPEN**（照 F315 的裁决登记）。`blind` 证明的是「四项事实加上无丢弃仍不足以定出响应的结束」这一表达能力与充分性事实，它算不算安全意义上的缺口，要等 HS 的安全判据接到这个域上。

## 7. 局限

- `Ends_` 只是核心的一个分量：`HSBlind.head_known_core` 仍把另外三项事实当前提，所以 `HeadKnown` 补的是这一个分量，不是整个核心。
- 第 2 节那条蕴含的**逆命题没有证**：就本文而言，一条执行可以不满足 `HeadKnown` 而仍然满足 `Ends_`。所以不能把 `~ Ends_` 读成「`HeadKnown` 必然不成立」以外的任何东西——`HSBlind.blind_without_head_known` 是在那条具体执行上得到的。
- `HeadKnown` 是否最弱仍是 OPEN（HS292 已经把它削到单步的 `FramedAt`，本轮没有接）。按本轮裁决，最弱性暂不研究，留到 SD-H1 或实现差分确实需要放宽时再启动。
- 本轮只覆盖 HTTP/1.1 单连接的标准执行。HTTP/2 一侧有 `TRVia2Ex.frames_blind`，HTTP/3 一侧什么都还没有；`SD2-F31` 要的 `CausedBy`／`TRDown.Made` 对应不在本文范围内。
- `blind` 的服务器用 414 拒绝，这条执行的规范依据（方法未定时拒绝如何分帧）在 HF-O51d 仍未定，本文没有触碰那个问题。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Inst HSH3One HSH3Same HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2672 -->
