# HS-VI-C／HS675：`Prompted` 换成协议义务，`In_turn` 要的是读取（HS-F363）

本轮一个文件：`theories/HSH3Turn.v`。按用户的安排处理 YES 判定剩下的两项前提——`HFXH3End.Prompted` 与 `TRConn3.In_turn`——问它们「能不能消除，或者来自哪些协议义务」。

**结论**

| 前提 | 本轮结果 |
|---|---|
| `HFXH3End.Prompted` | **记账形式可以消除**：换成候选合规条件 `HSH3Turn.Settled`，判定照常成立（`HSH3Turn.settled_no_desync`）。**两个条件互不蕴含**，所以这不是无条件放宽执行域 |
| `TRConn3.In_turn` | **尚未消除**：本轮证清了它的内容——它要的是**读取**而不是**到达**，而且域内的违反必然是「服务器没有解码过这条请求就作答」（`HSH3Turn.unasked_undelivered`） |

## 一、`Prompted` 要的到底是什么

连接层有两个声明事件。`CEnd` 是**有前提的**：`CS_end`（`HFXH3End.CStep` 的构造子） 要求该 lane 已经结束、没有被叫停、并且被整条取走。`CDone` 则**什么也不要**：`CS_done` 只要求这一侧还活着，所以 `HFXH3End.done_anywhere` 可以把它放在任何地方。`Prompted` 说的是「每个 `CDone` 之前都有对应的 `CEnd`」，于是它借 `CEnd` 的前提给 `CDone` 加了内容：

`HSH3Turn.prompted_drained`：若 `HFXH3End.CRun t s` 且 `Prompted t`，则在每个 `CDone who i` 处都有一个前缀状态 `s1`，满足 `HFXH3End.Drained s1 (opposite who) i`——该 lane 的 FIN 已经记下，而且读方已经把它的字节全部取走。证明就是 `HFXH3End.end_grounds`。

这正是 QUIC 一侧的义务：一条流只有在 FIN 到达并且数据全部交付之后才算结束。所以 `Prompted` 不是凭空的假设，它的内容是一条协议义务——只是写成了记账的形状。

## 二、把记账去掉：`Settled`

```coq
Definition Settled (t : list cev) : Prop :=
  forall who i t1 t2, t = t1 ++ CDone who i :: t2 ->
    exists s1, CRun t1 s1 /\ x_stop s1 (opposite who) i = false /\ Drained s1 (opposite who) i.
```

义务本身，不提 `CEnd`。**这是一个有协议依据的候选合规条件，不是已证的规范推论（F372）**，三项的依据各不相同：

| 条款 | 对应 | 依据强度 |
|---|---|---|
| `x_fin (opposite who) i = true` | 写方已结束该方向、全部数据已收到（RFC 9000 §3.2 的 Data Recvd） | 强 |
| `x_took = len x_txt` | 全部数据已交付应用（RFC 9000 §3.2 的 Data Read） | 强 |
| `x_stop (opposite who) i = false` | 本线自己加的 | **待证** |

第三项为什么在里面：`CS_end` 的前提里有它，补声明的构造要用。但它的规范含义**本轮没有分清**，这四件事在 HF 里还没有分开表达：

1. **HF 的 `XStop` 的实际语义**：`XS_stop` 只要求该侧还活着，效果只是把 `x_stop` 这一位置真，对已经收到的字节、已经交付的消息什么都不做。
2. **QUIC 的 STOP_SENDING**：RFC 9000 §3.5 明确说，发送 STOP_SENDING 并不保证后续到达的数据一定被忽略。
3. **应用层放弃读取**：HF 里没有单独的事件表达这件事。
4. **消息已经完整交付之后的停止动作**：按第 2 条，这种停止不收回已经交付的东西，所以**它不该让一个已经成立的声明失效**——而当前的 `Settled` 会（见下面第五节的 `stopped_c`）。

所以准确的说法是：`Settled` 的前两项是 RFC 9000 §3.2 的两个状态，第三项是本线为了接上 `CS_end` 而加的，把它换成「在停止之前该 lane 已经结束并交付完毕」是下一轮的改法。

补声明的构造是 `HSH3Turn.promptly`：在每个 `CDone who i` 前面插一个 `CEnd who i`，别的一律不动。

- `HSH3Turn.promptly_xs`：投影一字不差（`HFXH3End.xs` 不看这两个声明）。
- `HSH3Turn.promptly_prompted`：结果一定是 `Prompted` 的。
- `HSH3Turn.settled_promptly`：`CRun t s` ＋ `Settled t` ⟹ `CRun (promptly t) s`——`CS_end` 要的四项前提恰好是 `Settled` 给的，而且它不改状态。

## 三、冻结提取看不出这个差别

插进去的 `CEnd` 不进投影，所以提取出的事实也不变：

- `HSH3Turn.full3_promptly`：`TRConn3.full3` 只经 `xs` 看执行，所以写出的段一模一样。
- `HSH3Turn.unasked_promptly` 与 `HSH3Turn.unasked_promptly_inv`：`TRConn3.Unasked_at` 两个方向都保持（反方向要 `HSH3Turn.promptly_cx_inv`：`promptly` 里的每个 `CX` 切点都对应原执行的一个切点）。
- `HSH3Turn.in_turn_promptly`：于是 `In_turn` 在两条执行上同真同假。
- `HSH3Turn.deeds_promptly`：原执行的每一条 `TRDesyncThree.deeds3` 都是补声明后执行的一条（`T_done` 那一条切在 `CDone` 上，用 `HSH3Turn.promptly_done_inv` 对齐）。
- `HSH3Turn.took3_promptly`、`HSH3Turn.unsent3_promptly`：单元层的两个判据也只经 `xs`。

## 四、判定不再需要 `Prompted`

`HSH3Turn.settled_no_desync`：

```coq
xs c = t -> CRun c s -> H3Fit t s1 c1 b1 d1 e1 -> Settled c -> In_turn c -> ~ Desync3 c
```

证明是把 `c` 换成 `promptly c` 用 HS673 的 `HSH3Made.no_desync_from_domain`，再用 `TRDesync.desync_more` 与上面两个单元层引理把结论搬回来。**所以 HTTP/3 的无失步判定上，`Prompted` 这一项前提已经消除**，剩下的是 `Settled`（协议义务）与 `In_turn`。

## 五、这条义务排除什么、保留什么（F373）

**正面**：本线建过的连接都满足它。`HSH3Turn.lift_settled` 把 `HSH3Core.lift_ends` 本来就要的 `HSH3Core.Can_end`（每个 act 处的四项）搬成 `Settled`，于是

- `HSH3Turn.fit_settled`：HS660 的正常完整交换满足 `Settled`；
- `HSH3Turn.mix_settled`：HS663 的双流执行满足 `Settled`。

**排除**：`HSH3Turn.part_early_not_settled`——HS672 的提前声明执行不满足它，声明的那一刻该 lane 还没有被整条取走（状态由 `HFXH3Free.xgo` 算出来核对）。那条执行正是 HS672 判出 `Desync3` 的那一条，所以被排除的是真正的协议违反。

**与 `Prompted` 的强弱关系：互不蕴含（F373 第四项）。**

- `Settled` 成立而 `Prompted` 不成立：`HSH3Turn.bare_c` 是 HS660 的执行后面直接跟一个 `CDone AtServer 0`，一个 `CEnd` 都没有。`HSH3Turn.bare_run`、`HSH3Turn.bare_settled`、`HSH3Turn.bare_not_prompted`。这就是「有真实声明、满足义务、但没有记账」的那一条。
- `Prompted` 成立而 `Settled` 不成立：`HSH3Turn.stopped_c` 在 HS660 的执行后面依次放 `CEnd AtServer 0`、`CX (XStop AtServer 0)`、`CDone AtServer 0`。`XS_stop` 只要求该侧还活着，所以这条停止是合法的；`HSH3Turn.stopped_run`、`HSH3Turn.stopped_prompted`、`HSH3Turn.stopped_not_settled`。失败的恰是 `x_stop` 那一项——也就是上面第四条说的「消息已经完整交付之后的停止」。

所以 **`CRun ∧ Prompted ⟹ Settled` 不成立**，`HSH3Turn.prompted_drained` 只给出 `Drained` 那两项，`x_stop` 的差异消不掉。能宣布的是「消除了对 `Prompted` 记账形式的依赖」，**不能**宣布无条件放宽了执行域。

## 六、`In_turn` 的内容（F374）

`TRConn3.Asked_by` 要的是 `HFXH3Free.heard` 里的一个报文单元，而 `heard` 只由 `XRead` 填充。所以 `In_turn` 说的是「服务器已经**读过**这条请求流上的一个报文帧」，**不是**「请求已经到达」。这三件事必须分开：

| 事实 | 在模型里由什么表达 | `In_turn` 看不看 |
|---|---|---|
| 请求字节已到达传输端 | `XArrive`、`x_come` | **不看** |
| HTTP 层已读取该流的报文帧 | `XRead` → `heard` | **就是这一项** |
| 字段段已解码并交付 | `XDec … (Deliver …)` | 不直接看 |

由此要注意两条表述界线：

- **没有读取推不出没有到达**。HS673 的 `HSH3Made.ahead_c` 与本线下一步的见证都是「字节早已到达、只是没读」的样子。
- **「作答之前没有读过」也不自动决定这条响应的生成来源**。来源是 G10 的事（`HXMade3.Source_of`、`HXMade3.Grounded`），HS673 已证冻结提取恢复不出它；本文件的定理与来源无关。

定理实际覆盖的范围只有这一条：

`HSH3Turn.unasked_undelivered`：在 `HSH3Fit.H3Fit` 的域里，如果服务器在流 `i` 上开始作答时这条流一无所读（`~ Asked_by i t1`），那么在那之前**这条流上也没有过任何交付**（`XDec … (Deliver …)`，依据 `HSH3Src.delivery_source`）。

它**没有**说请求没有到达，**没有**说这样的执行不合规，也**没有**说这样的执行不存在。RFC 9114 §4.1 允许的是「请求尚未全部发送时完成响应，条件是响应不依赖尚未发送和接收的部分」，这是有条件的授权，不能直接读成「零读取的响应一律允许」或「一律禁止」。

## 七、本轮没有做什么

- 本文件没有建域内违反 `In_turn` 的执行，只把它的形状收窄成「服务器没读也没解码这条请求就作答」。那条执行在 HS681（`theories/HSH3Blind.v`）里建了出来。
- `Settled` 第三项的规范依据没有建立（见第二节），所以它是**候选合规条件**；把它改成「停止之前已经结束并交付完毕」是下一轮的事。
- 没有碰任何冻结定义，没有改别的研究线的文件。
- `Core (Src3 c)` 那一侧没有动：它仍要等价式，因而仍要 `Done_then`；用户建议的 `TRUnits.units_core` 路线留在下一轮。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSent HSDStraight HSDTwo HSDUnasked HSDVerdict HSDWire HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3488 -->
