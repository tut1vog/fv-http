# HS-VI-C／HS675：`Prompted` 换成协议义务，`In_turn` 要的是读取（HS-F363）

本轮一个文件：`theories/HSH3Turn.v`。按用户的安排处理 YES 判定剩下的两项前提——`HFXH3End.Prompted` 与 `TRConn3.In_turn`——问它们「能不能消除，或者来自哪些协议义务」。

**结论**

| 前提 | 本轮结果 |
|---|---|
| `HFXH3End.Prompted` | **可以消除**：换成协议义务 `HSH3Turn.Settled`，判定照常成立（`HSH3Turn.settled_no_desync`） |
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

义务本身，不提 `CEnd`。`x_stop` 在里面，是因为被叫停的 lane 不算「读方整条取走」。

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

## 五、`Settled` 不是空的

`HSH3Turn.part_early_not_settled`：HS672 的提前声明执行 `HSH3Safe.part_early` 不满足 `Settled`——声明的那一刻该 lane 还没有被整条取走（状态由 `HFXH3Free.xgo` 算出来核对）。所以这条义务排除的是真正的协议违反，不是记账口味的差别；而那条执行正是 HS672 判出 `Desync3` 的那一条。

## 六、`In_turn` 的内容：读取，不是到达

`TRConn3.Asked_by` 要的是 `HFXH3Free.heard` 里的一个报文单元，而 `heard` 只由 `XRead` 填充。**已经到达却没有读的字节一概不算**。所以 `In_turn` 不是「请求已经到了」，而是「服务器已经读过这条请求的一个单元」。HS673 的 `HSH3Made.ahead_c` 就是这种执行：请求的字节早已到达，服务器把读取挪到了响应之后，于是提取判 `Stray`；但那条执行已被证明不在合规域里（`HSH3Made.ahead_not_in_domain`）。

域内的违反长什么样，本轮也证了一条：

`HSH3Turn.unasked_undelivered`：在 `HSH3Fit.H3Fit` 的域里，如果服务器在流 `i` 上开始作答时这条流一无所读（`~ Asked_by i t1`），那么在那之前**这条流上也没有过任何交付**（`XDec … (Deliver …)`）。依据是 `HSH3Src.delivery_source`：每次交付都要求对应位置上已经读到 HEADERS。

换句话说：**域内的 `In_turn` 违反只能是「服务器没有读、也没有解码过这条请求，就写出了对它的响应」**，也就是用户裁决表里「请求未收全／流已创建但无字节到达」的提前响应那一类。

## 七、本轮没有做什么

- 没有找到域内违反 `In_turn` 的执行，也没有证明不存在：这一项**仍然 OPEN**。按上面一条，候选只剩「服务器完全不解码请求就作答」的提前错误响应，用户已裁决「请求未收全」是明文允许、「流已创建但无字节到达」是有条件允许，所以这条执行要是建得出来，HTTP/3 的 MUST 域判定就会翻向 NO。本轮只把候选的形状收窄到这一类。
- 没有碰任何冻结定义，没有改别的研究线的文件。
- `Core (Src3 c)` 那一侧没有动：它仍要等价式，因而仍要 `Done_then`；用户建议的 `TRUnits.units_core` 路线留在下一轮。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3100 -->
