# HS-V-C 第十七轮：第二条归属路线真的接进去了（HS551–HS555）

## 问题

`HSBrief` 给出两条通向同一对不变式的路：`HFMulti.Framings` 加 `HFMulti.Steady`，以及 `RefRefusals.plainly` 加 `HFMulti.NoIdled` 加 `HFMulti.Steady`。上一轮的报告说剩下的是把现有定理「按 `HSBrief.Attrib` 改写」，而 HS-F238 指出这句话不成立：`SOResp.recs_p` 不是在末状态用一次 `HFMulti.Framings`，它沿执行回溯（`HFMulti.framings_back`），然后在一步的两端各取一次 `HFMulti.MInv` 与 `HFMulti.XInv`。只知道末状态的 `HSBrief.Attrib`，那个归纳根本喂不动。

这一轮按这个意见重做。

## 要抽象的不是不变式，是归纳携带的东西

`SOResp.recs_p` 对 `HFMulti.Framings` 的用法只有两条：

1. 它沿一步回溯（`HFMulti.framings_back`）；
2. 在稳定状态上它给出那对不变式（`HFMulti.steady_minv`、`HFMulti.steady_xinv`）。

所以参数化的是「一个可回溯的不变量来源」，不是不变式本身。`HSPath.recs_p_src` 把这个条件作为参数：

```
Variable P : cconn -> sconn -> Prop.
Hypothesis Pback   : forall c d b b', JStep c d b b' -> P (fst b') (snd b') -> P (fst b) (snd b).
Hypothesis Pattrib : forall c d b, Steady c d b -> P (fst b) (snd b) -> Attrib (fst b) (snd b).
```

证明就是 `SOResp.recs_p` 的证明（SD-II-O 线的 #713），只把那三处换成参数的两条律，**其余一字未改**。这件事本身就是结论：`HFMulti.Framings` 进入那个归纳，只是作为一个可回溯的不变量来源。

## 两条路线都是这样的来源

- `HSPath.framings_src`：`HFMulti.Steady` 加 `HFMulti.Framings`，回溯律是 `HFMulti.framings_back`。
- `HSPath.brief_src`：`HSPath.Brief k s` 即 `RefRefusals.plainly s` 与 `HFMulti.NoIdled (s_log s)` 的合取，回溯律是 `HSPath.brief_jstep`（由 `HSBrief.plainly_jstep` 与本轮的 `HSPath.noidled_jstep` 拼成）。

于是同一条归属定理有了两个实例：

- `HSPath.recs_p_framings`：重新证出 `SOResp.recs_p`，逐字同一条陈述。
- `HSPath.recs_p_brief`：同样的结论，前提里**没有任何一方对分帧依据的一致要求**。

这是 HS551–HS555 的验收点：一条原本依赖 `HFMulti.Framings` 的真实归属定理，现在可以走第二条路。

## 落到本线关心的运行上

末尾是连接级 408 的运行，在末状态 `HFMulti.NoIdled` 不成立。`HSPath.idle_prefix_recs` 把结论落在服务器写出那条 408 之前的前缀上：

```
STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> plainly (snd b) -> NoIdled lg ->
exists l0 b0, STRun c d l0 b0 /\ s_log (snd b0) = lg /\ JRun c d b0 b /\
  (reads (fst b0) -> forall i n a e, nth_error (recs_at i l0) n = Some (a, e) -> RecP (fst b0) (snd b0) i n a e)
```

前提里没有 `HFMulti.Framings`。`RefRefusals.plainly` 由 `HSBrief.plainly_run` 从末状态回溯取得，`HFMulti.NoIdled` 由 `s_log (snd b0) = lg` 转成对前缀的条件。

## 没有做的，说清楚

`SORead.inst_source`、`SOResp.inst_piece`、`SOResp.inst_attrib_r` 在 SD-II-O 线自己的文件里，仍按 `HFMulti.Framings` 陈述。上面的抽象正是它们各自需要的那一条，但本文件不改别人线的定理。`HSPath.recs_p_src` 的证明因此是 `SOResp.recs_p` 的一份改写副本；长久的做法是那条线把自己的定理参数化，HS 这边的副本到时候撤掉。

`RefRefusals.plainly` 在 HS 这边仍是**附加条件**，不是协议义务（HS-F239）：`HSBoth.DomBoth ⇒ plainly` 本轮未判定，列在 HS561–HS565。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

在任何 HF 运行上，只要服务器每次拒绝都只写一条空正文响应、这一段里没有服务器自己的空闲 408、客户端仍在读，客户端每条记录就落在对应请求的分组里（`HSPath.recs_p_brief`）。这不要求两端对分帧依据认识一致。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

一项也没有完整消除。消除的是一项依赖：归属链条的第一环 `SOResp.recs_p` 不再只能经 `HFMulti.Framings`。`HSResolve.prefix_tables` 还要 `SORead.inst_source` 那一侧，那一侧仍按 `HFMulti.Framings` 陈述。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。`HSBoth.DomBoth` 上排除 `HCCv1.Viol` 仍为 OPEN，五项义务在全域上仍逐项 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. 两次运行分解之间的对应（HS-F237）：客户端最后一次归档之前的状态与服务器记下 `Idled` 之前的状态，尚未证明是同一个，也没有 `inst_at` 逐序号相等。这是 HS556–HS560。
2. `RefRefusals.plainly` 与 `HFMulti.Steady` 在目标 408 子域上的来源（HS-F239、HS-F234 第四行）。
3. F231 的区间布局；`RResp5.Agree` 的运行侧。
4. 状态码范围等 HF 的答复（HS-F235），在那之前保留 `100 <= st` 与 `st <> 101` 的显式前提。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1907 -->
