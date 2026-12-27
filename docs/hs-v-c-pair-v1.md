# HS-V-C 第十八轮：两次运行分解接到同一条运行上（HS556–HS560）

## 问题（HS-F237）

`HSSplit.run_split_last_record` 给出客户端最后一次归档之前的某个可达状态；`HSBrief.run_split_before_idle` 给出服务器记下 `Idled` 之前的某个可达状态。两条都是各自的存在命题，所以合起来只有两个状态，没有任何关系：既没有说它们在同一条执行上，也没有说谁在前。

## 一次归纳同时给出两个状态

`HSPair.split_both` 是一次归纳，结论里两个状态在同一条运行上，并且前后关系定死：

```
STRun c d l b -> s_log (snd b) = lg ++ [Idled m] -> ic_ev l = cpre ++ [(i, sp)] ->
exists lA bA lB bB, STRun c d lA bA /\ STRun c d lB bB /\
  JRun c d bA bB /\ JRun c d bB b /\
  ((s_log (snd bA) = lg /\ ic_ev lB = cpre) \/ (ic_ev lA = cpre /\ s_log (snd bB) = lg))
```

归纳能走通，靠的是两件事实：客户端的一步归档记录而不动服务器日志；服务器的一步写日志而 `SORead.jlab` 是 `JNone`，所以不归档。两个事件因此是**不同的两步**，归纳的每一步只会落在三种情形之一——是归档那一步、是写下 `Idled` 那一步、或者两个事件都在更早的前缀里。前两种情形各调用一次已有的分解引理，第三种情形用归纳假设再接一步。

`HSPair.split_both_order` 把两种次序分别写出来。

## 为什么是析取，而不是一个确定的次序

本轮**没有**排除第二种次序。要排除它，需要「末尾那条记录就是这条 408 的记录」，而那又回到响应归属。所以这里给出的是：两个状态在同一条运行上，先后关系在每一支里都是确定的，至于是哪一支，尚未判定。这正是 HS-F237 前两个问题的诚实答案。

## 第三个问题：较早那个状态带着什么

`HSPair.split_both_invs`：在服务器日志为 `lg` 的那个状态上，只要这条运行的拒绝都是「一条空正文响应」且 `lg` 里没有更早的空闲 408，那对不变式 `HSBrief.Attrib` 就成立，前提里**没有** `HFMulti.Framings`。`RefRefusals.plainly` 由 `HSBrief.plainly_run` 从末状态沿运行回溯取得。

反过来要说清楚：写下 `Idled` 之后的状态上，第二条路线什么也给不出（`HFMulti.NoIdled` 在那里不成立），那一段只能靠第一条路线。

## 第四个问题：服务器实例表逐序号相等

`HSSplit.strip_hcci` 要 `forall j, inst_at (ig o) j = inst_at (ig o0) j`。本轮把它归约成一件只关于客户端归档的事：

- `HSPair.inst_at_same`：若每个状态的服务器表与该状态的记录相符（这正是 `HSProjSeq.tables_of_run` 给的东西），且两个归档只差末尾一条 `(i, sp)`，则两张表在**除 `i` 以外**的每个序号上相等。
- `HSPair.inst_at_same_below`：于是在 `j < i` 上相等，而 `j = i` 正是那条新记录落的地方，两张表在那里本就不必相等。

所以这一项剩下的不是组合问题，而是「每个状态的表与记录相符」这条前提——它仍要 `HFMulti.Framings`，或者 `HSPath.recs_p_src` 那样的来源。`HSProjSeq.tables_of_run` 本身还按 `Framings` 陈述。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

任何带运行自身标签的稳定运行，若服务器日志末尾是连接级 408、客户端归档末尾是一条记录，则这条运行上存在两个状态，一个的日志恰为 408 之前的部分，一个的归档恰为末记录之前的部分，且二者有确定的先后（`HSPair.split_both`）。这只用执行的步骤结构，不用任何归属条件。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

一项也没有完整消除。消除的是 HS-F237 的前三个问题：两次分解的路径对应、先后关系、较早状态上还成立的不变量。第四个问题归约成了一条前提（`HSProjSeq.tables_of_run` 的结论），剩下的组合部分已经证完。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。`HSBoth.DomBoth` 上排除 `HCCv1.Viol` 仍为 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `HSProjSeq.tables_of_run` 与 `HSProjSeq.gs_build` 仍按 `HFMulti.Framings` 陈述；`HSPath.recs_p_src` 的抽象是它们需要的那一条。
2. 两种次序里哪一支成立，仍未判定（要「末记录就是这条 408 的记录」）。
3. 附加条件的来源：`RefRefusals.plainly`、`HFMulti.Steady`、状态码范围（HF 对 HS-F235 已有答复，并入 HS561–HS565）。
4. `RResp5.Agree` 的运行侧；F231 的区间布局。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1913 -->
