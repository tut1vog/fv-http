# HS-V-C 第十九轮后半：前缀条件是自动满足的（HS561–HS565）

## 一条日志里最多只有一个连接级 408

第二条归属路线（`HSBrief.brief_attrib`、`HSPath.recs_p_brief`）在前缀上带着 `HFMulti.NoIdled`，HS561–HS565 的第三行问：本线裁出来的那个前缀是不是自动满足它。**是。**

`HFServerConn.idled_closes`：日志里有连接级 408 的连接是 `Halted` 的。`HFServerConn.server_shut`：`Halted` 的服务器日志再也不会增长。于是一条日志里不可能有两个这样的条目——如果末尾那条 408 之前的那段里已经有一个，日志就不可能再长出末尾那条。

`HSOnce.noidled_before_idle` 就是这个论证。配套的 `HSOnce.jrun_srun` 把一条运行的服务器一侧取出来（客户端的步骤不碰服务器状态）。

于是 `HSOnce.idle_prefix_invs_auto` 与 `HSOnce.idle_prefix_recs_auto` 是第二条路线的两个结果，**前提里不再有 `NoIdled`**。

## 另一项前提在什么时候是白给的

`RefRefusals.plainly` 只约束限额拒绝的条目。一条什么都没拒绝的运行上它是平凡的（`HSBrief.plainly_no_refusal`），而宽松的限额配置正好给出这种运行（`HFLimits.no_limits_ok`）。`HSOnce.idle_prefix_invs_norefusal` 与 `HSOnce.idle_prefix_recs_norefusal` 把这一步接上：在没有拒绝的运行上，第二条路线除了执行本身不要任何前提。

这**不是**说 `HSBoth.DomBoth ⇒ plainly`。该域里完全可以有带正文的拒绝响应，本轮没有构造这样的运行，所以那一行仍是 OPEN（HS-F239）。准确的说法是：`plainly` 要么由「这条运行没有拒绝」给出，要么仍是一项附加条件。

## HS561–HS565 的五行，收尾状态

| 条件 | 判定 |
|---|---|
| 状态码范围 | **NO**：域给不出，有具体运行为证（`HSFinal.dom_both_no_range`）；另立 `HSFinal.DomRange` |
| `st <> 101` | 部分消解（`HSFinal.no101_group`），最后一个更早请求仍 OPEN |
| `HFMulti.NoIdled` | **自动满足**：`HSOnce.noidled_before_idle` |
| `RefRefusals.plainly` | **OPEN**：没有拒绝的运行上平凡；`DomBoth ⇒ plainly` 未判定，本轮没有构造带正文拒绝的运行 |
| `HFMulti.Steady` | **OPEN**：与 `JRun ⇒ Steady` 的反例分开判，本轮未做 |

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

一条连接的日志里最多只有一个连接级 408（`HSOnce.noidled_before_idle`），这只用服务器自己的两条事实：记下它之后连接是 `Halted`，而 `Halted` 之后日志不再增长。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除的是第二条归属路线的一项前提，而不是 HCC 的一项义务：`HFMulti.NoIdled` 在本线关心的前缀上不再需要假设。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

把 HS561–HS565 第三行从「尚未判定」改成「自动满足」。主命题仍为 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `RefRefusals.plainly` 与 `HFMulti.Steady` 两行的来源。
2. `HSProjSeq.tables_of_run` 与 `HSProjSeq.gs_build` 仍按 `HFMulti.Framings` 陈述。
3. 两次分解的两种次序里哪一支成立。
4. `RResp5.Agree` 的运行侧；F231 的区间布局。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1934 -->
