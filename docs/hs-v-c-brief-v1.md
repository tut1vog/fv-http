# HS-V-C：不依赖 Framings 的归属（HS546–HS549）

**文件**：`theories/HSBrief.v`（8 条）。**任务**：HS536–HS545 把两项义务都压到同一个瓶颈上——响应归属，而本项目此前只有一条路通到它：`HFMulti.Framings`，`HSBoth.DomBoth` 不给（`HSResolve.dom_both_framings_no`）。HS543 又说明 `Framings` 未必必需。所以换一条路和补上它同样合法。

## 用的是 REF-X 的成果

`RefRefusals.brief_minv`（#815）：`HFMulti.Steady`、`RefRefusals.plainly`（每次拒绝恰由一条无 Transfer-Encoding、Content-Length 为 0 的响应答复）与 `HFMulti.NoIdled`，给出 `HFMulti.MInv`，其中含归属，**前提里没有任何「两端对请求方法认识一致」的条件**。

它的 `NoIdled` 正好排除本线关心的连接级 408——但**不排除它之前的那段前缀**，而前缀正是那些义务需要归属的地方。

## HS546：在服务器记下 Idled 的那一步处分解

`run_split_before_idle`：若末状态的服务器日志是 `lg ++ [Idled m]`，则这条运行经过一个日志恰为 `lg` 的状态，并从那里走到末状态。用 `HFLimits.sstep_log`（一步要么不动日志，要么追加一条）直接归纳。

注意这与 `HSSplit.run_split_last_record` 不是同一处分解：那条按**客户端归档**的最后一条记录分，这条按**服务器日志**的最后一条分。408 的两边各要一处。

`plainly_jstep`、`plainly_run`：`RefRefusals.plainly_back` 是单步版本，客户端的步骤根本不碰服务器状态，所以条件沿整条运行向前回溯。

## HS547–HS548：前缀的归属，不要 Framings

`idle_prefix_minv`：在那个较早状态上套 REF-X 的定理，得到 `HFMulti.MInv`；`idle_prefix_gotinv` 取出 `HFMulti.GotInv`。**前提里只有 `plainly` 与前缀无空闲 408，没有 `Framings`。**

`after_prefix_gotinv`：本线的 HS516 见证满足条件——它根本不记录任何拒绝，所以 `plainly` 是平凡情形（`plainly_no_refusal`）。这条见证上，前缀的归属因此不再需要两端对请求方法的一致认识。

## HS549：真正被搬掉的一块

`gotinv_recorded`：`GotInv` 自己就给出「客户端已完成的请求下有记录」——不变式把记录条数与那一组的长度绑在一起，而运行里的组从不为空（`HFMulti.vgroups_nonempty`）。

`idle_prefix_records`：于是 `HSResolve.prefix_nonempty` 的内容在前缀上**不需要 `Framings`** 就能得到。原来那条是从 `HFMulti.received_recorded` 来的，而那条要 `Framings`。

## 没有搬掉的一半，说清楚

`HSResolve.prefix_tables` 要的是客户端记录与服务器分组在**区间层面**相符，本项目从 `HFMulti.XInv` 经 `HSProjSeq.gs_build` 取得，而 `HFMulti.steady_xinv` 仍然要 `Framings`。REF-X 这条路线没有对应的 `XInv` 版本。

所以准确的结论是：**瓶颈的响应级那一半有了不依赖 `Framings` 的路线，区间级那一半没有。** 本文件不作更强的陈述，因为更强的陈述没有被证明。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`run_split_before_idle`（运行在服务器记下 `Idled` 的那一步处分解）、`plainly_run`（拒绝的分帧条件沿运行向前回溯）、`gotinv_recorded`（归属不变式自己给出「已完成的请求下有记录」）、`idle_prefix_minv`／`idle_prefix_records`（前缀的归属与记录存在性，不要 `Framings`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了 `HSResolve.prefix_nonempty` 对 `Framings` 的依赖（在前缀上），并给出前缀的 `GotInv`。`HSResolve.prefix_tables` 对 `Framings` 的依赖**没有**消除。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。五项义务的判定不变；变的是瓶颈的结构：响应级归属现在有两条路（`Framings`，或 `plainly` 加前缀无空闲 408），区间级归属仍只有一条。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **区间级归属**：要么给 `HFMulti.XInv` 一条不依赖 `Framings` 的路线，要么让 `HSResolve.prefix_tables` 绕开它。
2. `HSSplit` 登记的两条接缝（`ncut` 对追加字节的稳定性、读方请求表在末尾步骤中不变）。
3. `RResp5.Agree` 的运行侧（F214–F217）。
4. F231 的区间布局；`HFMulti.Steady` 在 `HSBoth.DomBoth` 上的地位。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1893 -->
