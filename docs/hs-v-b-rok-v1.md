# HS-V-B：响应视图表的装配，第一部分（HS490）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1615 -->

HS-V-B 的最后一步是把两个组件对响应的视图装配成 HCC v1 要的那两张表。HS487–HS489 已经把判定归约到这两张表的四项义务（`ConnWF`、`EndWF`、`ConnFull`、`Agree`）。本轮做的是装配的前两件事：两侧的视图在什么条件下相符，以及这样一张表本身是什么形状。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

**什么时候两侧相符。** HF 在服务器的决定与客户端的记录之间给的是 `HFDuplex.SentAs`：版本、状态、原因相同，字段值相同到 SP 连续串，内容是服务器内容的开头（`rsp_body r = rsp_body r' ++ b`）。HS475 已证这只给出 `RResp5.rfwdc`，而 HCC v1 要 `RResp5.rokc`（`HSRview.sent_not_rokc`，见证正是客户端只拿到内容开头的那种情形）。本轮把界线划清楚：

- 客户端拿到的内容完整时，两侧不只是相符，而是**同一个视图**（`sent_rv_eq`、`sent_rokc`）。分帧判定看的是状态与字段，而它们相同到 SP 连续串，`HFGiven.coded_kind_sim` 说明这不影响判定（`sentas_kind`）。
- 客户端只拿到开头时，唯一可能不同的分量是**按计数分帧的内容边界**（`sentas_bnd_nolen`、`sent_rokc_nolen`）：状态、方法、角色在任何情形下都相符。

也就是说，装配要带的条件只关于计数分帧的内容，不关于响应本身。

**表的形状。** 两个组件造表的方式相同：按顺序走各个区间，在每个区间上取那一条响应的视图，方法取它所回答的请求的方法，结束决定落在最后一个区间上（HS475 的 `rv_close_last`）。`vtab` 就是这个走法，本轮证出 HCC v1 对这样一张表要的各项：它是区间的函数（`vtab_fun`，前提只有区间两两不同）、它的区间正是给定的那些（`vtab_spans`）、每个视图在分帧判定给出边界处是完整的（`vtab_full`）、视图里的方法就是给定的方法（`vtab_meth`）、结束决定只落在最后一个区间上（`vtab_close`）。`vtab` 不知道运行的任何事，区间、方法、响应都由运行按各自组件的数据提供。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

没有整项消除，本轮是把 `ConnWF`、`EndWF`、`ConnFull`、`Agree` 四项各自的证明条件化：`FunV`／区间归属／方法／结束决定四项归结为「区间两两不同」加表的构造（`vtab_*`），`Agree` 归结为「客户端的内容完整」或「该响应不按计数分帧」（`sent_rokc`、`sent_rokc_nolen`）。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。本轮不判定任何执行。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

- 把 `vtab` 的三个输入沿运行填上：区间取 `HSProjJoin.ig_of`／`HSProjSeq.ic_ev` 的区间，响应写方取 `HFServerConn` 的 `vgroups`、读方取客户端自己的 `c_got`，方法取对应请求的方法。`HSProjSeq.gs_build` 目前不输出每组的响应与请求，所以要先给它一个输出更多的版本。
- 区间两两不同：要从 `RHccI.Seq`（不重叠且非空）推出 `NoDup`。
- 两张表相等所需的配对：`HFMulti.conn_responses` 已经给出「服务器某组的响应与客户端为该请求记下的响应按位置两两 `SentAs`」，这是 `Agree` 的来源。
- 条件本身：客户端内容完整（否则按 `sentas_bnd_nolen` 只剩计数分帧这一处可能不符，要判断是候选误判还是执行域差异）、`KSwitch`／`KFault` 没有对应的 `RResp5.bnd`（已登记的局限）。

## 这一轮的结果（`theories/HSRok.v` 6 条、`theories/HSVtab.v` 9 条）

相符：`sentas_kind`、`sentas_bnd_nolen`、`sentas_bnd`、`sent_rv_eq`、`sent_rokc`、`sent_rokc_nolen`。形状：`lastsp_nth`、`vtab_nth`、`vtab_nth_inv`、`vtab_in_inv`、`vtab_spans`、`vtab_fun`、`vtab_full`、`vtab_meth`、`vtab_close`。

## 下一步

把 `vtab` 沿运行填上，给出 HS490 的条件安全定理。
