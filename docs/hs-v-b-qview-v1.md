# HS-V-B：请求视图接到冻结的 HCC v1（HS474）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjRead HSProjReq HSProjResp HSProjWf HSProto HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1512 -->

用户已批准把 HS 的正式目标改为 `∀e∈𝓔_HF, Safe_HCCv1(α(e))`，唯一入口是 `theories/HCCv1.v` 的固定实例。HS-V-A 的投影用的是 HS 自己固定的候选实例（请求本身作为被比较的值，`SpRun.req_sim` 作为连接内的一致关系）。本轮把请求这一侧换成 HCC v1 固定下来的东西：视图是 `RField5.qview`，连接内一致是 `RField5.qok`，完整是 `RField5.qfull`。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

在 HF 自己对一条连接上请求的保证 `SpRun.req_sim`（方法、目标、版本、正文相等，字段与 Trailer 的值相等到 SP 连续串）之上证明：只要被比较的值对 `SpRun.sq` 已是正规形（`QN`），两侧持有的就是同一个请求（`req_sim_eq`），因而 HCC v1 的连接内一致性在请求分量上成立（`qv_qok`）。同时把 HF 请求到 HCC v1 请求视图的映射固定下来，并证明它忠实：每个分量都取自持有它的那一方自己的请求，目标身份由该请求自己的方法、目标与字段经 `RCore5.tview_of` 得出（`qv_faithful`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RHop5.Cons5` 对一条客户端连接要求 `RHccI.HCCIx qok`，其中「同一请求的写方视图与读方视图一致」这一项，在请求分量上由 `qv_qok` 消除（在 `QN` 下）。`RHop5.Complete5` 经 `RHop4.Views` 要求每个请求视图 `qfull`，这一项在目标身份确定（`SNTarget.tclass_of` 取 `TIdent`）时由 `qv_full` 消除，其余五个分量由构造直接给出。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变任何既有判定。新登记一项 OPEN：HF 的请求保证与 HCC v1 的请求一致性之间存在一段差额，它在 HF 的执行上是否可达，本轮没有回答。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

响应视图 `RResp5.rview`（状态码、关联请求方法、中间或最终、内容边界、连接结束）尚未从 HF 的 `HFDuplex.Wrote`／`HFDuplex.SentAs` 建出；整条连接的观察尚未按 `RHop4.single4` ＋ `RHop5.crs`／`RHop5.urs` ＋ `RResp5.cvw`／`RResp5.uvw` 装配，`RResp5.WFV`、`RResp5.CompleteV`、`RResp5.ConsV` 三项尚未证明；空闲 408 的回归要走 `RHop5.HCCIxR` 的例外分支；以及本轮新登记的 SP 连续串可达性问题。

## 这一段差额是什么

HCC v1 对不属于已知列表字段的字段逐字节比较值（SD-II-R-V 的设计，`SNField.quote_missed`：引号内两个 SP 被读成一个就是差异）。HF 自己的保证只到 `SpRun.sq`：值相等到 SP 连续串。于是 `req_sim` 本身不给 `qok`——`sim_not_qok` 是模型里的见证，一对只在 Host 值的空格连续串上不同的请求，HF 的保证接受，候选分开；`sim_not_qt` 进一步指出，差的不只是字段值，而是目标身份本身：两个值是两个权威。

**这不说什么。** 它不说 HF 的执行能产生这样一对：那取决于 HF 的客户端写出的字节与服务端解析出的字段之间到底差在哪里，是 HS483、HS484 要回答的问题。按用户冻结 HCC v1 时保留的规矩，`¬Safe(e) ⇏ Viol(e)`，所以这一段差额也不是 HTTP Desync 的断言；它现在只是本线正面结论上的一个显式前提 `QN`，不是把执行移出域外。

## 这一轮的结果（`theories/HSQview.v`，12 条）

- 正规形：`sqn_eq`（`sq` 相等加两侧正规给出相等）、`nosp_sqn`（不含 SP 的值正规）、`fsim_eq`、`fs_sim_eq`、`req_sim_eq`。
- 视图：`qv_faithful`（忠实）、`fsame_refl`、`qok_refl`、`qv_qok`（一致性）、`qv_full`（完整性）。
- 差额的见证：`sim_not_qok`、`sim_not_qt`。

## 下一步

HS475 建响应视图 `RResp5.rview`，分量取自 HF 自己的 `HFDuplex.Wrote`／`HFDuplex.SentAs`；HS473 定下单连接的 HF 执行怎样进入 `HCCv1.Observation` 这个类型；之后 HS476–HS480 在冻结版本上重新判定五组命题，其中空闲 408 预期由 `RHop5.HCCIxR` 的 408 例外分支判为安全，而旧版 `RHccI` 上的反例按裁决不转移。
