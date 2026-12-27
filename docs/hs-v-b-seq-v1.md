# HS-V-B：两侧的表各自良构，F208 在连接一级闭合（HS485–HS486）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRview HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1560 -->

F208 要求的是：读方的记录表由读方自己的读取事件产生，写方的实例表由写方自己写出的字节产生，两张表的一致性再单独证明，而不是由构造给出。HS468–HS470 做了读取这一侧，HS471–HS472 做了每组一级的对接。还差连接一级：HS463 的 `HSProjConn.conn_projection` 仍然以 `HSProjConn.ic_of` 从写方的表造出读方的表。本轮把它换掉。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

**读方的表良构**（`ic_ev_seq`）：客户端自己的记录表满足 `RHccI.ObsWF` 对读方的要求——区间非空、彼此不重叠、按表中顺序排列。不重叠这一条对运行归纳证明：一条记录是以该步之前与之后的已消费位置记下的（`SORead.jlab`），而已消费位置从不后退（`SORead.kstep_cpos`），所以每条记录都从它之前所有记录的终点之后开始（`ic_ev_excl`，同时给出「每条记录都结束在当前已消费位置之前」这一不变量）。非空来自 `SORead.RecOK` 的 `a < e`（`ic_ev_nonempty`）。

**写方的表良构**（`gs_build`、`tables_of_run`）：一条运行的各组首尾相接——`respspan_zero` 给出第一组从 0 开始，`respspan_chain` 给出每组的终点就是下一组的起点（经 `HFMulti.gtexts_unique`），据此把组数据列表造出来并带上 `chained`；由此 `HSProjJoin.ig_of` 的区间也满足 `RHccI.ObsWF` 的要求（`ig_of_excl` 用组内的 `H1Joint.spans_of_excl` 与组间的界 `ig_of_within`，`ig_of_nonempty` 用每条响应文本非空 `HSProjResp.rsptext_nonempty` 经 `chunks_positive`），并且表里只有请求级实例、标号都在已完成的请求范围内（`ig_no_none`、`ig_tags`）。

**连接一级的两侧对接**（`conn_projection_ev`、`conn_projection_ev_safe`）：在与 HS463 相同的执行条件下（外加本线一贯的 `SORead.STRun`、`HFMulti.Framings`、`HFClientConn.reads`），存在一个观察，它的写方表是 `HSProjJoin.ig_of`（来自服务器自己的组），读方表是 `HSProjRead.ic_ev`（来自客户端自己的读取事件），两者在每个实例上相等，而且 `RHccI.ObsWF`、`RHccI.Known`、`RHccI.HCCI` 都成立，候选判定为安全。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RHccI.ObsWF` 的两项（写方实例表与读方记录表各自是 `RHccI.Seq`）在本轮从执行本身证出，不再是构造的副产品；`RHccI.LRespI`（每个请求名下两表相等）在连接一级由两张独立产生的表证出。**F208 由此闭合**：读方的区间来自 `SORead.jlab` 记录的实际读取位置，写方的区间来自服务器写出的字节按响应的唯一切分（HS471），两者的相等是定理而不是定义。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变判定，但改变了既有判定的依据强度：HS463 的「正常执行上候选判安全」原先的读方表由写方表构造，现在同一结论在两侧独立产生的表上重新证明（`conn_projection_ev_safe`）。这是本线迄今对「观察忠实」这一条最实质的加强。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

本轮的结论是在 HS-V-A 的候选（`RHccI.HCCI`，值类型是 `Spec.request`）上证的，换到冻结的 HCC v1 上还要把值类型换成 `RField5.qview` 与 `RResp5.rview`（映射已由 HS474、HS475 给出）、把视图表 `wv`、`rv` 沿连接装配，并证 HS473 清单里的其余各项（`RResp5.ConnWF`、`RResp5.EndWF`、`RResp5.ConnFull`、`RResp5.Agree`、`RHop4.Views`、连接级响应的状态）。之后才是 HS476–HS480 的五组重新判定与 HS487–HS490 的通用定理。

## 留下的前提

`conn_projection_ev` 的前提与 HS463 相同，另加三条本线一贯的运行条件和一条关于客户端归档范围的条件（记录的请求号不超过最后一个已完成的组）。它仍然只覆盖「日志全是 `Took`、服务器无部分读取、无提前响应」的正常执行；拒绝与部分读取的投影仍是 OPEN（F212 登记的三种情形）。

## 这一轮的结果（`theories/HSProjSeq.v`，25 条）

- 读方：`map_snd_ic_ev`、`ic_ev_excl`、`ic_ev_nonempty`、`ic_ev_seq`。
- 组的排布：`gend_app`、`chained_app`、`gend_ge`、`respspan_zero`、`respspan_chain`、`firstn_s_nth`、`gs_build`。
- 写方：`map_fst_tagged`、`spans_of_le`、`spans_of_pos`、`nonempty_in`、`in_tagged`、`ig_of_within`、`ig_of_excl`、`ig_of_nonempty`、`ig_tags`、`ig_no_none`、`chunks_positive`。
- 两侧：`tables_of_run`、`conn_projection_ev`、`conn_projection_ev_safe`。

## 下一步

把两侧的视图表沿连接装配到 `HSHcc1.one` 的六个槽位上，逐项消除 `HSHcc1.one_safe` 右边的条件。
