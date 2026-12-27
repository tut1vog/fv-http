# HS-V-B：正常单连接执行上 HCC v1 的请求一侧（HS487–HS489）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRview HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1600 -->

`HSHcc1.one_safe` 把 HCC v1 对一条 HF 连接的要求列成了十四个合取项。本轮把其中所有关于**请求**的项证掉，剩下的项全部关于两个组件对**响应**的视图。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

三步。

第一步是搬运：候选的请求视图不是请求，所以 HS485–HS486 造出的表要沿一个值上的映射搬到视图类型上（`vobs`、`vhist`）。良构性只看区间，所以它直接搬过去（`vobs_obswf`）；候选判断的写方一半也只看区间与长度（`vobs_compatwi`）。

第二步是值真正起作用的那一处：`RHccI.CompatRI` 要求读到的值与历史上的值相符，HF 给的是 `SpRun.req_sim`，而 HCC v1 要的是 `RField5.qok`。这一步正是 HS483–HS484 的内容——两侧持有同一条请求（`SameReqs`），于是相符就是自反性（`vobs_compatri`、`hcci_qviews`）。`SameReqs` 由两种前提给出：两侧都正规（`samereqs_qn`），或客户端的请求无 SP（`samereqs_nosp`）。

第三步是把统计项去掉：在每条响应都是为某个请求生成的连接上（`NoLoose`，HS485–HS486 的 `ig_no_none` 给出），候选关于「为无请求生成的响应」的状态义务全部落空，于是三条条件各自归约（`normal_wf`、`normal_complete`、`normal_cons`、`normal_safe`）。请求视图的完整性（`Views qfull`）则是目标身份被确定（F179，HS474 的 `qv_full`），本轮也一并证掉（`views_qfull`、`normal_safe_targets`）。

落到运行上：对 HS485–HS486 的那一类运行，存在一个观察，它的写方表是客户端自己请求的忠实像、读方表是服务器自己读到的请求的忠实像、`ip` 为 `None`，而 HCC v1 的判定只取决于响应视图表（`run_one`、`run_one_targets`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`HSHcc1.one_wf` 的六项里消除了四项（`RHccI.XObsWF`、`FunR`、`IpOK`、`StatOne`），`one_complete` 的六项里消除了四项（写方表存在、`Views qfull`、两条状态义务），`one_cons` 的两项里消除了一项（`HCCIxR qok o [] b []`）。剩下四项：`ConnWF`、`EndWF`、`ConnFull`、`Agree`，全部是响应视图表的。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。`normal_safe` 与 `normal_safe_targets` 都是等价式，不是单向的安全结论：它们说的是判定取决于哪些条件，不是这些条件成立。HS490 的判定要等响应视图表装配完成。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

- 四项响应视图义务：`ConnWF`（视图表是函数、每个区间在 `ig`／`ic` 里、方法与请求视图相符）、`EndWF`（结束标志等于「`rend` 且是最后一条响应」）、`ConnFull`（每条响应都有视图且完整）、`Agree`（两个组件对同一条响应的视图相符）。装配要用 HS475 的 `rv_of`，并按 IV-F169 把四种「结束」分开记（见 [`iv-x-c3.md`](iv-x-c3.md) 与 `HccClose.closed_other`）；`HFDuplex.SentAs` 只给 `RResp5.rfwdc` 而不给 `rokc`（`HSRview.sent_not_rokc`），所以 `Agree` 这一项要先定清楚取哪一个视图。
- 两条请求侧的条件本身：值的正规性（HS483–HS484 的局限，消除它所需的核心命题已写在 [`hs-v-b-qrun-v1.md`](hs-v-b-qrun-v1.md)）与目标身份被确定（F179）。
- 执行域：`run_one` 的前提与 HS485–HS486 相同（日志全是 `Took`、无部分读取、无提前响应等），拒绝与部分读取仍是 OPEN。

## 这一轮的结果（`theories/HSOne.v` 21 条、`theories/HSOneRun.v` 2 条）

搬运：`map_fst_vrow`、`map_snd_vrow`、`nth_error_vrow`、`nth_error_vtx`、`map_isp_vtx`、`map_ival_vtx`、`resp_of_vtx`、`length_vhist`、`vobs_obswf`、`vobs_compatwi`。值：`vobs_compatri`、`hcci_qviews`、`samereqs_nosp`、`samereqs_qn`。完整性：`wof_vobs`、`views_qfull`。归约：`normal_wf`、`normal_complete`、`normal_cons`、`normal_safe`、`normal_safe_targets`。运行：`run_one`、`run_one_targets`。

## 下一步

HS490：把响应视图表沿运行装配起来，给出第一条不以具体见证为内容的 HCC v1 条件安全定理。
