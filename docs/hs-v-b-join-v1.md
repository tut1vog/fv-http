# HS-V-B：切分是唯一的，两侧的表在每组上相等（HS471–HS472）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjRead HSProjReq HSProjResp HSProjWf HSProto HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1512 -->

HS470 证到的是「存在一种切分」：客户端为一组响应消费的区间，等于把该组文本按响应切开所得的区间表中的某一种。要把它接到写出这一侧，还差两件事。第一，切分必须由执行本身定死，否则「某一种」就是投影自己的选择（F208 要排除的正是这种选择）。第二，写出这一侧需要一张由组数据本身造出来的实例表，才能和读取这一侧逐条比较。这一轮两件都做了。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

**切分唯一**：同一段已写出的组文本，对同一组响应只有一种按响应的切法（`chunks_unique`）。证明对 `HFDuplex.Wrote` 的三个构造子归纳：最终响应与以关闭定界的响应各自只有一段，所以两张表长度都是 1 且串接相同；临时响应这一支先用 `byclose_not_interim`（中间响应不可能以关闭定界，因为 `Response.interim` 与 `Response.no_body` 在 1xx 上冲突）排掉关闭定界，再用 `HFMulti.rsp_text_unique` 消去首段，剩下的用归纳假设。推论 `group_spans_unique`：一组的区间不是投影的选择，执行把它定死了。

**两侧的表在每组上相等**：在同一条 HF 运行（`SORead.STRun`、`HFMulti.Framings`、`HFServerRead.reads`）上，对每一个已完成的组，客户端自己的读取事件所给的记录表，和由服务器自己写出的字节造出的实例表，是同一张表（`ev_meets_ig`）。写出这一侧的表 `ig_of` 由组数据直接构造：每组贡献自己文本按响应切开的区间，标上该组的序号；`inst_at_ig_of` 取出第 `j` 组的区间，`inst_at_ig_of_lt`、`inst_at_ig_of_ge` 说明别的序号下它是空的。组数据本身由 `groups_data` 对组数归纳造出，每一步用 `HSAnswer.resp_group_span` 取该组的起止，用 `HSProjMeet.ic_meets_group` 取该组的切分与相等。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RHop5` 的连接内一致性经 `RHccI.LRespI` 要求：每个请求名下，写方记的实例区间表与读方记的记录区间表是同一张。在本轮的受限域上，这一项对每一个已完成的组由 `ev_meets_ig` 给出，而且两张表分别来自两侧自己的事件——读取侧是 `HSProjRead.ic_ev`（`SORead.recs`），写出侧是 `ig_of`（服务器的 `HFServerConn.vgroups` 与 `s_out`）——没有一侧是由另一侧构造出来的。这正是 F208 要求的形状。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变任何既有判定。F208 的状态从「部分消除」改为「每组一级已消除」：两侧的表已经各自独立产生并证明相等。连接一级还没有改写——`HSProjConn.conn_projection` 仍然用 HS459 的 `g` 与 `HSProjConn.ic_of`，把它换成 `ic_ev` 与 `ig_of` 是 HS473 的事，在那之前 F208 不登记为完全消除。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

连接一级的观察还要重建在两侧的事件之上（HS473）；响应视图 `RResp5.rview` 还没有从 HF 的 `HFDuplex.Wrote`／`HFDuplex.SentAs` 建出（HS475）；整条连接还没有按 `RHop4.single4` ＋ `RResp5.SafeV` 装配，`HCCv1.safe_of_safev` 的三个前提都没有证；五组命题在冻结版本上的重新判定（HS476–HS480）尚未开始；通用的 `WF`、`Complete`、`Consistent`（HS487–HS489）仍然只有受限域上的分量。

## 为什么不能走 `HSProjIg.IgSpec`

HS459 的 `gtexts_ig` 把表存在量化（`exists g, IgSpec qs rs v g`），`IgSpec` 对每组只说区间带着该组的标号、落在该组文本之内、彼此有序，不说组内区间首尾相接。所以从 `IgSpec` 本身取不出「第 `j` 组的区间就是该组文本的某种切分」这件事，也就无法与读取侧逐条比较。本轮改为自己构造表（`ig_of`），它的每组区间直接就是切分；切分唯一保证这张表不是众多可能中的一张。代价是连接一级要重做一遍，这是 HS473。

## 这一轮的结果（`theories/HSProjJoin.v`，8 条）

- 唯一性：`chunks_one`、`chunks_unique`、`group_spans_unique`。
- 写出侧的表：`ig_of`、`inst_at_ig_of_lt`、`inst_at_ig_of`、`inst_at_ig_of_ge`。
- 两侧相等：`groups_data`、`ev_meets_ig`。

## 这一轮同时补上的文件

`theories/HSQview.v` 与 [`hs-v-b-qview-v1.md`](hs-v-b-qview-v1.md)（请求视图接到冻结的 HCC v1）在上一个 PR 里只进了入口文档，文件本身没有提交。按用户重排后的任务表，这部分归 HS474，本轮把文件补上并把入口文档里的编号从 HS466 改成 HS474。

## 下一步

HS473 把连接一级的投影重建在 `HSProjRead.ic_ev` 与 `ig_of` 之上，并定下单连接的 HF 执行怎样进入 `HCCv1.Observation` 这个类型；HS475 建响应视图。
