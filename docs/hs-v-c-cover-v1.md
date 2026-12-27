# HS-V-C：观察覆盖了什么，标签从哪来，`FullRead` 能推出多少（HS496–HS499）

**文件**：`theories/HSCover.v`（11 条）与 `theories/HSFull.v`（5 条）。**整改项**：HS-V-B 评审的 F216 与 F217。

## F216 的五个问题，逐条回答

评审指出 `HSSafe4.Normal` 并没有要求 `c_left k = []`、`s_pre s = []`、`HSProjReq.NoLateTook s`，而 `HSSafe4.conn_projection_gs` 对已组合出的实例统一用 `Some i` 标签，陈述里没有要求对应位置都是 `Took`，也没有导出 `IgTagOk`。要求是：能从现有条件推出的直接补证，不能推出的调整适用域或补足投影。

本轮引入一个条件 `AllTook s n`（覆盖长度以内的每条日志都是一次完整读取）与一个域 `Covered k s n := AllTook s (S n) /\ s_pre s = [] /\ c_left k = []`，然后逐条回答：

1. **请求读取表会不会漏掉请求？** 不会，只要 `AllTook`。`all_took_ir`：覆盖长度以内每个序号在 `HSProjReq.ir_of` 里都有自己的那一项（走 `HSProjReq.took_prefix_all`）。`all_took_ir_covers`、`all_took_ir_len` 是它的两种用法。没有这个条件时 `took_prefix` 会停在第一条非 `Took` 的记录上，`NoLateTook` 正是让这个停止无害的那个条件。
2. **会不会有连接级响应或拒绝响应被当成某个请求的响应？** 不会，只要 `AllTook`：`all_took_not_idled`、`all_took_not_refused` 直接排除覆盖长度以内的 `Idled` 与 `Refused`。
3. **响应表里的每个标签是否有真实的请求来源？** 是，同一个条件就够。`ig_of_tag_range`：`HSProjJoin.ig_of gs 0` 的标签恰好是 `0 … length gs - 1`（先证 `tagged_tag`，再对 `gs` 归纳）。`gs_tag_ok`：于是 `AllTook s (length gs)` 给出 `HSProjNone.IgTagOk s (ig_of gs 0)`。这正是 F216 第三问要的那条导出。
4. **提前写出的响应（`s_pre`）会不会被遗漏？** **`NoPartial` 推不出来**。HF 自己的不变量（`HFExpectConn`，第 113 行）只说：`s_pre` 非空且日志已全部答复时，服务器要么处于 `Halted`，要么处于某个 `Bodying q`。`NoPartial` 只排除后者，`Halted` 那一档仍然可能带着非空的 `s_pre`。所以 `s_pre s = []` 作为条件写进 `Covered`；有了它，写方视图里没有未闭合的组（`covered_no_open`，用 `HFMulti.vopen_nopre` 与 `wleft_nopre`）。
5. **已登记但尚未写出的请求怎么办？** `c_left k = []` 也写进 `Covered`；有了它，写方的每个区间都落在实际写出的八位组里（`covered_iw_in_out`，即 HS481 的界 `HSProjOut.iw_in_out`）。

**HS498**：`covered_projection` 把 HS490 的投影与这三项保证并列导出——`IgTagOk`、覆盖长度以内读取表无遗漏、写方区间都在 `c_out` 以内。

## F217：`FullRead` 能推出多少

分三块：

- **条数那一半可以直接证出**。`full_read_counts`：`HSParse.resp_span_parsed` 本来就给出 `Forall2 HFDuplex.SentAs`，于是两侧条数相等。不需要新条件。
- **内容那一半从 `SentAs` 推不出来**。`HFDuplex.SentAs` 的最后一项是 `exists b, rsp_body r = rsp_body r' ++ b`：读方可以只持有内容的前缀。HF 自己就有这样的运行——`HSIdle` 的那条 414，它的正文恰好是一条 200 的文本，被一个用 HEAD 提问的客户端读到（`HSStrong.desync_sentas`）。`sentas_not_bodies`：那两条响应满足 `SentAs`，而正文不等。所以任何证明都不可能只从 `SentAs` 得到内容相等。
- **能够消除它的前提是 `rsp_sim`**，也就是 HF 自己的「读到的是同一条消息，而不是它的前缀」。`SimRead k s n` 把这个前提按组写出来，`full_read_from_sim` 由它推出 `FullRead`（`sim_bodies` 取出正文相等那一项），`sim_counts` 说明条数那一半也随之而来。

于是 F217 被归约成每组一条 HF 层面的事实：客户端对该组八位组的读取与服务器写出的是 `rsp_sim`。对自定界的响应，这正是 HF 客户端那一步在做的事（对同一段八位组的一次 `Response.Resp` 解析，由 `HFOctets.rsp_one_cut` 唯一）；把它从客户端的步骤关系里导出来是余下的工作，这也是 `FullRead` 目前仍是 HS490 的前提而不是推论的原因。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

覆盖范围与标签来源：覆盖长度以内全是完整读取时，读取表不漏（`all_took_ir`）、不混入连接级与拒绝响应（`all_took_not_idled`、`all_took_not_refused`）、每个标签都指向一次真实的读取（`gs_tag_ok`）；`c_left = []` 时写方区间都在实际写出的字节里（`covered_iw_in_out`）；`s_pre = []` 时写方视图没有未闭合的组（`covered_no_open`）。另外从 HF 的 `SentAs` 关系里读出一条否定事实：它不蕴含正文相等，并给出 HF 自己的见证（`sentas_not_bodies`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`HSProjNone.IgTagOk` 这一项此前只在 `theories/HSProjConn.v` 的单独路径里证过，HS490 的装配没有导出它；现在 `covered_projection` 把它与投影一起导出。F216 的第一、二、三问由此关闭；第四、五问改为显式条件（`Covered`），并写明 `NoPartial` 为什么不够。F217 的条数一半消除，内容一半归约到 `SimRead`。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变 YES/NO/OPEN。它把 HS490 的「已覆盖响应组」从一句说明变成了可证的三项保证，并把两项无法推出的条件从隐含变成显式。按评审的建议，报告里的说法仍是「满足所列条件的已覆盖响应组观察安全」。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

F218–F219（三项特殊回归统一用执行证据、HS480 的 HF 可达 `Gap` 见证，HS500）；把 `SimRead` 从 HF 客户端的步骤关系里导出（F217 余下的一半）；把 HS490 的陈述改写成按序号取 `HSQstart.SentStart`／`TookStart` 与 `HSEnd.said_rclose`／`got_rclose`；以及 HS501–HS505 的执行域判定。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDrift HSEnd HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1731 -->
