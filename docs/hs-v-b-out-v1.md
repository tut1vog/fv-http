# HS-V-B：每个区间都落在实际上了线的字节之内（HS481–HS482）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRview HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1566 -->

F209 指出的问题是：`HSProjReq.qspan` 切的是 `c_out k ++ c_left k`，也就是客户端已经写出的字节**加上**它已经决定但尚未发送的字节，所以一条请求的区间可能伸到服务器根本不可能读到的位置（`HSProjFix.qspan_past_out` 是见证）。SD-II 的答复是：写方的记录可以包含已决定的消息，但投影由此欠一项单独的证明——读方一侧的每个区间，以及 HS-V-B 所用运行上写方一侧的每个区间，都必须落在 `c_out` 之内。本轮证的就是这一项。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

**读方一侧不需要任何附加条件**（`ir_in_out`、`ir_table_in_out`）：一个读取区间是从 `s_all s`（服务器已收到的字节）里切出来的，而在任何联合运行上 `s_all s` 都是 `c_out k` 的前缀（`HFConn.conn_ends`），所以区间的终点不超过客户端已写出的字节数。

**写方一侧分两档**：一般情形下界只能到「已写出加未发送」（`iw_in_written`）；在已决定的都已发送的运行上（`c_left k = []`），区间落在 `c_out` 之内（`iw_in_out`、`iw_table_in_out`）。两者合起来给出整条连接请求区间的结论（`req_intervals_in_out`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

不是 HCC 的义务，而是 SD-II 在答复 F209 时交给投影方的那一项：`ir` 与 `ip` 的每个区间必须落在 `c_out` 内。读方一侧无条件消除，写方一侧在 `c_left k = []` 的运行上消除。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。本轮不判定任何执行，只给投影的区间加上界。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

与上一轮相同的清单（`HSHcc1.one_safe` 右边的各项），外加：`c_left k <> []` 时写方区间与实际上线字节之间的差额仍然存在，本轮只把它界定清楚（`iw_in_written` 给出的上界包含未发送部分），没有消除。按 SD-II 的裁决这不是候选的缺陷，是投影要标明的适用范围。

## 这一轮的结果（`theories/HSProjOut.v`，6 条）

`ir_in_out`、`ir_table_in_out`；`iw_in_written`、`iw_in_out`、`iw_table_in_out`；`req_intervals_in_out`。

## 下一步

把请求与响应的视图表沿连接装配到 `HSHcc1.one` 的六个槽位上。
