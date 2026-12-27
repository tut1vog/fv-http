# HS-V-A：观察的良构性与已知请求（HS461）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjIc HSProjIg HSProjReq HSProjResp HSProjWf HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1453 -->

新文件 `theories/HSProjWf.v`，9 条，无公理、无 `Admitted`。

## 1. 为什么必须证而不是设

`RHccI.ObsWF` 是**和候选分开**的（SD-II F152、F154）：每个分量自己的记录必须是对连接的顺序使用——区间按序、不重叠、不为空；一份任何顺序读写方都产生不出来的记录（重复、倒序、重叠、空消息）是**观察本身不良构**（`RHccI.IIll`），不是违规。所以它必须被证明，不能当作前提塞进来。

## 2. 请求侧：来自 HF 自己的切点

`HSJoint.texts_ncut_lt` 说一个请求的区间不为空，`HSJoint.texts_ncut_mono` 说下一个区间的起点不早于这一个的终点，两者都只依赖客户端字节流的 `Texts`，而它对任何 `HFConn.JRun` 都由 `HFClientConn.client_texts` 给出。于是：

- `iw_of_seq`：写方消息的区间满足 `RHccI.Seq`；
- `ir_of_seq`：读方完整读取的区间同样满足（先证 `took_prefix_bound`：完整读取的条数不超过客户端发出的请求数，依据是 `HFConn.conn_requests`）；
- `reqproj_obswf`：这正是 `RHccI.ObsWF` 四个分量里请求投影负责的那两个。

响应侧的两个分量此前已经有了：组内区间的 `Seq` 在 HS458，整条连接的 `ig` 在 HS459，客户端记录在 HS460。

## 3. `Known`：只回答和记录客户端写过的请求

`group_known`：单组的 `ig`／`ic` 标签都被 `length (iw_of k) = length (c_sent k)` 界住，依据是 `i < c_owner k` 与 `c_owner k <= length (c_sent k)`（`owner_le`，直接来自 `c_owner` 的定义）。

## 4. 明确没有做的事

**没有把这些片段拼成某个执行的一份观察。** 单组的 `ig` 与 `ic` 会断言「服务器没有回答别的请求、客户端也没有记录别的东西」，这对有多个组的连接是假的，所以本文不构造这样的观察——拼装是 HS462 与 HS463 的事。连接级响应（标 `None`）同样留给 HS462。

## 5. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 请求两侧的区间都是对连接的顺序使用（不重叠、非空、按序），依据只有 `HFConn.JRun`——经由 HF 自己的切点函数 `HSJoint.ncut` 与 `Texts`。另外证了完整读取的条数不超过发出的请求数。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了 `RHccI.ObsWF` 四个分量中请求侧的两个（写方消息、读方完整读取），以及单组观察的 `RHccI.Known`。四值裁决要用 `ObsWF` 区分 `RHccI.IIll` 与 `RHccI.IViol`，所以这一步是裁决能落地的前提。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 没有。仍是基础设施。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** (a) 把单组的 `ig`／`ic` 拼成整条连接的两张表并证 `RHccI.LRespI`（HS462–463）；(b) 连接级响应与记录标 `None`，其中 `Idled` 那一类按 SD-II 的 R-III-7 裁决**不能**算作同序号请求的回答；(c) 完整性与两组回归，含非空见证（HS463–465）；(d) 请求侧部分读取时的 `ip`（HS457 剩余）。
