# HS-V-B：受限域上的 HCC v1 请求语义一致性（HS483–HS484）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRview HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1577 -->

HS474 把候选的请求视图建好，并说明了 HF 的保证在视图上给出什么：在被比较的值都正规（`HSQview.QN`）时两侧持有同一条请求，于是 `RField5.qok` 成立。那是关于一对请求的陈述，不是关于一次执行的陈述。本轮把它落到执行上：在任何带请求投影的联合运行上，服务器在第 `j` 位读到的请求与客户端在第 `j` 位写出的请求是**同一条请求**，于是两个组件对它的视图就是同一个视图，候选的连接级请求一致性在每一位上成立。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

新增的是「HF 的联合运行把同一条请求交给了两侧」这一步，前提只有 `HFConn.JRun` 与 `HSProjReq.ReqProj`，中间走的是 `HSProjReq.proj_sem`（HF 自己的语义一致性，即 `SpRun.req_sim`）。两档条件：

- 两侧的值都无 SP 连续串（`QN`）时相等（`run_req_eq`），于是视图相同（`run_qview_eq`）、`qok` 成立（`run_qok`），并可沿整条连接逐位给出（`run_qok_all`）。
- 若客户端自己发出的请求里**根本没有 SP**（`NoSP`），则不必对服务器一侧做任何假设：读方的值被唯一确定（`SpRun.sq_eq_nosp`），`run_req_eq_nosp`、`run_qok_nosp`。

第二档是本轮查明的一处改进：单侧正规并不足以定死另一侧（`sq u = sq v` 时，`u` 只有单个 SP 而 `v` 有连续串仍然可能），只有「无 SP」才足够。`nosp_qn` 说明前提是语法上可检查的，因此这一类不是空类。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`HSHcc1.one_cons` 右边 `HCCIxR qok o xs b sts` 中的 `qok` 部分，在上述两档条件下由 HF 的执行本身给出，不再是装配时的待证义务。`HSHcc1.one_cons` 的其余部分（响应侧 `Agree rokc`）不在本轮。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。本轮不判定任何执行，只把候选的一致性义务换成 HF 的保证加一条明确条件。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

剩下的是条件本身。HF 两侧之间的保证是 `SpRun.req_sim`，它只把字段值等同到 SP 连续串，因为展开 obs-fold 的接收方可以用多少个 SP 替换由它自己决定（RFC 9112 §5.2），NUL→SP 的替换同理（RFC 9110 §5.5，`Spec.fvalue`）；`Main.spec_complete` 的陈述就是「相同到字段值中 SP 连续串的长度」。HCC v1 对非列表字段是逐字节比较的，所以这样一对会被候选分开（`HSQview.sim_not_qok`）。本轮**不**修改候选，按第三项不可妥协要求，把这一项作为一条明确的待证事实登记下来：

> 设 `u` 被 `strict` 接受（`Req strict u q rest c`，这正是 HF 客户端一侧 `HFOctets.ReqOctets strict` 的内容），再设服务器以 `lenient_req` 读同一段 `u`（`Req lenient_req u q' rest' c'`），则 `q' = q`。

它应当成立，理由是：`Spec.strict` 的 24 个开关全为 false（`theories/Spec.v`），所以 `unfold_obs_fold_fields strict = false`、`nul_sp_fields strict = false`；被 strict 接受的字节里既不含 obs-fold 也不含字段值中的 NUL，而 `Req` 插入额外 SP 的唯一两个位置就是这两处。但这一步是关于 `Req` 关系自身结构的事实，现有的核心定理只给到 `req_sim`（`Ambiguity.req_unique`、`Main.spec_complete`），还没有把「SP 只在这两处被插入」单独证出来。在它被证出来之前，本线的肯定结论带条件；证出来之后，`run_qok` 的条件可以整条去掉。这同时是 SD-II 交给 HS-V 的附加研究义务 G3 的直接答复：松弛的来源已经定位到这两处，并给出了消除它所需的确切命题。

另有一点与 HS490 相关：`Mono` 的单调性把客户端自己的请求也变成服务器的一种合法读法，所以对每一段 strict 接受的字节，总**存在**一次把 `q` 原样读出的服务器运行；其余运行与它的差别只可能在 SP 连续串的长度上。本轮没有把这个「存在一次运行」构造出来（要构造整条 `JRun`），只在此登记。

## 这一轮的结果（`theories/HSQrun.v`，11 条）

`run_req_eq`、`run_qview_eq`、`run_qok`、`run_qok_all`、`nosp_qn`；定义 `NoSP` 与 `fsim_nosp`、`fs_sim_nosp`、`req_sim_nosp`、`nosp_qn'`、`run_req_eq_nosp`、`run_qok_nosp`。

## 下一步

HS487–HS489：正常单连接执行的通用 `WF`／`Complete`／`Consistent`，清单即 `HSHcc1.one_safe` 右边的各项。
