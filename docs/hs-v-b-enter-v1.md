# HS-V-B：单连接的 HF 执行怎样进入 HCC v1 的观察类型（HS473）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjRead HSProjReq HSProjResp HSProjWf HSProto HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1522 -->

HCC v1 的观察类型是 `HCCv1.Observation`，也就是 `RResp5.rhop`：一个代理，带着若干客户端连接、一条上游连接、每个组件决定的状态码，以及每个组件对自己写出或记录的每条响应的视图。HF 的一次运行只有一条连接，所以这个类型里除了一个槽位以外全是空的。本轮把装配固定下来（`one`），并且把「候选的三项条件在这条连接上还剩什么」一条不差地列出来。

本轮不证任何安全性。它交付的是接口：HCC v1 在一条 HF 连接上剩下的每一项义务，都是下面某个合取项。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

没有新增关于 HF 执行的事实。本轮证明的是候选自身的归约：在单连接装配 `one` 下，`HCCv1.WF` 等价于六项（`one_wf`）、`HCCv1.Complete` 等价于六项（`one_complete`）、`HCCv1.Consistent` 等价于两项（`one_cons`），`HCCv1.Safe`、`HCCv1.Viol`、`HCCv1.Gap`、`HCCv1.Ill` 随之等价于这些条件的组合（`one_safe`、`one_viol`、`one_gap`、`one_ill`）。等价而不是蕴含，所以这张清单既没有漏掉义务，也没有多出义务。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

代理相关的全部义务：客户端连接表 `cs`、转发表 `fq`／`fr`／`fl`、代理自己的 Expect `pexp`（因此 `HCCv1.ExpectTie` 成立）、上游状态表 `ust`、`RResp5.RelayV`、以及每条客户端连接上的 `RResp5.Agree` 与 `RHop5.FunR`——在单连接装配下这些槽位都是空的，相应义务由构造消除。`HCCv1.StatWF` 的三项里有两项（客户端连接、上游实例号）同样消除，只剩上游视图那一项（`StatOne`）。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。本轮没有判定任何执行。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

就是 `one_safe` 右边的那三组条件，按值类型分两步落地：

- 请求这一侧的值类型要从 `Spec.request` 换成 `RField5.qview`（HS474 已给出映射 `HSQview.qv_of` 与它的忠实性、一致性、完整性），响应这一侧要从「区间」换成 `RResp5.rview`（HS475）。HS-V-A 的投影 `HSProjConn.conn_projection` 产出的是以 `Spec.request` 为值的观察，所以它不能直接填进 `one`。
- 填进去之后要证的是：`RHccI.XObsWF`、`RHop5.FunR`、`RResp5.ConnWF`、`RResp5.EndWF`、`RResp5.IpOK`、`StatOne`（以上 `one_wf`）；写方消息已知、`RHop4.Views`、连接级响应有状态、例外分支下更早请求的末响应状态已知、`RResp5.ConnFull`、连接级响应的写方视图除方法外完整（以上 `one_complete`）；`RHop5.HCCIxR` 与 `RResp5.Agree`（以上 `one_cons`）。

## 这个接口怎么用

`one o xs b sts wv rv` 的六个参数就是一条 HF 连接要交出来的东西：`o` 是这条连接的请求与响应归属（`RHccI.iobs`：写方消息 `iw`、读方逐条解释 `ir`、未完成的读取 `ip`、写方实例表 `ig`、读方记录表 `ic`），`xs` 是读方的分段观察，`b` 与 `sts` 是服务器自己的结束决定与状态码，`wv`、`rv` 是两侧对每条响应的视图。HS471–HS472 已经给出 `ig` 与 `ic` 该填什么：写出这一侧是 `HSProjJoin.ig_of`，读取这一侧是 `HSProjRead.ic_ev`，两者在每个已完成的组上相等（`HSProjJoin.ev_meets_ig`）。按用户重排后的任务表，把连接一级的归属证明换到这两张表上是 HS485–HS486，所以 F208 目前仍登记为「每组一级已消除、连接一级未改写」。

## 这一轮的结果（`theories/HSHcc1.v`，10 条）

- 装配：定义 `one`，以及它把代理的槽位置空这件事（`one_hx`、`one_crs`、`one_cvw`）。
- 归约：`one_wf`、`one_complete`、`one_cons`。
- 判定：`one_safe`、`one_viol`、`one_gap`、`one_ill`。

## 下一步

HS475 从 HF 自己的 `HFDuplex.Wrote`／`HFDuplex.SentAs` 建出响应视图 `RResp5.rview`，并证 `RResp5.ConnWF` 要求的「视图里的方法就是它所答复的那条请求的方法」与 `RResp5.EndWF` 要求的结束表示唯一。
