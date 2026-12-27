# HS-V-B：HS490 的域非空（HS476–HS477），见证绑定完整观察

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1665 -->

HS490 给出的是一条蕴含式。在这一轮之前，不能排除它是空真的：也许根本没有 `Normal` 的连接。本轮在两条具体的 HF 运行上把 `Normal` 的每一项都验了一遍，于是主定理有了实际的内容。

## 本轮四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`theories/HSSafe5.v` 在 HS464 已经用过的两条具体运行上证明 `Normal` 成立，并由此给出 HCC v1 的 `Safe` 判定：

- **单次交换**（`one_normal`、`one_safe_v1`）：客户端发一个 GET，服务器读出它并写出一条带 `Content-Length` 的 200，客户端读全并归档。
- **双请求流水线**（`two_normal`、`two_safe_v1`）：两个 GET 连发，两条响应都写出、都读全、都归档。

`Normal` 的十二项没有一项是假设的，都在具体状态上验过：分帧判定 `bnd_of (req_method gq) ok3_r` 算出来不是 `None`（`ok3_bnd`）；客户端的归档与服务器写出的响应逐条比对（`got_of` 与 `s_said` 算出来相同）；请求的值正规性 `QN gq` 与目标身份 `TargetDet cxh gq` 都是从请求本身算出来的（`gq_qn`、`gq_target`）；客户端只为这些请求归档过记录（经 `HSProjRead.ic_ev_labels`，客户端的记录标号就是 `c_got` 的标号）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

本轮不消除新的义务，而是消除了一个更要紧的风险：HS490 的主定理不是空真的。另外按 F211 加强了 HS490 的结论——见证现在把整个观察绑到那次执行上，不只是 `iw` 与 `ir`：`ip` 是 `None`，`ic` 是客户端自己的记录事件 `ic_ev l`，而写方在每个请求上的实例恰好就是那些记录（`forall i, inst_at (ig o) i = recs_at (ic_ev l) i`）。这三项以前只在证明内部成立，没有对外陈述。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

`Normal` 的可满足性从「只有说理」变为 **YES**（`one_normal`、`two_normal`）。HS490 的主定理判定不变（`Normal` 域上 YES），但本轮之前它可能是空真的，现在不是。F211 登记的「见证未绑定完整观察」这一项，在 HS490 与本轮的两个见证上已经消除。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

`Normal` 域之外的五类执行（见 [`hs-v-b-wire-v1.md`](hs-v-b-wire-v1.md) 的第四问）不变。本组任务还剩三项：`HFMultiEx.idle_crosses` 在 HCC v1 上的判定（HS478，预期由 `RHop5.HCCIxR` 的 408 例外分支判安全，旧版候选上的反例按裁决不转移）、HS274 见证的 `Viol`（HS479）、目标不可确定时的 `Gap`（HS480，按 F196 分两档）。`theories/HCCv1Ex.v` 已经有这三项的抽象见证（`n_idle`、`v_hs274`、`g_target`），本组要做的是把它们接到 HF 自己的执行上。

## 这一轮的结果（`theories/HSSafe4.v` 加强，`theories/HSSafe5.v` 8 条）

`map_snd_withspans`、`gq_qn`、`gq_target`、`ok3_bnd`、`one_normal`、`one_safe_v1`、`two_normal`、`two_safe_v1`。

## 下一步

HS478：把 `idle_crosses` 的投影接到 HCC v1 的 408 例外分支上。`theories/HCCv1Ex.v` 的 `el` 系列引理（`wf5_el`、`wf_el`、`cons5_el`、`consistent_el`、`complete_el`）对观察是通用的，要补的是把 `co_idle` 一族的具体区间换成运行自己的区间。
