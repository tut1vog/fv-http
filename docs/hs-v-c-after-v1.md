# HS-V-C：一次完整交换之后的连接级 408（HS521–HS523）

**文件**：`theories/HSAfter.v`（23 条）。**任务**：第二组的第一步。到目前为止 HS 判过的每一条运行都只带一条请求——HS478 的空闲 408、HS500 的间隙运行、HS274 的交错运行，`c_sent` 都只有一项。因此 HCC v1 的 408 例外（`RResolve.Resolves0`）虽然一直被满足，却**一直是空满足**：它在 `i = 0` 上生效，「此前每条请求都已答复、其每条响应客户端都已取走」这组条件没有任何东西要检查。

本轮给出第一条**有东西要检查**的运行。

## 运行

`after_run`：15 步的 `SORead.STRun`，配置 `HFMultiEx.cl2` 与 `HSGap.origin_idle`。

1. 前 8 步是一次完整交换：客户端发 `gq`（GET），服务器读到并答 `ok3`（200），客户端在序号 0 归档 `ok3_r`。
2. 第 9、10 步客户端发出第二条请求并写到线上（`c_sent = [gq; gq]`，`c_out = gu ++ gu`），**服务器始终没有读它**。
3. 第 11–13 步是连接自己的 408：服务器 `W_take (Idled m)`、`W_answer` 出 `HFMultiEx.t408`、写出。
4. 第 14、15 步客户端收下这 53 个字节，并在**序号 1** 上归档 `HFMultiEx.r408`。

末状态 `ak8` 的 `c_got = [(0, ok3_r); (1, r408)]`，`as7 m` 的日志是 `[Took gq; Idled m]`。

标注 `l_after` 是运行自己的记录事件表（F219 的口径）：13 个 `JNone` 加两个 `JRec`，`HSProjRead.ic_ev l_after = [(0, (0, 41)); (1, (41, 94))]`——两条记录的区间都由 `SORead.jlab` 从客户端自己的 `c_all`、`c_in` 位置算出，没有一处是手工指定的。

## 例外的条件，这回不是空的

`after_resolves`：`Resolves0 (oafter v) true [(0, sp200)] 1 sp408`，即 `i = 1`。它的八项条件里，最后一项这回有内容：

- `recs_at c 1 = []`：序号 1 名下除了这条 408 没有别的记录。
- `forall j < 1, inst_at (ig o) j <> [] /\ recs_at c j = inst_at (ig o) j`：**j = 0 要真的检查**——请求 0 的实例表非空（服务器确实为它写了一条响应），而且客户端在它名下取走的正是那一条。

`after_strip`：把那条解决记录拿掉之后候选仍然成立，而剩下的历史**不是空的**：一条请求配一条响应，再加一条没有任何响应的请求（`[(sq0, v, [sp200]); (sq1, v, [])]`）。这正是 HS478 做不到的那一步——那里 `strip` 之后历史里只剩一条没有响应的请求。

`after_hccixr`：由此给出 `RHop5.HCCIxR` 的例外分支，其中 `RResolve.StatOK` 与 `RResolve.FinalOK` 都在两条状态（`(sp200, 200)`、`(sp408, 408)`）上检查过：`FinalOK` 要求请求 0 的最后一条响应状态不小于 200，而它是 200。

## 判定

`after_wf`、`after_complete`、`after_cons`、`after_safe`：`HCCv1.Safe`。两条响应的视图分别是：

| 区间 | 服务器的视图 | 客户端的视图 |
| --- | --- | --- |
| `sp200 = (0, 41)` | `rv_of (req_method gq) true false ok3_r` | 同左 |
| `sp408 = (41, 94)` | `rv_conn true true r408`（没有方法：它没为任何请求写这条） | `rv_of (req_method gq) true true r408` |

`RResp5.EndWF` 在这里第一次有两条响应可比：连接结束的决定必须落在**最后一条**响应上，所以 200 的 `rclose` 必须是 `Some false`、408 的必须是 `Some true`，两者都由 `HSRview.rv_of`／`HSSafe6.rv_conn` 从各自的数据算出，不是约定。

`after_hcc1_safe` 把运行与判定接在一起：请求来自 `c_sent`，读到的请求来自服务器日志，客户端的两条记录来自运行自己的标注，`after_exec_base` 说明它属于 `HSHccFix.ExecBase`。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

HF 的执行里存在这样一条运行：一次完整交换之后，客户端又发了一条服务器从未读过的请求，服务器以连接级 408 结束，而客户端把这条 408 归档在序号 1 上（`after_run`，15 步，`SORead.STRun`）。带两条请求的流水线运行此前已有（`HSSafe5.two_normal`），本轮真正的首次成果是：**在非空的已完成请求前缀之后验证连接级 408 的消解规则**（HS-F232）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

消除了「408 例外只在空条件下被验证过」这一项：`after_resolves`、`after_strip`、`after_hccixr` 在 `i = 1` 上检查了 `RResolve.Resolves0` 的全部条件，`RResolve.FinalOK` 与 `RResolve.StatOK` 也第一次在非空的状态表上检查。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变已登记的判定。新增一条：**「一次完整交换之后的连接级 408，其投影被 HCC v1 判为安全」为 YES**（`after_safe`、`after_hcc1_safe`）。原先这一条只在零长度前缀上有答案（HS478）。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **任意有限前缀**（HS524–HS530）：本轮是 n = 1 的具体见证，一般情形要把正常连接的组表（`HSSafe4.conn_projection_gs`）接上一条末尾的连接级响应，并证明 `RResolve.FinalKnown`。零长度前缀（HS478）与本轮应当成为同一条定理的特例。
2. 这条运行的域归属：本轮只给到 `ExecBase`，它是否属于 `HSHccFix.ExecRfc`、`HSFixed.DomKeep` 或 `HSBoth.DomBoth` 还要把同一条运行按 `HSClose.JPathG` 重建。
3. `HSBoth.DomBoth → forall e, ~ Viol` 与 `HSFixed.DomShould → forall e, ~ Viol` 两格仍 OPEN。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1825 -->
