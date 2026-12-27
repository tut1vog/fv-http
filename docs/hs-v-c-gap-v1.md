# HS-V-C：HF 自己的一条运行被判「间隙」（HS500，F218）

**文件**：`theories/HSGap.v`（6 条）。**整改项**：HS-V-B 评审的 F218（HS480 保持 OPEN，欠一条 HF 可达的 `Gap` 运行见证）。

## 评审指出的缺口

HS478–HS480 这一轮交付的是观察层的定理：`HSSafe6.idle_gap_views` 说「目标类别不是 `SNTarget.TIdent` 的观察被判 `Gap`」，`HSSafe6.undet_not_safe_run` 说「缺少目标身份信息的观察不满足 `Safe`」。两者都没有给出

```coq
exists c d k s o, JRun c d jfresh (k, s) /\ (o 是这条运行的投影) /\ HCCv1.Gap o
```

这样一条存在性定理。本轮补上。

## 做法：换一个请求，不动任何别的东西

运行就是 HF 自己的空闲 408（`HFMultiEx.idle_crosses` 的形状，在 HS 这边按同样的步骤重建，因为 HS 不改 HF 的文件），只改一处：客户端问的是 `OPTIONS *`，星号形式的请求目标。

- HF 照常收发它：客户端能序列化（`ser_ok oq = true`）、服务器按同样的步骤读到字节并在**没有解析请求**的情况下答出连接自身的 408（`opts_idle_run`，终态与空闲 408 那条运行逐项相同：`s_log = [Idled m]`、`s_said = [[r408]]`、`s_write = WLast`、`c_got = [(0, r408)]`、`c_mode = MClosed`）。
- 但 `SNTarget.supported` 对星号形式为 `false`（RFC 9110 §4.2.3、RFC 9112 §3.2.4：星号形式与整机 OPTIONS 不在支持之列），于是 `SNTarget.tclass_of cxh (fview_of oq) = TUnsupported`（`oq_target_undet`），请求视图因此不完整——`RField5.qfull` 要求目标是确定的身份（F179）。

**结论**：`opts_gap_run`：这条运行的投影（写方视图取客户端自己发出的那个请求，`ir` 为空因为服务器一条也没读出来，`ig` 的那一条是服务器写出的 408、不带标号，`ic` 是客户端为请求 0 记下的那条读取）被 HCC v1 判 `Gap`——良构与一致都成立，只有完整性不成立。`opts_gap_not_safe`：由 `HCCv1.verdicts_disjoint`，这条运行既不是 `Safe` 也不是 `Viol`。

**没有为了得到间隙而削弱任何东西**：观察的形状与 HS478 给空闲 408 建的那一份完全一样（`HSSafe6.idle_hcc1_safe` 的形状），区间、响应、记录都取自运行本身，只有请求不同。

## 仍然欠的那一半（F219）

F219 要求「正常与异常运行最终应当采用相同的投影规则」：HS478、HS479 与本轮的 `ic` 区间都是手工填写的，没有走 `HSProjRead.ic_ev` 或等价的实际事件提取。这需要为**连接级响应**建一套与正常响应组相同的区间提取（正常组那套以 `HSAnswer.RespSpan` 为前提，而连接级的 408 根本没有被读出的请求，所以那套前提不适用）。本轮没有做，留在 HS-V-C 的后续轮次，也与 HS506–HS520「正常请求前缀之后的连接级 408」是同一件事。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

一条 HF 可达的运行：客户端问 `OPTIONS *`，服务器空闲超时答 408，客户端把它归档（`opts_idle_run`）。这条运行的投影被 HCC v1 判 `Gap`（`opts_gap_run`），因而既非安全也非违反（`opts_gap_not_safe`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

不是消除义务，而是补上一条缺的见证：HS480 要的「HF 可达的 `Gap` 执行」。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

是：**HS480 从 OPEN 变为 YES**（目标身份不可确定时的 `Gap`，现在有 HF 自己的可达运行）。同时它直接否定一条全称命题：`forall e, JRun(e) -> Safe(pi(e))` 在基础执行域上不成立——不过要注意这是因为 `Gap`，不是因为 `Viol`，所以它不影响 `forall e, ~Viol(pi(e))` 那一条（评审第四节要求两条分开记）。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

F219（三项特殊回归统一用执行证据，即为连接级响应建与正常组相同的区间提取）；F217 余下的一半（把 `HSFull.SimRead` 从 HF 客户端的步骤关系里导出）；把 HS490 的陈述改写成按序号取执行给出的起点与结束标志；以及 HS501–HS505 的执行域判定——其中 HS502 要核对 `oq` 这条运行与 HS274 那条运行各自属于哪个执行域（`ExecBase`／`ExecRfc`／SHOULD 域）。

<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDrift HSEnd HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1737 -->
