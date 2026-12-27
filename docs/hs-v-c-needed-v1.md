# HS-V-C：缺的前提是不是排除违反所必需（HS543）

**文件**：`theories/HSNeeded.v`（6 条）。**任务**：回答评审在 HS536–HS545 里要求写明的那一问——某项证明义务缺前提时，究竟只是一条充分条件不成立，还是 HCC v1 会把这条连接判成违反。

## 答案：例外的整包条件是必需的

对**末尾是连接级响应、且客户端把它归档了**的连接：

1. `tail_breaks_plain`：候选的**普通路线在这种形状上必然失败**。客户端在某个请求序号下有记录，而服务器的表在那个序号下没有任何实例，`RHccI.LRespI` 因此不成立（`lrespi_fails_q` 是 `HSProjNone.lrespi_fails` 的 qview 版本，论证与值类型无关；`inst_at_above` 说明标签都小于那个序号时该序号下没有实例）。
2. `cons_needs_resolves`：于是一致性只能来自 408 例外——`RHop5.HCCIxR` 的左支被堵死，只剩右支。
3. `tail_viol_without_resolves`：如果例外的**整个包**（`RResolve.Resolves0`、候选对裁掉那条记录之后历史的判断、`RResolve.StatOK`、`RResolve.FinalOK`）对**每一个**候选解都不成立，那么在 `HCCv1.WF` 成立的前提下，裁决是 `HCCv1.Viol`，**不是** `Gap`。

所以 `Resolves0`、裁掉后的历史判断、`StatOK`、`FinalOK` 这**整包**条件是排除违反所必需的，缺一项裁决就是违反。

**这里必须把话说准**：必需的是这个包，**不是**我们推出它的那些前提。`HFMulti.Framings` 与 `HFMulti.Steady` 只是 `HSResolve.resolves_of_run` 用来推出 `Resolves0` 的**充分**前提；本文件没有证明它们本身必需，而且 `HSClose.idle_head_witness` 正是一条 `Framings` 不成立而归属仍然成立的运行。**它们是否必需仍为 OPEN。**

## 那项状态码范围条件的后果

`low_status_tail_viol` 把这件事落到本项目已有见证的那处失败上：前缀里某条响应在状态表里记的状态码低于 200。只要有一条连接级响应，`HSPrefix.resolves_unique` 说解唯一，所以**一条这样的状态码就一次性否掉所有解**，裁决是 `Viol`。

而 `HSResolve.final_status_needs_range` 已经说明这种状态码在语法上是合法的（`Response.status_code` 是 3DIGIT）。**这就是一处候选可能误判的位置**：标准允许的东西，HCC v1 在这种形状上会判成通信历史违反。

**还没证的是运行侧的那一半**：HF 的执行能不能真的走到这样一份观察——需要一个会写出低于 200 的状态码的服务器。本项目的参考服务器不写这种状态码，所以这还不是一条已证的误判，只是一处已登记的可能误判。按项目的口径，这类发现只写在模型里，不构造真实软件的复现。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

本轮是关于候选裁决结构的，不是关于某条执行的：这种形状上普通路线必然失败（`tail_breaks_plain`），因而例外是唯一出路（`cons_needs_resolves`），例外整包失败即为违反（`tail_viol_without_resolves`、`low_status_tail_viol`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

没有消除义务，而是**定性了义务**：把例外的整包条件（`Resolves0`、裁掉后的历史判断、`StatOK`、`FinalOK`）从「我们这条路线要用的充分条件」改成「排除违反所必需的条件」。注意这不及于我们推出它们的前提：`Framings` 与 `Steady` 是否必需仍为 OPEN，`HSClose.idle_head_witness` 是一条 `Framings` 不成立而归属仍成立的运行。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变已登记的判定。新增一处可能误判的登记：状态码低于 200 的前缀响应加上末尾连接级响应，HCC v1 判 `Viol`，而该状态码在语法上合法。运行侧未证，所以不是已证的误判。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. **响应归属**：`HSResolve.resolves_of_run` 要的 `HFMulti.Framings`，`HSBoth.DomBoth` 不给（`HSResolve.dom_both_framings_no`）。它是否为排除违反所必需，仍为 OPEN——所以也可能该换一条不要它的路线，而不是补上它。
2. **运行在记下 `Idled` 的那一步处分解**：要把 `RHccI.HCCI qok (strip o c)` 接到运行上，需要证明这种形状的运行必经过一个「归档恰为前缀、服务器恰答完所读请求」的状态。这是下一步。
3. **`RResp5.Agree` 的运行侧**：视图忠实性，F214–F217。
4. F231 的区间布局；`HFMulti.Steady` 在 `DomBoth` 上的地位。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1878 -->
