# HS-VI-B HS630：一条真实执行的记录满足 `NormalObs`

HS626 证明了「满足 `HSXNormal.NormalObs` 的良构观察判 `XOneH1B.HSafe`」，HS-F261 把第三层「正常 HF 执行必然产生这样的观察」登记为 OPEN。本轮关闭这一层的第一个实例，按 HS-F266 的措辞归档为：**首条真实 HF 执行上的条件安全见证，读写记录相等已证明，完整性标志的统一提取仍待完成。**

Rocq 文件是新增的 `theories/HSXFirst.v`（22 条结果）。HS 一百三十个文件<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXFirst HSXHead HSXLife HSXNormal HSXObs HSXViews = 2268 -->共有 2268 条定理、引理与推论。本轮没有引入公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。没有修改 HF、HCC-X 或其他研究线的任何文件。

## 一、运行

`first_run` 是 `HSAfter.l_after` 的第一次交换，走到两端都把它办完为止：客户端发出一条 GET，服务器读出它、答 200 并写出，客户端收到字节并归档这条响应。末状态是 HF 自己走到的 `HSAfter.ak4` 与 `HSAfter.as4`。

```coq
Theorem first_run : STRun cl2 origin_idle l_first (ak4, as4).
```

## 二、观察：两端各自算，不是装配出来的

`first_xf` 的每一张表都由 `HSXObs` 与 `HSXViews` 的投影函数从末状态算出来：

| 表 | 来源 |
|---|---|
| 请求方向写出 | `cl_writes`，切的是客户端实际写出的 `c_out` |
| 请求方向读取 | `first_qrd`，取的是服务器自己日志里的 `took_prefix (s_log as4)` |
| 响应方向写出 | `srv_writes_full`，响应取自服务器自己的 `s_said` |
| 响应方向读取 | `cl_takes_full`，取自客户端的 `c_got` 与运行自己的标签表 |
| 四张生命周期表 | `cl_cq`／`cl_cr`／`srv_sq`／`srv_sr`，各自从两端状态算 |

手工给的只有 span 布局需要的那一段响应文本，`first_out` 证明它就是服务器写出的字节 `s_out as4`，`first_said` 给出记录里的响应。

**与 HS626 的 `one_obs` 相比，本轮的关键差别在这里**：`HSXNormal.NormalDir` 要求 `br b = bw b`，在 `one_obs` 里那是装配进去的，而这里两张表分别从两端算出来，它们相同是**证出来的**——

```coq
Lemma first_dirq_same cx g : first_qrd cx g = cl_writes cx g ak4.
Lemma first_dirr_same : cl_takes_full ak4 l_first = srv_writes_full as4 [HFDuplexEx.ok3].
```

响应方向那一条尤其值得记一笔：客户端那一行的视图按 `HSXObs.cmeth` 取自己发出的那条请求的方法，服务器那一行按自己日志里 `Took q` 的 `req_method q`，两者相同（`first_cmeth`），区间与键也相同，所以两行逐项相等。

## 三、裁决

| 结果 | 内容 |
|---|---|
| `first_xf_wf` | `XOneH1B.HWF` |
| `first_xf_normal` | `HSXNormal.NormalObs`，前提只剩 `HSOne.TargetDet`（请求的目标身份确定） |
| `first_xf_safe` | `XOneH1B.HSafe` |
| `first_xf_not_viol` | `~ XOneH1B.HViol` |
| `first_xf_not_gap` | `~ XOneH1B.HGap` |

## 三甲、HS-F265：请求区间也是服务器自己读出来的

`first_qrd` 的请求取自服务器日志，而区间取自客户端的 `HSProjReq.qspan`，所以单凭 `first_dirq_same` 还不能说两端算出的区间相同。缺的那一环是 `HSXObs.srv_reads_of_run`（它背后是 `HSJoint.conn_read_at`）：那张表是服务器读取的记录，每一行的区间就是服务器自己的读取器落在的位置。本轮把它实例化到这条运行上——

| 结果 | 内容 |
|---|---|
| `first_jrun` | 这条运行给出 `HFConn.JRun`（经 `SORead.strun_steady` 与 `HFMulti.steady_run`） |
| `first_srv_reads` | `HSXObs.SrvReadRows`：请求行是服务器读取的记录 |
| `first_read_span` | 这一行的区间就是服务器的 `HSJoint.ReadSpan` |

## 三乙、HS-F266：还有哪些信息来自投影之外

三类：span 布局要的响应文本列表（由 `first_out` 支撑）、完整性标志与「没有部分读取」的声明、以及 `HSOne.TargetDet` 这个前提。`first_buffers` 给出标志背后的执行事实——运行结束时两端都没有未读未写的字节，而且客户端收到的字节就是服务器写出的字节、服务器收到的就是客户端写出的——但标志本身仍是观察自己声明的字段。

## 四、这条结果的位置，以及还差什么

按 HS-F261 的三层归档，本轮动的是第三层，但只动了一个实例：

| 命题 | 状态 |
|---|---|
| 满足 `NormalObs` 的良构观察判 Safe | 已证（HS626） |
| 存在满足条件的观察 | 已证（HS626，手工观察） |
| **某一条真实 HF 执行产生这样的观察** | **已证（本轮，`first_xf_normal`）** |
| 正常 HF 执行**必然**产生这样的观察 | 仍 OPEN |

还差的是一般投影定理：对任意满足「每条写出的消息都被完整读到」的域内执行，证明两端的表相同。本轮证的是这条执行上的相等，用的是计算，不是一般引理。一般形式要走 `HSJoint.conn_read_at`（服务器的读取落在客户端的区间上）加上响应方向的对应物，而响应方向那一半目前还没有：客户端归档一条响应时，并没有一条 HF 定理说它归档的实例就是服务器写出的那一个实例。这正是 HS-VI-B 第一组最后一项「登记无法由 HF 执行自身提供的证据」里的第一条。

还要注意两处限定，它们没有因为本轮而消失：

- 完整性标志（两个方向的 `bwc`、`brc`，以及 `bp = None`）仍是观察自己声明的字段。本轮的运行确实满足它们所声明的情况（`first_buffers`），但不是执行强迫取这些值；统一提取留给 HS637。
- 本轮这条执行只有一次交换，而且是正常完成的那一类。双请求流水线、连接级响应、HEAD 那几条执行都不满足 `NormalObs`（`HSXHead.head_viol` 就是其中一条判 Viol 的）。

坐标按 SD-II 的 V-15 是原始通信字节。

## 执行域的三项固定报告

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol`（HEAD 定界过强，SD-II 已登记为定义缺口） |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | 本轮起有了一条**投影出来的**真实执行见证：`HSXFirst.first_xf_safe`（此前是 `HSXViews.after_xf_safe`，观察是手工装配的） |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据（`HSXLife.part_q_gap`、`part_r_gap`、`switch_take_gap`），还没有落在判据上的具体执行 |

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。

## 四个问题（HS621–HS630 这十项）

**1. 本轮新证明了 HTTP 协议本身的什么性质？**

对这条执行：客户端按自己发出的请求的方法解释响应，服务器按自己日志里那条请求的方法解释同一条响应，两者得到同一个视图，区间与归属也相同（`first_dirr_same`）。换句话说，在这条正常完成的交换上，HTTP/1.1 的规则让两端对「写出的是哪条消息、它属于哪次交换」形成一致记录。这一轮还证明了连接级 408 可以先于任何请求（`HSXBegun.begun_run`），以及 HEAD 待答时两端用不同规则得到同一条消息边界（`HSXHead.head_agree_but_bnd`）。

**2. 这些性质消除了 HCC-X 的哪一项实际安全义务？**

`NormalDir` 的 `br b = bw b` 这一项，在这条执行上由协议执行兑现，不再是观察的假设。其余义务（完整性标志、一般执行上的相等）仍在。

**3. 是否改变了某个执行域上的 YES/NO/OPEN？**

`∃e, HSafe` 这一项的证据级别提高了：从「可达执行＋手工装配观察」变成「真实执行＋投影出来的观察」。判定本身仍是 YES。

**4. 是否发现安全定义或协议形式化存在需要其他分支处理的问题？**

两项。其一交 HF-X：`HXRead.GenAfterBegun` 不能由域导出，而且它排除了合法执行（`HSXBegun.dom_run_not_genafter`），建议把「响应归档到哪条请求」与「这条请求是否已经开始」分开记录。其二交 SD-II 与 HF-X：客户端归档响应实例与服务器写出响应实例之间，缺一条对应定理，这是一般投影定理的真正障碍。

## 本轮的定理

`theories/HSXFirst.v`（新建）：`first_run`、`first_out`、`first_said`、`first_cmeth`、`first_dirq_same`、`first_dirr_same`、`first_hq_bw`、`first_hr_bw`、`first_tabs`、`first_keys`、`first_keys_r`、`first_dirq_normal`、`first_dirr_normal`、`first_xf_wf`、`first_xf_normal`、`first_xf_safe`、`first_xf_not_viol`、`first_xf_not_gap`；HS-F265／F266 整改新增 `first_jrun`、`first_srv_reads`、`first_read_span`、`first_buffers`。
