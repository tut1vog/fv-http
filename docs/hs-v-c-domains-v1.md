# HS-V-C：执行域与第一批正式判定（HS501–HS505）

**文件**：`theories/HSDomains.v`（14 条，含 F220 与 F221 的整改）。**任务**：评审第二组——明确各执行域的关系、核对见证的域成员资格、在见证已经足以决定时直接给出判定。

## HS501：三层域与 SHOULD 域的关系

HS452 已经固定了三层（`theories/HSHccFix.v`）：

| 域 | 定义 | 含义 |
| --- | --- | --- |
| `ExecBase` | `HFConn.JRun c d jfresh (k, s)` | HF 的一条联合运行，支撑「标准本身」这一主张 |
| `ExecRfc` | `HFLimits.LimitsOk` ＋ 每个服务器步骤满足 `HFLimits.RefusalStep` | RFC 义务 |
| `ExecPolicy` | 再加 `HFLimits.CloseOn408` | **额外部署策略**（已裁决） |

`layers_order`、`should_in_policy` 复述包含关系：`ExecPolicy ⊆ ExecRfc ⊆ ExecBase`，HS-IV 的冻结域（`HSFixed.DomKeep`、`DomShould`）落在策略层以内。**凡是需要 `ExecPolicy` 的结论都不能说成标准自身的保证**，这一条不变。

## HS502：两条见证的域成员资格

- **`OPTIONS *` ＋ 连接级 408**（HS500 的那条运行）：`opts_rfc` 把它重建为一条带 `RefusalStep` 的路径（服务器只写入 `Idled` 记录，而 `RefusalEntry` 对 `Idled` 恒真；不写入记录的步骤由日志长度直接排除），于是它在 **`ExecRfc`** 内，因而也在 `ExecBase` 内（`opts_base`）。
- **HS274 的运行**：`cross_base` 给出它在 `ExecBase` 内。它的客户端不遵守 SHOULD（`cross_not_should`，即 `HSIdle.lax_adrift`），所以它落在 HS-IV 的冻结域之外；`ExecRfc` 只约束服务器步骤，不约束客户端，因此这一条不妨碍它可能在 `ExecRfc` 内——但要断言这一点需要把那条运行也重建成路径，本轮没有做。

## HS503–HS505：判定

| 命题 | 判定 | 依据 |
| --- | --- | --- |
| `forall e in ExecBase, Safe(pi(e))` | **NO** | `exec_base_safe_no`：`OPTIONS *` 那条运行的投影被判 `Gap`，由三裁决互斥故非 `Safe` |
| `forall e in ExecRfc, Safe(pi(e))` | **NO** | `exec_rfc_safe_no`：同一条运行在 `ExecRfc` 内，满足 RFC 义务并不恢复判定 |
| `forall e in ExecBase, ~ Viol(pi(e))` | OPEN（已有否定候选） | `exec_base_noviol_no`：HS274 的运行被判 `Viol`（`HSSafe6.hs274_hcc1_viol`）。该投影的 `ic` 区间仍是手工填写的（F219），所以域级登记按用户裁决仍记 OPEN，定理本身成立 |
| `forall e in ExecRfc, ~ Viol(pi(e))` | OPEN | 需要把 HS274 的运行重建成带 `RefusalStep` 的路径 |
| 双方遵守 SHOULD 时是否 `Safe`／`~ Viol` | OPEN | HS274 的客户端正是不遵守 SHOULD 的那一类（`cross_not_should`） |
| 额外部署策略下是否 `Safe`／`~ Viol` | OPEN | — |

**两种否定的性质不同，必须分开读。** 前两行是被 `Gap` 打掉的：候选无法从星号形式的目标做出身份，于是视图不完整——这是候选覆盖范围的事实，不是协议缺陷。第三行是被 `Viol` 打掉的：客户端把从 408 正文里读出的 200 归档为自己请求的响应，两个组件对同一段字节的通信历史给出互相矛盾的说法——这正是走私一类的现象。

按用户要求，从本轮起每个执行域固定报告三项：

| 域 | `forall e, Safe(pi(e))` | `forall e, ~ Viol(pi(e))` | `exists e, Gap(pi(e))` |
| --- | --- | --- | --- |
| `ExecBase` | **NO**（`exec_base_safe_no`、`exec_base_no_safe_universal`） | OPEN，有否定候选（`exec_base_noviol_no`，待 F219） | **YES**（`HSGap.opts_gap_run`） |
| `ExecRfc` | **NO**（`exec_rfc_safe_no`） | OPEN | **YES**（同一条运行，`opts_rfc`） |
| SHOULD 域 | OPEN | OPEN | OPEN |
| 策略域 | OPEN | OPEN | OPEN |

## F220：全称否定，而不只是见证

`exec_base_no_safe_universal`：那条运行上，**任何**写方视图取自客户端自己请求的观察都不可能 `Safe`——`OPTIONS *` 的目标没有身份，于是 `RField5.qfull` 不成立，与响应区间怎么提取无关（用 `HSSafe6.undet_not_safe_run`）。第二个合取项保留存在性那一半（确实有这样一份观察，且它被判 `Gap`），所以这条陈述不是空真。正因为它独立于区间提取，这一项不必等 F219。

## F221：目标不受支持，而不是目标信息缺失

`SNTarget.tclass_of` 区分两种「做不出身份」：`TUnsupported` 是**候选自己把该请求目标形式排除在外**，`TNoAuth` 是**运行证据没有给出权威信息**。本轮的见证属于第一种，精确分类是 `oq_target_unsupported`（等于 `TUnsupported`）与 `oq_not_noauth`（不是 `TNoAuth`）；正常见证的请求则是 `gq_target_ident`（等于 `TIdent`）。三条合起来说明两个见证只在这一个字段上不同。这个区别对 SD-II 后续跨版本定义很重要：第一种是候选表达范围的问题，第二种才是投影证据不足的问题。

**「需要哪些附加条件」这一问有了第一个具体答案**：第三行那条运行的客户端是宽松的（`cl_lax` 的级别是 `Must`，不遵守 SHOULD，`HSIdle.lax_adrift`），而 HS-IV 的冻结域正是靠 SHOULD 与不漂移条件排除这一类。所以「客户端遵守 SHOULD」是排除该违反的候选附加条件之一，HS520 要把它写成定理还是反例，取决于 SHOULD 域上的判定（仍 OPEN）。

## 四问

**1. 本轮从 HF 协议执行本身新增证明了什么？**

两条见证的域成员资格：`OPTIONS *` 那条运行在 `ExecRfc` 内（`opts_rfc`，把运行重建成带 `RefusalStep` 的路径），HS274 的运行在 `ExecBase` 内且其客户端不遵守 SHOULD（`cross_base`、`cross_not_should`）。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

不消除义务，而是给出判定。`opts_gap_at` 把 HS500 的间隙结论固定到具名状态上，使它能与域成员资格拼接。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

是，两项由 OPEN／「有否定候选」变为 **NO**：`ExecBase → Safe`（并加强为全称否定，F220）与 `ExecRfc → Safe`。`ExecBase → ¬Viol` 有定理在手（`exec_base_noviol_no`），但该投影的 `ic` 区间仍手工填写，按用户裁决域级登记仍记 OPEN，待 F219。`ExecRfc → ¬Viol`、SHOULD 域与策略域仍 OPEN。另外两域的 `exists e, Gap` 均为 **YES**。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

`ExecRfc → ¬Viol`（需要把 HS274 的运行重建成路径）、SHOULD 域与策略域上的两条判定、F219（连接级响应的区间提取统一到执行证据）、F217 余下的一半（`HSFull.SimRead` 的导出），以及把 HS490 的陈述改写成按序号取执行给出的起点与结束标志。


<!-- hs-count: HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomain HSDomains HSDrift HSEnd HSExec HSFiled HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSOne HSOneRun HSParse HSPartial HSPipe HSPlace HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1751 -->
