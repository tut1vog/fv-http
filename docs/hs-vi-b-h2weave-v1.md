# HS-VI-B 第二组 补充：交错下的逐流投影与请求实例（F291、F292）

> **编号说明**：这一轮是在用户对 HS639–HS642 的评审到达之前做的，当时的任务表把「合法帧交错下的请求实例一致性」列为 HS643。评审调整后的表把 HS643 指给了 F286–F288（接通冻结域、保序投影、独立覆盖检查），那三项已在 #910、#911、#912 中整改完成。本轮因此作为**第二组的补充**保留，不占用编号；它与调整后的 HS643 的关系是：F287 关心的是投影有没有保留执行的顺序，本轮关心的是**交错本身改不改变每条流的消息**，两者相互独立，本轮的结论不依赖 `obs_of` 还是 `obs_chrono`。

一条流的消息由它自己的帧组成，而 HTTP/2 允许别的流的帧插在它们中间。按评审的 F291，本轮的结论分**三层**，第三层没有证，也不能宣称：

| 命题 | 判定 | 依据 |
|---|---|---|
| 已解释单元的保序交错保持逐流投影 | **YES** | `HSH2Weave.weave_stream`、`HSH2Weave.weave_events`（一般结论，不依赖执行） |
| `woven` 与 `alone` 两条具体执行的流 1 请求消息相同 | **YES** | `HSH2Weave.woven_alone`（计算） |
| 任意合法原始帧交错都保持目标流的消息解释 | **尚未证明，不能无条件推广** | HPACK 的动态表属于整条连接：`HSH2Weave.shared_state_matters`（取自 `HFXH2Ex.table_shared`）给出反面见证 |

所以本轮此前写的「交错碰不到消息」这一概括**超出了证明范围**，现予收紧：碰不到的是**已解释单元**的逐流投影，不是原始帧的解释。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、一般结论（第一层）

`HSH2Weave.Weave` 是三元交错关系：`Weave a b c` 说 `c` 是把 `a` 与 `b` 保序地交错起来的结果（任意位置）。这里的元素是 `uinst`——**已经解释过的单元**，各自带着流号与消息内容。

- `HSH2Weave.weave_stream`：若 `b` 的每个单元都不在流 `i` 上，则 `stream_units i c = stream_units i a`——**不论别的流的单元被插在哪里，这条流的单元就是它单独时的那些**。
- `HSH2Weave.weave_events`：于是事件列也相同。

这条结论是关于单元列的，而单元列是一条执行的帧**已经变成**消息之后的东西（`HFXH2Msg`）。它不依赖具体执行，也不依赖交错的位置；它**没有**说原始帧交错之后解释出来的单元仍然相同。

## 二、具体执行

`HSH2Weave.woven` 在 HF-X 的 `HFXH2Ex.crossing` 之上加了两端的答复：流 1 的头部段分两帧、正文再分两帧，流 3 的帧插在它们中间；服务器**先答流 3、后答流 1**。

- `HSH2Weave.woven_goes`：驱动接受这串动作。
- `HSH2Weave.woven_exchange`：它是一条 `HFXH2Wire.WRun`，两条流的请求与响应都完整，于是由 HS640 的 `HSH2Pair.wire_exchange`，每条流各有自己的一对实例。
- `HSH2Weave.woven_asks`：服务器读出的两条请求，是客户端分别想发的那两条，各自跨越交错被拼了起来，内容不同（`one-` ＋ `two` 对 `three`）。
- `HSH2Weave.woven_alone`：把流 3 的帧全部拿掉（`HSH2Weave.alone`，流 1 的帧顺序不变），服务器在流 1 上读到的请求消息**完全相同**。这是第一节那条一般结论在这条执行上的样子。

## 三、第三层为什么不能推广（F291）

HPACK 的动态表属于整条连接，所以同一个字段块在不同历史之后可以是不同的意思。`HSH2Weave.shared_state_matters` 把 HF-X 自己的见证（`HFXH2Ex.table_shared`）取了出来：

- 两条执行里流 3 的那个请求帧**逐字节相同**；
- 它们前面的连接级压缩表状态不同；
- 解释出来的 `:authority` 一个是 `a`、一个是 `b`；
- 没有前置动态表状态时，这个字段块**根本解不开**（`HFHpack.decode lim HFHpack.initial (get_ ++ first_) = None`）。

所以一条关于原始帧交错的定理需要两端的表纪律（HF-X-V），而不是隔离假设。按评审第四节，HS 的主目标是**命题 B**（同一执行内双端解释一致），不是命题 A（跨执行的交错不变性）。

## 四、跨执行比较的方式（F292）

`uinst` 自身带着 `u_from`、`u_to`，记录原始帧在连接帧序列中的位置。插入别的流的帧之后，即使目标流的消息语义完全不变，这些坐标也会变。所以 `HSH2Weave.woven_alone` 用 `events_of` 比较**消息语义**，不要求两条独立执行的 `uinst` 相等；后续一般化时，实例坐标与来源只在**同一执行内部**使用，跨执行只比较消息语义，必要时另给保序的位置映射。

## 五、这一轮说明的事

HTTP/1.1 的一条连接上，两条请求的字节只能首尾相接，所以「谁的字节到哪里为止」要靠长度或分块编码说清楚——走私正是在这里出现的。HTTP/2 允许帧交错，而帧自带流号与长度，所以交错不产生新的歧义：`weave_stream` 说别的流的帧插在任何位置都不改变这条流的消息，`woven_alone` 在一条真实执行上把它算了出来。

| 命题 | 本轮状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 交错执行上成立（`woven_exchange`）；一般结论 `weave_stream` 只到已解释单元这一层 |
| P₂ 两端对该消息的解释一致 | 请求方向上成立（`woven_asks`），仍是逐执行的计算 |
| P₃ 响应确实为对应请求生成 | 仍然未证 |
| P₄ 局部对应组成一致的事务历史 | 仍然未证，也不预先假定可由 P₁∧P₂∧P₃ 推出 |

## 六、本轮没有做的

- `weave_stream` 讲的是**已解释**单元列，不是整条执行：从 `WRun` 得到「这条流的单元是交错的一支」还需要一步（`kept_units` 带保留标志），未证；原始帧层面的交错不变性按 F291 需要 HF-X-V 的表纪律（HS645）。
- **F293**：`HSH2Proj.obs_chrono` 目前只提取 `Msg` 类型的发送与保留读取事件，控制事件（`RST_STREAM`、`GOAWAY`）被过滤掉。两条正常完成的见证不受影响，但进入 HS646 之前必须明确这些事件的保留方式，否则会出现「执行里发生了终止行为、安全观察却看不到」的情况。
- 交错执行还没有接进安全观察：`HSH2Proj.two_audit`（保序观察）与 `HSH2Proj.one_audit` 的审计运行证明目前覆盖单帧头部段的执行，分帧头部段与多帧正文需要新的书册引理。
- 响应方向的逐字段相等、`RST_STREAM`／`GOAWAY`（HS646）仍未做。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈D, Safe(π(e))` | **OPEN** | π 只在 HS641、HS642 两条执行上算过，本轮的交错执行尚未接入 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal`（F286） |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf`、`HSH2Proj.two_safehf_chrono` |
| `∃e∈D, Gap(π(e))` | **OPEN** | 还没有落在判据上的执行 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本轮不动（第一组已冻结）。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Weave.v`（新建）：`weave_stream`、`weave_events`、`woven_goes`、`woven_exchange`、`woven_asks`、`alone_goes`、`woven_alone`、`shared_state_matters`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2433 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2449 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2450 -->
