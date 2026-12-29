# HS-VI-B 第二组 HS648：阶段验收——HTTP/2 的协议规则能独立保证到哪一层

本轮回答用户在 #917 评审第四节提出的那个问题：

> HTTP/2 的形式化协议规则究竟能够独立保证到哪一层事务一致性？从哪一层开始，必须引入端点内部的事务来源事实？

答案是三层，分界点可以精确说出来，形式化的部分在 `theories/HSH2Line.v`（新建）。不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、分界线

| 层 | 内容 | 状态与依据 |
|---|---|---|
| **第一层：连接事件自己决定** | 消息交付到它所属的流；两端对越过线路的内容解释一致；观察上的残留能分出「已读未保留」与「尚未读到」 | **协议规则独立保证**。`HSH2Line.what_the_protocol_gives` 把三条并排（分别来自 `HFXH2Msg.delivered_said`、`HSH2Both.both_front`、`HSH2Stop.residue_cases`），对任何线路执行、任何流成立 |
| **第二层：要审计忠实性条件** | 响应归属到请求实例（键一级）；服务器记录与观察一致 | **条件性成立**。`HSH2Cond.attribution_forced`、`HSH2Cond.srv_is_ideal`，条件写在 `HSH2Cond.Faithful` 里，其中两条由执行上的条数事实化归（`HSH2Cond.faithful_counts`），覆盖与重置两条目前是执行上的计算条件 |
| **第三层：必须引入端点内部的来源事实** | 响应到底是为哪条请求算出来的 | **协议规则给不出**。`HSH2Line.frames_do_not_fix_origin` |

第三层的论证是两条定理并排：

1. `HSH2Line.obs_from_events`、`HSH2Line.verdict_from_events`：审计观察是连接单元事件的函数，所以任何判定也是。
2. `HSH2Line.frames_do_not_fix_origin`：HF-X 自己的两条代理故事，连接上的帧**完全相同**（`HFXH2PairEx.same_frames`），而其中一条里代理交下去的响应是为**另一条**请求做的（`HFXH2PairEx.stream_right` 与 `HFXH2PairEx.stream_wrong`）。

既然判定只是事件的函数，而事件在两条故事里相同、来源却不同，那么**任何读连接事件的判定都决定不了响应的来源**。所以 P₃c 不是「还没人去证」，是这一层的执行语义根本不记录它要讲的那件事。

按 QA 线的核对，范围要说准：缺的是**单条连接的执行**（`HFXH2Wire.WRun`）；HF-X 的代理层已经带着这项事实（`HFXH2Front.h2_front` 的 `PGive`、`HFXH2Front.h2_origin`），所以 P₃c 应当陈述在 `HFXProxy.PRun` 上，而且在那里仍是**代理的义务**，不是协议定理；源站不是代理时，依据哪条请求生成仍然只有流号，由实现差分模型承担。

## 一之二、阶段结论（已按用户裁决冻结，HS650）

F299–F302 已在 HS649 做完（见 [`hs-vi-c-h2bound-v1.md`](hs-vi-c-h2bound-v1.md)）。下表是用户在第二组评审第四节给出的冻结结论，本组以此为准：

| 安全性质 | 当前结论 |
|---|---|
| P₁ 消息交付的流身份正确 | **YES** |
| P₂ 双端消息事件前缀一致 | **YES** |
| P₃a 响应来自对应流的对端生成事件 | **YES** |
| P₃b 归属键约束 | **条件 YES** |
| P₃c 代理事务来源可由连接事件恢复 | **NO**（`HSH2Bound.origin_not_from_conns`） |
| P₃c 纯源站生成来源正确 | **语义缺口** |
| P₄ 完整事务历史一致 | **OPEN** |
| H2Normal 全域 Safe | **OPEN** |
| H2Normal 全域排除 Viol | **OPEN** |

P₃c 的观察不可恢复性**没有**证伪 HTTP/2 的协议安全性，它确定的是单连接证明能够覆盖的范围。

P₃c 的分工按用户裁决：HS 负责协议本身能提供的保证及其上限，HF-X 负责提供代理事务来源的执行事实，SD-2.0 负责规定事务来源必须满足的安全性质，实现差分模型负责解释端点内部的实际处理与生成行为。HS 不自己重建代理语义。

## 二、P₁–P₄ 的最终状态

| 命题 | 状态 | 依据 |
|---|---|---|
| P₁ 消息交付到所属流 | **YES（一般）** | `HSH2Origin.h2_stream_origin`、`HSH2Src.resp_origin` |
| P₂ 两端解释一致（逐流事件前缀，允许两端独立配置） | **YES（一般）** | `HSH2Both.both_front`、`HSH2Both.normal_front` |
| P₃a 响应由对端在对应流上生成 | **YES（一般）** | `HSH2Src.resp_origin` |
| P₃b 响应归属到相应请求实例（键一级） | **YES（`Faithful` 之下，一般）** | `HSH2Cond.attribution_forced` |
| P₃c 生成来源确实是该事务 | **OPEN，且在连接层不可表述** | `HSH2Line.frames_do_not_fix_origin` |
| P₄ 局部对应组成一致的事务历史 | 未证，不预先假定由 P₁∧P₂∧P₃ 推出 | — |

## 三、与 SD-TR 修订后核心的对应

对照的是 SD-TR 在 PR #921（提交 `c2b26ca`）里的 `TRDown.Core2`，八个分量。其中 `Core2` 本身**待用户裁决**，所以下表是按那一版写的对应范围，不是结论。

| `Core2` 分量 | HTTP/2 这一侧的覆盖 |
|---|---|
| `c2_boundary`（边界） | 覆盖：帧与单元的边界由 `HSH2Both.both_front` 在同一执行内对齐 |
| `c2_sent`（交付归属） | 覆盖：P₁ |
| `c2_link`（事务链接） | **不覆盖**：即 P₃c，第三层 |
| `c2_living`（事务生命周期） | 部分：中间响应与最终响应的种类区分（`HSH2Src.InterimResp`、`HSH2Src.inst_kind`）、合法中止的记录（`HSH2Stop.abort_is_recorded`）。「每个事务至多一个最终响应实例」在 HTTP/2 上**未证** |
| `c2_sourced`（自产表示的来源） | 不适用于单条连接，属代理／网关层 |
| `c2_switch`（协议切换） | **未处理**：HTTP/2 的 101 与隧道切换本轮没做（HTTP/1.1 一侧亦然） |
| `c2_hop`（上游读取内容的真实来源） | 不适用于单条连接，属代理层 |
| `c2_ends`（消息结束有依据） | 部分：`HSH2Src.EndsStream` 与 `HSH2Src.inst_kind` 在完整实例上把「终结流」与「最终响应」对齐；不完整消息上两者分离（`HSH2Src.final_before_end`） |

## 四、这一组交出去的东西

- 给 SD-TR（SD2-16）：`HSH2Src.Answers`（请求实例 `(i,0)` 对响应实例 `(i,j)`）、`HSH2Src.EndsStream`／`HSH2Src.InterimResp`／`HSH2Src.FinalResp` 与 `HSH2Src.inst_kind`（完整实例上种类与终结流一致）。
- 给语义适用性审查（QA04）：第三层那条缺口，以及它的准确范围。
- 留在 HS 的 OPEN：`∀e∈D, Safe` 与 `∀e∈D, ¬Viol`（归属方向已闭合，其余分量要的是执行事实）、审计忠实性（HF 没有定义从执行到观察的映射，`obs_wire` 仍是 HS 自己的投影）、命题 A（跨执行交错不变性，`HSH2Weave.shared_state_matters` 说明它不是自由的）、101 与隧道切换。

**待裁决**：`HSH2Proj.obs_chrono` 与 `HSH2Stop.obs_wire` 并存（判定相同，只有 `XOneH2.reset` 在前者上恒为假），以及是否接受把 P₃c 固定陈述在 `HFXProxy.PRun` 上。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| P₁、P₂ 与残留分类 | **YES（一般）** | `HSH2Line.what_the_protocol_gives` |
| P₃b（键一级） | **YES（`Faithful` 之下）** | `HSH2Cond.attribution_forced` |
| `∀e∈D, Safe(π(e))` | **OPEN** | `Evidence`、`Finished` 的其余分量 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf` |
| `∃e∈D, Gap(π(e))` | **OPEN** | 还没有落在判据上的执行 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本组不动，第一组已冻结。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Line.v`（新建）：`obs_from_events`、`verdict_from_events`、`what_the_protocol_gives`、`frames_do_not_fix_origin`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Cond HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2517 -->
