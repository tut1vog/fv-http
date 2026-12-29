# HS-VI-C HS654：HTTP/2 协议事实的接口，以及阶段结论（F308）

按用户对 SD 路线的新裁决，SD 2.0 继续保持候选状态，第二层会有 SD-H1／SD-H2／SD-H3 三个协议实例。所以本轮把 HS 这条线能提供的 HTTP/2 事实整理成**与候选版本无关**的一个接口：`theories/HSH2Face.v`。下面任何语句都不提核心候选、相位机或 SD 的任何定义，只用 HTTP/2 自己的话说——流、单元、消息、实例、重置。将来核心改了，直接对着这些事实重新实例化即可，不必改这个文件。

不新增公理，不修改 HF、HF-X、HCC-X、SD-2.0 或其他研究线的任何文件。

## 一、接口：每条执行、每一端、每条流

`HSH2Face.h2_protocol_facts` 一次给出四组事实：

| 事实 | 内容 | 来源 |
|---|---|---|
| 交付 | 一端整条取到的消息，正是对端在该流、该序号上生成的那条 | `HFXH2Msg.delivered_said` |
| 三层 | 保留 ⊑ 读到 ⊑ 对端说过；读到而未保留的残留非空时，**本端自己重置过该流** | `HSH2Layer.layers_and_their_gaps` |
| 切分 | 一条流的消息拼回去就是这条流；种类为最终的至多一条，两条即同一条；结束该流的单元之后不再说话 | `HSH2Cut.cut_on_a_run` |
| 增长 | 更长的执行只会给流追加单元 | `HSH2Cut.said_units_more` |

`HSH2Face.h2_observation_facts` 再给出审计观察这一侧：请求半边就是客户端在该流上成帧的事件，响应半边是客户端在那里保留下来的；服务器保留的请求、服务器说过的响应与它们之间是前缀关系（`HSH2Both.e1_general`、`HSH2Both.e2_general`）。所以想要双端一致性的实例不必回到帧层。

另有两条本线的一般结论可直接引用：

- 提取保持执行前缀：`HSH2Cut.subs_front_run`（无旁条件）。
- 没有静默丢弃：`HSH2Layer.no_silent_drop`。

## 二、接口**不**提供的，以及为什么（F308）

| 缺口 | 现状 |
|---|---|
| 响应的来源 | `HSH2Bound.origin_not_from_conns`：没有任何连接事件上的谓词能判定 HF-X 的 `Right2`。要「这条消息是用哪条上游连接的第几次读做出来的」，就得取端点自己的记录（`HFXH2Front.h2_origin`）。**它与任一候选的来源概念之间还没有正式对应定理**，只能登记为「已有不可恢复性证据，对应关系 OPEN」。 |
| 端点心目中的响应实例 | 切分是「这条流上说过什么」的切分（HS653），端点内部怎么想没有证。 |
| 两条最终响应不被并成一条 | 只在 END_STREAM **之后**排除；之前要靠消息语法，`HFXH2Unit` 按设计略去（`HSH2Cut.nothing_follows_an_end`）。 |
| 响应归属到请求实例 | 只在审计忠实性条件下成立，且保留 `wfb` 前提（`HSH2Cond.attribution_forced`）。 |
| 合法「答完再重置」怎么映射 | F305 的裁决：优先读作请求传输方向的中止、响应事务完成；在映射定下来之前，不宣称任何核心误拒了合法执行。 |

## 三、HTTP/2 阶段结论（更新到 F303–F308）

| 安全性质 | 当前结论 |
|---|---|
| P₁ 消息交付的流身份正确 | **YES** |
| P₂ 双端消息事件前缀一致 | **YES** |
| P₃a 响应来自对应流的对端生成事件 | **YES** |
| P₃b 归属键约束 | **条件 YES**（`Faithful ∧ wfb`） |
| P₃c 代理事务来源可由连接事件恢复 | **NO** |
| P₃c 纯源站生成来源正确 | **语义缺口** |
| P₄ 完整事务历史一致 | **OPEN** |
| H2Normal 全域 Safe | **OPEN** |
| H2Normal 全域排除 Viol | **OPEN** |
| 消息生命周期（切分给出的形状） | **YES** |
| 切分与执行对应（不漏、结束后不隐藏） | **YES** |
| 提取保持执行前缀 | **YES** |
| 读到而不保留必有本端重置 | **YES** |
| 两条最终响应不被并成一条 | **部分**（END_STREAM 之后） |
| 端点内部的响应实例即此切分 | **OPEN** |

P₃c 的观察不可恢复性**没有**证伪 HTTP/2 的协议安全性，它确定的是单连接证明能覆盖的范围。

## 四、接下来

HS655–HS658 按原计划转入纯 HTTP/3：执行域与流身份对应，然后是同一执行内双端解释一致性（QPACK 共享状态）。本接口文件的写法可以照搬到 H3 一侧，供 SD-H3 实例化。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| 接口四组事实在全域成立 | **YES** | `HSH2Face.h2_protocol_facts` |
| 观察两半边的来源与前缀关系 | **YES** | `HSH2Face.h2_observation_facts` |
| `∀e∈D, Safe(π(e))` | **OPEN** | `Evidence`、`Finished` 的其余分量 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf` |
| `∃e∈D, Gap(π(e))` | **OPEN** | `gives_up` 上已有 `¬Complete`，`¬Conflict` 还没证 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧不动，第一组已冻结。

## 本轮的定理

`theories/HSH2Face.v`（新建）：`h2_protocol_facts`、`h2_observation_facts`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2575 -->
