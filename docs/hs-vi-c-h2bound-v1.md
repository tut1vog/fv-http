# HS-VI-C HS649、HS650：观察的上限写成定理，以及阶段报告冻结（F299–F302）

本轮做完用户对第二组的四项整改，并按裁决冻结 HTTP/2 阶段结论。新建 `theories/HSH2Bound.v`（F299–F301 的形式化部分），F302 是 `theories/HSH2Cond.v` 的定性与措辞更正，报告冻结在 `docs/hs-vi-b-h2done-v1.md`。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、F299：不可由连接观察确定，写成定理

HS648 给的是正反两条见证，本轮把最后一步闭合：

`HSH2Bound.origin_not_from_conns`

$$\neg\exists D,\ \forall e\in E_{\mathrm{proxy}},\ D(\mathrm{conns}(e))\iff \mathrm{Right2}(e)$$

其中

- 执行域 `HSH2Bound.ProxyRun` 就是那个代理的**可达执行**（`HFXProxy.PRun`），两条故事都在域里（`HFXH2PairEx.either_run`，经 `HSH2Bound.story_runs`）；
- `D` 是连接事件上的**任意逻辑谓词**，不限于可计算函数；
- 用到的事实：`HFXH2PairEx.same_frames`（两条执行的连接事件相同）、`HFXH2PairEx.stream_right`、`HFXH2PairEx.stream_wrong`。

`HSH2Bound.origin_hidden_from_a_served_client` 再并上 `HFXH2PairEx.either_there`：两条执行里客户端都**整条收到**同一条响应，所以这不是「客户端信息不全」的特例。

措辞按裁决：这是**不可由连接观察确定**（信息不足），不是计算理论意义上的不可判定。分开登记的两件事：

| 命题 | 本轮结论 |
|---|---|
| 连接事件能否确定响应所属的 HTTP/2 流 | **YES**（P₁） |
| 连接事件能否确定代理实际选了哪个上游响应实例 | **NO**（本定理） |
| 纯源站内部是否确实依据对应请求生成响应 | **语义缺口**，现有反例来自代理执行，不能充当源站内部处理的反例 |

## 二、F300：撤回「两种观察判定相同」

原推理不成立：`XOneH2.ccq`、`XOneH2.ccr` 读 `XOneH2.reset`，而 `reset` 只有带控制事件的投影看得见，两者直接进入 `XOneH2.h2obs`。

- `HSH2Bound.chrono_no_reset`：消息投影**从不**报告重置。
- `HSH2Bound.gives_up_states`：在 `HFXH2Ex.gives_up` 上，被重置的那条流 `obs_wire` 记 `Aborted`、`obs_chrono` 记 `Going`，而服务器自己的记录是 `Going`。
- `HSH2Bound.gives_up_obs_differ`：两个观察本身不相等。
- `HSH2Bound.no_reset_same_obs`：确实成立的那一条，是**充分条件**——没有记录到相关重置时，两个观察**相等**，于是任何判定都一致。反方向（只有没有重置时才相等）没有证，本轮也没有证出「两种投影给出不同的最终安全判定」的执行：已经证明的是观察状态有差异（`gives_up_states`、`gives_up_obs_differ`），以及两者在那条执行上都不完整（`gives_up_open`、F303 的 `gives_up_not_complete`）。

按裁决，后续安全证明正式采用 `HSH2Stop.obs_wire`，`HSH2Proj.obs_chrono` 保留为消息投影与既有证明的辅助接口。

另外按补充要求收紧 `HSH2Stop.abort_is_recorded` 的说法：它只说明**状态记录正确**。`HSH2Bound.gives_up_open` 算出在那条执行上，两种观察都**不完整**（`completeb1 = false`，服务器记录里那条流仍在进行），所以不能宣称合法残留已经通过完整安全判据。

## 三、F301：重置一致性到底在要求什么

`HSH2Cond.Faithful` 的那一条比较的是服务器**自己发**的重置与客户端**自己发**的重置，要求的是**双方发送重置的事实一致**（F304 的准确措辞）：两端都发过算一致，两端都没发也算一致，只有一端发了另一端没发才不满足。它和「两端如何认定流已终止」的关系，本轮不宣称一般性的严格蕴含。本轮：

- 字段改名为 `HSH2Cond` 的 `f_both_reset`，注释写明它比较的是两端发送重置的事实，不是「双方一致认为流已终止」。
- `HSH2Bound.sent_rst`、`HSH2Bound.heard_rst` 把「本端发送」与「本端收到」分开；「本端确认流已终止」在单元层是接收端账本上的状态（`HFXH2Unit.sv ... = Closed`，见 `HSH2Stop.drop_needs_reset`），「实例因重置而中止」是 `XOneView` 的 `Aborted` 状态（见上面的 `gives_up_states`）——四者互不相同。
- `HSH2Bound.reset_is_client_sent`：审计那个标志读的就是「客户端自己发过重置」。
- `HSH2Bound.sent_vs_heard`：在 `gives_up` 上客户端发了、服务器只是收到。
- `HSH2Bound.gives_up_not_faithful`：所以这条条件**确实排除**了 HF-X 这条合法的单边重置执行。按裁决暂时保留原条件，但名字与注释已改准。

## 四、F302：HS647 的定性

HS647 改称**条件记录对应与归属约束定理**。`HSH2Cond.attribution_forced` 的陈述保留 `wfb` 前提，说明的是判据对归属键有识别能力；`Faithful ⇒ SafeHF` 与 `Faithful ⇒ ¬Viol` 都**未证**，`HSH2Cond.one_faithful`、`HSH2Cond.two_faithful` 只排除条件空真的风险。文件头注释与报告都已照此改写。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| P₁、P₂ 与残留分类 | **YES（一般）** | `HSH2Line.what_the_protocol_gives` |
| P₃b 归属键约束 | **条件 YES（`Faithful ∧ wfb`）** | `HSH2Cond.attribution_forced` |
| 代理来源可由连接事件恢复 | **NO** | `HSH2Bound.origin_not_from_conns` |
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

H1 一侧不动，第一组已冻结。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Bound.v`（新建）：`ProxyRun`、`story_runs`、`origin_not_from_conns`、`origin_hidden_from_a_served_client`、`chrono_no_reset`、`gives_up_states`、`gives_up_obs_differ`、`gives_up_open`、`no_reset_same_obs`、`sent_rst`、`heard_rst`、`reset_is_client_sent`、`sent_vs_heard`、`gives_up_not_faithful`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2528 -->
