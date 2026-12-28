# HS-VI-B 第二组 HS645：同一执行内双端解释一致，以及 E1、E2 的一般化（F291、F292）

补充那一轮说明了一条流的帧并不与别的流无关：HPACK 的动态表属于整条连接，同一个字段块在不同历史之后可以是不同的意思（`HSH2Weave.shared_state_matters`）。这排除的是**命题 A**（跨执行的交错不变性），不是协议本该给出的那条性质。本轮（`theories/HSH2Both.v`，新建）证的是**命题 B**：在同一条执行里，只要两端按规定维护共享状态，它们对越过线路的东西做出的解释相同——哪怕别的流确实会影响解释。

按评审第四节，这才是 HS 证明协议自身安全保证的主目标；本轮**没有**为命题 A 引入任何隔离条件。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、命题 B（一般结论）

`HSH2Both.both_front`：在**任何**线路执行、**任何**流上，一端整条读到的东西，逐事件就是另一端在那条流上说过的开头：

$$\mathit{events}(\mathrm{said}_{\overline{who}}(i,t)) = \mathit{events}(\mathrm{kept}_{who}(i,t)) \mathbin{+\!\!+} \mathit{rest}$$

它直接用 HF-X-V 经由 `HFXH2Msg.kept_said` 得到的结论，而 HF-X-V（`HFXH2Same.same_frames`）说的正是：同样的八位组、同样的表，两个解码器给出同样的意思，**不问各自选了多大的尺寸或上限**。所以这条结论不要求流隔离，也不要求两端的表设置相同——只要求两端按规则维护那张表，而这正是 `HFXH2Wire` 的执行所满足的（帧按说出的样子被读到）。

## 二、E1、E2 现在是一般定理

HS641 的补充里，E1 与 E2 只在两条执行上由计算给出。本轮把它们做成了对**任何**执行成立：

- `HSH2Both.chrono_sreq`、`HSH2Both.chrono_srsp`：保序投影 `HSH2Proj.obs_chrono` 逐流给出的，正是客户端自己说出的事件与留下的事件（证明走 `HFXH2Wire.carried_units`、`HFXH2Msg.uinsts_carried`、`HFXH2Msg.events_project`，中间一步是通用的 `HSH2Both.combine_filter`）。
- `HSH2Both.e1_general`：观察在一条流上显示的请求 ＝ 服务器在那条流上读到的 ＋ 尚未读到的尾巴。
- `HSH2Both.e2_general`：服务器在一条流上封出的响应 ＝ 客户端读到的 ＋ 尚未读到的尾巴。
- `HSH2Both.e1_read_all`、`HSH2Both.e2_read_all`：尾巴为空时就是 E1、E2 本身。
- `HSH2Both.one_e1_general`、`HSH2Both.two_e1_general`、`HSH2Both.two_e2_general`：两条见证现在是一般定理的实例，而不再是对观察的单独计算。

## 三、跨执行比较的方式（F292）

全程只用 `events_of` 比较消息语义，没有在任何地方要求两条执行的 `uinst` 相等；实例坐标（`u_from`、`u_to`）只在同一条执行内部使用。

## 四、本轮没有证明的

- 这里的一致性讲的是**越过线路的东西**：`HFXH2Wire` 只有「帧按说出的样子被读到」的执行，两端的表纪律正是 HF-X 放在那里的。某一端破坏这个纪律的执行不在本结论范围内，本结论也**没有**说它安全。
- `e1_general`、`e2_general` 留了一个未读的尾巴；两条推论靠执行上的长度检查把它合上，不是靠协议论证。
- 命题 A 一概未证，`HSH2Weave.shared_state_matters` 说明它不是自由的。
- 审计忠实性缺口仍在：HF 没有定义从执行到观察的映射，`obs_chrono` 仍是 HS 自己的投影。
- 控制事件仍被 `obs_chrono` 过滤（F293，交 HS646）。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal`（F286） |
| 两端解释一致（P₂） | **YES（一般）** | `HSH2Both.both_front`，并由 `HSH2Both.e1_general`、`HSH2Both.e2_general` 接到观察上 |
| `∀e∈D, Safe(π(e))` | **OPEN** | E1、E2 已一般化，但完整的安全判定还要覆盖检查与控制事件（HS647） |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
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

`theories/HSH2Both.v`（新建）：`events_app`、`both_front`、`half_app`、`obs_from_app`、`says_app`、`hears_app`、`half_local_from`、`half_remote_from`、`combine_filter`、`chrono_sreq`、`chrono_srsp`、`e1_general`、`e2_general`、`e1_read_all`、`e2_read_all`、`one_e1_general`、`two_e1_general`、`two_e2_general`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2481 -->
