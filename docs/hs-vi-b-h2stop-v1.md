# HS-VI-B 第二组 HS646：重置、GOAWAY，以及「尾巴」到底是什么（F293、F297）

HS645 留下两件事：它的投影只保留消息帧，`RST_STREAM` 与 `GOAWAY` 根本不在观察里（F293）；它的尾巴被说成「尚未读到」，而评审指出这过强（F297）——`HFXH2Msg.kept_units` 数的是接收端**保留**下来的事件，而一端重置了某条流之后，仍会照读不误、只是不再保留。

本轮（`theories/HSH2Stop.v`，新建）按评审给的 a–e 五步回答这两项。不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、HS646a：生成、读取、保留、交付

同一条流上三张表排成一条链：

- `HSH2Stop.heard_units`：一端在某条流上**读到**的单元（保留与否不论）。
- `HSH2Stop.kept_heard`：它**保留**的是它**读到**的开头——在一条流上，一端一旦不再保留就不会再保留（它已经重置了这条流）。依据是 HF-X 的 `HFXH2Msg.fronted_front` 与 `HFXH2Msg.hears_fronted`。
- `HSH2Stop.heard_said`：它读到的是另一端在那条流上**说过**的开头（经 `HFXH2Msg.same_seen`）。
- `HSH2Stop.residue_cases`：于是 HS645 那条尾巴分成两段——**已读未保留**的，和**尚未读到**的。

这正是 F297 要的区分：尾巴非空本身不等于通信有缺失。

## 二、HS646b：控制事件进入观察（F293）

`HSH2Stop.obs_all` 与 `HSH2Stop.obs_wire` 在 `HSH2Proj.obs_chrono` 的基础上保留控制事件：客户端自己发的重置是 `Control Local i Reset`，它读到的重置是 `Control Remote i Reset`，任一方向的 `GOAWAY` 是 `Drain g`。

- `HSH2Stop.half_all`、`HSH2Stop.wire_sreq`、`HSH2Stop.wire_srsp`：控制事件不进任何一个半边，所以两个半边与 HS645 用的完全相同——HS645 的一般结论对这个投影原样成立（`HSH2Stop.wire_e1`、`HSH2Stop.wire_e2`）。
- `HSH2Stop.reset_said`：观察里出现「客户端重置了流 `i`」**当且仅当**执行里有客户端说出 `RST_STREAM` 的事件。
- `HSH2Stop.drain_said`：`Drain g` 出现当且仅当客户端说出或读到了那条 `GOAWAY`。

换句话说，审计记下的中止不是投影自己造的，它是执行事件的投影。

## 三、HS646c：一条「已读未保留」的残留（回归）

`HSH2Stop.gives_up_residue` 在 HF-X 的 `HFXH2Ex.gives_up` 上并排给出四件事：

1. 客户端在流 1 上读到的，**等于**服务器在那条流上说过的全部——所以尾巴不是「还没读到」；
2. 它保留的却不等于它读到的——差额正是重置之后那些不再保留的单元；
3. `HSH2Stop.obs_wire` 里有 `Control Local 1 Reset`；
4. `HSH2Proj.obs_chrono` 里**没有**它——这就是 F293 说的那个丢失。

## 四、HS646d：谁能留下这样的尾巴

- `HSH2Stop.drop_needs_reset`：一端读到一条消息而不保留，只可能发生在它**自己已经重置**了那条流、并且在它自己的账上那条流已经关闭的时候（直接由 `HFXH2Unit.UStep` 的 `US_late` 规则给出）。
- `HSH2Stop.rst_said`：那个「已重置」不是凭空来的状态——它必定对应执行里这一端自己说出的 `RST_STREAM`。
- `HSH2Stop.dropped_was_reset`：合起来就是：执行里任何一条「读到而不保留」的消息事件，都蕴含读的那一端此前在那条流上说过 `RST_STREAM`。

所以判定可以这样分：**自己没有重置过的流上，读到的都保留了**，那里剩下的尾巴只可能是还没到的东西；而合法中止留下的残留一定带着一条自己发出的重置。至于尾巴什么时候真的为空，HS645 的 `HSH2Both.e1_read_all`、`HSH2Both.e2_read_all` 给的仍然是条数相等这个计算条件——本轮**没有**试图证明「所有执行的尾巴都为空」，评审也明确说这个命题很可能过强。

## 五、HS646e：判据对合法残留的处理

`HSH2Stop.abort_is_recorded`：在 `gives_up` 上，客户端的记录把流 1 报成 `Aborted`（而不是「响应没到」），把流 3 报成 `Ended`，请求两条都是 `Ended`。所以 HCC-X 的判据本来就给合法中止留了位置，残留不会被当成缺失的响应。

> **F300 整改说明（原结论撤回）**：本节原写「安全判据只看两个半边，所以两者判定相同」，这个推理**不成立**，已撤回。`XOneH2.ccq`、`XOneH2.ccr` 读 `XOneH2.reset`，而 `reset` 只有带控制事件的投影看得见，两者直接进入 `h2obs`，所以消息半边相等并不蕴含判定相同。HS649 把差别算了出来：`HSH2Bound.gives_up_states`（被重置的那条流上，`obs_wire` 记 `Aborted`、`obs_chrono` 记 `Going`）、`HSH2Bound.gives_up_obs_differ`（两个观察本身不相等），以及确实成立的那一条 `HSH2Bound.no_reset_same_obs`（没有记录到相关重置时两者相等，判定一致）。按用户裁决，后续安全证明正式采用 `obs_wire`，`obs_chrono` 保留为消息投影与既有证明的辅助接口。

另外，`HSH2Stop.abort_is_recorded` 只说明**状态记录正确**，不能据此宣称合法残留通过了完整安全判据：`HSH2Bound.gives_up_open` 算出在那条执行上两种观察都不完整（服务器自己的记录里那条流仍在进行）。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| 两端解释一致（P₂，逐流事件前缀） | **YES（一般）** | `HSH2Both.both_front`、`HSH2Both.normal_front` |
| 残留的来源可区分 | **YES（一般）** | `HSH2Stop.residue_cases`、`HSH2Stop.dropped_was_reset` |
| `∀e∈D, Safe(π(e))` | **OPEN** | 一般安全判定仍缺覆盖检查与观察忠实性（HS647） |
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

H1 一侧本轮不动。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Stop.v`（新建）：`heard_units`、`kept_heard`、`heard_said`、`residue_cases`、`obs_all`、`obs_wire`、`half_all`、`wire_sreq`、`wire_srsp`、`wire_e1`、`wire_e2`、`reset_said`、`drain_said`、`gives_up_residue`、`drop_needs_reset`、`rst_said`、`dropped_was_reset`、`abort_is_recorded`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2504 -->
