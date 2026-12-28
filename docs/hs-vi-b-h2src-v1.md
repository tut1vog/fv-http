# HS-VI-B 第二组 HS644：请求与多个响应实例的关系，以及归属的依据（F289、F290）

HS640 把一条流上的实例配了对。本轮（`theories/HSH2Src.v`，新建）按评审处理 F289 与 F290，并先把配对对**响应来源**说了什么、没说什么弄清楚。

表述上对齐用户刚采用的 SD-TR 口径（[`sd-tr-v-d.md`](sd-tr-v-d.md)）：`Sync` 由 `Boundary`、`Attribution`、`ProtocolState`、`TransactionLink`、`EndGrounded` 合取而成。本轮所做的属于 `Attribution`（按流号的归属）与 `ProtocolState` 的「响应种类不变」一项；`TransactionLink`（回答所用的响应必须是为同一事务的那条请求写出的）在 HTTP/2 上仍然是开的，正对应 P₃。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、交付指认生成者（一般结论）

- `HSH2Src.resp_origin`：在**任何**线路执行里，客户端在流 `i` 上整条收到的第 `k` 条响应消息，就是服务器在流 `i` 上生成的第 `k` 条。
- `HSH2Src.req_origin`：请求方向同理。

这两条是 HF-X 的 `HFXH2Msg.delivered_said` 在两个方向上的样子，不依赖任何例子，也不需要额外假设。

## 二、反过来不成立

`HSH2Src.lost_undelivered`：在 HF-X 的 `HFXH2Ex.lost` 里，服务器把响应整条生成、整条写出，最后一帧的十二个字节到了十个，这一帧永远读不到（`HFXH2Ex.cut_short`）；于是**客户端在流 1 上没有任何整条消息**。生成不是交付。

## 三、F289：一条请求，多个响应实例

`HSH2Pair.Exchange` 要求请求与响应同流号、同位置，这适合「一问一答」。有中间响应时位置就分开了：请求是实例 `(1,0)`，103 是响应实例 `(1,0)`，200 是响应实例 `(1,1)`。

- `HSH2Src.again`：一条带 103 中间响应的执行（`HSH2Src.again_goes` 由计算确认）。
- `HSH2Src.again_answers`：请求实例 `(1,0)` 与两个响应实例都在；`HSH2Src.FinalKind` 算出 103 那条不终结、200 那条终结，而 103 之所以算一条完整消息，靠的是它是中间响应（`interim_unit`），不是靠结束流。
- `HSH2Src.again_no_exchange`：`Exchange` 在位置 1 上**配不出来**——那里根本没有请求实例。这就是评审说的「请求位置和响应位置不应长期共用一个序号」。
- `HSH2Src.Answers` 按建议把关系一般化为请求实例 `(i,0)` 对响应实例 `(i,j)`，终局性由 `FinalKind` 单独处理；`HSH2Src.exchange_answers` 说 `Exchange` 正是 `j = 0` 的那一例，所以 HS640 的定理原样保留。

用 SD-TR 的话说：这一轮把 `ProtocolState` 的「种类不变」一项在 HTTP/2 的实例层写了出来（中间响应不终结事务），但「最终响应之后不再有别的响应归给它」这一项还没有证。

## 四、F290：恒等归属函数的依据

`h2obs aid` 把客户端读到的每条响应按**它来的那条流**归档。这个键不是投影自己造的：

- `HSH2Src.aid_reads_the_record`（由 `XOneH2.rw_id`）：`rw` 的每一条写出都以那条流既作键、又作实例身份的载体——也就是说，`aid` 只是把审计观察里本来就带着的流号照搬过去。HF 的客户端审计里每个响应帧都带流号（`HFH2AuditSession.observation` 的 `Frame Remote i e`），所以按流号归档读的是 HF 自己的记录，不是额外加的解释。
- `HSH2Src.aid_not_free`：在 HS642 的执行上，任何把某条写出的键移离它那条流的归属函数都被判为违反（经 `XOneH2.viol_of`）。所以 `aid` 不是随便选的一种解释，而是这条执行上唯一不被判违反的那种。
- 它**不能**做的事：把响应变成「对那条请求的答复」。那是 SD-TR 意义上的 `TransactionLink`，要求回答所用的响应正是为那条请求写出的那个；`HSH2Src.early_not_after` 说明流号给不出它。这正是 P₁ 与 P₃ 的分界。

HF 的客户端**没有**提供的是事务级的归档事件：观察里有流号，没有「这条响应属于哪个事务」的独立记录。在纯 HTTP/2 上按流号恢复归属是协议语义本身规定的解释（流是请求与响应的载体），但它只到流级交付这一层。

## 五、「答复性」的必要条件，以及它为什么还不够

`HSH2Src.AfterRequest` 给出一个必要条件：请求在这条执行里被服务器整条读到，响应被服务器生成，并且存在执行中的一个时点，在那里服务器手上正好是这条请求的单元、而且**在这条流上还没有说过话**。

- `HSH2Src.one_after`：HS641 的那条执行满足它。
- `HSH2Src.early_no_request`：在 HF-X 的 `HFXH2Ex.early` 里，服务器在流 1 上**从来没有**整条请求（客户端的头部段没有 END_STREAM），而客户端已经整条收到了响应（`HFXH2Ex.answered_early`）。于是 `HSH2Src.early_not_after` 说那里不可能有 `AfterRequest`。

所以「响应生成在请求所在的那条流上」**推不出**「响应是对那条请求的答复」。这正是 P₃ 的边界：响应是不是由那条请求算出来的，是关于服务器自身处理的事实，HF-X 不建模它——它属于服务器模型（SD-TR 的事务精化），不属于协议的分帧。本轮把协议这一层能说的说清楚，把其余的如实登记。

## 六、四个命题

| 命题 | 本轮状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 成立（HS641–HS643），本轮给出交付与生成的一般对应 |
| P₂ 两端对该消息的解释一致 | 请求方向逐执行成立；一般版本未证 |
| P₃ 响应确实为对应请求生成 | **部分**：协议层面只能到「交付指认生成者」与 `AfterRequest` 这个必要条件；按 SD-TR 的口径这是 `TransactionLink`，充分性需要服务器模型，登记给 SD-TR |
| P₄ 局部对应组成一致的事务历史 | 仍然未证，也不预先假定可由 P₁∧P₂∧P₃ 推出 |

## 七、本轮没有做的

- `AfterRequest` 只是必要条件，没有给出充分条件，也没有定义「由该请求算出」（SD-TR 的 `TransactionLink`）。
- `ProtocolState` 的第二项（最终响应之后不再有别的响应归给该事务）在 HTTP/2 上还没有证；`HSH2Src.FinalKind` 只是把终局性算了出来。
- `HSH2Src.aid_not_free` 是这条执行上的结论，不是对一切执行的「归属唯一」定理。
- `one_after` 的时点是算出来的（执行的前缀），没有一般性的「前缀单调性」引理把它推广到任意执行。
- 响应方向的逐字段相等、`RST_STREAM`／`GOAWAY`（HS646）仍未做。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈D, Safe(π(e))` | **OPEN** | π 只在 HS641、HS642 两条执行上算过 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf` |
| `∃e∈D, Gap(π(e))` | **OPEN** | 还没有落在判据上的执行；`HFXH2Ex.early`、`HFXH2Ex.lost` 是候选，尚未接入 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本轮不动（第一组已冻结）。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Src.v`（新建）：`resp_origin`、`req_origin`、`lost_undelivered`、`one_after`、`early_no_request`、`early_not_after`、`again_goes`、`again_answers`、`again_no_exchange`、`exchange_answers`、`aid_reads_the_record`、`aid_not_free`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2439 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2461 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2462 -->
