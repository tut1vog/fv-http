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
- `HSH2Src.again_answers`：请求实例 `(1,0)` 与两个响应实例都在；`HSH2Src.EndsStream` 算出 103 那条不终结流、200 那条终结流，`HSH2Src.InterimResp`／`HSH2Src.FinalResp` 则分别算出两条的**种类**，而 103 之所以算一条完整消息，靠的是它是中间响应（`interim_unit`），不是靠结束流。
- `HSH2Src.again_no_exchange`：`Exchange` 在位置 1 上**配不出来**——那里根本没有请求实例。这就是评审说的「请求位置和响应位置不应长期共用一个序号」。
- `HSH2Src.Answers` 按建议把关系一般化为请求实例 `(i,0)` 对响应实例 `(i,j)`，终局性单独处理；`HSH2Src.exchange_answers` 说 `Exchange` 正是 `j = 0` 的那一例，所以 HS640 的定理原样保留。

### F294：响应种类与流终止是两件事

按评审，原来的 `FinalKind` 判的其实是「最后一个单元是否带 END_STREAM」，所以改名为 `HSH2Src.EndsStream`，种类另立：

- `HSH2Src.InterimResp` 由实例的第一个单元是不是 1xx 头部决定（`HFXH2Msg.interim_unit`），`HSH2Src.FinalResp` 是它的反面。
- `HSH2Src.inst_kind`：在**完整实例**这个明确限定的域上（`HSH2Pair.Generated`，即来自 `HFXH2Msg.parts` 且 `Whole_`），两者取值相同。证明分两种情形：单独成条的中间响应不带 END_STREAM（`HSH2Src.interim_not_fin`），其余实例要么末单元带 END_STREAM，要么只能是中间响应（`HSH2Src.parts_head`）。
- `HSH2Src.final_before_end`：在 `HFXH2Ex.gives_up` 上，服务器在流 1 上的回答种类已经是最终（头部是 200），但末单元不带 END_STREAM，消息也还不完整。所以**不完整消息上两者确实分离**，一般化到 SD-TR 的 `ProtocolState` 时要用种类，不能用 `EndsStream` 顶替。

用 SD-TR 的话说：这一轮把 `ProtocolState` 的「种类不变」一项在 HTTP/2 的实例层写了出来（中间响应不终结事务），但「最终响应之后不再有别的响应归给它」这一项还没有证。

## 四、F290：恒等归属函数的依据

`h2obs aid` 把客户端读到的每条响应按**它来的那条流**归档。这个键不是投影自己造的：

- `HSH2Src.aid_reads_the_record`（由 `XOneH2.rw_id`）：`rw` 的每一条写出都以那条流既作键、又作实例身份的载体——也就是说，`aid` 只是把审计观察里本来就带着的流号照搬过去。HF 的客户端审计里每个响应帧都带流号（`HFH2AuditSession.observation` 的 `Frame Remote i e`），所以按流号归档读的是 HF 自己的记录，不是额外加的解释。
- `HSH2Src.aid_unique`（F295 整改）：在 HS642 的执行上，**只要某条实际出现的流（1 或 3）的键被移离它自己**，观察就被判为违反（经 `XOneH2.viol_of`）。原来的 `aid_not_free` 只覆盖了流 1，漏掉了 `att(1)=1` 而 `att(3)≠3` 的情形，现在两条流都覆盖了。两项限定保留并写明：只讨论良构观察（`wfb = true`），唯一性只针对**实际出现的归属键**，函数在其他输入上的取值不受约束（`HSH2Src.aid_keeps_keys` 说 `aid` 在这两个键上就是恒等）。
- 它**不能**做的事：把响应变成「对那条请求的答复」。那是 SD-TR 意义上的 `TransactionLink`，要求回答所用的响应正是为那条请求写出的那个；光有流号给不出它。这正是 P₁ 与 P₃ 的分界。

HF 的客户端**没有**提供的是事务级的归档事件：观察里有流号，没有「这条响应属于哪个事务」的独立记录。在纯 HTTP/2 上按流号恢复归属是协议语义本身规定的解释（流是请求与响应的载体），但它只到流级交付这一层。

## 五、F296：`AfterRequest` **不是**答复性的必要条件

按评审第三节，原报告把 `HSH2Src.AfterRequest` 定性为「响应归属正确的必要条件」，这个主张**撤回**。理由评审已经说清：服务器完全可以在读完整条请求之前就发出中间响应或提前拒绝，这时最终响应的来源仍然可以完全正确，而 `AfterRequest` 不成立；主线的 `TRSync.TransactionLink` 也只要求已交付的响应能对应到该事务请求的读写记录，并不要求先把请求读完。所以

$$\neg\mathrm{AfterRequest}(e)\not\Rightarrow\neg\mathrm{TransactionLink}(e)$$

而且本项目也没有给出这两个谓词之间的映射证明。

保留下来的是 `HSH2Src.early_not_after` 以及它准确证明的那件事：

> 同流响应已经完整交付，**推不出**服务器此前已经完整接收该流的请求。

- `HSH2Src.early_no_request`：在 HF-X 的 `HFXH2Ex.early` 里，服务器在流 1 上**从来没有**整条请求（客户端的头部段没有 END_STREAM）。
- `HSH2Src.early_answered_without_after`：同一条执行里客户端已经整条收到了响应，而 `AfterRequest` 在任何位置都不成立。合在一起，这是一条有价值的协议事实，但**不能**据此判定事务归属错误。
- `HSH2Src.AfterRequest` 本身与 `HSH2Src.one_after` 保留：它们说的是「HS641 那条执行里服务器确实先读完了请求才说话」，是对那条执行的刻画，不是对一切正确执行的要求。

## 六、四个命题，P₃ 分三层

按评审第四节，P₃ 分层表述：

| 命题 | 含义 | 本轮状态 |
|---|---|---|
| P₁ 消息被正确交付到所属流 | — | 成立（HS641–HS643），本轮给出交付与生成的一般对应 |
| P₂ 两端对该消息的解释一致 | — | 请求方向逐执行成立；一般版本见 HS645 |
| P₃a | 响应由对端在对应流上生成 | **成立**，一般性证明 `HSH2Src.resp_origin` |
| P₃b | 响应被归属于相应请求实例 | **部分**：`HSH2Src.Answers` 配上位置，`HSH2Src.aid_unique` 说明在 HS642 那条执行上、实际出现的键上没有别的归属能通过判定 |
| P₃c | 响应的生成来源确实是该请求所属事务 | **OPEN**，且不在 HS 内部加假设 |
| P₄ 局部对应组成一致的事务历史 | — | 仍然未证，也不预先假定可由 P₁∧P₂∧P₃ 推出 |

P₃c 不要求服务器的业务逻辑正确：问的是事务身份是否保持，不负责证明响应内容答得对（与 SD-TR 把 `Sync` 和 `Integrity` 分开同一个方向）。

**表达能力缺口（交给 HTTP 形式化语义适用性审查）**：**单条连接的执行**（`HFXH2Wire.WRun`）里没有「生成这条响应时依据的是哪个事务」这项记录。`HFXH2Unit.uev` 只带端点、序号、流号和单元，`HFXH2Msg.uinst` 只带 `u_from`、`u_to`、`u_sid`、`u_item`。所以 P₃c 在这一层无法表述，只能作为缺口登记，不能靠往执行域里添一条「来源正确」的假设来宣布 P₃ 成立。按 QA 线的核对（见 HS647 报告）：HF-X 的代理层已经带着这项事实（`HFXH2Front.h2_front` 的 `PGive`、`HFXH2Front.h2_origin`），所以 P₃c 应当陈述在 `HFXProxy.PRun` 上，并且在那里仍需作为代理的义务去证或明写为条件；源站不是代理时，依据哪条请求生成仍然只有流号，由实现差分模型承担。

## 七、本轮没有做的

- `AfterRequest` 既不是必要条件，也没有给出充分条件；它与 `TRSync.TransactionLink` 之间没有映射证明。
- `ProtocolState` 的第二项（最终响应之后不再有别的响应归给该事务）在 HTTP/2 上还没有证；`HSH2Src.inst_kind` 只是把「种类」与「终结流」在完整实例上对齐。
- `HSH2Src.aid_unique` 是这条执行上的结论，不是对一切执行的「归属唯一」定理。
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

`theories/HSH2Src.v`（新建）：`resp_origin`、`req_origin`、`lost_undelivered`、`one_after`、`early_no_request`、`early_not_after`、`early_answered_without_after`、`again_goes`、`interim_not_fin`、`parts_head`、`inst_kind`、`final_before_end`、`again_answers`、`again_no_exchange`、`exchange_answers`、`aid_reads_the_record`、`aid_not_free`、`aid_unique`、`aid_keeps_keys`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2439 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2461 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2462 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2469 -->
