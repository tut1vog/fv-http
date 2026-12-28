# HS-VI-B 第二组 HS644：响应交付的流与它的来源

HS640 把一条流上的实例配了对。本轮（`theories/HSH2Src.v`，新建）问的是：这个配对对**响应的来源**说了什么，又没说什么。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、交付指认生成者（一般结论）

- `HSH2Src.resp_origin`：在**任何**线路执行里，客户端在流 `i` 上整条收到的第 `k` 条响应消息，就是服务器在流 `i` 上生成的第 `k` 条。
- `HSH2Src.req_origin`：请求方向同理。

这两条是 HF-X 的 `HFXH2Msg.delivered_said` 在两个方向上的样子，不依赖任何例子，也不需要额外假设。

## 二、反过来不成立

`HSH2Src.lost_undelivered`：在 HF-X 的 `HFXH2Ex.lost` 里，服务器把响应整条生成、整条写出，最后一帧的十二个字节到了十个，这一帧永远读不到（`HFXH2Ex.cut_short`）；于是**客户端在流 1 上没有任何整条消息**。生成不是交付。

## 三、「答复性」的必要条件，以及它为什么还不够

`HSH2Src.AfterRequest` 给出一个必要条件：请求在这条执行里被服务器整条读到，响应被服务器生成，并且存在执行中的一个时点，在那里服务器手上正好是这条请求的单元、而且**在这条流上还没有说过话**。

- `HSH2Src.one_after`：HS641 的那条执行满足它。
- `HSH2Src.early_no_request`：在 HF-X 的 `HFXH2Ex.early` 里，服务器在流 1 上**从来没有**整条请求（客户端的头部段没有 END_STREAM），而客户端已经整条收到了响应（`HFXH2Ex.answered_early`）。于是 `HSH2Src.early_not_after` 说那里不可能有 `AfterRequest`。

所以「响应生成在请求所在的那条流上」**推不出**「响应是对那条请求的答复」。这正是 P₃ 的边界：响应是不是由那条请求算出来的，是关于服务器自身处理的事实，HF-X 不建模它——它属于服务器模型（SD-TR 的事务精化），不属于协议的分帧。本轮把协议这一层能说的说清楚，把其余的如实登记。

## 四、四个命题

| 命题 | 本轮状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 成立（HS641–HS643），本轮给出交付与生成的一般对应 |
| P₂ 两端对该消息的解释一致 | 请求方向逐执行成立；一般版本未证 |
| P₃ 响应确实为对应请求生成 | **部分**：协议层面只能到「交付指认生成者」与 `AfterRequest` 这个必要条件；充分性需要服务器模型，登记给 SD-TR |
| P₄ 局部对应组成一致的事务历史 | 仍然未证，也不预先假定可由 P₁∧P₂∧P₃ 推出 |

## 五、本轮没有做的

- `AfterRequest` 只是必要条件，没有给出充分条件，也没有定义「由该请求算出」。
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

`theories/HSH2Src.v`（新建）：`resp_origin`、`req_origin`、`lost_undelivered`、`one_after`、`early_no_request`、`early_not_after`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2439 -->
