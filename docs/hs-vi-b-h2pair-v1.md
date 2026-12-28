# HS-VI-B 第二组 HS640：流身份、请求实例与响应实例

HS639 冻结了纯 HTTP/2 的目标域 `HSH2Origin.H2Normal`。本轮（`theories/HSH2Pair.v`，新建）在这个域上写下流身份与两个方向的消息实例之间的对应，并把「这条对应到底证到了什么程度」说清楚。范围仍限于单连接纯 HTTP/2，不含 HTTP/2 到 HTTP/1.1 的转换。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、流身份读出的实例

HTTP/1.1 里的请求与响应对应要靠顺序与字节区间重建（第一组的 `HSXConv.normal_match` 就是那条路）。HTTP/2 把它写在协议里：每条消息带着流号，每条流上的消息还有自己的位置。

- `HSH2Pair.ReqInst h i k m`：客户端在流 `i` 上生成的第 `k` 条完整消息（`HFXH2Msg.Generated` 的请求方向）。
- `HSH2Pair.RspInst h i k m`：服务器在同一条流、同一位置生成的完整消息。
- `HSH2Pair.Exchange h i k q r`：两者合起来，就是这条流这个位置上的一对实例。
- `HSH2Pair.inst_unique`：流号与位置**定死**实例——一端在那里至多生成一条完整消息；`HSH2Pair.inst_pair_unique` 把它抬到一对实例上。

这就是 HTTP/2 相对 HTTP/1.1 省下来的东西：不需要区间，也不需要归档顺序。

## 二、完整读到的，就是对端在那里生成的

在 `HFXH2Wire.WRun` 的执行上：

- `HSH2Pair.wire_req_inst`：服务器在流 `i` 位置 `k` 完整读到的消息（`HFXH2Msg.Delivered`），就是客户端在那里生成的请求实例。
- `HSH2Pair.wire_rsp_inst`：客户端完整读到的，就是服务器在那里生成的响应实例。
- `HSH2Pair.wire_exchange`：两个方向都完整读到时，两端拿到的就是同一对实例。

`HSH2Pair.h2_exchange` 把这些落到 HS639 冻结的域上：`H2Normal` 给出一条逐事件对应的 `WRun` 执行（拒绝事件除外），其上以上三条都成立，而且那对实例唯一。底下用的是 HF-X 的 `HFXH2Into.into_run` 与 `HFXH2Msg.delivered_said`，没有越级取用。

**交付仍是前提。** 按 `HFXConform.agree_without_delivery`，解释一致推不出「此刻已交付」，所以 `Delivered` 写在前提里，这一点与 HS639 相同。

## 三、这不是因果归属

`Exchange h i k q r` 说的是「这条流这个位置上，一边生成了 `q`，另一边生成了 `r`」。它**没有**说 `r` 是**为** `q` 生成的。连接的事件里带的是流号与位置，不是原因。所以：

| 命题 | 本轮状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 单连接上成立（`wire_req_inst`、`wire_rsp_inst`），以 `Delivered` 为前提 |
| P₂ 两端对该消息的解释一致 | 帧一级由 `HFXConform.h2_both` 给出，消息一级由 `WRun` 的读取语义给出 |
| P₃ 响应确实为对应请求生成 | **未证**。本轮给的是同流同位置的实例配对，不是事务因果；跨代理时连流号都不保证（`HFXH2PairEx.stream_wrong`） |
| P₄ 全部局部对应组成一致的事务历史 | **未证，且不预先假定可由 P₁∧P₂∧P₃ 推出**；与 SD-TR-V-B 的联合事务精化对接 |

## 四、本轮没有做的

- 没有给出这个域的非空见证执行（HS641）。
- 没有把 `Delivered` 从执行规则推出；按界线，这是应该的。
- 没有处理并发流之间的交错（HS642、HS643）、`RST_STREAM` 与 `GOAWAY`（HS646），也没有碰 HPACK 的解释一致性（HS645）。
- 没有把这个域接到任何安全判定或观察上。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈D, Safe(π(e))` | **OPEN** | 本轮仍未把这个域接到任何安全判定上 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Gap(π(e))` | **OPEN** | 同上；HTTP/2 的投影与判据尚未定义 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本轮不动（第一组已冻结）。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Pair.v`（新建）：`inst_unique`、`inst_pair_unique`、`wire_req_inst`、`wire_rsp_inst`、`wire_exchange`、`h2_exchange`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Origin HSH2Pair HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2408 -->
