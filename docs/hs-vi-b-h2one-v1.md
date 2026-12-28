# HS-VI-B 第二组 HS641：一条真实的 HTTP/2 执行，以及接入安全观察还差什么

HS639 冻结了目标域，HS640 把流身份与两个方向的消息实例对应起来，两轮都没有给出执行。本轮（`theories/HSH2One.v`，新建）给出一条：流 1 上一条 GET，服务器用一个头部段加一个 DATA 帧回答。它是用 `HFXH2Ex` 的驱动造的，每一步都由计算给出，不靠假设。

本轮还核对了「接入安全观察」这一步真正缺的是什么，结论写在第三节：**HCC-X1 的 HTTP/2 实例与 HF-X 的 HTTP/2 执行建立在两套不同的形式化之上，中间还没有桥。** 这是本组要登记的第一处定义缺口。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、这条执行

`HSH2One.one`：客户端发前导加 `HEADERS(stream 1, END_STREAM|END_HEADERS)`，服务器读到；服务器发 `HEADERS(1, END_HEADERS)` 与 `DATA(1, END_STREAM)`，客户端读到。

- `HSH2One.one_goes`：驱动接受这串动作（计算）。
- `HSH2One.one_exchange`：它是一条 `HFXH2Wire.WRun`；请求在服务器一端完整（`HFXH2Msg.Delivered ... Server 1 0`），响应在客户端一端完整（`... Client 1 0`）；于是由 HS640 的 `HSH2Pair.wire_exchange`，两端在流 1 位置 0 上持有同一对实例（`HSH2Pair.Exchange`）。
- `HSH2One.one_asks`：服务器从请求里读出的，就是客户端想表达的字段段——`events_of (kept_units Server 1 (told one)) = [Head true (ask_ (B "GET"))]`，逐字段相等，由计算给出。

所以 HS639 的目标域与 HS640 的配对都**不是空的**。

### F286：这条执行确实落在冻结的目标域里

评审指出，HS639 冻结的目标域是 `HSH2Origin.H2Normal`（`HFXH2Free.IRun` 加两端 `Behaves`），而本轮造的是 `HFXH2Wire.WRun`；`HSH2Origin.h2_stream_origin` 的方向是从域到线路，单凭它推不出「有一条 WRun 就有域内执行」。按评审的建议，本轮直接实例化 HF-X 现成的逆向接口 `HFXH2Into.from_wire`：

- `HSH2One.smallb` 与 `HSH2One.smallb_sized`：把 `from_wire` 要的 `sized` 条件化成可计算的检查；
- `HSH2One.one_small`：这条执行里每个表大小选择都在 SETTINGS 能说的范围内（计算）；
- `HSH2One.one_normal`：于是存在 `s`，使 `HSH2Origin.H2Normal (fun _ => lim) (fun _ => top) (map shape (told one)) s (loc_of (ends_in one))`。

也就是说，**冻结域的非空性现在是正式证明的**，不再只是「WRun 一侧的对应执行」。

## 二、本轮的执行给了 P₁ 与 P₂ 什么

| 命题 | 这条执行上的状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 成立且是算出来的：两个方向都 `Delivered`，配对由 `wire_exchange` 给出 |
| P₂ 两端对该消息的解释一致 | 请求方向上是逐字段相等（`one_asks`）；这比 HF-X 的一般结论更具体，但只对这条执行 |
| P₃ 响应确实为对应请求生成 | 仍然未证：执行里没有「为什么写这条响应」的信息 |
| P₄ 局部对应组成一致的事务历史 | 仍然未证，也不预先假定可由 P₁∧P₂∧P₃ 推出 |

## 三、接入安全观察：缺的是一座桥

HCC-X1 在 HTTP/2 上的实例是 `XOneH2`（SD-II-T-II）。核对下来有两件事：

**第一，它消费的执行不是 HF-X 的执行。** `XOneH2.h2obs` 的输入是 `HFH2AuditSession.observation` 的列表——客户端一侧、解压之后的审计观察；而 HS639、HS640、本轮用的是 HF-X 的 `HFXH2Free.iev` 与 `HFXH2Wire.wev`。两套形式化之间目前没有对应定理，所以**本轮不能把这条执行投影进那个观察**，报告里也不声称投影过。

**第二，`XOneH2` 自己写明了它要 HS 提供什么。** 它的服务器记录是显式输入，标为 `External` 时代表 HS、IV 或别的对应证明必须补上的证据，一共五条（`XOneH2` 文件开头的 E1–E5）。对照本组已有的结果：

| 义务 | 内容 | 本组的状态 |
|---|---|---|
| E1 | 服务器记录里的「读」就是它的 HTTP/2 层交付的请求消息，各带来的流 `(s, 0)` | **内容已有**：`HSH2Pair.wire_req_inst` 正是这件事（在 HF-X 的执行上） |
| E2 | 「写」就是它封帧的响应消息，带流号与序号 `(s, n)` | **内容已有**：`HSH2Pair.wire_rsp_inst`、`HSH2Pair.Exchange` |
| E3 | 完整性标志有依据（读过或写过的流都列出） | **没有**：完整性标志的执行依据在 H1 一侧也还没有统一提取 |
| E4 | 生命周期记录跟着它自己的 END_STREAM 与 RST_STREAM | **没有**：HS646 的任务 |
| E5 | 记录取自服务器的执行，而不是客户端的记录 | **结构上满足**：HF-X 的执行里两端是独立的（`HFXH2Into.Behaves` 各说一端），但要落到 `XOneH2` 的记录类型上仍需第一条那座桥 |

**结论**：E1、E2 在内容上已经由本组给出，差的是把 HF-X 的 `wev` 执行与 `HFH2AuditSession.observation` 对上的那一步，以及 E3、E4。这一步要么由 HS 在后续轮次里做成一条投影定理，要么由 SD-II 为观察层增加一个以 `HFXH2Wire.WRun` 为输入的变体。两条路都不该两边同时做，建议在 HS642 之前定下由谁来做。

## 四、本轮没有做的

- 没有把这条执行投影进任何安全观察（见第三节的理由）。
- 没有并发流（HS642、HS643）、`RST_STREAM` 与 `GOAWAY`（HS646）、HPACK 解释一致性的复用（HS645）。
- 没有给出响应方向的逐字段相等（只给了请求方向）。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`（经 `HFXH2Into.from_wire`，F286） |
| `∀e∈D, Safe(π(e))` | **OPEN** | 还没有 π：HF-X 执行到 HCC-X1 观察的投影不存在（第三节） |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Gap(π(e))` | **OPEN** | 同上 |

域本身非空由 `HSH2One.one_normal` 给出：`HSH2One.one_exchange` 是 `WRun` 一侧的执行，`HFXH2Into.from_wire` 把它送回 `HSH2Origin.H2Normal`（F286）。

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本轮不动（第一组已冻结）。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2One.v`（新建）：`one_goes`、`one_exchange`、`one_asks`、`smallb_sized`、`one_small`、`one_normal`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2411 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2414 -->
