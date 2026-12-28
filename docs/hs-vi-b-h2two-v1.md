# HS-VI-B 第二组 HS642：两条内容不同的并发流，答复顺序相反

HS641 给出了一条执行。本轮（`theories/HSH2Two.v`，新建）给出两条并发的流，而且让服务器**先答流 3、后答流 1**，以此说明 HTTP/2 相对 HTTP/1.1 真正省下来的是什么。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、这条执行

`HSH2Two.two`：客户端在流 1 上发 `HEADERS(END_STREAM|END_HEADERS)`，权威是 `a`；在流 3 上发同样形状的请求，权威是 `b`。服务器先答流 3（头部段加 `DATA(END_STREAM)`，正文 `ho`），再答流 1（正文 `hi`）。全部用 `HFXH2Ex` 的驱动写成，每一步由计算给出。

- `HSH2Two.two_goes`：驱动接受这串动作。
- `HSH2Two.two_exchange`：它是一条 `HFXH2Wire.WRun`；两条请求在服务器一端都完整，两条响应在客户端一端都完整；于是由 HS640 的 `HSH2Pair.wire_exchange`，**每条流各有自己的一对实例**。
- `HSH2Two.two_asks`：服务器在流 1 读出的是权威为 `a` 的那个字段段，在流 3 读出的是权威为 `b` 的那个——两条流没有混。

### F286：这条执行也落在冻结的目标域里

按评审的 F286，`HSH2Two.two_small` 验完 `HFXH2Into.from_wire` 要的 `sized` 条件，`HSH2Two.two_normal` 由此给出一条 `HSH2Origin.H2Normal` 的执行。所以两条并发流的见证同样是**域内**的执行，不只是 `WRun` 一侧的对应执行。

## 二、这一轮真正说明的事

HTTP/1.1 里，响应与请求的对应**靠顺序**：第一组的 `HSXConv.normal_match` 要从归档顺序与字节区间把它重建出来，而且一旦顺序乱了，对应就无从谈起。本轮的执行里答复顺序是反的（先流 3，后流 1），而归属一点没有动——流号自己带着它。

这也是 HS640 的 `HSH2Pair.inst_unique` 在具体执行上的样子：确定实例的是流号与位置，不是先来后到。

| 命题 | 这条执行上的状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 成立且是算出来的，两条流各自成立，答复顺序相反也不影响 |
| P₂ 两端对该消息的解释一致 | 请求方向上逐字段相等，且两条流的字段段确实不同 |
| P₃ 响应确实为对应请求生成 | 仍然未证 |
| P₄ 局部对应组成一致的事务历史 | 仍然未证，也不预先假定可由 P₁∧P₂∧P₃ 推出 |

## 三、接缝归属的处理（待用户评审）

HS641 登记的那处定义缺口——HF-X 的 `wev` 执行与 HCC-X1 的 HTTP/2 审计观察（`HFH2AuditSession.observation`）之间没有对应定理——协调者先做了选择：**由 HS 做投影定理**，理由是 SD-II 已进入维护、v0.2 已冻结，不给观察层加新变体。这是协调者的选择，**待用户评审**。

据此安排：投影先覆盖 HS641 的那条执行与 `XOneH2` 的 E1、E2；E3、E4 缺什么就如实登记，不补假设；如果做下来发现必须改动已冻结的定义，就停下来报告，不改。

## 四、本轮没有做的

- 没有做投影（下一轮）。
- 没有 `RST_STREAM`、`GOAWAY` 与合法提前结束（HS646），没有帧交错下的一般性定理（HS643 要的是一般结论，本轮只有这一条执行）。
- 没有给出响应方向的逐字段相等。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal`（经 `HFXH2Into.from_wire`，F286） |
| `∀e∈D, Safe(π(e))` | **OPEN** | 还没有 π：投影是下一轮的任务（第三节） |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Gap(π(e))` | **OPEN** | 同上 |

域的非空见证现在有两条，而且都是正式的域内执行：`HSH2One.one_normal` 与 `HSH2Two.two_normal`（F286）。

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧本轮不动（第一组已冻结）。`HSFinal.DomRange`（HCC v1）按冻结表不变。

## 本轮的定理

`theories/HSH2Two.v`（新建）：`two_goes`、`two_exchange`、`two_asks`、`two_small`、`two_normal`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2414 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2419 -->
