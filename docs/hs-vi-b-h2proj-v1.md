# HS-VI-B 第二组 HS641（续）：把 HF-X 的执行投影进安全观察

> 按用户的任务表，本轮记为 **HS641「接入安全观察」的补充**，不占用 HS643（HS643 是「合法帧交错下的请求实例一致性」）。

HS641 登记的接缝：HCC-X1 的 HTTP/2 实例 `XOneH2` 消费的是客户端一侧的审计观察（`HFH2AuditSession`），而本组的执行是 HF-X 的（`HFXH2Wire.WRun`），两套之间没有对应定理。协调者的选择（**待用户评审**）是由 HS 这边做这座桥。本轮（`theories/HSH2Proj.v`，新建）把这座桥做了出来，覆盖 HS641 的那条执行，顺带覆盖 HS642 的两条并发流。

不新增公理，不修改 HF、HCC-X 或其他研究线的任何文件。

## 一、两个定义

- `HSH2Proj.obs_of`：把一条线路执行投影成一串审计观察——客户端说出的单元成为它那条流上的 `Local` 帧，客户端留下的单元成为 `Remote` 帧。
- `HSH2Proj.srv_of`：服务器记录**全部取自这条执行里服务器自己的一侧**：读到的请求取自 `kept_units Server`，封出的响应取自 `said_units Server`，生命周期取自服务器自己的 END_STREAM（经 `stat`）与 RST_STREAM（经 `HSH2Proj.own_rst`），完整性标志取自服务器自己经手的流（`HSH2Proj.scovers`）。所以 **E5（记录取自服务器执行）由构造本身给出**，不是一句标签。

## 二、这一轮证明的

- `HSH2Proj.one_audit`：HS641 那条执行的投影**是一条真正的审计运行**（`HFH2AuditSession.run`），所以 `XOneH2` 的客户端一侧函数对它适用。
- `HSH2Proj.one_reads`（**E1**）：`XOneH2` 从客户端审计读出的流 1 请求，正是那条执行里服务器的 HTTP/2 层在流 1 上交付的消息。
- `HSH2Proj.one_writes`（**E2**）：客户端在流 1 上收到的响应实例，正是服务器在流 1 上封出的那些。
- `HSH2Proj.one_record`：于是由服务器一侧造出的记录，与 `XOneH2` 从客户端审计算出的记录相等——在这里这是**关于执行的定理**，不是 `ideal` 的那条完成假设。
- `HSH2Proj.one_life`（**E4** 在这条执行上）：生命周期读自服务器自己的帧。
- `HSH2Proj.one_x1safe` 与 `HSH2Proj.one_safehf`：判定是**两端都来自 HF 的安全**（`SafeHF`）——正是 `XOneH2.ideal_not_safehf` 对 `Ideal` 记录排除掉的那一档。
- `HSH2Proj.two_reads_writes` 与 `HSH2Proj.two_safehf`：HS642 的两条并发流（答复顺序相反）同样如此，两条流各自的 E1、E2 都成立。

这是本项目第一次在 HTTP/2 上拿到不依赖完成假设的安全判定：以前 `XOneH2` 的安全结论（`h2_inorder` 等）都建立在 `ideal`——“单连接按序交付”的完成假设——之上。

## 三、这一轮没有证明的（如实登记）

1. **审计忠实性缺口**：`obs_of` 是 HS 自己定义的投影。`one_audit` 说明它的像是一条合法的审计运行，E1、E2 说明逐流的事件列与服务器自己一侧相符；但**没有** HF 一侧的定理说“HF 的客户端审计对这条执行给出的就是 `obs_of t`”。HF 没有定义从 `WRun` 到 `observation` 的映射，这一条只能由 HF 层补，或者由 HS 在拿到 HF 的客户端审计构造后再证。这是本接缝剩下的主要缺口。
2. **E1、E2 只在这两条执行上由计算给出**，不是对一切 `WRun` 的一般定理；一般版本要用 HF-X 的两端一致性（`HFXConform.agree_without_delivery`／`HFXH2Same`），未证。
3. **E3 只到“算出来的”这一档**：标志由服务器自己经手的流算出（`scovers`），不是假设；但“这组流确实穷尽了它读写过的流（例如由连接关闭保证）”没有证。
4. **E4 的覆盖面**：生命周期确实读自服务器自己的帧，但还没有任何带 `RST_STREAM` 或 `GOAWAY` 的执行（HS646）。
5. `obs_of` 的排序是先请求帧后响应帧，对这两条执行是按时间的，但对一般执行不是。

## 四、四个命题

| 命题 | 这两条执行上的状态 |
|---|---|
| P₁ 消息被正确交付到所属流 | 成立（HS641、HS642），且现在接进了安全观察 |
| P₂ 两端对该消息的解释一致 | 请求方向逐字段相等；E1、E2 把它接到了 `XOneH2` 的读写记录上 |
| P₃ 响应确实为对应请求生成 | 仍然未证（E2 说的是“服务器封出的”，不是“为该请求生成的”） |
| P₄ 局部对应组成一致的事务历史 | 仍然未证，也不预先假定可由 P₁∧P₂∧P₃ 推出 |

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈D, Safe(π(e))` | **OPEN** | π 现在有了（`obs_of`、`srv_of`），但只在两条执行上算过；一般结论未证 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf`（两端都来自 HF 的安全） |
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

`theories/HSH2Proj.v`（新建）：`open1_any`、`open3_any`、`head_any`、`one_audit`、`one_reads`、`one_writes`、`one_record`、`one_life`、`one_x1safe`、`one_safehf`、`two_reads_writes`、`two_safehf`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2426 -->
