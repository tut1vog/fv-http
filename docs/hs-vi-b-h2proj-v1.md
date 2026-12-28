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

## 二之二、按评审整改的三项（F286–F288）

### F286：两条见证都落在冻结的目标域里

`HSH2One.one_normal` 与 `HSH2Two.two_normal` 用 HF-X 现成的逆向接口 `HFXH2Into.from_wire`，把这两条 `WRun` 送回 `HSH2Origin.H2Normal`（所需的 `sized` 条件由 `HSH2One.one_small`、`HSH2Two.two_small` 计算验证）。所以判定表里「存在冻结域内执行、其投影满足 `SafeHF`」这一行现在成立：域内执行的线路一侧正是本轮投影的那条运行。

### F287：`obs_of` 会改变事件顺序，`obs_chrono` 不会

评审指出，`obs_of` 先按 `ks` 列请求、再列响应，而 HS642 的执行里服务器**先答流 3**，所以报告此前「对这两条执行是按时间的」这句话**不成立**。本轮更正：

- `HSH2Proj.obs_chrono` 直接走执行自身的单元序列，保留客户端事件的实际顺序；
- `HSH2Proj.two_chrono_order` 算出它确实是「请求 1、请求 3、响应 3、响应 1」的顺序，并证明 `obs_chrono (told two) <> obs_of (told two) [1;3]`；
- `HSH2Proj.two_audit`：保序观察是一条真正的审计运行（书册状态与 `XH2.t_rev` 相同，结构照 `XH2.run_rev`）；
- `HSH2Proj.two_chrono_reads_writes`：E1、E2 在保序观察上同样成立；
- `HSH2Proj.two_safehf_chrono`：**直接对保序观察**给出 `SafeHF`；
- `HSH2Proj.two_same_streams` 与 `HSH2Proj.h2obs_same`：`obs_of` 从此明确归类为**按流整理的观察**；`h2obs_same` 是一般引理——`XOneH2.h2obs` 只通过逐流投影、逐流重置与覆盖检查读取观察，所以在这三项相同的条件下整理不改变判定，`two_same_streams` 正是这条件在 HS642 执行上的验证。
- `HSH2Proj.one_chrono`：单条流上两种观察相同。

### F288：客户端流的独立枚举

`XOneH2.covers` 检查的是**投影之后**的观察里出现的流，而 `obs_of` 只放 `ks` 指定的流，所以它看不见投影阶段漏掉的客户端流。本轮按评审建议补了独立检查：

- `HSH2Proj.cstreams` 从执行本身枚举客户端写过与读过的流，**包括服务器尚未读到的流**（取自 `said_ Client`）；`HSH2Proj.ccovers` 据此检查 `ks`；
- `HSH2Proj.one_covered`、`HSH2Proj.two_covered`：两条见证上客户端与服务器两侧的覆盖都成立；
- `HSH2Proj.covers_not_circular`：在 HF-X 的 `HFXH2Ex.leaving` 上，客户端开了流 3 而服务器从未读到它，取 `ks = [1]` 的投影把它丢掉——此时 `covers` 对剩下的观察说「是」，而 `ccovers` 对这条执行说「否」。这正说明原来的检查有循环取证风险，新的检查没有。

## 三、这一轮没有证明的（如实登记）

1. **审计忠实性缺口**：`obs_of` 是 HS 自己定义的投影。`one_audit` 说明它的像是一条合法的审计运行，E1、E2 说明逐流的事件列与服务器自己一侧相符；但**没有** HF 一侧的定理说“HF 的客户端审计对这条执行给出的就是 `obs_of t`”。HF 没有定义从 `WRun` 到 `observation` 的映射，这一条只能由 HF 层补，或者由 HS 在拿到 HF 的客户端审计构造后再证。这是本接缝剩下的主要缺口。
2. **E1、E2 只在这两条执行上由计算给出**，不是对一切 `WRun` 的一般定理；一般版本要用 HF-X 的两端一致性（`HFXConform.agree_without_delivery`／`HFXH2Same`），未证。
3. **E3 只到“算出来的”这一档**：标志由服务器自己经手的流算出（`scovers`），不是假设；但“这组流确实穷尽了它读写过的流（例如由连接关闭保证）”没有证。
4. **E4 的覆盖面**：生命周期确实读自服务器自己的帧，但还没有任何带 `RST_STREAM` 或 `GOAWAY` 的执行（HS646）。
5. ~~`obs_of` 的排序对这两条执行是按时间的~~——此说法已由 F287 更正：`obs_of` 是按流整理的观察，保序的是 `HSH2Proj.obs_chrono`。保序观察目前只在 HS642 的执行上接到了判定（`two_audit`、`two_safehf_chrono`），交错执行的审计运行还需要新的书册引理。
6. `h2obs_same` 说明了整理在三项相同时不改判定，但没有证明「任何保序重排都满足这三项」；这仍是逐执行验证。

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
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal`（F286） |
| `∀e∈D, Safe(π(e))` | **OPEN** | π 现在有了（`obs_chrono`／`obs_of`、`srv_of`），但只在两条执行上算过；一般结论未证 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf`、`HSH2Proj.two_safehf_chrono`（保序观察，F287），两端都来自 HF |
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

`theories/HSH2Proj.v`（新建）：`open1_any`、`open3_any`、`head_any`、`one_audit`、`one_reads`、`one_writes`、`one_record`、`one_life`、`one_x1safe`、`one_safehf`、`two_reads_writes`、`two_safehf`、`one_chrono`、`two_chrono_order`、`two_audit`、`two_chrono_reads_writes`、`two_safehf_chrono`、`two_same_streams`、`flat_map_in`、`h2obs_same`、`one_covered`、`two_covered`、`covers_not_circular`。

## 另外登记的两项（交 HS644）

- **F289**：`HSH2Pair.Exchange` 要求请求与响应同流号同位置，这在两条见证上成立，但有中间响应时同一请求对应多个响应实例，现有形式写不出「最终响应与请求配对」。按评审意见保留现有定理，把一般关系扩展为请求实例 `(i,0)` 对应响应实例 `(i,j)` 并单独处理终局性。
- **F290**：`h2obs aid` 的恒等归属函数仍需执行语义依据——HF 客户端是否实际提供按流号归档的事件，若没有，按流号恢复归属是否属于协议语义规定的解释，以及它只能证流级交付正确、证不了响应的生成来源。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2426 -->

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2442 -->
