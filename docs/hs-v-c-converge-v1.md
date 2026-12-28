# HS-V-C 第二十七轮：主命题收敛审查与阶段冻结（HS606–HS610）

> 本轮经用户验收通过，**HS-V-C 阶段在此冻结**。本报告含 F254–F258 的收尾整改。

本轮按评审列的五问作答。新文件 `theories/HSConverge.v` 只放需要证明的那一部分，其余是本报告的结论。

## 一、运行级条件安全定理是否已经具有非空实例？

分三种形式回答，因为它们的非空性不同。

| 形式 | 是否有满足全部前提的实例 |
|---|---|
| `HSNoViol.dom_range_noviol`（条件性排除 `Viol`） | **YES**：`HSNoViol.after_dom_range_noviol`，十八项前提逐条兑现 |
| `HSCond.layout_tail_iff`（布局级 `Safe` 等价） | **YES**：`HSCond.after_cond`、`HSPre.after_cond_run` |
| `HSCond.dom_range_tail_iff`（运行级 `Safe` 等价） | **仍无**：它要末状态满足 `reads`，而 HS591 已证那在这一形状上不可能。按 HS-F251 的裁决，不再为它的一般非空性投入工作，只保留这条适用范围说明 |

`HSConverge.converge_witness` 把第一行的内容收在一条定理里：一条 `HSFinal.DomRange` 的执行，带自己的标签，`Resolves0` 来自运行、`StatOK` 只依赖服务器、`FinalOK` 只问更早的状态，裁决是 `¬HCCv1.Viol`。

所以评审最看重的那条——「第一条真正能在已关闭的 HF 执行上实例化、并直接推出 HCC v1 排除 Viol 的条件安全定理」——现在有了。但它排除的是 `Viol`，不是给出 `Safe`，而且前提里仍有两项是 HCC 自己的性质。

### HS-F254：一般定理里两个状态之间的执行关系

`HSNoViol.dom_range_noviol` 与 `HSConverge.dom_range_noviol_closed` 取两条运行 `SORead.STRun c d l0 (k0, s0)` 与 `SORead.STRun c d l (k, s)`，并要求它们之间的若干对应关系（`HSProjRead.ic_ev l0 = cpre`、`ic_ev l = cpre ++ [(i, sp)]`、`vgroups s0 = vgroups s`），**但没有要求 `(k, s)` 是 `(k0, s0)` 走出来的，也没有要求 `l0` 是 `l` 的前缀**。按字面读，它允许两条各自可达、恰好满足这些对应关系的运行。

本轮补一条带执行关系的推论，不重做主体证明：

- `HSConverge.STExt` 是带标签的两状态之间的运行关系，`SE_step` 的一步就是 HF 的 `JStep` 加上 `SORead.STRun` 要求的发送不变量；
- `HSConverge.strun_ext`：运行经 `STExt` 延伸之后仍是运行，标签正好是两段拼接；
- `HSConverge.dom_range_noviol_step`：把第二条运行换成第一条的延伸，并要求 `l = l0 ++ ls`。于是「后状态是前状态走出来的」写进了命题，`l0` 是 `l` 的前缀也由构造给出。

本线的见证也接上了这条关系：`HSConverge.after_ext` 是客户端归档那条 408 并关闭的**单独一步**，`HSConverge.after_noviol_step` 用新推论重走裁决。因此这条路线上的「关闭前状态」与「末状态」确实是同一条执行的两点。

### HS-F255：运行侧实例化与具体观察的裁决是两件事

`HSNoViol.after_dom_range_noviol`、`HSConverge.after_noviol_closed`、`HSConverge.after_noviol_step` 的结论都是 `exists gtab, forall o, …` 的形式。源码没有直接展示这里的存在量词见证必然就是本线那条具体观察 `HSAfter.oafter` 的实例表。因此本阶段分三条分别登记，不把它们合成一条：

1. **运行级条件定理的执行侧前提已经实例化**：`after_dom_range_noviol`（经 `after_dom_range_nil`、`after_pre_run`、`after_server_layout` 等逐条兑现）。
2. **具体观察的五项义务已分别证明**：`HSPre.after_resolves_run`（`Resolves0`）、`HSSides.after_statok_server`（`StatOK`）、`HSNoViol.after_finalok_pre`（`FinalOK`）、以及 `HCCI(strip)`、`Agree` 两项作为前提带入。
3. **具体观察的 `¬Viol` 已经成立**：`HSNoViol.after_noviol`，它直接组合 `HSPrefix.tail_noviol` 与上面几条。

三条都成立，但「任意忠实投影下的一般安全保证」不在其中，本阶段不扩大。

## 二、附加条件的四类划分（HS-F258）

统一按四类标记。**本节的划分取代本阶段前几轮报告里较松的措辞**，特别是把 `HSSides.ClientSeen` 从「证明方法」改到「执行范围」，并收窄关于 `HFMulti.Framings` 的结论。

### 1. 协议规范义务（RFC 或 HF 自己的规则给出）

| 条件 | 来源 |
|---|---|
| 每条响应状态码在 100–599 | RFC 9110 §15；`HSFinal.DomRange` 写在域里 |
| **连接级响应位于末尾** | `HSConverge.said_close_last`——说 close 的那一组是服务器完成的最后一组（`HFServerConn.close_said_closes`），而 HF 写拒绝响应的规则 `HFServerConn.bare_refusal` 产出的就是带 `connection: close` 的响应 |
| **客户端在末状态已关闭** | `HSPre.told_not_reads`，归档里有说 close 的响应就不在 `HFClientConn.reads` 里 |
| 连接级 `Idled` 条目的响应恰是一条 408 | `HSResolve.idled_is_408`（`HFServerConn.Replied` 对 `Idled` 不给选择） |
| 较早的响应都不是 101 | `HSConverge.no101_earlier`，由 `HSFinal.no101_group` 加 `said_close_last` 得出（见第四节） |

`HSConverge.tail_shape_from_close` 把中间两条合成一条：凡是客户端归档了一条说 close 的响应、而服务器在第 `i` 组写出它的运行，那一组就是服务器完成的最后一组，并且客户端已不在 `reads` 里。**这说明目标子域的形状不是为了方便挑出来的切片**，`HSConverge.after_tail_shape` 在本线的运行上把它读了出来。

### 2. 执行范围限制（限定了研究的是哪一类执行，不是证明技术）

| 条件 | 限制了什么 |
|---|---|
| `HSSides.ClientSeen` | 客户端收全服务器写出的字节，并归档了全部响应。这是一类运行形状，不是证明技巧：客户端尚未读完的执行被排除在外（见第四节类别 B） |
| `vgroups s0 = vgroups s` | 关闭前状态到末状态之间服务器没有再完成新的响应组。本线由最后一步是客户端步给出；一般情形要单独说 |
| `SORead.STRun`（隐含 `HFMulti.Steady`，`SORead.strun_steady`） | 只覆盖带标签的稳定运行。`DomRange ⇒ Steady` 仍未判定（HS-F234、F252） |
| `HSConverge.STExt`（F254 推论里） | 两个状态必须同属一条执行 |

### 3. 附加安全策略（研究等级，不是 RFC 的强制）

| 条件 | 说明 |
|---|---|
| 两侧都在 `HFContext.Should` | 选定的合规研究等级 |
| `HSFinal.DomRange` 的状态码范围 | 既是 RFC 义务，也是本阶段选定的域收窄方式（`ExecBase ⊇ ExecRfc ⊇ ExecPolicy` 之外的一层） |

### 4. 当前证明方法依赖

| 条件 | 为什么只是方法 |
|---|---|
| 更早状态上的 `HFMulti.Framings` | 走到 `HSProjSeq.gs_build` 的唯一路。`HSResolve.dom_both_framings_no` 给出的是 **`DomBoth` 推不出它**；`DomRange` 更小，**不能仅凭域包含关系断言它也推不出**，这一条在 `DomRange` 上未判定 |
| `HSSides.ServerLayout` ＋ 文本非空 | 把状态表接到服务器字节流的方式 |
| 每条运行的 `Hcorr`（较早状态码是服务器自己的） | 现在逐运行兑现 |

## 三、哪些条件是排除 `Viol` 本身必需的

`HSPrefix.tail_noviol` 只要五项：`RResolve.Resolves0`、`RHccI.HCCI qok (strip o cpre)`、`RResolve.StatOK`、`RResolve.FinalOK`、`RResp5.Agree rokc (wv, rv)`。第二类与第四类里的条件都不在这五项之内，它们只是现在走到这五项的路。

## 四、末尾连接级 408 之外，还有哪些执行类别没有被覆盖？

按「服务器写出了什么」分类：

| 类别 | 覆盖情况 |
|---|---|
| A. 没有任何说 close 的响应（正常连接） | 由 `HSBoth.normal_proj_noviol` 在投影契约 `HSBoth.ProjObs` 下覆盖；**契约本身含响应归属**，所以这一类的域全称仍未闭合 |
| B. 连接级响应已写出，客户端**尚未归档** | 末尾没有记录，候选走普通路线 `RHccI.LRespI`；**未判定** |
| C. 连接级响应是 `Refused st`，`st ≠ 408` | **OPEN，未覆盖**，见下 |
| D. 较早响应里有 101 | **本轮已关闭（在目标子域内）**，见下 |
| E. 中间响应（1xx）、HEAD、CONNECT 升级、三条以上请求的流水线 | 形状条件允许，但没有实例；现有见证都是两条请求 |
| F. 客户端走 `K_skip`（拒绝并跳过）的执行 | 没有判定过 |

### 类别 D 已经关闭：101 进不了目标子域

HS-F235 审查（PR 825）的结论是 101 已由切换规则排除在此前的完整交换之外。本轮核对了这条结论，它确实关闭类别 D，而且 HF 里已经有现成的不变式：

- `HSFinal.no101_group` 给出：在稳定状态上，`S j < s_done s` 的每一组都没有 101。HSFinal 自己的注释写明它留下的是 `S j = s_done s` 那一例。
- 本轮 `HSConverge.said_close_last` 正好把**连接级那一组**钉在 `S i = s_done s` 上。于是 `j < i` 的每一组都满足 `S j < s_done s`，而 `RResolve.FinalOK` 只看 `j < i`。

这里要分清四样东西，`no101_earlier` 说的只是其中一样：

| 对象 | 本轮的结论 |
|---|---|
| 服务器**实际完成**的响应组（`s_said`，下标 `< s_done s`） | 较早的每一组都没有 101 |
| `vgroups s` 里**尚未完成**的那一组 | 不在结论内；`no101_group` 只覆盖 `S j < s_done s` |
| 客户端归档的响应（`c_got`） | 只在目标子域上经 `HSSides.ClientSeen` 与服务器的组对应；一般情形不对应 |
| 观察投影里的状态记录（`sts`、`RHccI.recs_at`） | 经 `HSSides.ServerLayout` 与 `Hcorr` 接到服务器的组 |

`HSConverge.no101_earlier` 给出：目标子域上每一条**较早的已完成响应**都不是 101；`HSConverge.no101_of_close` 把前提换成「服务器在第 `i` 组写出的某条响应说 close」，也就是 HF 写拒绝响应时自动满足的条件。由此 `HSConverge.dom_range_noviol_closed` 是 HS601–HS605 那条定理**去掉 101 前提**的版本，换上的 `S i = s_done s` 由 `said_close_last` 从协议给出；`HSConverge.after_noviol_closed` 是它在本线运行上的实例。

**结论**：类别 D 在目标子域内是空的，101 不再是这一支的证明义务，也不再登记为可能推翻主命题的方向。

### 类别 C：登记为 OPEN，移交 HS-VI（HS-F257）

服务器以非 408 的连接级拒绝结束的执行，本阶段**既不登记为协议安全性的负面证据，也不宣称它成立**。现有分析只说明：`RResolve.StatOK` 要求末尾那行是 408，`HSResolve.idled_is_408` 只覆盖 `Idled`，于是 408 例外用不上，而 `HSNeeded.tail_breaks_plain` 说普通路线必然失败。要据此下任何判定，还缺：

- 这类执行是否满足必要性定理要求的全部观察前提（观察形状、实例标签、请求序号、`WF` 条件）；
- `Refused` 在该执行中的实际来源与归属；
- 这条裁决是否对应一处独立的通信历史分歧。

这些依赖 HCC v1 对 `Resolves0`、`StatOK` 与连接级响应的特殊处理。既然 HCC-X 已成为下一阶段的候选，这一支转由 HS-VI 重新裁决。

## 五、距离 DomRange 的二值判定，剩下哪些不可替代的证明义务？

| 义务 | 性质 |
|---|---|
| 1. `RHccI.HCCI qok (strip o cpre)` 的运行侧 | 候选自己的性质，排除 `Viol` 必需 |
| 2. `RResp5.Agree rokc (wv, rv)` 的运行侧 | 候选自己的性质，排除 `Viol` 必需 |
| 3. `HFMulti.Framings` 的域全称，或一条不经过它的归属路线 | 当前方法的瓶颈；在 `DomRange` 上未判定 |
| 4. `HSSides.ClientSeen` 的域全称 | 执行范围限制；一般执行里客户端可以尚未读完 |
| 5. ~~`FinalOK` 的 101 条件~~ | **本轮已在目标子域上关闭**（`HSConverge.no101_earlier`） |
| 6. 非 `Idled` 的连接级响应（类别 C）的 `StatOK` 来源 | **OPEN**，移交 HS-VI |
| 7. `DomRange ⇒ Steady`（带标签的执行） | 执行范围限制 |

1 与 2 是排除 `Viol` 所必需的，3、4、7 不是——它们只是现在走到前五项义务的路。5 本轮已关闭。6 仍未判定，本阶段不把它算作指向 NO 的证据。

## 每个执行域的三项固定报告

本轮没有改变任何判定。

### `HSBoth.DomBoth`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomBoth, Safe(π(e))` | **NO** | 既有 |
| `∀e∈DomBoth, ¬Viol(π(e))` | **NO**（当前见证构造下） | `HSLow.dom_both_viol` |
| `∃e∈DomBoth, Gap(π(e))` | **YES** | `HSBoth.dom_both_safe_no` |

### `HSFinal.DomRange`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomRange, Safe(π(e))` | **NO** | `HSRegress.dom_range_safe_no`、`HSSides.dom_range_no_safe_faithful` |
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 条件形式 `HSNoViol.dom_range_noviol` 已有实例；未覆盖的类别只登记为 OPEN，不作为指向 NO 的证据 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

## HS-V-C 阶段冻结状态

| 命题 | 判定 |
|---|---|
| SD 1.0 请求方向安全，限定 `JRun` | **YES** |
| HCC v1 正常连接域全部 Safe | **YES** |
| `DomBoth` 全部 Safe | **NO** |
| `DomBoth` 全部排除 Viol，限定当前见证投影 | **NO** |
| `DomRange` 存在 Safe | **YES** |
| `DomRange` 存在 Gap | **YES** |
| `DomRange` 全部 Safe | **NO** |
| `DomRange` 全部排除 Viol | **OPEN** |
| 已关闭执行上的条件性排除 Viol | **YES** |
| 目标子域中较早响应出现 101 | **NO**（不可达） |
| 完整 RFC 合规执行全部安全 | **OPEN** |

042 保留为异常输入上的过强判定候选，交 SD-II 继续审查。HCC v1 自此转为回归基线，不再以消除它全部特有证明义务为研究目标；下一阶段 HS-VI 迁移至 HCC-X v0.1。

## 判定 Resolves0 与 FinalOK 时缺的前提是否为排除 Viol 所必需

`Resolves0` 与 `FinalOK` 本身必需（`HSNeeded.tail_viol_without_resolves`）。`FinalOK` 原先缺的 101 条件**是必需的**——没有它，一条 101 的较早响应就会让 `FinalOK` 不成立——而本轮已证它在目标子域内不可达，于是这一项不再是待补的前提。`Resolves0` 缺的前提（`Framings`、更早状态的 `reads`、`STRun`）**不是必需的**，只是当前方法的路。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`said_close_last` 与 `tail_shape_from_close`：说 close 的那一组是服务器完成的最后一组，并且归档了它的客户端已不在 `reads` 里。于是目标子域的两项形状条件都是 HF 自己规则的后果，而不是这条研究线挑出来的切片。`no101_earlier` 与 `no101_of_close`：目标子域上每一条较早的已完成响应都不是 101。`strun_ext` 与 `after_ext`：带标签的运行可以由两状态之间的步关系延伸，本线的两个状态确实同属一条执行。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResolve.FinalOK` 的 101 条件，在目标子域上。HS601–HS605 还把它当显式前提（`HSNoViol.after_no101` 只对本线运行成立），本轮由 `HSFinal.no101_group` 加 `said_close_last` 推出，于是 `dom_range_noviol_closed` 不再需要它。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

三项固定判定没有改变。类别 D（101）由候选线索改判为**在目标子域内不可达**；类别 C 按 F257 登记为 OPEN，不再作为指向 NO 的线索。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

见第五节。按优先级：`HCCI(strip)` 与 `Agree` 的运行侧（给出 YES 必需的两项）、`Framings` 与 `ClientSeen` 的域全称、`DomRange ⇒ Steady`、类别 C 的裁决。其中类别 C 与非 408 拒绝的安全意义移交 HS-VI 在 HCC-X 下重新裁决。

## 本轮的定理

`theories/HSConverge.v`（新增）：`said_close_last`、`said_close_last_run`、`tail_shape_from_close`、`converge_witness`、`after_tail_shape`、`no101_earlier`、`no101_of_close`、`dom_range_noviol_closed`、`after_noviol_closed`、`strun_ext`、`dom_range_noviol_step`、`after_ext`、`after_noviol_step`，以及两状态之间的运行关系 `HSConverge.STExt`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 2081 -->
