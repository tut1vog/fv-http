# HS-V-C 第二十七轮：主命题收敛审查（HS606–HS610）

> 本轮内容尚未经用户评审，**待用户验收**。

本轮按评审列的五问作答。新文件 `theories/HSConverge.v` 只放需要证明的那一部分，其余是本报告的结论。

## 一、运行级条件安全定理是否已经具有非空实例？

分三种形式回答，因为它们的非空性不同。

| 形式 | 是否有满足全部前提的实例 |
|---|---|
| `HSNoViol.dom_range_noviol`（条件性排除 `Viol`） | **YES**：`HSNoViol.after_dom_range_noviol`，十八项前提逐条兑现 |
| `HSCond.layout_tail_iff`（布局级 `Safe` 等价） | **YES**：`HSCond.after_cond`、`HSPre.after_cond_run` |
| `HSCond.dom_range_tail_iff`（运行级 `Safe` 等价） | **仍无**：它要末状态满足 `reads`，而 HS591 已证那在这一形状上不可能 |

`HSConverge.converge_witness` 把第一行的内容收在一条定理里：一条 `HSFinal.DomRange` 的执行，带自己的标签，`Resolves0` 来自运行、`StatOK` 只依赖服务器、`FinalOK` 只问更早的状态，裁决是 `¬HCCv1.Viol`。

所以评审最看重的那条——「第一条真正能在已关闭的 HF 执行上实例化、并直接推出 HCC v1 排除 Viol 的条件安全定理」——现在有了。但要注意它排除的是 `Viol`，不是给出 `Safe`，而且前提里仍有两项是 HCC 自己的性质。

## 二、哪些附加条件来自协议本身？

| 条件 | 来源 |
|---|---|
| 每条响应状态码在 100–599 | RFC 9110 §15；`HSFinal.DomRange` 写在域里 |
| 两侧都在 `HFContext.Should` | 选定的合规研究等级（是研究边界，不是 RFC 的强制） |
| **连接级响应位于末尾** | **本轮已证来自 HF 自己的规则**：`HSConverge.said_close_last`——说 close 的那一组是服务器完成的最后一组（`HFServerConn.close_said_closes`），而 HF 写拒绝响应的规则 `HFServerConn.bare_refusal` 产出的就是带 `connection: close` 的响应 |
| **客户端在末状态已关闭** | **本轮已证来自 HF 自己的规则**：`HSPre.told_not_reads`，归档里有说 close 的响应就不在 `reads` 里 |
| 连接级 `Idled` 条目的响应恰是一条 408 | `HSResolve.idled_is_408`（`HFServerConn.Replied` 对 `Idled` 不给选择） |

`HSConverge.tail_shape_from_close` 把中间两条合成一条：凡是客户端归档了一条说 close 的响应、而服务器在第 `i` 组写出它的运行，那一组就是服务器完成的最后一组，并且客户端已不在 `reads` 里。**这说明目标子域的形状不是为了方便挑出来的切片**，`after_tail_shape` 在本线的运行上把这三项读了出来。

## 三、哪些条件仅源于现有证明方法？

| 条件 | 为什么只是方法 |
|---|---|
| 更早状态上的 `HFMulti.Framings` | 走到 `HSProjSeq.gs_build` 的唯一路；域给不出（`HSResolve.dom_both_framings_no`） |
| `SORead.STRun`（隐含 `HFMulti.Steady`，`SORead.strun_steady`） | 带标签的运行是现在读归档的方式；`DomRange ⇒ Steady` 未判定（HS-F234、F252） |
| `HSSides.ServerLayout` ＋ 文本非空 | 把状态表接到服务器字节流的方式 |
| `vgroups s0 = vgroups s` | 因为最后一步是客户端步；一般情形要单独说 |
| `HSSides.ClientSeen` | 客户端收全与归档全部响应，两条运行上的事实 |
| `FinalOK` 的 101 条件（`HSNoViol.after_no101`） | 只对本线的运行证过，一般情形未证——见第四节 |
| 每条运行的 `Hcorr`（较早状态码是服务器自己的） | 现在逐运行兑现 |

## 四、末尾连接级 408 之外，还有哪些执行类别没有被覆盖？

这是本轮最该读的一节。按「服务器写出了什么」分类：

| 类别 | 覆盖情况 |
|---|---|
| A. 没有任何说 close 的响应（正常连接） | 由 `HSBoth.normal_proj_noviol` 在投影契约 `HSBoth.ProjObs` 下覆盖；**契约本身含响应归属**，所以这一类的域全称仍未闭合 |
| B. 连接级响应已写出，客户端**尚未归档** | 末尾没有记录，候选走普通路线 `RHccI.LRespI`；**未判定** |
| C. 连接级响应是 `Refused st`，`st ≠ 408` | `said_close_last` 同样把它放在末尾，但 `RResolve.StatOK` 要求末尾那行是 408，`HSResolve.idled_is_408` 只覆盖 `Idled`。于是 408 例外用不上，而 `HSNeeded.tail_breaks_plain` 说普通路线必然失败——**这一类是实在的覆盖缺口，而且方向上指向 `Viol`** |
| D. 较早响应里有 101 | **本轮已关闭（在目标子域内）**：见下一节 |
| E. 中间响应（1xx）、HEAD、CONNECT 升级、三条以上请求的流水线 | 形状条件允许，但没有实例；现有见证都是两条请求 |
| F. 客户端走 `K_skip`（拒绝并跳过）的执行 | 没有判定过 |

### 类别 D 已经关闭：101 进不了目标子域

HS-F235 审查（PR 825）的结论是 101 已由切换规则排除在此前的完整交换之外。本轮核对了这条结论，它确实关闭类别 D，而且 HF 里已经有现成的不变式：

- `HSFinal.no101_group` 给出：在稳定状态上，`S j < s_done s` 的每一组都没有 101。HSFinal 自己的注释写明它留下的是 `S j = s_done s` 那一例。
- 本轮 `said_close_last` 正好把**连接级那一组**钉在 `S i = s_done s` 上。于是 `j < i` 的每一组都满足 `S j < s_done s`，而 `RResolve.FinalOK` 只看 `j < i`。

所以 `HSConverge.no101_earlier` 给出：目标子域上**每一条较早响应都不是 101**；`no101_of_close` 把前提换成「服务器在第 `i` 组写出的某条响应说 close」，也就是 HF 写拒绝响应时自动满足的条件。由此 `dom_range_noviol_closed` 是 HS601–HS605 那条定理**去掉 101 前提**的版本，换上的 `S i = s_done s` 由 `said_close_last` 从协议给出；`after_noviol_closed` 是它在本线运行上的实例，新前提由 `after_tail_shape` 兑现。

**结论**：类别 D 在目标子域内是空的，101 不再是这一支的证明义务。101 的缺口只剩在目标子域之外（类别 A、B 那样的执行，而那些执行本来就不走 `FinalOK` 这条路）。

类别 C 仍然是一条值得优先追的线索：它在 `DomRange` 里、不被状态码范围排除，而且指向 `Viol`。**本轮不宣称它成立**——还要构造一条服务器以非 408 拒绝结束、客户端归档了那条响应的合法执行。按项目口径，这一条作为「异常输入上的过强判定候选」的新线索登记，交 SD-II 与 HF 审查。

## 五、距离 DomRange 的二值判定，剩下哪些不可替代的证明义务？

| 义务 | 性质 |
|---|---|
| 1. `RHccI.HCCI qok (strip o cpre)` 的运行侧 | 候选自己的性质，排除 `Viol` 必需 |
| 2. `RResp5.Agree rokc (wv, rv)` 的运行侧 | 候选自己的性质，排除 `Viol` 必需 |
| 3. `HFMulti.Framings` 的域全称，或一条不经过它的归属路线 | 当前方法的瓶颈；域给不出 |
| 4. `HSSides.ClientSeen` 的域全称 | 当前方法 |
| 5. ~~`FinalOK` 的 101 条件~~ | **本轮已在目标子域上关闭**（`HSConverge.no101_earlier`） |
| 6. 非 `Idled` 的连接级响应（类别 C）的 `StatOK` 来源 | **可能直接给出 NO** |
| 7. `DomRange ⇒ Steady`（带标签的执行） | 当前方法 |

1 与 2 是排除 `Viol` 所必需的，3、4、7 不是——它们只是现在走到前五项义务的路。6 既在必需的一侧，又可能把判定翻成 NO。5 本轮已关闭。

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
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 条件形式 `HSNoViol.dom_range_noviol` 已有实例；类别 C 与 D 是指向 NO 的两条线索 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

## 判定 Resolves0 与 FinalOK 时缺的前提是否为排除 Viol 所必需

`Resolves0` 与 `FinalOK` 本身必需（`HSNeeded.tail_viol_without_resolves`）。`FinalOK` 缺的 101 条件**是必需的**：没有它，一条 101 的较早响应就会让 `FinalOK` 不成立，而域不排除 101。`Resolves0` 缺的前提（`Framings`、更早状态的 `reads`、`STRun`）**不是必需的**，只是当前方法的路。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`said_close_last` 与 `tail_shape_from_close`：说 close 的那一组是服务器完成的最后一组，并且归档了它的客户端已不在 `reads` 里。于是目标子域的两项形状条件都是 HF 自己规则的后果，而不是这条研究线挑出来的切片。另外 `no101_earlier` 与 `no101_of_close`：目标子域上每一条较早响应都不是 101。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResolve.FinalOK` 的 101 条件，在目标子域上。HS601–HS605 还把它当显式前提（`HSNoViol.after_no101` 只对本线运行成立），本轮由 `HSFinal.no101_group` 加 `said_close_last` 推出，于是 `dom_range_noviol_closed` 不再需要它。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变三项判定。类别 D（101）由 YES 的候选线索改判为**在目标子域内为空**，类别 C 仍是指向 NO 的候选线索。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

见第五节。按优先级：类别 C 的构造（可能直接给出 NO）、`HCCI(strip)` 与 `Agree` 的运行侧（给出 YES 必需的两项）、`Framings` 与 `ClientSeen` 的域全称、`DomRange ⇒ Steady`。

## 本轮的定理

`theories/HSConverge.v`（新增）：`said_close_last`、`said_close_last_run`、`tail_shape_from_close`、`converge_witness`、`after_tail_shape`、`no101_earlier`、`no101_of_close`、`dom_range_noviol_closed`、`after_noviol_closed`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 2077 -->
