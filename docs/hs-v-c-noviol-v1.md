# HS-V-C 第二十六轮：条件性排除 Viol，一条有实例的定理（HS601–HS605）

> 本轮内容尚未经用户评审，**待用户验收**。

评审给这一组的要求是：优先证 `¬Viol`，不要求完整的 `Safe` 等价定理，目标形式是 `DomRange(e) ∧ C(e) ⇒ ¬Viol(π(e))`，`C` 必须明确分类，并且至少提供一条满足全部前提的真实 HF 执行，同时写明哪些前提仍直接包含 HCC 性质。本轮按这条要求做完了，新文件 `theories/HSNoViol.v`。

## 为什么 `¬Viol` 比 `Safe` 便宜

`HSPrefix.tail_noviol` 早就把这件事说清楚了：排除 `HCCv1.Viol` 只要五项——`RResolve.Resolves0`、`RHccI.HCCI qok (strip o cpre)`、`RResolve.StatOK`、`RResolve.FinalOK`、`RResp5.Agree`——**不要任何完整性条件，也不要 `RHccI.ObsWF`、`HSPrefix.OneTail`、`RHop5.FunR`**。本轮就是把这五项按 HS591–HS600 找到的最窄来源各自接到运行上。

| 义务 | 本轮的来源 | 还要什么 |
|---|---|---|
| `Resolves0` | `HSPre.resolves_pre_run` | `reads` 只问最终归档之前的状态 |
| `StatOK` | `HSSides.server_statok` | 只要服务器自己的布局 |
| `FinalOK` | 本轮 `finalok_pre_range` | `reads` 同样只问更早的状态 |
| `HCCI qok (strip o cpre)` | **仍是显式前提** | 这是候选对历史的判断，不是协议义务 |
| `Agree rokc (wv, rv)` | **仍是显式前提** | 这是两端对每条响应视图的一致，不是协议义务 |

## `FinalOK` 也搬到了更早的状态

`HSFinal.finalok_of_run_range` 要 `reads k`。但 `FinalOK cpre i sts` 只谈 `cpre` 与状态表，根本不谈运行结束的状态——它读的归档正是更早那个状态已经有的那份。于是

```
finalok_pre_run : STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 ->
                  i <= c_owner k0 -> ic_ev l0 = cpre -> … -> FinalOK cpre i sts
```

`finalok_pre_range` 再把状态码范围那一半接到 `HSFinal.DomRange` 上（最后一步是客户端步，服务器的组没有变，这一点作为显式前提 `vgroups s0 = vgroups s` 写在定理里）。

## 主定理

```
dom_range_noviol :
  DomRange c d (k, s) ss ->                                  (* 域 *)
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 ->     (* 更早状态 *)
  i <= c_owner k0 -> i <= s_done s0 -> ic_ev l0 = cpre -> vgroups s0 = vgroups s ->
  STRun c d l (k, s) ->                                      (* 末状态：只要形状 *)
  i = length (ir_of k s) -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 -> ic_ev l = cpre ++ [(i, sp)] ->
  ServerLayout meth s ts sts -> Forall (fun t => t <> []) ts ->
  nth_error sts n = Some (sp, 408) ->
  (FinalOK 还需要的两条) ->
  exists gtab, forall o, (o 的五条等式) ->
    RHccI.HCCI qok (strip o cpre) -> Agree rokc (wv, rv) ->
    ~ HCCv1.Viol (one o [] true sts wv rv)
```

## `C` 的分类

| 分类 | 条件 |
|---|---|
| **已由协议域保证** | 每条响应状态码在 100–599（`DomRange`）；两侧都在 `HFContext.Should` |
| **需要证明的执行形状** | 连接级响应是最后一条记录，记在服务器读过的请求之后的那个序号上：`i = length (ir_of k s)`、`i < length (iw_of k)`、`length (got_of i (c_got k)) = 1`、`ic_ev l = cpre ++ [(i, sp)]` |
| **可选安全策略** | 本定理**不要** `HSClose.CloseOn408`，也不要 `RefRefusals.plainly`；`Should` 这一级是选定的合规研究等级 |
| **当前证明技术限制** | 更早状态上的 `HFMulti.Framings` 与 `SORead.STRun`（后者即 `HFMulti.Steady`，见下）、`ServerLayout`、文本非空、`vgroups s0 = vgroups s` |
| **仍直接包含 HCC 性质** | `RHccI.HCCI qok (strip o cpre)`、`RResp5.Agree rokc (wv, rv)` |

关于 `Steady`（HS-F252）：`SORead.STRun ⇒ HFMulti.Steady`（`SORead.strun_steady`），而本定理两处都要 `STRun`，所以**它仍然隐含要求 `Steady`**，这一点登记在上表的「当前证明技术限制」一行里。`DomRange` 能否给出这条带标签的执行仍是独立问题。

## 前提是可满足的

`after_dom_range_noviol` 是把 `dom_range_noviol` 应用到 200 后接连接级 408 那条运行上，**十八项前提逐条兑现**。为此本轮把 `HSDomRun.after_path` 的路径按空闲方法＝空方法重放了一遍（`after_path_nil`、`after_dom_range_nil`），因为域成员资格与 `HSPre.after_pre_run` 必须说的是同一条运行，而 `Framings` 要求空闲方法不是 HEAD。HSDomRun.v 本身未改。

裁决本身：

```
after_noviol : ~ HCCv1.Viol (one (oafter (qvf cx g gq)) [] true sts_after wv_after rv_after)
```

五项来源分别是 `HSPre.after_resolves_run`（运行给出的 `Resolves0`）、`HSAfter.after_strip`、`HSSides.after_statok_server`（只依赖服务器）、本轮的 `after_finalok_pre`、`HSDomRun.after_agree`。

## 每个执行域的三项固定报告

本轮没有改变任何判定。首要命题 `∀e∈DomRange, ¬Viol(π(e))` 仍是 **OPEN**：本轮给的是它的条件形式，而 `C` 里仍有两项是 HCC 自己的性质。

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
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 本轮给出条件形式 `dom_range_noviol`，并有满足全部前提的实例 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

## 判定 Resolves0 与 FinalOK 时缺的前提是否为排除 Viol 所必需

`Resolves0`、`StatOK`、`FinalOK` 三项本身都是排除 `Viol` 所必需的（`HSNeeded.tail_viol_without_resolves` 说整包必需，`tail_noviol` 说这五项够用）。它们**各自缺的前提**则分两类：`DomRange` 给的状态码范围是必需的（没有它 `FinalOK` 不成立，`HSResolve.final_status_needs_range` 给了反例）；而 `Framings`、更早状态的 `reads`、`ServerLayout`、`vgroups s0 = vgroups s` 都只是当前走到这三项的方法所需，不是排除 `Viol` 本身所必需。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`finalok_pre_run`：`FinalOK` 只读更早状态已经有的那份归档，所以运行结束的状态不进入它。另外把 HS516 的路径按空闲方法＝空方法重放，得到 `after_path_nil` 与 `after_dom_range_nil`，使域成员资格与 `HSPre.after_pre_run` 说的是同一条运行。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResolve.FinalOK` 对末状态 `reads` 的依赖。连同前两轮，五项义务里 `Resolves0`、`StatOK`、`FinalOK` 三项现在都不再要求末状态可读，`FunR` 由服务器布局给出，只剩 `HCCI(strip)` 与 `Agree` 两项是候选自己的性质。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。首要命题仍是 OPEN。改变的是它条件形式的质量：`C` 里不再有「末状态可读」这类无法满足的条件，并且有一条真实执行满足全部前提。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `RHccI.HCCI qok (strip o cpre)` 的运行侧——现在是两项 HCC 性质前提之一。
2. `RResp5.Agree` 的运行侧——另一项。
3. 更早状态上的 `HFMulti.Framings`（域给不出）。
4. `HSSides.ClientSeen` 的域全称。
5. `FinalOK` 剩下的 101 条件（本轮仍作显式前提 `after_no101`，一般情形未证）。
6. 末尾连接级 408 之外的执行类别。

## 本轮的定理

`theories/HSNoViol.v`（新增）：`finalok_pre_run`、`finalok_pre_range`、`dom_range_noviol`、`after_path_nil`、`after_dom_range_nil`、`after_vgroups`、`after_corr`、`after_no101`、`after_dom_range_noviol`、`after_finalok_pre`、`after_noviol`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 2068 -->
