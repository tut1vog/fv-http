# HS-V-C 第二十四轮：在客户端关闭之前走完运行级路线（HS591–HS595）

> 本轮内容尚未经用户评审，**待用户验收**。

## 本轮要解决的障碍

上一轮交出的运行级条件定理 `HSCond.dom_range_tail_iff` 要求 `HFClientConn.reads k`，而目标子域的末状态上客户端已经关闭：`HSAfter.ak8` 的 `c_mode` 是 `MClosed`。评审（HS-F251）要求先把这件事判定清楚，再按「把证明放到最终归档之前」的路线重做。

本轮按这条路线做完了，新文件是 `theories/HSPre.v`。HSAfter.v、HSCond.v 以及其他既有文件一个字都没有改。

## 一、障碍不是这两条见证的偶然（HS591）

先把三个问题分开，这是评审点名要分的。

| 问题 | 判定 | 依据 |
|---|---|---|
| 1. 当前两条见证的末状态是否不满足 `reads`？ | **YES，已证** | `HSPre.after_not_reads`、`HSPre.low_not_reads` |
| 2. 目标形状的运行是否都不满足 `reads`？ | **YES，已证**（归档里有一条说 close 的响应就不满足） | `HSPre.told_not_reads`、`HSPre.final_close_not_reads` |
| 3. `dom_range_tail_iff` 的完整前提是否存在实例？ | **仍 OPEN** | 本轮改走另一条路线，没有去构造它 |

问题 2 的一般结论值得单独看。`HFClientConn.KInv` 的 `ki_told` 在每条客户端运行的每个状态上都成立：归档里只要有一条 `says_close` 的响应，客户端就在 `MClosed` 或 `MSwitched`。于是

```
told_not_reads : KInv c k -> In (i, r) (c_got k) -> says_close (rsp_fields r) = true -> ~ reads k
```

而 HF 自己写拒绝响应的规则 `HFServerConn.bare_refusal` 产出的就是带 `connection: close` 的 408。配合 `final_close_not_reads`——客户端只要以 `CClose` 收下一条终响应，它走到的状态就同时持有那条记录并且在 `reads` 之外——可以说：**对这一形状的每条运行，持有末尾记录的状态都在 `reads` 之外**，不是这两条见证的偶然。

所以不是「绕过」障碍，而是这条障碍本身说明：运行级论证只能在更早的状态上读归档。

## 二、最终归档之前的那个状态（HS592–HS594）

`HSAfter.after_run` 只把运行建到 `ak8`，`ak7` 只活在那条证明里面。本轮把运行重放到 `ak7`，让两个状态都带着自己的标签：

```
after_pre_run : STRun cl2 origin_idle l_pre (ak7, as7 []) /                STRun cl2 origin_idle l_after (ak8, as7 [])
```

其中 `l_pre` 是 `l_after` 去掉末尾那条记录事件，`l_after = l_pre ++ [JRec 1 ...]`（`l_after_pre`）。空闲方法取空方法，因为 HS593 需要 `HFMulti.Framings`，而 `HSCond.answers_for_nil` 正好允许服务器为空方法作答。

`ak7` 上：`reads ak7`（`c_mode = MSend`）、`c_owner ak7 = 1`、`s_done (as7 []) = 2`、`Framings ak7 (as7 [])`。于是 `HSProjSeq.gs_build` 和 `HSResolve.prefix_tables` 在这里都能用。

本轮最该看的一条是 `after_gtab`：

```
after_gtab : exists gtab, inst_at gtab 0 <> [] /\ recs_at (ic_ev l_pre) 0 = inst_at gtab 0
                          /\ gtab = [(sp200, Some 0)]
```

请求 0 的来源表**不是手写的**：`gs_build` 按服务器自己写出的字节把那一组铺开，`prefix_tables` 说它与客户端自己的记录逐项相等，再由 `length gs = 1` 定死它只能是 `[(sp200, Some 0)]`——也就是 HS516 当初手写进 `HSAfter.oafter` 的那一项。手写的那张表现在有了来自运行的依据。

最后一步保持较早序号的归档，是一条一般引理：

```
recs_keep_below : j <> i -> recs_at (ic_ev (l ++ [JRec i a e])) j = recs_at (ic_ev l) j
```

服务器那边这一步根本没动（最后一步是客户端步，`as7 []` 不变），所以服务器的组表与 `s_done` 自然保持。

## 三、在最终状态重建 Resolves0（HS595）

把 `HSResolve.resolves_of_run` 的装配部分抽出来，来源表作为输入而不是当场建出来——`resolves_of_table` 里没有任何一处看客户端的模式。再由 `resolves_pre_run` 把更早状态建出的表喂进去：

```
resolves_pre_run :
  (* 更早的状态：reads 只在这里被要求 *)
  STRun c d l0 (k0, s0) -> Framings k0 s0 -> reads k0 ->
  i <= c_owner k0 -> i <= s_done s0 -> ic_ev l0 = cpre ->
  (* 运行结束的状态：对它的模式不作任何要求 *)
  STRun c d l (k, s) -> i = length (ir_of k s) -> i < length (iw_of k) ->
  length (got_of i (c_got k)) = 1 -> ic_ev l = cpre ++ [(i, sp)] ->
  exists gtab, ... /\ (forall o, ... -> Resolves0 o true cpre i sp)
```

这就是评审要的形式：**`reads` 只问更早的状态，不再问最终状态**。

在这条 200 后接连接级 408 的运行上，每一项前提都已兑现，结论是

```
after_resolves_run : Resolves0 (oafter (qvf cx g gq)) true [(0, sp200)] 1 sp408
```

与 `HSAfter.after_resolves` 同一个陈述，区别只在来源：那一条是对手写观察做计算，这一条来自运行。`after_cond_run` 把上一轮的条件安全定理在这条运行上重新实例化一遍，`Resolves0` 换成运行给出的那一条，其余不变。

## 验收要求的对照

评审给 HS591–HS595 的验收要求是「至少在现有 200 后接 408 的完整执行上成功实例化」。`after_resolves_run` 和 `after_cond_run` 就是在那条完整执行上的实例化，`reads` 不再出现在末状态的要求里。

## 仍然诚实保留的部分

- 问题 3（`dom_range_tail_iff` 完整前提的非空性）没有判定。本轮没有去构造它，因为 `resolves_pre_run` 已经不需要末状态的 `reads`；那条定理作为组合定理保留。
- `resolves_pre_run` 仍要求更早状态上的 `HFMulti.Framings`，域给不出这一条（`HSResolve.dom_both_framings_no`），这条运行上则成立。
- 这里兑现的只是五项义务里的 `Resolves0`，而且只在末尾是连接级 408 的那一类执行上；别的执行类别的覆盖情况仍未说明。
- `after_gtab` 给的是请求 0 这一项的来源，不是任意执行的统一忠实投影（HS-F244、HS-F248 仍未关闭）。

## 每个执行域的三项固定报告

本轮没有改变任何判定。

### `HSBoth.DomBoth`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomBoth, Safe(π(e))` | **NO** | 既有 |
| `∀e∈DomBoth, ¬Viol(π(e))` | **NO**（当前见证构造下） | `HSLow.dom_both_viol` ＋ `HSLayout.viol_witness_layout` |
| `∃e∈DomBoth, Gap(π(e))` | **YES** | `HSBoth.dom_both_safe_no` |

### `HSFinal.DomRange`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomRange, Safe(π(e))` | **NO** | `HSRegress.dom_range_safe_no` |
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 首要命题；本轮只动了它条件形式里的一项前提 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

## Resolves0 与 FinalOK 的前提是否为排除 Viol 所必需

`Resolves0` 是 `HCCv1` 的 408 例外本身的条件，排除 `Viol` 必须经过它（`HSPrefix.tail_safe` 的第一项），所以本轮兑现的这一项是必需的。`resolves_pre_run` 额外要的 `Framings` 与更早状态的 `reads` 则**不是**排除 `Viol` 所必需的前提，而是当前证明方法的条件：它们只是走到 `gs_build` 的路。`FinalOK` 本轮没有改动，其 101 条件的状态与上一轮相同。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

两件。其一，`told_not_reads`：客户端归档里只要有一条说 close 的响应，它就不在 `reads` 里——这是对每条客户端运行的每个状态的陈述，来自 `HFClientConn.KInv` 自己的 `ki_told`。其二，`after_pre_run`：这条运行在最终归档之前的状态与它的标签，以及该状态上的 `Framings` 与 `reads`。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResolve.Resolves0`。它此前在这条运行上只能由手写观察计算得到（`HSAfter.after_resolves`），现在由运行本身给出（`after_resolves_run`），且不再要求末状态满足 `reads`（`resolves_pre_run`）。顺带把请求 0 的来源表从手写项变成运行给出的项（`after_gtab`）。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有改变任何域上的三项判定。改变的是 HS-F251 三个问题中前两个的判定：问题 1 与问题 2 现在都是 YES 且已证明，问题 3 仍 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `resolves_pre_run` 的 `Framings`：沿 `HSPath` 的参数化路线去掉它。
2. `HSLayout.LayoutOk` 的域全称（`StatOK`、`FunR`、投影忠实性都归在这一条）。
3. `RHccI.HCCI qok (strip o cpre)` 的运行侧。
4. 结论右边七项完备性条件里 `RResp5.Agree` 的运行侧。
5. `FinalOK` 剩下的 101 条件。
6. 末尾连接级 408 之外的执行类别。

## 本轮的定理

`theories/HSPre.v`（新增）：`closed_not_reads`、`told_not_reads`、`r408_says_close`、`after_not_reads`、`low_not_reads`、`l_after_pre`、`after_pre_run`、`ak7_reads`、`ak7_owner`、`as7_done`、`pre_ic`、`after_framings`、`after_gtab`、`ic_ev_snoc_rec`、`recs_keep_below`、`after_keeps_below`、`resolves_of_table`、`resolves_pre_run`、`after_got1`、`after_resolves_run`、`final_close_not_reads`、`after_cond_run`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 2034 -->
