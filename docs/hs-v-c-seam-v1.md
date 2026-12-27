# HS-V-C 第二十二轮：两条接缝与 `StatOK`（HS581–HS585）

> 本轮内容尚未经用户评审，**待用户验收**。

## 三件事

本轮处理 HS-F241、HS-F242，并把 `RResolve.StatOK` 从「还要靠归属」变成「只要有布局」。全部在新文件 `theories/HSSeam.v`，HF 的文件与其他研究线的文件都没有改动，已合入 main 的 `theories/HSBrief.v`、`theories/HSSplit.v`、`theories/HSPair.v` 也一个字没改——需要加强的地方是重新证一份，不是改旧的。

## HS-F241：分解要带着标签前缀

`HSPair.split_both` 交出两个状态和它们的先后，但陈述里只有状态。要对同一条原始执行的标签继续推理，必须知道两段的标签列表是原来那条的前缀。

`HSSeam.LPre a b := firstn (length a) b = a`，配 `lpre_refl`、`lpre_snoc`、`lpre_len`、`lpre_trans`、`lpre_step` 五条基本性质。

两条基础分解各重证一份，带上前缀：

- `HSSeam.run_split_before_idle_pre`（对应 `HSBrief.run_split_before_idle`）
- `HSSeam.run_split_last_record_pre`（对应 `HSSplit.run_split_last_record`）

然后是本轮的 F241 结论：

```
Theorem split_both_pre c d l b lg mm cpre i sp :
  STRun c d l b -> s_log (snd b) = lg ++ [Idled mm] -> ic_ev l = cpre ++ [(i, sp)] ->
  exists lA bA lB bB,
    STRun c d lA bA /\ STRun c d lB bB /\ JRun c d bA bB /\ JRun c d bB b /\
    LPre lA lB /\ LPre lB l /\
    ((s_log (snd bA) = lg /\ ic_ev lB = cpre) \/ (ic_ev lA = cpre /\ s_log (snd bB) = lg)).
```

证明就是 `split_both` 的那次归纳，每一步多带一个前缀分量：用归纳假设的那几支由 `lpre_step` 延长，直接构造的那两支由 `lpre_snoc` 给出。两种次序里哪一支成立仍是析取——这一条本轮没有判定。

## HS-F242：前提只放在它成立的地方

`HSPair.inst_at_same` 要求两份观察在**所有**序号上 `recs_at = inst_at`。连接级 408 正好填在末尾那个序号上，那里等式不成立，所以这个前提本身就过强。

- `HSSeam.inst_at_same_lt`：前提只要 `j < i`，结论也只在 `j < i`。这正是裁决要用的那一段。
- `HSSeam.inst_at_at_i`：在 `i` 本身，两张表不是「无关」，而是差一个区间——`inst_at g i = inst_at g0 i ++ [sp]`（由 `HSSeam.recs_at_snoc_same`）。
- `HSSeam.inst_at_seam`：两条合起来，`j <= i` 的前提给出「下面相等、末尾多一个，而那一个就是连接自己的响应」。

这样 HS-F237 里 `strip_hcci` 要求的「逐序号相等」就分成了两段：`j < i` 由 `inst_at_same_lt` 给出，`j = i` 由 `inst_at_at_i` 定量描述。原来那条路会在末尾序号上撞回 F228 指出的问题。

## `RResolve.StatOK`：不再需要归属

`StatOK rst sp` 说「记在末尾区间 `sp` 上的状态码都是 408」。那个「都」正是归属回潮的地方：原则上可以有两行带同一个区间却带不同状态码。

在一张布局表里不可能——只要没有哪条响应写成零字节，区间的起点就严格递增：

- `HSSeam.spans_from_start`、`HSSeam.spans_from_start_inj`：同一个起点只能来自同一个下标。
- `HSSeam.layout_span_status`：满足 `HSLayout.LayoutOk` 且文本都非空时，**区间决定状态码**。
- `HSSeam.layout_statok`：于是 `StatOK` 只要「末尾区间那一行是 408」就成立，不再要求任何关于记录被归在哪个序号下的条件。

两条实例说明它不是空的：`HSSeam.after_statok_layout`（200 后接 408 的运行）与 `HSSeam.low42_statok`（042 那条运行）。

**这里的「全称」是什么意思，要说清楚**：`layout_statok` 对所有满足 `LayoutOk` 且文本非空的运行与表成立，这比逐条运行强；但它还不是对 `HSFinal.DomRange` 全称，因为「该域里每条执行都满足 `LayoutOk`」还没有证（需要从运行算出区间表的函数，即 `HSProjSeq.tables_of_run` 一支）。所以 `StatOK` 的剩余缺口从「归属」变成了「`LayoutOk` 的域全称」，和投影忠实性的剩余缺口合并成了同一条。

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
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 首要命题 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

一条执行被两条接缝切开时，两段的标签列表确实是原来那条的前缀（`HSSeam.split_both_pre`）。这是对执行本身的陈述，和观察无关。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResolve.StatOK`。在布局表上它不再需要任何归属条件（`HSSeam.layout_statok`），只要末尾区间那一行是 408。另外把 `inst_at` 逐序号相等这项义务拆成了可证的两段（`HSSeam.inst_at_seam`）。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。首要命题仍是 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `HSLayout.LayoutOk` 的域全称：现在 `StatOK` 与投影忠实性都归到这一条上，它是下一步最值钱的目标。
2. `RefRefusals.plainly` 与 `HFMulti.Steady` 在 `HSFinal.DomRange` 上的地位。
3. `RResolve.FinalOK` 里剩下的 101 条件（`S j = s_done s` 那一例）。
4. 两次分解的两种次序里哪一支成立（仍是析取）。
5. `RResp5.Agree` 的运行侧。

## 本轮的定理

`theories/HSSeam.v`（新增）：`LPre`、`lpre_refl`、`lpre_snoc`、`lpre_len`、`lpre_trans`、`lpre_step`、`run_split_before_idle_pre`、`run_split_last_record_pre`、`split_both_pre`、`recs_at_snoc_same`、`inst_at_same_lt`、`inst_at_at_i`、`inst_at_seam`、`spans_from_start`、`spans_from_start_inj`、`nth_error_combine_rev`、`layout_span_status`、`layout_statok`、`after_statok_layout`、`low42_statok`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 2006 -->
