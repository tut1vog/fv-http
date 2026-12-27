# HS-V-C 第二十三轮：一条条件安全定理，条件分了类（HS586–HS590）

> 本轮内容尚未经用户评审，**待用户验收**。

## 为什么是条件定理

首要命题——`HSFinal.DomRange` 上全部排除 `HCCv1.Viol`——仍然是 OPEN。本轮按评审给的退一步要求，交一条**直接量化执行**的条件安全定理，并把剩下的每一项条件都摆在明面上、分好类。

`theories/HSCond.v` 的 `dom_range_tail_iff`：给定一条在 `DomRange` 里、日志以连接级 408 结尾的执行，以及它的区间表就是这条运行的布局，则对任何按两侧状态建出的观察，

```
HCCv1.Safe (one o [] true sts wv rv)
  <->  ConnWF ... /\ EndWF ... /\ StatOne ... /\ Views ... /\ ConnFull ...
       /\ (exists r, In (sp, r) wv /\ lfull r) /\ Agree rokc (wv, rv)
```

也就是说：`HSPrefix.tail_safe` 的五项义务里，**三项在定理内部就消掉了**。

| 义务 | 来源 |
|---|---|
| `RResolve.StatOK` | 布局（`HSSeam.layout_statok`），不再需要归属 |
| `RResolve.FinalOK` | 域的状态码范围（`HSFinal.finalok_of_run_range`） |
| `RHop5.FunR` | 布局（本轮新增 `HSCond.layout_funr`） |
| `RResolve.Resolves0` | 运行本身（`HSResolve.resolves_of_run`） |
| `RHccI.HCCI qok (strip o cpre)` | 仍是显式前提 |

## 条件分类

这是本轮最该看的一张表。

| 条件 | 分类 |
|---|---|
| 两侧都在 `HFContext.Should` | 当前选定的协议合规研究等级 |
| 每条响应状态码在 100–599 | **RFC 义务**（RFC 9110 §15） |
| `HSClose.CloseOn408` | 额外安全策略（配置的选择） |
| 日志以 `Idled` 结尾、`ic_ev l = cpre ++ [(i, sp)]` | 目标执行子域的形状 |
| `HSLayout.LayoutOk` ＋ 文本非空 | **证明技术条件**（投影是这条运行的布局） |
| `HFMulti.Framings` | **证明技术条件**，而且域给不出（`HSBoth.dom_both_framings_no`）；这条 200 运行满足它（`HSCond.ok3_framings`） |
| `reads k` 与几条序号形状条件 | 证明技术条件；**`reads k` 在目标子域的末状态上为假**，见下一节 |
| `RHccI.HCCI qok (strip o cpre)` | 候选判据对去掉末尾记录后的历史的判断 |
| 结论右边那七项 | 完备性条件，`Safe` 与它们等价 |

`Framings` 这一项要单独说：它**不是** RFC 义务，也不是域给得出的东西，而是现在这条证明路线对执行的额外要求。`HSPath` 已经给出了把它参数化的办法（`Pback`／`Pattrib` 两条律，`HSBrief` 的 `Brief` 是它的另一个实例），但 `HSResolve.resolves_of_run` 与 `HSFinal.finalok_of_run_range` 目前还是按 `Framings` 陈述的，所以这条定理也只能这么陈述。把那两条沿 `HSPath` 的路线重证，是下一轮最直接的活。

## 一个本轮查出来的障碍：`reads k`

想给 `dom_range_tail_iff` 找一条具体执行时，撞上了一件此前没写明的事。

`HSResolve.resolves_of_run` 要求 `HFClientConn.reads k`。本线关心的那种运行里，客户端**在同一步**里归档连接级 408 并关闭连接，所以在「末尾那条记录已经存在」的那个状态上，客户端是 `MClosed`，`reads` 为假（`reads k` 展开成 `c_mode k = MSend \/ c_mode k = MQuiet`）。

也就是说：**从运行推出 `Resolves0` 的那条路线，用不到目标执行子域的末状态上**。这不是本轮引入的限制，而是 `resolves_of_run` 一直带着的；此前各轮的见证都是直接手证 `Resolves0`（`HSAfter.after_resolves`），所以没有碰到。

两件可做的事，都记在下一轮：把 `resolves_of_run` 对关闭了的客户端重证一遍；或者把归档与关闭拆成两步的运行也纳入目标子域。

另外本轮顺手证了两件与 `Framings` 有关的事实，它们在上面那条路线修好之后立刻有用：`HSCond.answers_for_nil`（什么都没读到时服务器回答的方法是空方法 `AnswersFor [] []`）与 `HSCond.ok3_framings`（空方法不是 HEAD，所以那条 200 运行满足 `HFMulti.Framings`）。后者正是「`Framings` 域给不出」之外、这条具体运行**确实**满足它的证据。

## 第二种形式，以及它的具体执行

既然运行一侧的 `Resolves0` 暂时接不上，本轮同时给出 `HSCond.layout_tail_iff`：把 `Resolves0`、`FinalOK` 当作显式前提，只用布局消掉 `StatOK` 与 `FunR`。它**有**一条把每一项前提都给全的具体执行：

`HSCond.after_cond`——200 后接连接级 408 的那条运行，`ObsWF` 来自 `HSAfter.after_obswf`、`Resolves0` 来自 `HSAfter.after_resolves`、`HCCI(strip)` 来自 `HSAfter.after_strip`、`FinalOK` 来自 `HSDomRun.after_finalok`、`StatOK` 与 `FunR` 来自 `HSLayout.after_layout` 的布局，`OneTail` 当场算出来。

所以本轮交出的是：一条前提分好类、但暂时找不到实例的运行级条件定理，和一条前提分好类、而且有实例的布局级条件定理。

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
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 首要命题；本轮给出条件形式 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

## `Steady` 与 `plainly` 在新域上的地位

评审要求检查这两项。结论是**都还没判定**，本轮也没有新的证据：

- `HFMulti.Steady`：`JRun ⇒ Steady` 是 NO（既有反例），但那条反例在合规域外，所以 `DomRange ⇒ Steady` 仍要单独判（HS-F234）。本轮用的路线不经过 `Steady`，所以没有被迫去判它。
- `RefRefusals.plainly`：没有拒绝的运行上平凡（`HSOnce.idle_prefix_invs_norefusal`），`DomRange ⇒ plainly` 仍未判定（HS-F239）。本轮这条定理不要求 `plainly`。

这两项不在 `dom_range_tail_iff` 的前提里，是因为这条路线用的是 `resolves_of_run` 与布局，不是第二条归属路线。换句话说，它们现在只挡着另一条路线，不挡这一条。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

什么都没读到时服务器回答的方法是空方法（`HSCond.answers_for_nil`），由此那条 200 运行满足 `HFMulti.Framings`（`HSCond.ok3_framings`）。这是对执行本身的陈述。另外查明：目标子域的末状态上客户端已经关闭，所以 `reads k` 为假——这是 `resolves_of_run` 用不到那里的原因。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RHop5.FunR`（`HSCond.layout_funr`，由布局给出）。另外把 `StatOK`、`FinalOK`、`FunR`、`Resolves0` 四项一起装进了一条定理里，剩下的只有 `HCCI(strip)` 和右边那七项完备性条件。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。首要命题仍是 OPEN，本轮给的是它的条件形式。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. 把 `HSResolve.resolves_of_run` 与 `HSFinal.finalok_of_run_range` 沿 `HSPath` 的参数化路线重证，去掉 `Framings`。
2. `HSLayout.LayoutOk` 的域全称（现在 `StatOK`、`FunR`、投影忠实性都归到这一条）。
3. `RHccI.HCCI qok (strip o cpre)` 的运行侧。
4. 结论右边七项完备性条件里，`RResp5.Agree` 的运行侧仍是最大的一块。
5. `FinalOK` 剩下的 101 条件。

## 本轮的定理

`theories/HSCond.v`（新增）：`layout_funr`、`dom_range_tail_iff`、`answers_for_nil`、`ok3_framings`、`layout_tail_iff`、`after_cond`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 2012 -->
