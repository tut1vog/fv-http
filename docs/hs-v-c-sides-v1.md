# HS-V-C 第二十五轮：把投影的接缝一侧一侧分开（HS596–HS600）

> 本轮内容尚未经用户评审，**待用户验收**。

本轮做评审点名的四项整改：HS-F247、HS-F249、HS-F250、HS-F248。新文件 `theories/HSSides.v`，既有文件一个字未改。

## HS-F247：否定结论保留执行与观察的关系

`HSRegress.dom_range_no_safe_universal` 的形式是 `∃e∈DomRange, ¬∀o, Safe(o)`，观察与执行之间没有显式关系。按评审的建议直接复用旧定理、把执行域加强到 `DomRange`、保留原有投影条件：

```
dom_range_no_safe_faithful : exists m,
  DomRange cl2 origin_idle (ok4, os3 m) [...] /\
  (forall o xs b sts wv rv,
     RHccI.iw o = Some (map (vrow (qvf cxh g)) (iw_of ok4)) -> ~ HCCv1.Safe (one o xs b sts wv rv))
```

写方自己的请求（`iw_of ok4`）决定这条陈述说的是哪些观察，这正是 `HSBoth.dom_both_no_safe_universal` 保留的那层对应关系。

## HS-F249：`StatOK` 不再依赖客户端状态

评审的判断是对的：`HSSeam.layout_statok` 的证明只用到 `LayoutOk` 的第五条（`sts = table_of ts (concat (s_said s))`），客户端是否收全、是否归档全部响应对结论没有作用。本轮把依赖关系按层摆开：

| 定理 | 需要什么 |
|---|---|
| `table_span_status` | 只要「状态表＝服务器响应的区间表」与区间非空 |
| `server_span_status`、`server_statok`、`server_funr` | 只要 `ServerLayout`（服务器那三条） |
| `server_layout_sound` | 只要 `ServerLayout`，结论只谈服务器自己的流 |

```
ServerLayout meth s ts sts :=
  concat ts = s_out s
  /\ Forall2 (fun t r => exists en, RspOctets rstrict meth t r en) ts (concat (s_said s))
  /\ sts = table_of ts (concat (s_said s))
```

于是评审要的形式成立：`ServerLayout(s) ∧ 末尾那行是 408 ⇒ StatOK sts sp`（`server_statok`），**不含客户端的任何执行状态**。两条见证上都有实例（`after_statok_server`、`low42_statok_server`）。

## HS-F248：`LayoutOk` 不是忠实投影的定义

把 `LayoutOk` 拆成它真正的两块，并给后一块起了名字，让它以「假设」的身份出现：

```
ClientSeen k s := c_all k = s_out s /\ map snd (c_got k) = concat (s_said s)

layout_split : LayoutOk meth k s ts sts <-> ServerLayout meth s ts sts /\ ClientSeen k s
```

`ClientSeen` 在本线两条运行上成立（`after_client_seen`、`low42_client_seen`），**但它是这两条运行的事实，不是关于一般执行的定理**：直接拿 `LayoutOk` 当一般安全定理的执行域，会提前排除尚未收全、部分归档或两侧记录有差异的运行。这一点现在由定义的名字本身说清楚。

关于「所有响应共用一个 `meth`」：`ServerLayoutQ` 按位置取方法，

```
ServerLayoutQ fm s ts sts :=
  concat ts = s_out s
  /\ (forall n t r, nth_error ts n = Some t -> nth_error (concat (s_said s)) n = Some r ->
        exists en, RspOctets rstrict (fm n) t r en)
  /\ sts = table_of ts (concat (s_said s))
```

`server_layout_q` 说共用一个方法是它的常值情形，`server_q_sound` 与 `server_q_statok` 是推广后的结论。状态表的函数性本来就不看方法，所以混合方法的流水线上状态码那一侧不受影响。

## HS-F250：接缝的两侧

评审指出 `HSSeam.inst_at_seam` 作为抽象列表引理成立，但把它解释成目标连接级 408 的接缝不准确：服务器给的实例标签是 `None`，所以请求序号 `i` 上的 `inst_at` **不增长**，增长的是客户端的 `recs_at`。本轮按这个分法分别证明。

```
seam_tables : (forall j, inst_at (g0 ++ [(sp, None)]) j = inst_at g0 j)
           /\ recs_at (ce0 ++ [(i, sp)]) i = recs_at ce0 i ++ [sp]
           /\ (forall j, j <> i -> recs_at (ce0 ++ [(i, sp)]) j = recs_at ce0 j)
```

客户端那一侧从运行自己的标签给出：`recs_grow_at : recs_at (ic_ev (l ++ [JRec i a e])) i = recs_at (ic_ev l) i ++ [(a, e)]`。

服务器那一侧现在是**一般定理**，不是对某条运行的计算：

```
idled_no_inst : map snd g = tags_srv s -> nth_error (s_log s) j = Some (Idled mm) -> inst_at g j = []
```

任何以服务器自己的标签（`HSDomRun.tags_srv`）为标签的表，在一个不是「服务器读到的请求」的条目序号上都没有实例——因为 `tag_at` 只在 `Took` 条目上给出 `Some`，且只在该条目自己的位置上给出。`after_seam_sides` 把两侧落到 200 后接 408 那条运行上：`s_log` 在序号 1 上是 `Idled`，所以 `inst_at (ig (oafter v)) 1 = []`，而 `recs_at (ic_ev l_after) 1 = [sp408]`、`recs_at (ic_ev l_pre) 1 = []`。

F242 与 F250 由此一并处理：需要的两条陈述分别成立，而且来源分明——前者来自服务器加的是 `None` 标签，后者来自客户端归档。

## 投影条件的登记

评审要求「分别登记已证明的投影条件和当前仍需假设的条件」。

| 分量 | 状态 | 依据 |
|---|---|---|
| 写方标签表 `ig` 的标签 | **已证来自服务器日志** | `HSDomRun.after_ig_tags`、`HSLow.low_ig_tags` |
| 请求 0 的来源表 | **已证来自运行** | `HSPre.after_gtab` |
| 状态表的状态码 | **已证来自服务器响应** | `after_sources`、`low42_sources` 第四项 |
| 两侧视图的结束决定 | **已证各自来自本侧** | `HSDomRun.after_views_from_sides`、`HSLow.low_views_from_sides` |
| 视图里的方法 | **已证来自客户端自己发的请求** | `*_methods_from_client` |
| 记录表 `ic` | **已证来自运行自己的标签** | `HSAfter.after_ic`、`HSLow.low_ic` |
| 服务器区间布局 | **已证** | `ServerLayout` ＋ `server_layout_sound` |
| 客户端已收全、已归档全部响应 | **仍是假设** | `ClientSeen`，两条运行上成立，一般执行上未证 |
| 双端视图来源与对应的统一陈述 | **仍未闭合** | HS-F244、HS-F248 的剩余部分 |

`after_sources` 与 `low42_sources` 是这张表的形式化版本：正反两条见证的每个分量，连同「客户端那一侧仍是假设」，写在同一条定理里。这也让 HS-F243 对 042 的定性保持诚实——它的 `HCCv1.Viol` 不是手写投影的产物。

## 每个执行域的三项固定报告

本轮没有改变任何判定。

### `HSBoth.DomBoth`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomBoth, Safe(π(e))` | **NO** | 既有 |
| `∀e∈DomBoth, ¬Viol(π(e))` | **NO**（当前见证构造下） | `HSLow.dom_both_viol` ＋ `low42_sources` |
| `∃e∈DomBoth, Gap(π(e))` | **YES** | `HSBoth.dom_both_safe_no` |

### `HSFinal.DomRange`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomRange, Safe(π(e))` | **NO** | `HSRegress.dom_range_safe_no`，本轮补上保留投影条件的形式 `dom_range_no_safe_faithful` |
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 首要命题 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

## 判定 Resolves0 与 FinalOK 时缺的前提是否为排除 Viol 所必需

`StatOK` 是 `HSPrefix.tail_safe` 的第三项，排除 `Viol` 必须经过它；本轮把它的来源收窄到只依赖服务器，所以**它缺的前提少了一条**（客户端状态不再需要）。`ClientSeen` 不是排除 `Viol` 所必需的前提，而是当前把区间表接到客户端流上的方法所需要的；`StatOK` 本身已经不需要它了。`Resolves0` 与 `FinalOK` 本轮未改动。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

`idled_no_inst`：任何以服务器自己的标签为标签的表，在不是「服务器读到的请求」的条目序号上没有实例。这是对服务器日志与标签表的一般陈述，不是对某条运行的计算。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

`RResolve.StatOK` 与 `RHop5.FunR` 对客户端执行状态的依赖（`server_statok`、`server_funr` 只要 `ServerLayout`）。另外把 `LayoutOk` 拆成服务器侧与客户端侧，使剩余的假设只剩 `ClientSeen` 一条，并给出按位置取方法的推广 `ServerLayoutQ`。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。`∀e∈DomRange, Safe` 的 NO 本轮补上了保留投影条件的形式，判定本身不变。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. `ClientSeen` 的域全称（客户端收全与归档全部响应）。
2. `HSPre.resolves_pre_run` 的 `Framings`。
3. `RHccI.HCCI qok (strip o cpre)` 的运行侧。
4. `RResp5.Agree` 的运行侧。
5. `FinalOK` 剩下的 101 条件。
6. 末尾连接级 408 之外的执行类别。

## 本轮的定理

`theories/HSSides.v`（新增）：`dom_range_no_safe_faithful`、`layout_split`、`layout_server`、`server_layout_sound`、`table_span_status`、`server_span_status`、`server_statok`、`server_funr`、`after_server_layout`、`low42_server_layout`、`after_statok_server`、`low42_statok_server`、`server_layout_q`、`server_q_sound`、`server_q_statok`、`seam_tables`、`recs_grow_at`、`idled_no_inst`、`after_seam_sides`、`after_client_seen`、`low42_client_seen`、`after_sources`、`low42_sources`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 2057 -->
