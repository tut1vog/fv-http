# HS-V-C 第二十一轮：区间布局，正反见证共用一套构造（HS571–HS575）

> 本轮内容尚未经用户评审，**待用户验收**。

## 本轮做了什么

HS-F231、F233、F244 指的是同一条缝：观察里的区间是手写的，没有定理说服务器写出的字节真的落在那些区间上。本轮把这条缝在本线的两条运行上闭合，并且是**同一套构造**同时覆盖正面见证（判 `Safe`）和负面见证（判 `Viol`）。

`theories/HSLayout.v` 定义 `LayoutOk`，它说「一张区间表是某条运行的布局」要满足五件事：

| 条件 | 含义 |
|---|---|
| `concat ts = s_out s` | 这些文本按顺序接起来，正好是服务器写出的全部字节 |
| `c_all k = s_out s` | 客户端收到的就是同一串字节 |
| `map snd (c_got k) = concat (s_said s)` | 客户端归档的响应就是服务器自己记下的那些 |
| `Forall2 (fun t r => exists en, RspOctets rstrict meth t r en) ts (concat (s_said s))` | 每段文本都是同一位置那条响应的一个序列化 |
| `sts = table_of ts (concat (s_said s))` | 区间表就是把这些文本依次铺开得到的区间，配上那些响应各自的状态码 |

`HSLayout.layout_sound` 是它换来的东西：

```
Theorem layout_sound meth k s ts sts (L : LayoutOk meth k s ts sts) :
  forall n a e st, nth_error sts n = Some ((a, e), st) ->
  exists t r, nth_error ts n = Some t
           /\ nth_error (concat (s_said s)) n = Some r
           /\ seg a e (s_out s) = t
           /\ seg a e (c_all k) = t
           /\ (exists en, RspOctets rstrict meth t r en)
           /\ st = rsp_status r.
```

也就是：表里的每一行，那个区间从**两侧各自的字节流**里切出来的，正好是第 n 条响应的文本；而挂在这个区间上的状态码，就是那条响应自己的状态码。区间不再是「看上去对」，它是被切出来的。

`seg a e u := firstn (e - a) (skipn a u)` 是按下标切字节，`spans_from` 把文本依次铺开（`HSLayout.spans_cover` 证明铺出来的区间互不重叠、首尾相接，每个区间切出的就是对应那段文本）。

## 正反见证共用一套构造

| 定理 | 运行 | 裁决 |
|---|---|---|
| `HSLayout.after_layout` | 200 后接连接级 408 | `HCCv1.Safe` |
| `HSLayout.low_layout` | 第一条响应参数化（只要 RFC 写方把它的字节读回成该响应） | 取决于参数 |
| `HSLayout.low42_layout` | 上一行用 042 实例化 | `HCCv1.Viol` |

两条打包定理就是 HS571–HS575 的验收：

- `HSLayout.safe_witness_layout`：那条运行在 `HSFinal.DomRange` 内、满足 `LayoutOk`、观察的 `ig` 区间就是布局表的区间、裁决是 `Safe`。
- `HSLayout.viol_witness_layout`：042 那条运行在 `HSBoth.DomBoth` 内、满足**同一个** `LayoutOk`、观察的 `ig` 区间也是布局表的区间、裁决是 `Viol`。

`HSLayout.after_ig_layout` 与 `HSLayout.low_ig_layout` 是把观察里 HCC v1 真正裁决的那张区间表（`ig`）与布局表对上的两行。

## 还缺什么

说清楚本轮**没有**做到的：

- `LayoutOk` 是对本线这两族运行证明的，不是对任意 `DomBoth`／`DomRange` 执行证明的。要做到后者，需要一个从运行直接算出区间表的函数，并证明它在整个执行域上都满足 `LayoutOk`——也就是 `HSProjSeq.tables_of_run` 那一支，本轮没有动。
- `c_all k = s_out s` 在这两条运行上是事实，不是一般定理。一般情况下它是「客户端确实收到了服务器写出的那些字节」这一条投递假设，HF 的模型里有自己的表达，本轮没有把它接上。
- 区间与**请求**一侧的对应（`ic`／`inst_at`）仍按 HS-F237、F241、F242 的清单留着。

所以准确的登记是：F231／F233 对**本线的两条见证**已闭合，对执行域全称仍未闭合；而 HS-F244 要求的两层判定里，第一层（当前见证构造下）现在有了比上一轮更强的支撑——区间不再只是「按两侧状态写出来的」，而是「从两侧字节流里切出来的」。

## 每个执行域的三项固定报告

本轮没有改变任何一行的判定。

### `HSBoth.DomBoth`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomBoth, Safe(π(e))` | **NO** | 既有 |
| `∀e∈DomBoth, ¬Viol(π(e))` | **NO** | `HSLow.dom_both_viol`，本轮补上布局（`HSLayout.viol_witness_layout`） |
| `∃e∈DomBoth, Gap(π(e))` | **YES** | `HSBoth.dom_both_safe_no` |

### `HSFinal.DomRange`

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomRange, Safe(π(e))` | **NO** | `HSRegress.dom_range_safe_no` |
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 首要命题；042 见证不在此域（`HSRegress.low42_not_range`） |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

另外：`∃e∈DomRange, Safe(π(e))` 为 **YES**（`HSRegress.dom_range_safe`，本轮补上布局 `HSLayout.safe_witness_layout`）。

## 四个问题

**1. 本轮从 HF 协议执行本身新增证明了什么？**

两条运行里，服务器写出的字节流可以被切成若干段，每一段都是它自己记下的那条响应的一个合规序列化（`RspOctets`），而客户端收到的是同一串字节、归档的是同一批响应（`HSLayout.after_layout`、`HSLayout.low_layout`）。这是对执行本身的陈述，不涉及 HCC。

**2. 本轮消除了 HCC 的哪一项具体证明义务？**

没有消除 HCC 的义务，消除的是**投影一侧**的一项义务：HCC v1 裁决所用的区间表，现在有定理说它的每一行都从执行的字节流里切得出来（`HSLayout.layout_sound`），不再是读出来的。这项义务此前是正反两个结论共同的前提。

**3. 本轮是否改变了任何安全命题的 YES/NO/OPEN 判定？**

没有。本轮加强的是已有判定的依据，不改判定本身。首要命题（`DomRange` 上全部排除 `Viol`）仍是 OPEN。

**4. 距离协议自身的 HCC 安全判定还剩哪些直接障碍？**

1. 把 `LayoutOk` 从「这两条运行」推到「执行域全称」：需要从运行算出区间表的函数，即 `HSProjSeq.tables_of_run` 一支，并在 `DomRange` 上证明它满足 `LayoutOk`。
2. `RefRefusals.plainly` 与 `HFMulti.Steady` 在 `DomRange` 与目标子域上的地位。
3. `RResolve.FinalOK` 里剩下的 101 条件（`S j = s_done s` 那一例）。
4. `RResolve.StatOK` 的执行层全称证明。
5. HS-F237、F241、F242：两次分解之间的标签前缀关系与 `inst_at` 的前提收窄。

## 本轮的定理

`theories/HSLayout.v`（新增）：`seg`、`skipn_prefix`、`firstn_prefix`、`seg_mid`、`spans_from`、`spans_of`、`table_of`、`nth_error_combine`、`forall2_nth`、`nth_error_map_some`、`spans_from_nth`、`concat_split`、`spans_cover`、`LayoutOk`、`layout_sound`、`r408_octets`、`after_layout`、`low_layout`、`low42_layout`、`after_ig_layout`、`low_ig_layout`、`safe_witness_layout`、`viol_witness_layout`。

HF 的文件没有改动，其他研究线的文件也没有改动。HCC v1 与冻结定义都没有改动。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSConn HSCons HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSend HSShould HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab = 1987 -->
