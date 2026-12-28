# HS-VI-A 第二轮：HCC-X 要的视图，以及 HCC v1 的视图给不了什么（HS616–HS620）

> 本轮内容尚未经用户评审，**待用户验收**。

接 HS611–HS615。新文件 `theories/HSXViews.v`，**既有文件里只改本研究线自己的报告与入口文档源**；HCC-X 的候选文件一个字未改。

## 一、HS616：HCC v1 的响应视图在 HCC-X 下永远判不出 Safe

这是本轮第一条、也是最该先说的结论。HS611–HS615 的观察用的是 HCC v1 的响应视图（`RResp5.rview`，经 `XOneH1B.HR` 转成候选的视图）。而 HCC v1 判响应只看状态码、方法、角色、分界与关闭，**不带字段、正文与尾部字段**：

```coq
hr_unknown : h1f (HR v) = None /\ h1c (HR v) = None /\ h1tr (HR v) = None
hr_not_full : ~ XOneH1B.hfull (XOneH1B.HR v)
```

而 `XOneH1B.HComplete` 要 `XOne.Evidence`，`Evidence` 要 `Full`，`Full` 要每一条视图 `hfull`。于是：

```coq
v1_views_not_safe : In x (br (hr o)) -> bval x = HR v -> ~ XOneH1B.HSafe o
```

**任何一次响应读取的视图取自 HCC v1 的观察，都不可能被判 Safe**，与那条执行做了什么无关。这不是某条见证的毛病，而是两套安全定义的差别：迁移必须从协议自己的记录重新造视图，不能复用 HCC v1 的。

这是 HCC v1 与 HCC-X 的第一条实质差异，登记在第六节的差异表里。

## 二、HS617：HF 自己的记录给得出的视图

HF 的 `Response.response` 本来就带 `rsp_fields`、`rsp_body`、`rsp_trailers`。于是：

| 视图 | 用在哪 | 内容 |
|---|---|---|
| `HSXViews.rsp_hv_known` | 服务器读到了请求的那一组，以及客户端这一侧（客户端总知道方法） | 角色、状态文本、字段、正文、尾部字段、方法、分界 `HSRview.bnd_of`、关闭 |
| `HSXViews.rsp_hv_conn` | 服务器没读到请求的那一组 | 同上但**不带方法**，分界取写方自己的字节长度 |

- `rsp_hv_known_full`（要 `bnd_of m r <> None`）、`rsp_hv_conn_full`：两者都满足 `XOneH1B.hfull`，所以完整性这一关不再是定义上过不去；
- `rsp_hv_known_meth`：`XOneH1B.MethFull` 只在有交换号的行上要方法，而连接级的行没有交换号（HS613 的 `srv_writes_conn_key`）；
- `rsp_hv_known_final`、`rsp_hv_conn_final`：候选读出的「终响应」与 HF 的 `interim` 一致；
- `rsp_hv_conn_known_ok`：服务器的连接级视图与客户端的视图在 `XOneH1B.hok` 下一致——服务器不知道方法这一项由 `agree` 放过，分界要两侧算出同一个值，这是一条**实打实的前提**，不是自动成立的。

记录本身与视图无关：`HSXViews.takes_of`、`HSXViews.writes_of` 以视图函数为参数，`cl_takes_as_takes_of`、`srv_writes_as_writes_of` 说明 HS611–HS615 的记录就是它们取 HCC v1 视图的实例，`takes_of_shape`、`writes_of_shape` 说明换视图不动区间与键。

## 三、HS618：良构性的一般判据

```coq
xobs_wf_crit : bp (hq o) = None -> bp (hr o) = None ->
  map bkey (bw (hq o)) = map Some (seq 0 n1) -> map bkey (br (hq o)) = map Some (seq 0 n2) ->
  map fst (hcq o) = seq 0 n1 -> map fst (hcr o) = seq 0 n1 ->
  map fst (hsq o) = seq 0 n2 -> map fst (hsr o) = seq 0 n2 ->
  XOne.WF (XOneH1B.xone o)
```

值得注意的是它**完全不读响应方向**（除了「没有部分读取」）：候选的 `XOne.WF` 只在请求方向上谈交换。所以换响应视图不会改变任何良构性结论，这也是上一节那条差异只落在完整性上、不落在良构性上的原因。

## 四、HS619：第一份真实 HF 执行的 HCC-X 观察

取 HS516 的那条执行：一次交换以 200 作答，随后连接自己的 408，客户端把它归档在请求 1 名下并关闭。

| 观察 | 响应视图 | 良构 |
|---|---|---|
| `HSXViews.after_xf` | HF 自己的记录（`rsp_hv_known`／`rsp_hv_conn`） | `after_xf_wf`：`XOneH1B.HWF` |
| `HSXViews.after_x1` | HCC v1 的视图（`XOneH1B.HR`） | `after_x1_wf`：`XOneH1B.HWF` |

两者只有两张响应记录不同，良构性的证明一字不差（都走 `xobs_wf_crit` 加 `HSAfter.seq_two`／`HSSafe6.seq_one`）。`after_x1_not_safe` 是第一节那条一般结论在这条执行上的实例。

四个记录完整性标志在这两份观察里都取 `true`，客户端看到关闭取 `true`，组件划分取 `[]`，两侧来源标签都是 `FromHF`——按 HS615 的登记，这五项是外部论证，不是从状态算出来的。

## 五、HS620：408 例外在 H1 条款下的条件

HCC v1 在这条执行上要 `RResolve.Resolves0`（HS521）；HCC-X 的 H1 实例有自己的条款 `XOneH1B.Res408`，要求更细：

```coq
after_xf_res408 : XOneH1B.Res408 (after_xf cx g) 1
```

兑现的十七项里值得单独说的三项：

- **两侧对 408 的视图必须一致**（`hok`）：服务器那一侧不知道方法，`agree` 放过；但分界要两侧算出同一个值，本例是 `bnd_of (req_method gq) r408 = Some (Len (length (rsp_body r408)))`，由 `rsp_hv_conn_known_ok` 接上。
- **这次读取必须是客户端的最后一次**，且它的区间不等于此前任何一次读取的区间。
- **每个更早的交换都要有自己的终响应**：本例是请求 0 的那条 200，`hfinal` 为真。

同时 `after_xf_misattr` 如实给出：客户端那次归档在候选眼里**确实是一次 `XOne.Misattr`**——408 是为「没有交换」写的，却被读作请求 1 的响应。所以这条执行的裁决不取决于这次归属本身，而取决于**去掉那次读取之后的观察是否仍然一致**（`XOneH1B.res408_consistent`）。那一步归 HS621–HS625。

## 六、HCC v1 与 HCC-X 的差异（本轮已证的部分）

| 项目 | HCC v1 | HCC-X v0.1（H1 实例） | 依据 |
|---|---|---|---|
| 响应视图的完整性 | 不要字段、正文、尾部字段 | 要（`hfull`） | `hr_not_full`、`rsp_hv_known_full` |
| 用 HCC v1 的视图能否判 Safe | 可以（`HSAfter.after_safe`） | **永远不能** | `v1_views_not_safe` |
| 良构性读哪一侧 | 四张表都读 | 只读请求方向（外加没有部分读取） | `xobs_wf_crit` |
| 部分读取 | 由 `RResp5.IpOK` 约束区间 | 只要存在就判不出 Safe | `XOneH1B.partial_not_safe`、`HSXObs.x1_partial_not_safe` |
| 连接级 408 的例外 | `Resolves0`＋`StatOK`＋`FinalOK` | `Res408`，另加两侧视图一致与「这是最后一次读取」 | `after_xf_res408` |
| 连接级响应的方法 | `rv_conn` 不带方法 | 同样不带，且 `MethFull` 只对有交换号的行要 | `rsp_hv_known_meth`、`HSXObs.srv_view_meth` |

## 每个执行域的三项固定报告

本轮没有改变任何判定。

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO**（取 HCC v1 视图时） | `v1_views_not_safe`：任何一条带响应读取的执行，取 v1 视图都判不出 Safe |
| `∀e, ¬HViol(π_X(e))` | **OPEN** | 本轮只到 `Res408`，`strip` 之后的一致性未证 |
| `∃e, HSafe(π_X(e))` | **OPEN** | 要等 HS621–HS625 的一致性与完成性 |
| `∃e, HGap(π_X(e))` | **OPEN** | 同上（`after_x1` 已知 `~HSafe`，但还要排除 `HConflict` 才能定为 Gap） |

### `HSFinal.DomRange`（HCC v1，回归基线）

判定按 HS-V-C 的冻结表保持不变。

## 四个问题

**1. 本轮新证明了 HTTP 协议本身的什么性质？**

严格说，本轮证明的多数是**安全定义之间**的性质，不是协议的性质：`hr_not_full` 与 `v1_views_not_safe` 说的是 HCC v1 的观察在 HCC-X 下的命运。协议那一侧新增的是：HF 的响应记录足以给出候选要的全部视图分量（`rsp_hv_known_full`、`rsp_hv_conn_full`），以及这条真实执行上 `Res408` 的十七项条件都由执行本身兑现（`after_xf_res408`）。

**2. 这些性质消除了 HCC-X 的哪一项实际安全义务？**

`XOne.Full`（完整性里最吃视图的一项）在构造层面消除——只要视图从 HF 的响应记录造；`XOneH1B.MethFull` 的连接级那一半；以及这条执行上的 `Res408`。剩下 `XOneH1B.HConflict0 (strip o)`、`XOne.Finished` 与两张记录的完整性标志。

**3. 是否改变了某个执行域上的 YES、NO 或 OPEN？**

新增一条 NO：取 HCC v1 视图的 H1 观察，`∀e, HSafe` 为 NO（而且是定义层面的 NO，不是某条执行的反例）。HCC v1 的判定没有变化。

**4. 是否发现安全定义或协议形式化存在需要其他分支处理的问题？**

一项，交 SD-II：`XOneH1B.Res408` 要求两侧对那条 408 的视图在 `hok` 下一致，其中**分界**要两侧算出同一个值。服务器写连接级响应时没有方法，所以它算分界只能按自己的字节；客户端按方法与状态算。本例两者相等，但这不是定义保证的，而是这条响应恰好带 `Content-Length` 的结果。请 SD-II 裁决：连接级响应的分界证据应当由谁给出，两侧算法不同是否应当算作一次冲突。

## HS-F260 整改：真实执行与这份观察的对应

按评审要求补上最小的对应证明，并把仍然缺的那一项如实降级。

| 评审要求 | 本轮给出的 |
|---|---|
| 运行中的 `m` 对所提取的记录没有影响，或提供对应的具体运行 | **给出具体运行**。`HSAfter.answers_nil` 证明空输入时 `HFDuplex.AnswersFor [] []`，于是 `HSAfter.after_run` 从 `exists m, STRun …(ak8, as7 m)` 改成 `STRun cl2 origin_idle l_after (ak8, as7 [])`，正好就是 `after_xf` 所用的那个状态 |
| 手工提供的响应列表与实际执行记录一致 | `after_said`：观察里的响应来自服务器自己的 `s_said`，逐组相同；`after_out`：手工给的两段文本拼起来就是服务器写出的字节 `s_out`；`after_ok3_octets`、`after_t408_octets`：每段文本确实是对应那条响应的八位组形式 |
| 完整性标志有对应的执行事实依据 | `after_buffers`：运行结束时两侧都没有未读或未写的字节（`s_in`、`s_left`、`c_in`、`c_left` 全为空），`s_done` 等于 `s_said` 的组数。这是标志背后的执行事实，**但不是标志被执行强迫取这个值的证明** |

因此本轮的定位按评审的措辞降级并保留在判定表里：**这是一条可达执行，加上在它末状态上手工装配的观察**，还不是统一执行投影上的存在性。`XOneH1B.hobs` 的那几个标志是观察自己声明的字段，上面的引理只说明执行与所声明的值一致。

关于 SD-II 的 V-15（原始字节坐标与规范化坐标混用）：本观察用的是这条运行的原始通信字节坐标。请求区间来自 `HSProjReq.qspan`，它切的是客户端实际写出的 `c_out`；响应区间来自 `HSLayout.spans_of`，取的文本由 `after_out` 证明就是服务器实际写出的字节。没有使用重新序列化的长度。

## 本轮的定理

`theories/HSXViews.v`（新增）：`hr_not_full`、`hr_unknown`、`v1_views_not_safe`、`rsp_hv_known_full`、`rsp_hv_conn_full`、`rsp_hv_known_meth`、`rsp_hv_known_final`、`rsp_hv_conn_final`、`rsp_hv_known_ok`、`rsp_hv_conn_known_ok`、`cl_takes_as_takes_of`、`srv_writes_as_writes_of`、`takes_of_shape`、`writes_of_shape`、`xobs_wf_crit`、`qrows_spans`、`after_sent`、`after_sread`、`after_xf_wf`、`after_x1_wf`、`after_x1_not_safe`、`after_xf_br`、`after_xf_bw`、`after_cmeth`、`after_xf_res408`、`after_xf_misattr`；HS-F260 整改新增 `after_said`、`after_out`、`after_ok3_octets`、`after_t408_octets`、`after_buffers`，另在 `theories/HSAfter.v` 新增 `answers_nil` 并把 `after_run` 改成具体运行。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXObs HSXViews = 2155 -->
