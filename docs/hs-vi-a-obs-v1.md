# HS-VI-A 第一轮：把 HF 的真实 HTTP/1.1 执行接到 HCC-X v0.1（HS611–HS615）

> 本轮内容尚未经用户评审，**待用户验收**。

HS-V-C 判的是 HCC v1。本轮起判的是冻结的 HCC-X v0.1 研究候选（`docs/sd-ii-t-final.md`），HCC v1 转为回归基线。新文件 `theories/HSXObs.v`，**既有文件里只改本研究线自己的报告与入口文档源**。

## 一、HS611：固定单跳 H1 接口与依赖版本

| 部分 | 文件 | 本线使用的入口 |
|---|---|---|
| 一跳核心 HCC-X1 | `theories/XOne.v`、`theories/XOneView.v`、`theories/XOneDec.v` | `XOne.obs`、`XOne.WF`、`XOne.Conflict`、`XOne.Complete`、`XOne.Evidence` |
| H1 实例 | `theories/XOneH1B.v` | `XOneH1B.hobs`、`XOneH1B.HWF`、`XOneH1B.HConflict`、`XOneH1B.HComplete`，四类裁决 `XOneH1B.HSafe`／`HViol`／`HGap`／`HIll` |
| 冻结登记 | `evidence/sd-ii-t/hccx-v01.json`、`scripts/check-sd-ii-tfinal.py` | 候选五个文件的 SHA-256 |

本轮**一个候选文件都没有改**。`HSXObs.x1_verdicts`、`HSXObs.x1_safe_parts`、`HSXObs.x1_gap_parts` 把裁决的定义在本线重述一遍，候选那边一旦改动，这个文件就编译不过。

两跳接口（`XTwo`）本阶段不碰：按用户的分工，代理事务归 RT。

`XOneH1B.partial_not_safe` 值得先记下来：**只要任一方向留着一次部分读取，裁决就不可能是 `HSafe`**（`HSXObs.x1_partial_not_safe`）。所以 HS616 起的每条回归，都要说清楚那条 HF 执行是否留下部分读取。

## 二、HS612：客户端自己的记录

全部只读 `HFClientConn.cconn`：

| 记录 | 定义 | 来源 |
|---|---|---|
| 发出的请求 | `HSXObs.cl_writes` | `c_sent`（请求本身）、`HSProjReq.qspan`（客户端自己的区间，由 `c_out ++ c_left` 算出）、`HSOne.qvf`（视图） |
| 归档的响应 | `HSXObs.cl_takes` | `HSProjRead.ic_ev`（运行自己的标签给出每次读取的请求号与区间）、`c_got`（响应本身） |
| 响应答的方法 | `HSXObs.cmeth` | `c_sent`——客户端知道方法，因为请求是它写的 |
| 发送生命周期 | `HSXObs.cl_cq` | 请求区间是否已落在 `c_out` 内 |
| 接收生命周期 | `HSXObs.cl_cr` | `c_got` 里是否有该请求的终响应；没有而 `c_mode = MClosed` 则记为 `Aborted` |

忠实性：`HSXObs.cl_writes_faithful`（第 `j` 行的请求就是 `c_sent` 的第 `j` 条，区间是 `HSJoint.WriteSpan`），`HSXObs.cl_takes_faithful`（第 `n` 行就是 `c_got` 的第 `n` 条，键就是客户端当时归档用的请求号）。

**一处要点**：客户端把连接级 408 归档在某条请求名下，`cl_takes` 如实记成 `Some i`，不改成 `None`。在 HCC-X1 里这就是一次 `XOne.Misattr`，而 `XOneH1B.Res408` 正是为这种情形留的例外条款。HS617 的空闲 408 回归要走的就是这条。

## 三、HS613：服务器自己的记录，不预设两端一致

| 记录 | 定义 | 来源 |
|---|---|---|
| 写出的响应 | `HSXObs.srv_writes` | `s_said`（已完成的响应组）、`HSLayout.spans_of ts`（服务器自己输出的分段）、`HSDomRun.tag_at`（键来自服务器自己的日志） |
| 服务器的视图 | `HSXObs.srv_view` | 读到请求的组用 `HSRview.rv_of (req_method q)`；没读到的组用 `HSSafe6.rv_conn`，**不带方法** |
| 读取生命周期 | `HSXObs.srv_sq` | `s_log`、`s_mode`（`Bodying` 且是最后一条时仍在进行） |
| 写出生命周期 | `HSXObs.srv_sr` | `s_done` |
| 读到的请求 | `HSXObs.SrvReadRows`（关系） | `s_log` 的 `Took` 条目与 `HSJoint.ReadSpan`——服务器自己的 `Sequence` |

禁止预设两端一致这条要求，落在读取记录上：`ir_of` 之类的既有定义把服务器的读取区间直接取成客户端的 `qspan`。本轮不这么做。`SrvReadRows d s vf rows` 只说每一行必须由**服务器自己的** `ReadSpan` 证成；客户端的区间是否满足它，是一条定理而不是前提：

```coq
srv_reads_of_run : JRun c d jfresh (k, s) ->
  SrvReadRows d s (fun q => HQ (qvf cx g q)) (qrows (qspan k) 0 (took_prefix (s_log s)) …)
```

它的证明走 `HSJoint.conn_read_at`——HF 自己说服务器的读取就落在那些位置。**两端一致在这里是结论，不是输入。**

另外 `HSXObs.srv_writes_conn_key` 与 `HSXObs.srv_view_meth`：服务器为「没读到请求的那一组」写的响应，键是 `None`，视图里也没有方法。`XOneH1B.MethFull` 只对有键的行要方法，所以这两条正好对上。

## 四、HS614：字节区间作为实例身份的证据

H1 上消息实例的身份是写方输出里的位置 `(0, j)`，而一次读取的交付证据就是「区间与它相同的那条写出消息」（`XOneH1B.srcof`）。本轮给出这条查找的两面：

- `HSXObs.src_of_in`：读取的区间只要是某条写出消息的区间，就一定查得到证据，且证据指向的那条写出消息的区间正是它；
- `HSXObs.src_of_none`：查不到证据时，没有任何写出消息的区间等于它——这正是 `XOneH1B.Boundary` 要判的那种情形；
- `HSXObs.src_of_written`：证据给出的编号确实是写方记录里的一条。

所以候选判的归属，判的是字节指向的那条消息。

## 五、HS615：来源登记，以及 HF 给不出的信息

`HSXObs.hobs_of` 把观察装起来。**两个状态之后的每一个参数，都是 HF 的状态给不出的东西**：

| 参数 | 是什么 | 为什么 HF 给不出 | 打算怎么办 |
|---|---|---|---|
| `ts` | 服务器输出按响应切开的分段 | `s_out` 只是一条字节流，怎么切是读方的事 | HS616 从 `HSSides.ServerLayout` 取，它已经证明了 `concat ts = s_out s` |
| `qrd` | 服务器的读取记录 | `ReadSpan` 是关系，不是函数：服务器的读法由 `Sequence` 给出，没有可计算的区间函数 | 关系式登记（`SrvReadRows`），具体执行上由 `srv_reads_of_run` 兑现 |
| `comp` | 相关组件对同一段字节的划分 | HF 只有两端，没有第三个组件 | 正常执行取 `[]`；要判 `XOneH1B.CompConflict` 需要另一个组件的执行 |
| `qwc`、`qrc`、`rwc`、`rrc` | 四个记录完整性标志 | 「这份记录是全的」不是状态里的一个字段 | 每条回归分别论证；`XOneH1B.boundary_needs_record` 说明标志为假时边界条款根本不判 |
| `cl` | 客户端看到连接关闭的证据 | `c_mode = MClosed` 是客户端自己关了，不等于它看到对方关了 | HS617 回归里分别讨论 |

两侧的来源标签都取 `FromHF`：没有外部记录，也没有 `Ideal`，所以结论不是条件性的。

构造本身能给出的良构性，本轮已证：

```coq
hobs_of_wf : SrvReadRows d s (fun q => HQ (qvf cx g q)) qrd -> sread_n s <= length (c_sent k) ->
             XOne.WF (XOneH1B.xone (hobs_of …))
```

即写方身份两两不同、一个读取位置只算一次、每条请求行都带自己的交换号、四张生命周期表只谈本侧真有的交换。`XOneH1B.HWF` 在它之上只差 `XOneH1B.BSeq`，也就是区间的互斥与非空——那要布局事实，归 HS616。

`HSXObs.hobs_of_keys`：请求方向上，客户端这一侧的交换就是它发出的请求，服务器那一侧的就是它读到的请求。两侧的交换集合**不要求相同**，HCC-X1 的 `XOne.Orphan` 正是为此留的。

## 六、与 HF-X-I 的分工

HF-X-I 这一轮（PR 848）在做安全无关的执行层：不以 `Steady` 为准入的带事件执行、请求与响应实例的生命周期、从同一条执行导出 `dom_range_noviol_step` 的前提。本轮不与它重复：

- HCC-X 观察的构造、`XOneH1B` 的条款判定、将来的 `HCCI`／`Agree` 对应物仍归 HS；
- 执行事实（前缀、区间、读取记录、实例身份）将来从 HF-X 取。

但**本轮不接 HF-X 的事件接口**：用户评审（PR 848，HFX-F01）指出事件标签目前可能与实际动作不符，整改完成前，本线仍从 HF 自己的状态取事实。已经告诉 HF-X-I 的执行语义缺口：带标签运行的存在性、客户端尚未读完的执行、服务器侧的请求读取记录、响应实例身份、非 408 连接级拒绝的归属、跨状态不变量。

## 七、接手 `tr_begun`：下一轮的判定任务

用户把 HF-X 的 `tr_begun` 交给 HS：在**同一条具体执行**上判定

```
DomRange c d (k, s) (spath t) /\ XRun(t) ==> GenAfterBegun(t, i)
```

三种可能的结果（能推出／域内有反例／需要额外的协议义务）都要如实登记，**不得为了得到「能推出」把 `GenAfterBegun` 加进执行域**。这条排在 HS616–HS620，并且要等 PR 848 的 F01–F03 整改完成之后才能正式依赖它的事件接口。它与本线原有的 `DomRange ⇒ Steady`（HS-F234、F252）是同一个问题的两种说法：HF-X 的 `steady_begun` 把 `Steady` 归结为「连接级 408 生成时客户端是否已经开始同编号的请求」。

## 每个执行域的三项固定报告

本轮没有改变任何判定，HCC-X 下的判定一条都还没有。

### `HSFinal.DomRange`（HCC v1，回归基线）

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e∈DomRange, Safe(π(e))` | **NO** | `HSRegress.dom_range_safe_no`、`HSSides.dom_range_no_safe_faithful` |
| `∀e∈DomRange, ¬Viol(π(e))` | **OPEN** | 条件形式 `HSNoViol.dom_range_noviol` 有实例 |
| `∃e∈DomRange, Gap(π(e))` | **YES** | `HSRegress.dom_range_safe_no` |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **未开始** | 观察刚建好，裁决归 HS616–HS630 |
| `∀e, ¬HViol(π_X(e))` | **未开始** | 同上 |
| `∃e, HGap(π_X(e))` | **未开始** | 同上 |

## 四个问题

**1. 本轮新证明了 HTTP 协议本身的什么性质？**

服务器的请求读取区间不必由客户端给出：`srv_reads_of_run` 说，在 HF 的任何 `JRun` 上，客户端自己算出的区间都是服务器读取记录的一个合法实例，依据是 HF 自己的 `conn_read_at`。另外两条是协议自带的归属事实：服务器为没读到请求的那一组写的响应，在它自己的记录里既没有交换号也没有方法（`srv_writes_conn_key`、`srv_view_meth`）。

**2. 这些性质消除了 HCC-X 的哪一项实际安全义务？**

`XOne.WF` 的全部七项，在构造层面消除（`hobs_of_wf`，只要服务器读取记录合法、读到的请求不多于发出的请求）。另外 `XOneH1B.MethFull` 对连接级行的那一半由 `srv_view_meth` 给出。`XOneH1B.BSeq` 与全部冲突条款仍未动。

**3. 是否改变了某个执行域上的 YES、NO 或 OPEN？**

没有。HCC-X 下还没有任何判定，HCC v1 的判定按 HS-V-C 的冻结表保持。

**4. 是否发现安全定义或协议形式化存在需要其他分支处理的问题？**

两项，都已登记：(a) HF 没有服务器读取区间的**函数**，只有关系 `ReadSpan`，所以投影的这一分量只能关系式给出——交 HF-X；(b) `XOneH1B.hobs` 的四个记录完整性标志、组件划分与关闭证据在 HF 里没有对应物，候选把它们当输入，所以「记录是全的」这件事在模型层永远是外部论证——交 SD-II 记录在候选的适用范围里。

## 本轮的定理

`theories/HSXObs.v`（新增）：`x1_verdicts`、`x1_safe_parts`、`x1_gap_parts`、`x1_partial_not_safe`、`qrows_length`、`qrows_nth`、`qrows_in`、`qrows_keys`、`qrows_keyed`、`states_keys`、`states_nodup`、`grouped_in`、`srv_read_rows_length`、`srv_reads_of_run`、`in_combine_seq`、`in_indexed`、`src_of_in`、`src_of_none`、`src_of_written`、`map_fst_combine_seq`、`map_snd_combine_seq`、`indexed_fst`、`indexed_snd`、`somes_map_some`、`nodup_pair0`、`wk_xdir`、`wi_xdir`、`rp_xdir`、`rk_xdir`、`keys_of_map`、`xwkeys_of`、`xrkeys_of`、`hobs_of_hq`、`hobs_of_hr`、`hobs_of_keys`、`hobs_of_wf`、`cl_writes_faithful`、`nth_error_pair`、`cl_takes_faithful`、`srv_writes_faithful`、`srv_writes_conn_key`、`srv_view_meth`。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXObs = 2123 -->
