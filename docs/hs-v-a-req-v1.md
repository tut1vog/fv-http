# HS-V-A：请求侧投影（HS454–HS457）

<!-- hs-count: HSAhead HSAlign HSAnswer HSAttrib HSBody HSBridge HSCases HSChain HSClient HSClose HSConn HSCons HSDomain HSDrift HSExec HSFiled HSFixed HSFramed HSFree HSGot HSGroups HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLife HSLimit HSLocal HSMain HSMinv HSNeed HSObl HSObs HSOct HSParse HSPartial HSPipe HSPlace HSProjReq HSProto HSRHead HSRead HSRecv HSRefuse HSRel HSResp HSSend HSSpan HSSpec HSStart HSStrong HSTail HSTimeout HSTrack HSTrip = 1419 -->

新文件 `theories/HSProjReq.v`，14 条，无公理、无 `Admitted`。

## 1. 区间不是本轮发明的

`RHccI.iobs` 在请求侧要三样东西：写方的消息连同字节区间（`iw`）、读方已完整读取的消息连同区间（`ir`）、读方最后一次提前停止的读取（`ip`）。前两样的区间 HF 早就定好了，本轮只是把它们取出来：

- `HSJoint.ncut` 只从客户端自己的字节流算出切点——它跑的是规范自己的读取器——所以 `qspan k i := (ncut (c_out k ++ c_left k) i, ncut … (S i))` 是执行的函数，不是本轮的选择；
- `HSJoint.conn_write_at`：客户端第 `i` 个请求确实占据 `qspan k i`（`HSJoint.WriteSpan`）；
- `HSJoint.conn_read_at`：日志下标 `j` 处的一次完整读取占据同一区间（`HSJoint.ReadSpan`），也就是 HS175 的 `HSJoint.conn_span_match`。

于是两个列表都用同一个 `qspan` 作下标函数：

```coq
Definition iw_of (k : cconn) : list (span * request) := withspans (qspan k) 0 (c_sent k).
Definition ir_of (k : cconn) (s : sconn) : list (span * request) :=
  withspans (qspan k) 0 (took_prefix (s_log s)).
```

忠实性是机证的，不是约定：`iw_of_faithful` 说 `iw_of` 的每一项都真的是客户端发出的那个请求、带着它真实的 `WriteSpan`；`ir_of_faithful` 说 `ir_of` 的每一项都真的对应日志里的一条 `Took`、带着它真实的 `ReadSpan`。两条都以 `HFConn.JRun` 为唯一前提，**没有用到 `StrictAttrib`、`GotInv`、`FileOk` 或 `RHccI.HCCI` 的成立**。

## 2. 本轮的结论：请求侧的对齐与语义一致

```coq
Definition ReqProj (k : cconn) (s : sconn) (o : hobs) : Prop :=
  NoPartial s /\ iw o = Some (iw_of k) /\ ir o = ir_of k s /\ ip o = None.

Theorem proj_align c d k s o : JRun c d jfresh (k, s) -> ReqProj k s o -> ILAlign o (iw_of k).
Theorem proj_sem   c d k s o : JRun c d jfresh (k, s) -> ReqProj k s o -> ILSem hok o (iw_of k).
Corollary proj_request_side c d k s o : ExecBase c d k s -> ReqProj k s o ->
  ILAlign o (iw_of k) /\ ILSem hok o (iw_of k).
```

- `ILAlign` 的来源是两张列表共用 `qspan`，加上 `HFConn.conn_requests`——读到第 `j` 条就意味着客户端发过第 `j` 条；
- `ILSem` 的来源也是 `HFConn.conn_requests`，它直接给出 `SpRun.req_sim q q'`，正好是 HS453 的 `HSHccFix.hok`。

两条的前提都只有 `HSHccFix.ExecBase`（＝`HFConn.JRun`），没有合规层、没有部署策略层。按 SD-II 的裁决，**这是 HF 的功劳**：`HFConn.conn_requests` 属 HF，本轮做的是把它接到候选的 `ILAlign`／`ILSem` 上。`¬ChainSmuggling ⇒ ILSem` 仍是单独的待评价命题，本轮没有碰。

`reqproj_nonvacuous` 证前提可满足（用 HS428 那条 `HFConn.JRun`），所以上面两条不是空真。那条见证的 `ir` 是空的——它唯一的日志项是 `Idled`——所以**带一次完整读取的见证仍然欠着，那是 HS464**。

## 3. 两项限制是写明的，不是藏起来的

两项都会让候选更容易被满足，所以都放在定义或定理的前提里，而不是悄悄处理：

| 限制 | 含义 | 为什么不是「丢弃使 HCC 自动成立」 |
| --- | --- | --- |
| `NoPartial s`（即 `forall q, s_mode s <> Bodying q`） | 服务器不在任何 `Bodying` 状态，因此没有「读了一半」的请求要记，`ip = None` 才是忠实的 | 它写进了 `ReqProj` 本身：有部分读取的执行在本文**没有任何**请求投影，`bodying_not_reqproj` 把这一点机证了。本文对那类执行不作任何断言，填 `ip` 是 HS457 的剩余部分 |
| `NoLateTook s`（拒绝或空闲记录之后不再有完整读取） | `took_prefix` 在第一个非 `Took` 的日志项处停下 | `ir_of_complete`（HS463 的读方一半）只在该条件下成立；不满足它的执行会被漏掉读取事件，本文同样不对那类执行作任何断言 |

就是说：本轮没有靠「不记拒绝」「不记提前响应」「不记连接级响应」「不记尾部记录」来换取正面结论，而是把这些情形排在断言之外，留作后续义务。

## 4. 判定表

| 命题 | 判定 | 依据 |
| --- | --- | --- |
| 请求区间由 HF 执行唯一确定（不是投影的自由选择） | YES | `HSJoint.ncut` 是流的函数；`iw_of_faithful`、`ir_of_faithful` |
| `HFConn.JRun` ⇒ 请求侧 `ILAlign` | YES（`NoPartial` ＋ `ip = None` 的投影上） | `proj_align` |
| `HFConn.JRun` ⇒ 请求侧 `ILSem hok` | YES（同上） | `proj_sem` |
| 有部分读取时请求侧投影是什么 | OPEN（HS457 剩余） | `bodying_not_reqproj` 明确排除 |
| 拒绝／空闲记录之后仍有完整读取时 `ir` 是否完整 | OPEN（HS463） | `ir_of_complete` 需要 `NoLateTook` |
| 响应侧（`ig`、`ic`）的投影 | 未开始（HS458–HS460） | 本文让这两个分量保持自由，不作断言 |

## 5. 本轮四问

1. **从 HF 协议执行本身新增证明了什么？** 从 `HFConn.JRun` 这一层——没有合规层、没有部署策略层——证明了：客户端写出的请求与服务器完整读取的请求落在同一组由 HF 自己算出的字节区间上，并且同一下标上的两个值满足 `hok`。即请求侧的 `ILAlign` 与 `ILSem`（`proj_align`、`proj_sem`、`proj_request_side`），并附忠实性（`iw_of_faithful`、`ir_of_faithful`）与非空性（`reqproj_nonvacuous`）。
2. **消除了 HCC 的哪一项具体证明义务？** 消除了 `hcci_parts` 三项分解中的两项在**请求侧**的部分：`ILAlign` 的第一条款（完整读取与写出对齐）与 `ILSem`。`ILAlign` 的第二条款（`ip`，提前停止的读取）尚未消除，本文以 `NoPartial` 排除在外；`LRespI` 属响应侧，未动。
3. **是否改变了任何安全命题的 YES/NO/OPEN 判定？** 改变了两项：请求侧 `ILAlign`、请求侧 `ILSem` 从 OPEN 变为 YES（限定在 `NoPartial` 的投影上）。HCC 整体判定未变，`¬ChainSmuggling` 一侧未变。
4. **距离协议自身的 HCC 安全判定还剩哪些直接障碍？** 四项：(a) 部分读取时的 `ip`（HS457 剩余）；(b) 响应侧投影 `ig`、`ic`，要保留逐实例区间、顺序与真实来源，且不得把 `s_said` 当作已完整写出的字节（HS458–HS460）；(c) `ObsWF` 与 `Known`，其中连接级记录要单独处理（HS461–HS462）；(d) 完整性与两组回归（HS463–HS465），其中差异回归要用 `HFMultiEx.idle_crosses` 核对 SD-II 的候选误判裁决。

## 整改（HS-V-B，F209）

用户指出 `qspan` 是从 `c_out k ++ c_left k` 切的，而 `iw_of` 走的是 `c_sent k`，所以它刻画的是客户端**已经确定**的完整请求文本，其中可能包含尚未实际输出的部分。这是事实：已登记请求的区间一直铺到决定好的字节末尾，而不是输出的末尾（`HSProjFix.spans_reach_unsent`），所以 `c_left k <> []` 时最后一段区间越过了 `length (c_out k)`（`HSProjFix.qspan_past_out`）。

四个状态分开记：`c_sent` 是客户端已经登记的请求，`c_out` 是已经实际输出的字节，`c_left` 是尚未输出的字节，「完整写出」指该请求所需区间已经全部进入输出。

SD-II 按冻结的 HCC v1 答复：写方记录**可以**包含已决定但未完全输出的消息——`iw` 只受 `RHccI.ObsWF`（区间有序、互斥、非空）与 `RHccI.CompatWI`（`iw` 恰为历史的请求划分及写方视图）约束，没有任何条款提到实际输出了多少；读方一侧，`ir` 必须是历史的按序前缀，未完成读取 `ip` 的起点等于下一请求的起点、终点不超过它的终点。代价是多一项**投影义务**：`ir` 与 `ip` 的每个区间都必须落在已实际输出的字节（`c_out`）之内。这一条不属于良构性，由 HS 证明。按用户的意见，正面结论先放在完整写出（`c_left k = []`）的运行上，再用这项义务处理不完整写出。
