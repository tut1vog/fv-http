# HS-VI-C／HS656：请求流身份与消息实例的对应

接 HS655 冻结下来的执行域（`HSH3Dom.H3Dom`）。本轮把 HTTP/3 的**消息实例**放到这个域上：实例是什么、由什么命名、什么时候封闭，以及哪些东西本轮还接不上。源码在 `theories/HSH3Inst.v`。

## 一、实例就是请求流的一条 lane

一条请求流是两条 lane。客户端在流 `i` 上说的是请求，服务器在**同一条** `i` 上说的是响应（RFC 9114 §4.1：响应走载有该请求的那条流）。所以：

```
Record HSH3Inst.Inst := MkInst { i_stream : nat; i_side : side }.
Definition HSH3Inst.request_inst (i : nat) := MkInst i AtClient.
Definition HSH3Inst.response_inst (i : nat) := MkInst i AtServer.
```

实例由流标识符命名，而且是被两端同时命名的——名字里不含任何一端自己的记录。`HSH3Inst.instance_named_by_stream` 给出单射，`HSH3Inst.request_and_response_differ` 说明同一条流的两个方向是两个实例。

## 二、归属在 HTTP/3 是传输事实

`HFH3Lifecycle.exchange` 要求 `rid = qid` 且 `qid mod 4 = 0`（`HSH3Inst.exchange_on_one_stream`）。把它放到域上：

```
HSH3Inst.instance_pairing :
  H3Dom t s -> In i (sids t) -> exchange ext hop other i i q r m ->
  HSH3Dom.Request i /\ i_stream (request_inst i) = i_stream (response_inst i)
```

**这正是和 HTTP/2 的分水岭。** HTTP/2 那边，响应实例要靠归属函数才认得出来，而归属只在审计忠实性与 `wfb` 之下成立（`HSH2Cond.attribution_forced`），来源本身不可由连接观察恢复（`HSH2Bound.origin_not_from_conns`，F308 登记为 OPEN）。HTTP/3 里请求与响应共享流标识符是传输给的，不是端点记下来的，所以这一段不需要归属函数。

注意这只在**一条连接之内**成立。跨连接的来源问题（代理把哪个上游的响应放进来）与 HTTP/2 完全一样，本轮没有任何改进。

## 三、帧与事件之间还隔着 QPACK

`HSH3Inst.said_frames`、`HSH3Inst.heard_frames` 读的是 lane 上的**帧**（`FHeaders` 带的是字段**块**）；`HFH3Lifecycle.exchange` 的两侧是 `HFH3Frames.event`（带的是**字段**）。两者之间的桥是 QPACK，而 QPACK 要走另一条 lane。所以 `instance_pairing` 只拿 exchange 的两侧作前提，只说标识符定了什么；把帧接到事件上是 HS660 的任务，并且必须把编码器流的状态当作执行语义的一部分处理，**不能照搬 HTTP/2 的前提**。

本轮在帧这一层给出的是承载：

```
HSH3Inst.frames_carried :
  XRun t s -> Units p1 k (said w sid t) -> Units p2 k (heard (opposite w) sid t) ->
  exists z, said_frames w sid t = heard_frames (opposite w) sid t ++ z
```

一端读到的帧是对端在该流上写下的帧的开头——由 `HSH3Dom.units_carried` 顺下来，前提仍是两端各自按 HF 的读取器读。

## 四、实例由 lane 的结束封闭

`HSH3Inst.closed_after_fin`、`HSH3Inst.closed_after_reset`：一端 `XFin` 或 `XReset` 自己的 lane 之后，该 lane 上 `said` 不再增长；`HSH3Inst.frames_closed_after_fin`、`HSH3Inst.frames_closed_after_reset` 把它搬到帧上。证明走 `HFXH3Free.no_more_after_fin`／`no_more_after_reset`：若其后仍有一次 `XSay`，就能切出一条违反它的执行前缀（`HSH3Inst.said_nil` 处理「不再出现」这一步）。

这给出 HTTP/3 版本的「消息实例是个封闭的对象」：请求实例在客户端 FIN 之后定稿，响应实例在服务器 FIN 之后定稿，放弃也一样。

## 五、本执行域的三项固定报告

| 项 | 本轮状态 |
|---|---|
| `∀e∈D, Safe` | **OPEN**，与 HS655 相同；本轮没有定义安全判据。 |
| `∀e∈D, ¬Viol` | **OPEN**，同上。 |
| `∃e∈D, Gap` | **已证**。`HSH3Inst.bare_is_a_run`、`HSH3Inst.bare_has_no_instance`：流 0 是合法请求流，执行却在它上面一帧未载，所以「lane 上的帧构成一条消息」（`HFH3Message.request_message`、`HFH3Message.final_message`）只能是定理的前提，不是域的性质。另有 HS655 的读法缺口仍在。 |

## 六、局限

- 实例的名字只到「流 + 方向」。一条请求流上若出现中间响应，本轮没有把它与最终响应分成两个实例——HTTP/2 那边是 `aid` 与 `HSH2Src.InterimResp` 在做这件事，HTTP/3 版本留给 HS661。
- `instance_pairing` 不说 exchange 的两侧就是该 lane 上的东西（见第三节）。
- 跨连接的来源问题未动。
- 推送流（`HFH3Lifecycle.pushed`，残数 3）本轮没有进入实例的定义。

## 七、下一轮

HS657：单请求的完整执行及非空见证——在这个域上给出一条真正载有请求与响应的执行，并说清它要哪些前提。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Inst HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2614 -->
