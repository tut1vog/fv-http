# HS-VI-C／HS656：请求流两个方向的身份（F311–F313、F315 整改版）

接 HS655 冻结下来的执行域（`HSH3Dom.H3Dom`）。本轮在它上面给出请求流**两个方向**的身份，并说清这个身份还不能给什么。源码在 `theories/HSH3Inst.v`。

## 一、方向级身份，不是消息实例身份（F313）

一条请求流是两条 lane。客户端在流 `i` 上说的是请求方向，服务器在**同一条** `i` 上说的是响应方向（RFC 9114 §4.1）。

```
Record HSH3Inst.DirId := MkDir { d_stream : nat; d_side : side }.
Definition HSH3Inst.request_dir (i : nat) := MkDir i AtClient.
Definition HSH3Inst.response_dir (i : nat) := MkDir i AtServer.
```

按评审的分层：

| 对象 | 身份 | 在哪一轮 |
|---|---|---|
| 流 | 标识符 | HS655 |
| 传输方向 | `DirId`＝标识符 ＋ 方向 | 本轮 |
| 消息实例 | 标识符 ＋ 方向 ＋ 序号 | HS661 |
| 事务来源 | 独立的因果关系 | OPEN |

HTTP/3 允许一条请求流上出现多个中间响应与一条最终响应，所以 `DirId` **不是**消息实例身份——它里面没有序号。把一个方向切成实例是 HS661 的任务。`HSH3Inst.dir_named_by_stream` 给出单射，`HSH3Inst.request_and_response_differ` 说明同一条流的两个方向是两个对象。

## 二、交换定义的结构性质，不是归属定理（F311）

```
HSH3Inst.exchange_is_on_a_request_stream :
  H3Dom t s -> In i (sids t) -> exchange ext hop other i i q r m ->
  HSH3Dom.Request i /\ d_stream (request_dir i) = d_stream (response_dir i)
```

**这条定理证明的是**：凡是满足 HF 的 HTTP/3 交换定义的请求与响应，流号相同（`HFH3Lifecycle.exchange` 自己就含 `rid = qid`，见 `HSH3Inst.exchange_on_one_stream`），而且在域上那个流号是请求流。它的 `q`、`r` 是前提里给的，与执行 `t` 的实际消息之间**没有建立联系**。

**尚未证明、登记为 OPEN**：任意合规执行中实际收到的响应，都属于该流上的请求。

原报告把结论写成「归属不必构造」，超过了证明范围，已撤回。

## 三、撤回「本质分水岭」的判断（F312）

RFC 9113 §8.1 与 RFC 9114 §4.1 都规定服务器在请求所在的同一条流上发送响应。原报告拿 HTTP/3 的传输层事实去比 HTTP/2 的审计层证明义务，层次不同，这个比较**撤回**。

| 性质 | HTTP/2 | HTTP/3 |
|---|---|---|
| 流标识符由哪一层承载 | HTTP/2 帧 | QUIC 流 |
| 请求与响应使用同一流 | 是 | 是 |
| 流号足以证明响应实际生成来源 | 否，现有证据有限 | 尚未证明 |
| 审计记录与实际执行的对应 | 需要证明 | 同样需要证明 |

HTTP/3 的实际优势是传输层自己提供逐流的字节交付，因而减少了一部分证明义务；但 QUIC 并不知道服务器为什么把某条响应写进某条流。HTTP/3 可以直接用流号构造归属映射，**仍需证明这个映射满足所要的安全性质**。「HTTP/3 更底层的流隔离是否因此带来更强的事务一致性保证」是 HTTP/3 阶段最终要回答的问题之一。

## 四、帧的承载与写入序列的封闭

- `HSH3Inst.frames_carried`：一端读到的帧是对端在该流上写下的帧的开头（前提仍是两端各自按 `HFXH3Units.Units` 读）。由 `HSH3Dom.units_carried` 顺下来。
- `HSH3Inst.closed_after_fin`、`HSH3Inst.closed_after_reset` 及 `frames_closed_after_*`：一端 `XFin` 或 `XReset` 自己的 lane 之后，该 lane 上 `said` 不再增长。证明走 `HFXH3Free.no_more_after_fin`／`no_more_after_reset`，`HSH3Inst.said_nil` 处理「不再出现」这一步。

**这只是写入序列的封闭（F313）**：它不说明该 lane 上的消息已经完整，也不说明接收端已经完成 QPACK 解码。

## 五、帧与事件之间还隔着 QPACK

`HSH3Inst.said_frames` 读的是 lane 上的**帧**（`FHeaders` 带的是字段**块**）；`HFH3Lifecycle.exchange` 的两侧是 `HFH3Frames.event`（带的是**字段**）。两者之间的桥是 QPACK，而 QPACK 要走另一条 lane。接上去是 HS660 的任务，并且必须把编码器流的状态当作执行语义的一部分处理，**不能照搬 HTTP/2 的前提**。

## 六、本执行域的三项固定报告（F315 整改）

| 项 | 本轮状态 |
|---|---|
| `∀e∈D, Safe` | **OPEN**，本轮没有定义安全判据。 |
| `∀e∈D, ¬Viol` | **OPEN**，同上。 |
| `∃e∈D, Gap` | **OPEN**（原登记为「已证」，撤回）。`HSH3Inst.bare_is_a_run`、`HSH3Inst.bare_has_no_instance` 证明的是：合法范围内的流标识符**可以不承载任何完整消息**。这是执行域表达能力与合规性的事实，算不算 `Gap`、`Viol` 还是未决，取决于还没定义的安全定义与投影。 |

由此也得到本轮真正的用途：「lane 上的帧构成一条消息」（`HFH3Message.request_message`、`HFH3Message.final_message`）只能是后续定理的前提，不是域的性质。

## 七、局限

- 方向级身份不含序号，中间响应与最终响应的切分在 HS661。
- `exchange_is_on_a_request_stream` 不把 exchange 的两侧接到执行上（第二节），实际响应的归属 OPEN。
- FIN／RESET 之后不再追加帧，只是写入序列封闭，不等于消息完整，也不等于对端解码完成。
- 跨连接的来源问题与 HTTP/2 完全一样，本轮没有改进。
- 推送流（`HFH3Lifecycle.pushed`）没有进入本轮的身份定义。

## 八、下一轮

HS657：单请求的完整执行及非空见证，并按评审要求证明请求与响应**实际来自对应方向的记录**；HS658 用异质请求、异质响应、反序完成的见证。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Inst HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2614 -->
