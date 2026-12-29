# HS-VI-C／HS655：纯 HTTP/3 执行域的冻结

本轮开始 HS-VI-C 的 HTTP/3 部分。按 HS655 的验收目标，只做一件事：把后续每一条结论都要引用的**执行域**冻结下来，并说清这个域里 QUIC、QPACK、控制流各自的语义范围，再把「流标识符决定什么」一次证清楚。源码在 `theories/HSH3Dom.v`。

本轮不证任何关于消息、请求、响应或安全性的结论。请求流身份与消息实例的对应是 HS656 的任务。

## 一、执行域

执行就是 `HFXH3Free.XRun`：一条 HTTP/3 连接，落在它各条 QUIC 流的字节上，两端、无第三方，每一端自己说它写下或读到的字节是什么意思。一条 lane 是「写的一方 + 流标识符」；一条请求流是两条 lane，每端一条。

```
Record HSH3Dom.H3Dom (t : list xev) (s : ist) : Prop := {
  d_run : XRun t s;
  d_ids : forall i, In i (sids t) -> in_range i }.
```

域只加一条：执行触及的每个流都有合法的标识符（`HFH3Transport.in_range`，RFC 9000 §2.1 的 62 位上界）。它**不**要求任何一端是合规的，不要求某条流上载有一条消息，也不要求两端对任何事情意见一致。这是刻意的：HTTP/2 那一轮的教训是，一旦把端点的正确性写进执行域，后面的「安全」就成了空话。各端的合规性一律作为定理的前提出现（见第四节）。

## 二、语义范围

**QUIC（`HFXH3Free.XStep`）给的是一份契约**：一端在自己的流上写下的字节，原样、按序到达另一端，可以在任何位置被切开；各条流之间的先后随意（`XArrive` 与 `XRead` 独立于别的流）；流可以被写方结束（`XFin`）或放弃（`XReset`），读方可以不再读（`XStop`）；端可以退出（`XLeave`、`XRefuse`）。**除此之外 QUIC 的任何东西都没有建模**：没有包、没有丢包与重传、没有拥塞与流量控制的具体数值、没有 0-RTT 与连接迁移、没有加密。标识符的分配只有 `HFH3Transport.allocated` 的计数与「不重用」（`HFH3Transport.not_reused`）。

**QPACK** 在这个域里是两条单向 lane（编码器流、解码器流）加上请求流上的字段段。每一端有自己的表、自己的上限、自己的待决段；一端的解码器把某个段的字段交付出来是一个独立事件（`XDec`），可以比读到该帧晚很多，也可以永远不发生。**编码器流与请求流之间的依赖是执行语义的一部分**，不是旁注：一个字段段可能在它引用的插入到达之前就被读到，于是它要等（`HFXH3Life.wait_iff`）；解码器放弃一条流之后仍欠编码器一条 Stream Cancellation（`HFXH3Life.cancel_owed`）。本轮不证这些，只登记它们属于域内，并且 HS660 必须把它们当作解释一致性的前提处理，不能照搬 HTTP/2 的证明前提。

**控制流**是每端的单向流：类型在流上的第一个整数里，不在标识符里（`HFH3Transport.first_uni`）。SETTINGS、GOAWAY 是控制流上的帧，本轮不解释它们的含义。

## 三、流标识符决定什么

| 定理 | 结论 |
|---|---|
| `HSH3Dom.ident_self` | 合法标识符 `i` 的持有者与方向就是 `initiator i`、`direction_of i` |
| `HSH3Dom.ident_forced` | 若有任何一端以某方向有权使用 `i`，那一端与那个方向只能是上面这两个 |
| `HSH3Dom.index_forced` | 标识符就是「种类 + 序号」：`number (initiator i) (direction_of i) (i / 4) = i` |
| `HSH3Dom.request_client_bidi` | 请求流正是客户端发起的双向流 |
| `HSH3Dom.request_numbered`、`HSH3Dom.request_index_inj`、`HSH3Dom.number_is_request` | `i ↦ i / 4` 在请求流上单射，逆映射是 `HFH3Transport.number AtClient Bidi`（F314：这只是标识符的算术，**没有**证明它与执行中实际开启次序一致） |
| `HSH3Dom.request_not_uni`、`HSH3Dom.uni_direction` | 残数 2、3 的是**单向流**（`HSH3Dom.UniStream`）：控制流、两条 QPACK 流、推送流都在其中，具体是哪一种由流类型识别而不是由标识符识别；单向流永远不是请求流 |
| `HSH3Dom.stream_kinds` | 合法标识符只有三组：请求流、单向流、服务器发起的双向流 |

第三组是 RFC 9114 §6.1 说 HTTP/3 不使用的那一组。域不禁止它出现，只说清它既不是请求流也不是控制流；HTTP/3 要求把它当作错误，这一条本轮没有建模，登记为局限。

## 四、传输承载什么

**无条件承载的是流身份。** `HSH3Dom.read_is_prefix`：在任何执行上，一端在某条流上读到的字节，正是**对端**在**该条流**上写下的字节的开头。别的流上写的东西进不来，本端自己在该流上写的东西也进不来——请求流的两个方向是两条 lane，各走各的（`HSH3Dom.request_directions`）。这就是「流身份对应」：传输不会把身份弄串。

**需要前提才承载的是单元切分。** `HSH3Dom.units_carried`：当两端都被要求用 HF 的读取器按同一种 lane 类型读（`HFXH3Units.Units`），读到的单元序列就是写下的那一列的开头。这是把 `HFXH3Units.same_units` 放到执行上。前提是两端各自的合规性，**不是**域的一部分。

## 五、不承载的是读法

传输不看意思。`HSH3Dom.reading_not_carried` 给出同一域里的两条执行：写的一方完全相同，读到的字节完全相同，而读的一方把它们认作不同的单元；`HSH3Dom.writer_and_reader_differ` 在一条执行里给出写方与读方的读法不同。两条都是 `H3Dom` 的成员（`HSH3Dom.both_are_runs`）。

排除来自读取器本身，不来自传输：`HSH3Dom.wrong_not_read` 证明那条读法在任何上限下都不是 `HFXH3Units.Units`（`HFXH3Units.free_unit` 把上限消掉），而正确的那条是（`HSH3Dom.right_is_read`）。这就是为什么本线后面每一条结论都会把两端的合规性写成前提。

## 六、本执行域的三项固定报告

| 项 | 本轮状态 |
|---|---|
| `∀e∈D, Safe` | **OPEN**。本轮没有在这个域上定义任何安全判据。HTTP/3 的观察投影是 HS656 之后的事；`XH3`、`XStream` 上现有的 H3 结论建在手写的 `xobs` 上，不是建在 `XRun` 上。 |
| `∀e∈D, ¬Viol` | **OPEN**，同上。域里已有不合规的执行（第五节的两条），所以这一项将来只能以两端合规为前提。 |
| `∃e∈D, Gap` | **OPEN**（F315 整改，原登记为「已证」，撤回）。`HSH3Dom.reading_not_carried`、`HSH3Dom.writer_and_reader_differ` 证明的是：**传输允许**同一段字节有两种端点解释。这是执行域表达能力与合规性的事实，不是安全判定上的缺口；它到底算 `Gap`、`Viol` 还是未决，取决于还没定义的安全定义与投影。 |

## 七、局限

- 域只管标识符合法，不管流的类型是否与它的用途相符；单向流的类型来自流上的第一个整数（`HFH3Transport.first_uni`），本轮没有把「某条 lane 确实是编码器流」或「是推送流」接到标识符上，所以 `HSH3Dom.UniStream` 只说「这是单向流」。
- 编号只到算术（F314）：`i / 4` 的单射与编号恢复已证，但 `HSH3Dom.H3Dom` 里没有事件次序，**没有**定理把这个序号与执行中实际开启流的次序对应起来。
- `HSH3Dom.sid_of` 对 `XDec` 返回 `None`（F314）：QPACK 的操作可以自带流标识符（例如放弃某条流），所以 `d_ids` 只覆盖直接写在传输事件上的流号；把 QPACK 操作内部引用的流接到执行的流上是 HS660 的义务。
- 服务器发起的双向流没有按 RFC 9114 §6.1 当作错误处理。
- QPACK 的等待、解除阻塞与取消义务只登记在域内，本轮没有定理。
- 不能把 HTTP/2 的任何证明前提搬过来：HTTP/2 那一侧的单元流是一条连接上的帧序列，这里是多条 lane，且字段的解释依赖另一条 lane 的状态。

## 八、下一轮

HS656：请求流身份与消息实例的对应——在这个域上说清一条请求流上「一条消息」是什么，它与 `i / 4` 这个序号的关系，以及一端心目中的实例与另一端心目中的实例如何对上。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2597 -->
