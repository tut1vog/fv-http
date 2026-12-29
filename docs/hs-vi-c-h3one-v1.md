# HS-VI-C／HS657：单请求的完整执行及非空见证

HS655 冻结了域，HS656 命名了请求流的两个方向，两轮都没有给出一条真正载有请求与响应的执行。本轮给出：`theories/HSH3One.v` 的 `one_t` 是请求流 0 上的一条单请求 HTTP/3 执行。

## 一、这条执行

客户端写一个 HEADERS 帧并结束自己的 lane；服务器读到它、让自己的解码器交付请求字段、写一个 HEADERS 帧与两个 DATA 帧并结束自己的 lane；客户端把三个帧都读走，并让自己的解码器交付响应字段。

帧的字节是真的帧字节：HEADERS 是 `[x01; x01] ++ 块`，DATA 是 `[x00; x01] ++ 内容`。

## 二、按评审要求：请求与响应实际来自对应方向的记录

| 定理 | 结论 |
|---|---|
| `HSH3One.one_is_a_run` | 它是 `HSH3Dom.H3Dom` 的一条执行 |
| `HSH3One.one_units` | **两端在单元层都合规**：四条记录（两端各自说过的、读到的）都是请求流的单元记录（`HFXH3Units.Units` 在 `HFXH3Units.kind0 0` 上），所以「这是一个 HEADERS 帧和两个 DATA 帧」是读取器算出来的，不是本文件的断言 |
| `HSH3One.request_from_the_clients_record` | 服务器读到的请求帧**正是**客户端在自己 lane 上的记录 |
| `HSH3One.response_from_the_servers_record` | 客户端读到的响应帧**正是**服务器在自己 lane 上的记录 |
| `HSH3One.nothing_left_unread` | 两个方向都没有未读的尾巴，所以 `HSH3Dom.read_is_prefix` 的前缀在这里就是全部 |
| `HSH3One.one_both_ended` | 两条 lane 都已结束，于是按 `HSH3Inst.closed_after_fin` 两份记录都不会再增长 |

## 三、接到 HF 的消息层

`HSH3One.said_events` 把一条 lane 的记录按「写方自己认定该 HEADERS 帧携带的字段」读成消息事件。于是：

- `HSH3One.one_request_events`：客户端这条 lane 读出来就是 `HFH3Examples.qstream`；
- `HSH3One.one_response_events`：服务器这条 lane 读出来就是 `XH3.rs0`；
- `HSH3One.one_exchange`：这两条消息是流 0 上一次请求换响应的交换（`HFH3Lifecycle.exchange`，直接取自 `XH3.stream0`）。

`HSH3One.one_request_carried_whole` 把上面这些收成一条。

## 四、见证到此为止

- 两个 `XDec` 交付的正是写方认定的字段，而 **`XRun` 里没有任何东西强制这一点**——传输不承载意义（HS655）。这里成立是因为构造如此，所以它见证了这种一致**可能**，不是证明它被强制。要强制它需要两端各自的 QPACK 合规（`HFXH3Plays.fields_agree`、`HFXH3Joint.count_window`），那是 HS659、HS660 的任务。
- 同理，本轮不声称字段块真的编码了那些字段。`HSH3One.one_units` 讲的是帧，不是 QPACK。
- 本执行域上 Safe、Viol、Gap 三项仍然都是 **OPEN**：还没有在 `XRun` 上定义任何安全判据。本轮加上的是**非空性**——一条完整的单请求执行存在，所以后面的结论不是关于空域的。
- 这条执行只有一条流。异质请求、异质响应、反序完成的并发见证是 HS658。

## 五、下一轮

HS658：两条内容不同的并发请求，响应按相反顺序完成——按评审要求，避免内容相等或恰好按序交付掩盖归属证明的不足。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Inst HSH3One HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2624 -->
