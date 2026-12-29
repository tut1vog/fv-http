# HS-VI-C／HS658：两条并发请求，响应反序完成

HS657 把一条请求整条载完。一条请求分不出正确的归属和碰巧对上的归属——只有一条流、一条响应时，任何从响应到请求的映射都是对的。本轮按评审要求给出**异质请求、异质响应、反序完成**的见证：`theories/HSH3Two.v`。

## 一、这条执行

请求流 0 上客户端问 HF 的示例请求；请求流 4 上问另一条（`HSH3Two.q2`：另一个 authority、另一个 path）。两条请求都写完并结束各自的 lane 之后，服务器**先**把流 4 的响应整条写完并结束该 lane，客户端也把它整条读完；**之后**服务器才在流 0 上写第一个字节。两条响应的正文不同。

执行写成 `two_pre ++ two_post`，所以「反序」这件事是按构造摆明的，不靠额外论证。

## 二、见证的三项异质性

| 定理 | 结论 |
|---|---|
| `HSH3Two.request_fields_differ` | 两条请求的字段不同（`query ≠ q2`） |
| `HSH3Two.requests_differ` | 两条请求在 lane 上的记录不同 |
| `HSH3Two.responses_differ` | 两条响应在 lane 上的记录不同 |

于是本文件里没有任何一条结论可以靠「内容恰好相等」或「交付恰好按请求次序」来满足。

## 三、反序完成

`HSH3Two.answered_in_reverse`：在 `two_pre` 这个时点上——

- 流 4 的响应已整条写出（`said_frames AtServer 4 two_pre` 是三个帧），
- 客户端已整条读完（`heard_frames AtClient 4 two_pre` 与之相同），
- `XFin AtServer 4` 已经发生，
- 而服务器在流 0 上**什么都还没写**（`said_frames AtServer 0 two_pre = []`），
- 两条请求的记录在此之后都不再变（`said_frames AtClient 0 two_pre = said_frames AtClient 0 two_t`）。

完整执行里流 0 的响应才写出（`said_frames AtServer 0 two_t` 是另外三个帧）。

## 四、字段块这次是能解析的（F316）

按复审意见，本轮从一开始就选能实际解析的字段块：四个块都是 Required Insert Count 为 0、Delta Base 为 0（所以读方不需要任何动态表条目，也不会被阻塞），其后是静态表的索引字段行。

```
HSH3Two.blocks_parse : parse_section unlimited t 0 blk0 = Some sec0 /\ ... （四条）
```

每个 `XDec` 交付的正是它那个块解析出来的字段段；四个字段段的 RIC 都是 0，所以 `HFQpackDecode.acknowledge` 对它们都不要求确认，事件也都不带确认（`HSH3Two.no_blocking_and_no_acknowledgement`）。

每个 `XDec` 的最后一个参数是该字段段在本流**已读单元中的位置**（`HFXH3Plays.In_` 的 `In_rhead` 分支记的是 `length (heard w sid t)`）。流 4 的请求 HEADERS 与响应 HEADERS 各自都是本方向上读到的第一个单元，所以这两处都应当是 `0`，复审指出的写成 `4` 已经改正（**F320**）。

这比 HS657 的一字节块前进了一步，但**还不是 QPACK 合规见证**，而且差在哪已经可以明说（**F319**）。四个块里的字段行条数是 1、2、1、2，而写方声明的字段数是 4、4、2、2，所以至少前三个块解码出来的字段与声明的字段**不同**。本轮把这件事也机证了：

```
HSH3Two.blocks_decode_not_declared :
  (exists fs, decode_section (start 0) false sec0 = Decoded fs /\ fs <> query) /\ ...（三条）
```

也就是说，这条执行是**帧层与解析层**的见证，不是解码层的。真正能解码出目标字段的编码，以及 F318 要求的那条双向 QPACK 合规执行，都是 HS660 的任务。

## 五、两条流互不串

`HSH3Two.read_per_stream`：每条流上，一端读到的正是**对端在该条流上**的记录——四条等式。两条流同时开着、而且反序完成，记录仍然没有串。这是 `HSH3Dom.read_is_prefix` 在这条执行上的实例，前缀在这里就是全部。

`HSH3Two.two_units`：八条记录（两条流 × 两端 × 说过／读到）都是请求流的单元记录（`HFXH3Units.Units` 在 `HFXH3Units.kind0` 上），所以**两端在两条流上都在单元层合规**。

## 六、接到 HF 的消息层

- `HSH3Two.two_request_events`：两条 lane 读成 `HFH3Examples.qstream` 与 `[Headers q2]`；
- `HSH3Two.two_response_events`：另两条读成 `XH3.rs0` 与 `XH3.rs4`；
- `HSH3Two.two_exchanges`：每条流上这一对消息都是该流上的一次交换——流 0 取自 `XH3.stream0`，流 4 由本文件的 `HSH3Two.exch2` 给出（`q2_layout`、`q2_control`、`q2_valid` 按 HF 示例的同样方式证，响应那一半直接取自 `XH3.stream4`）。

`HSH3Two.two_requests_reverse_order` 把上面收成一条。

## 七、本轮**没有**建立什么

- **归属没有建立**：这条执行说明记录不串、而且异质的反序交换是可能的；但「每条响应是为该流上的那条请求生成的」不在 `XRun` 里——服务器为什么把某条响应写进某条流，传输不知道（F311、F312 的裁决在这里继续适用）。
- 字段一致仍是构造如此：两端的 `XDec` 交付的是写方认定的字段，`XRun` 不强制；块能解析不等于它解码出来就是那些字段（第四节，HS660）。
- 本执行域上 Safe、Viol、Gap 三项仍全是 **OPEN**。
- 并发只到两条流、每条一次交换；没有中间响应，没有重置，没有推送。

## 八、下一轮

HS659：同一执行内双方消息解释一致——这正是本轮与 HS657 都只能「构造如此」的那一条，要靠两端各自的 QPACK 合规来强制。


<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Inst HSH3One HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2646 -->
