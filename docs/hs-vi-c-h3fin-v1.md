# HS-VI-C／HS665：两条流各自是一次完整交换（F338）

本轮的文件是 `theories/HSH3Fin.v`（11 条）。HS663 的「反序完成」只到帧层与字段交付层——`HSH3Mix.mix_answers_in_reverse` 的陈述里没有 FIN，所以「完成」当时还不是关于消息生命周期的断言。评审把这一点登记为 F338，本轮在 HS663 自己的见证上补齐。结论只针对形式化协议模型。

## 一、FIN 落在哪里

- `HSH3Fin.fin_upto4`：在第一段（`HSH3Mix.mix_upto4`）结束时，流 4 已经被两端结束，流 0 的客户端 FIN 也在，但**服务器对流 0 的 FIN 还没有**——服务器在这条流上连一个帧都还没写（`said_frames AtServer 0 mix_upto4 = []`）。
- `HSH3Fin.fin_zero_ends`、`HSH3Fin.fin_order`：流 0 在后续执行里正常结束，而且服务器的两个 FIN 就是反序的——流 4 的在第 28 个事件，流 0 的在第 44 个。

## 二、两条流的记录不串

`HSH3Fin.fin_records` 给出四条等式：每条流、每个方向上，一端读到的帧就是另一端写出的帧。两条流同时开着、反序完成，记录也不混。

## 三、两条完整交换

`HFH3Lifecycle.exchange` 要求请求是一条完整的请求消息、响应是一条被接受的最终消息，并且流号满足 `qid mod 4 = 0`。

- `HSH3Fin.fin_exchange_zero`：流 0 的那一对就是 HF 的示例交换（`XH3.stream0`），请求事件列表等于 `HFH3Examples.qstream`、响应等于 `XH3.rs0`。
- `HSH3Fin.fin_exchange_four`：流 4 的那一对是新的。请求是 HS658 的 `HSH3Two.q2`（由 `HSH3Two.q2_valid` 证明合法），响应是 `HSH3Mix.a4`——一个**不带主体、也不带 content-length 的纯 200**。`HSH3Fin.a4_layout`、`HSH3Fin.a4_valid` 证明它是一条合法的最终消息：HTTP/3 用流的结束给主体定界，所以这里不需要 content-length（`HFH3Message.length_ok` 的左支）。
- `HSH3Fin.fin_four_complete_early`：流 4 的这次完整交换**在第一段里就已经成立**——两条消息在那段前缀里已经完整，记录也已对上。

这正是 F338 要的那句：反序完成现在也是消息层的结论，而不只是帧与字段交付层的。

## 四、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336：

**可以登记的局部性质**：

- `∃e∈D, TwoExchanges(e)`：域里有一条执行，其中两条流各自构成一次完整交换，且完成顺序与请求顺序相反（`HSH3Fin.mix_completes_in_reverse`）。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 五、本轮**没有**建立什么

- **归属仍不在模型里**：两条流各自是一次完整交换，但「这条响应是为这条流上的那条请求生成的」仍然不在 `HFXH3Free.XRun` 里（F311、F312）。完整交换说的是两条消息各自合法、在同一条流上，不是说它们之间有因果关系。
- **消息实例切分仍未做**（F337）：哪些读取单元合成一条消息，由消息语法与实例切分决定，本轮用的是 `said_events`／`heard_frames` 这一层的记录等式，没有定义实例。
- 只有两条流、一种交错形状；`HSH3Fin.a4_valid` 只针对这一个纯 200 响应，不是对「无 content-length 响应」的一般结论。
- 本轮说的「完整交换」是 `HFH3Lifecycle.exchange` 的那几项条件，不等于完整的 RFC 合规。

## 六、下一轮

按评审的顺序：F334（实际驻留表与阻塞状态对应），然后消息实例切分，再接入 SD 2.0 的事务归属。接 SD 2.0 时以最终事实提取上的五项核心 `Core` 为目标，不单独引用 `Secure_b`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Byte HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Inst HSH3Mix HSH3Once HSH3One HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2850 -->
