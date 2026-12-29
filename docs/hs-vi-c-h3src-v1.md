# HS-VI-C／HS664：字段交付的唯一字节来源

本轮的文件是 `theories/HSH3Src.v`（5 条）。HS661 到 HS663 各自证了链条上的一环，评审要求把链条本身做成一条 SD 可以直接引用的定理，并且**不要为此另建理论**。本文件就是组装：`HFXH3Plays.in_inv`、`HFXConform.h3_origin`、`HSH3Once.delivered_once`、`HSH3Byte.place_bytes`、`HSH3Byte.place_once`。结论只针对形式化协议模型。

## 一、一条定理

`HSH3Src.delivery_source`：设执行落在 HS660 的域 `HSH3Fit.H3Fit`，并且在某处交付了一个字段段

```
t = t1 ++ XDec w (Deliver s fs f) j :: t2
```

那么存在 `txt`、`blk`，使得在交付发生的那一刻：

| 结论 | 内容 |
|---|---|
| 读方的位置 | `nth_error (heard w (stream s) t1) j = Some (txt, UFrame (FHeaders blk))` |
| 写方的同一位置 | `nth_error (sayings (opposite w) (stream s) t1) j = Some (txt, UFrame (FHeaders blk), Some fs)`——写方在那条通道的同一序号上写了同样的字节，并且声明的正是被交付的那组字段 |
| 字节区间 | 这些字节就是该通道字节序列上 `[span_start j, span_stop j)` 的那一段 |
| 非空 | `span_start j < span_stop j` |
| 不共享 | 该端在这条流上的任何其他位置都不覆盖这一段里的任何一个字节 |
| 不重复 | 其后不再有同一流同一位置的第二次交付 |

也就是说：**每次字段段交付均对应唯一的 HEADERS 帧读取位置，该位置具有确定且非空的对端写出字节区间，同一位置不会重复交付。**

有两点要讲清楚，免得把这条读得过强：**内容相同的字段段仍然可以出现在不同位置**——区间不同只说明是不同的读取单元实例，不说明内容不同；**QPACK 动态表所提供的信息依赖不包含在这段 HEADERS 帧区间内**——这条追溯的是字节，那段字节解码成哪些字段还要看读方当时的驻留表。

## 二、组装用到的四件现成结果

- `HFXH3Plays.in_inv` 的 `ii_src`：读方待决队列里的每一项都记着开始它的那次 HEADERS 帧读取，以及当时的解析。本文件的 `HSH3Src.queued_frame`、`HSH3Src.delivered_frame` 把它转成「位置 j 处读到的就是那张帧」。
- `HSH3Src.heard_is_said`：读方在某个位置持有的单元，就是写方在同一序号写出的单元（经 `HFXH3Plays.units_agree`：读到的是写出的前缀）。
- `HFXConform.h3_origin`（经 `HSH3Fit.fit_origin_client`／`fit_origin_server`）：写方在那个位置声明了这组字段。
- `HSH3Byte.place_bytes`、`HSH3Byte.span_nonempty`、`HSH3Byte.place_once` 给字节区间，`HSH3Once.delivered_once` 给「不会交付第二次」。

## 三、在两条见证上

- `HSH3Src.fit_request_source`：HS660 的交换里，请求的字段段来自客户端 HEADERS 帧的 **8** 个字节（流 0 的位置 0，字节区间 0–8），写方声明的字段就是 `HFH3Examples.query`。
- `HSH3Src.mix_second_source`：HS663 的见证里，第二条请求的字段段来自它自己 HEADERS 帧的 **13** 个字节（流 4 的位置 0，字节区间 0–13），声明的字段是 `HSH3Two.q2`——另一条流、另一张帧、另一组字段。

## 四、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336：

**可以登记的局部性质**：

- `∀e∈D, UniqueByteSource(e)`：域里每一次字段交付都有上表那条链（`HSH3Src.delivery_source`）。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 五、本轮**没有**建立什么

- **归属不在这里**：「这条响应是为那条请求生成的」仍在模型之外（F311、F312）。HS 登记的空闲 408 发现正说明为什么它必须是独立的一项：一条执行可以逐项满足已形式化的义务，仍然归属失步。
- **动态表依赖要单独表达**：这一条追溯的是**字节**——被交付的字段段来自对端写出的哪一段字节。那段字节**解码成哪些字段**，还要看读方当时的驻留表：同一个块在不同的表下可以给 `Wait`，也可以给别的字段。这一点本轮**没有**见证——`HSH3Mix.mix_blocked_vs_static` 比较的是同一张起始表下两个**不同**字段段的解码结果，不能当作同一个块在不同驻留表下结果不同的见证（F343）。驻留表状态与阻塞解除的对应留给 F334。
- **消息实例不在这里**：两个位置是两个读取单元实例，它们合成一条 HTTP 消息要由消息语法与实例切分决定（F337）。
- 没有跨连接、跨中间件的来源：只在一端、一条连接、一条执行内部。
- 本轮没有新理论，只有接口组装——这正是评审的要求。

## 六、下一轮

字节层到此收敛。余下的按评审的优先级：带放弃与取消的非空见证（一条流在字段段等待期间被放弃、另一条正常完成）；F334（实际解码器状态与阻塞解除的对应）；消息实例的切分及其生命周期，并把本轮的链条接到 SD-2.0 的判据上。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Byte HSH3Dom HSH3Fit HSH3Inst HSH3Mix HSH3Once HSH3One HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2805 -->
