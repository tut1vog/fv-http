# HS-VI-C／HS666：一条流在等待中被取消，另一条正常走完

本轮的文件是 `theories/HSH3Cut.v`（34 条）。HS661 证了「放弃之后不再交付」，但域里的每条见证都不放弃任何流，那条定理在它们上面全是空真的。评审把「带真实取消行为的非空见证」列为字节层收口后的第一项，本轮给出这条见证。结论只针对形式化协议模型。

## 一、执行

前 31 个事件就是 HS663 的第一段：流 0 的字段段引用两条读方还没看到的动态条目，所以等待；流 4 只用静态表，请求、响应、两端的 FIN 与两次字段交付全部走完。接下来服务器**不**去解除流 0 的阻塞，而是把它放弃：

| 事件 | 含义 |
|---|---|
| `XDec AtServer (Abandon 0 (Some (HFQpackState.Cancel 0))) 0` | 放弃这个字段段。按 QPACK 的规则（`HFQpackDecode.emit_cancel`）它欠下一条 Stream Cancellation |
| `XStop AtServer 0` | 停止读取客户端的流 0——这是传输层的取消，不只是解码器内部的事 |
| `XSay AtServer 7 [x40] (UFeed (HFQpackState.Cancel 0)) None` | 在自己的解码器流上写出 `Cancel 0`（0x40 就是 Stream Cancellation 的前缀编码） |
| `XRead AtClient 7 [x40] (UFeed (HFQpackState.Cancel 0))` | 客户端读到它，编码器据此注销那个未决段 |

`HSH3Cut.cut_is_a_run` 证明它是一条连接的执行，`HSH3Cut.cut_cancel_sent` 证明取消确实在线上并被读到。

## 二、取消是合规行为，不是出域

`HSH3Cut.cut_client_conforms`、`HSH3Cut.cut_server_conforms` 给出两端的 `HFXBudget.H3Budgeted`，`HSH3Cut.cut_is_a_pair` 把这条执行放进 HS660 的域 `HSH3Fit.H3Fit`。域里第一次有了会取消的成员。

这里 `HFXH3Joint.Final` 第一次需要真正的证明：此前的见证都靠「一个放弃事件都没有」交差。本轮给了可复用的判定 `HSH3Cut.finalb` 与 `HSH3Cut.final_from_check`——按事件表扫一遍，放弃之后不再有该流的 HEADERS 读取就判通过。

## 三、被取消的那条流

- `HSH3Cut.cut_waiting_when_abandoned`：放弃时那个段仍在等——它的 ric 是 2，而服务器**一条编码器指令都没读过**（`HSH3Cut.cut_no_instruction_read`），所以驻留表还是起始表，段在这张表下给 `Wait`。
- `HSH3Cut.cut_after_abandon`：HS661 的 `HSH3Once.abandoned_not_delivered` 在这条执行上**不再空真**——放弃之后服务器交付的任何段都不属于流 0。
- `HSH3Cut.cut_zero_never_delivered`：事实上整条执行里，两端交付的段没有一个属于流 0。
- `HSH3Cut.cut_stops_stream0`、`HSH3Cut.cut_no_more_reads`：取消之后那条通道被停了，再读它的任何一个单元都**不构成**一条执行——不是「合规义务禁止」，是传输层规则本身排除。
- `HSH3Cut.cut_zero_unanswered`：服务器读到过这条请求的 HEADERS 帧（段确实进过队列），客户端也 FIN 了它，而服务器在这条流上一个帧都没写过。

## 四、取消与另一条流的正常完成可以共存

`HSH3Cut.cut_stream4_whole`：流 4 的请求与响应各自写出、读到、交付，两端都有 FIN。

这里要说准确（F341）：流 4 **是在流 0 被取消之前**就完成的——事件 27 是服务器在流 4 上的 FIN，30 是客户端交付流 4 响应的字段段，31 才是放弃流 0，32 是停止读取，33 到 36 是取消反馈的写出与读取。所以本轮证明的是**取消与另一条流的正常完成可以在同一条合规执行里共存**，**不是**「取消之后其他流仍能继续推进」。后面那句要等一条「取消之后另一条流继续交付」的见证，那时 `HSH3Cut.cut_after_abandon` 里对后续交付的量化也才有正面实例。

## 五、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336：

**可以登记的局部性质**：

- `∃e∈D, Cancelled(e)`：域里有一条执行，其中一条流在字段段等待期间被取消，另一条正常完成，两端仍合规。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 六、本轮**没有**建立什么

- **取消的理由不在模型里**：服务器为什么放弃这条流（超时、策略、资源）不是 `HFXH3Free.XRun` 的一部分，本轮只说放弃之后会怎样。
- **不是「取消就安全」**：本轮证明的是这条执行里被取消的流没有被交付，不是任何取消都不会造成归属问题。归属仍在模型之外（F311、F312）。
- 没有 RESET_STREAM 一侧的取消（写方放弃自己的流），也没有「取消后又被对端当作完整消息」的反例；消息实例切分与完整交换仍未做（F337、F338）。
- 驻留表状态与阻塞解除的对应仍是 F334。
- 结论只在一条连接、一条执行内部，不涉及完整的 RFC 合规。

## 七、下一轮

按评审的顺序，接下来是 F334（实际驻留表与阻塞状态对应）、消息实例切分与完整交换，然后是请求与响应的事务归属——那一项才是能不能推出 SD 2.0 所要的归属一致性的关键。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Byte HSH3Cut HSH3Dom HSH3Fit HSH3Inst HSH3Mix HSH3Once HSH3One HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2839 -->
