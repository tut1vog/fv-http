# HS-VI-C／HS667：驻留表、待决字段段与解码结果的对应（F334）

本轮的文件是 `theories/HSH3Blk.v`（18 条）。此前每条见证都是「把一个段对着一张表算一次」，F334 要的是**对应本身**：读方的驻留表、队列里的字段段、以及它们解码出什么，三者之间的关系。本轮按评审的建议，直接用域里已有的三条执行来落地。结论只针对形式化协议模型。

## 一、等待就是「表落后了」

`HSH3Blk.wait_iff`：`decode_section tb policy s = Wait` **当且仅当** `inserted tb < ric s`。等待不是别的什么状态，就是读方的表还没到这个段要求的插入计数。`HSH3Blk.queued_waits` 把它用在队列项上。

**解除等待不等于解码成功（F345）**：这条只说明 `inserted tb >= ric s` 时结果**不再是** `Wait`，它仍然可以是 `Failed`。一次成功的交付另外还要解码成功、并满足队列顺序与 `HFQpackDecode.not_early` 那几项条件——见第四节。

## 二、预算守得住

`HSH3Blk.in_bound`：沿着读方的任何一条 `HFXH3Plays.In_`，解码器始终满足 `HFQpackDecode.decoder_bound`，而且它的 `allowance` 就是建它时的阻塞流预算。于是 `HSH3Blk.blocked_within_budget`：**队列里等待中的流数始终不超过读方宣告的预算**。这正是 HS660 的 F332／F333 想要的那一半——宣告的预算不只是写在 SETTINGS 里，读方的状态真的被它约束。

## 三、表只因读到编码器指令而变

`HSH3Blk.step_table`、`HSH3Blk.table_steady`：一步之内，驻留表要么不变，要么这一步就是读到一条编码器指令。`HSH3Blk.table_needs_instruction` 把它推到任意一段事件：**这段里一条编码器指令都没读到，表就一个字节都没动**。所以**只要那个段仍在队列里、且没有读到编码器指令，它的等待判定就保持不变**——解除阻塞不是时间问题，是信息问题。注意这说的是表与判定的保持，**不是说那个段一定会等到指令**：它也可以被放弃（F346，见第五节的 HS666）。

## 四、交付要求表已经追上

`HSH3Blk.delivery_needs_table`：如果执行里有一次字段段交付，那么在它发生之前那一刻，这个段**在队列里**，它要求的插入计数**已经被达到**，而且它在读方当时的表下**解码出了被交付的那些字段**。与 HS664 的 `HSH3Src.delivery_source` 合起来：交付的字节来源唯一，交付的字段则由当时的驻留表决定——这正是 HS664 里登记为「动态表依赖要单独表达」的那一条，现在有了定理。

## 五、三条执行，在关键的那一刻

| 执行 | 定理 | 状态 |
|---|---|---|
| `HSH3Fit.fit_t`（HS660） | `HSH3Blk.fit_blocked_state` | 刚读完请求的 HEADERS 帧：段在队列里，表落后，`Wait`，等待数不超预算 |
| 同上 | `HSH3Blk.fit_unblocked_state` | 读完两条插入之后：同一个段、同一个队列，表已追上，解码出 `HFH3Examples.query` |
| `HSH3Mix.mix_t`（HS663） | `HSH3Blk.mix_blocked_state` | 第一段结束时：流 0 的段仍在队列里等待，而流 4 的交换已经完整 |
| `HSH3Cut.cut_t`（HS666） | `HSH3Blk.cut_blocked_state` | 放弃的前一刻：段仍在等待 |
| 同上 | `HSH3Blk.cut_abandon_clears` | 放弃之后：队列空了，欠下一条 `Cancel 0` |

三条执行覆盖了一个等待中的段的三种去向：**被解除**、**被别的流绕过**、**被放弃**。

## 六、取消之后不能再读，隔多少事件都一样（F342）

`HSH3Blk.xstep_stop`、`HSH3Blk.xstop_mono`：被停掉的通道不会再变回可读。于是 `HSH3Blk.cut_no_read_ever`：HS666 取消之后，**无论中间隔着什么事件**，再读那条通道都不构成一条执行。这比 HS666 里那条「紧接着不能读」强。

## 七、哪一种顺序是反的（F344）

`HSH3Blk.mix_three_orders` 把 HS663 执行里的三种顺序摆出来：

| 顺序 | 先后 | 事件下标 |
|---|---|---|
| 客户端请求的写出与 FIN | 流 0 → 流 4 | 14、15、16、17 |
| 服务器对请求字段段的交付 | 流 4 → 流 0 | 23、36 |
| 服务器响应的 FIN | 流 4 → 流 0 | 27、43 |

所以「反序」是**响应完成顺序相对请求发送顺序**是反的，而它与**服务器能处理（交付）的顺序是一致的**。发送顺序、可处理顺序、响应生成顺序是三件不同的事实——这个区分对接下来的事务归属很要紧。

## 八、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336：

**可以登记的局部性质**：

- `∀e∈D, BlockingCorresponds(e)`：域里每条执行、每个读方，等待与表落后互为充要，等待数不超预算，表只因读到指令而变，交付只在表追上之后。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 九、本轮**没有**建立什么

- 没有说明**表为什么会落后**：写方插入了什么、什么时候让读方看到，那是写方的行为，本轮只说读方的状态随之如何。
- 没有「取消之后另一条流继续交付」的见证（F341，按裁决暂不增加并发排列见证）。
- 归属仍在模型之外（F311、F312）；消息实例切分仍未做（F337）。
- 本轮的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规。

## 十、下一轮

消息实例切分（F337），然后接入 SD 2.0 的事务归属判定——以冻结基线上最终事实提取的五项核心 `Core` 为目标，不单独引用 `Secure_b`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Inst HSH3Mix HSH3Once HSH3One HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2868 -->
