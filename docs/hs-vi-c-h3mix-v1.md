# HS-VI-C／HS663：两条异质并发请求，反序完成，两端都合规

本轮的文件是 `theories/HSH3Mix.v`（33 条）。HS658 给了异质并发、反序完成的见证，但只到帧层与解析层；HS660 给了双向 QPACK 合规的交换，但只有一条请求。本轮把两者合起来——这是评审定的 P0。结论只针对形式化协议模型。

## 一、执行 `HSH3Mix.mix_t`（60 个事件）

两端各开控制流、编码器流、解码器流，加两条请求流：

| 流 | 谁开 | 内容 |
|---|---|---|
| 10／11 | 客户端／服务器 | 控制流：SETTINGS `[(1, 128); (7, 1)]` |
| 2／3 | 客户端／服务器 | 编码器流：Set Capacity 128 与插入 |
| 6／7 | 客户端／服务器 | 解码器流：Section Acknowledgement |
| 0 | 客户端 | HS660 的**被阻塞**请求（字段段引用两条尚未读到的动态条目），响应带两个 DATA |
| 4 | 客户端 | **不含任何动态引用**的请求（静态索引加带静态名字的字面量），响应**不带主体** |

流 4 的块 `blk4` 是算出来的，不是抄的：`[x00; x00]` 是 ric 0、base 0，`xd1`、`xd7` 是静态表 17、23，`x70 x01 x62` 与 `x71 x02 x2f x78` 是带静态名字 0、1 的字面量字段行。它解析出 `HSH3Mix.sec4` 并解码出 HS658 的第二条请求 `HSH3Two.q2`（`HSH3Mix.second_request_decodes`）。

## 二、异质在哪里

`HSH3Mix.mix_blocked_vs_static`：流 0 的字段段在只有静态表时给 `Wait`（ric 2），流 4 的直接给 `Decoded q2`（ric 0）。所以两条流不是同一种流——一条必须等动态表，一条不必等。内容也不同：`HSH3Mix.mix_requests_differ`、`HSH3Mix.mix_responses_differ`。

## 三、反序完成（帧与字段交付层），而且阻塞流不挡别的流

执行被切成两段，`HSH3Mix.mix_phase1` = 31。在第一段结束时（`HSH3Mix.mix_upto4`，它是 `mix_t` 的前缀，`HSH3Mix.mix_upto4_prefix`）：

- 服务器在流 4 上写完了整条响应，客户端也读完了，并交付了它的字段段（`HSH3Mix.mix_answers_in_reverse` 的前三项，第三项是第 31 个事件就是客户端对 `rsec4` 的交付）；
- 服务器在流 0 上**一个字节都还没写**（同一条定理的第四项）；
- 谁都还没有交付流 0 的字段段，而流 4 的已经交付（`HSH3Mix.mix_blocked_does_not_block`）。

同时 `HSH3Mix.mix_delivery_order` 给出顺序：流 0 的请求**先**被读到（事件 20），流 4 的字段段**先**被交付（事件 23），流 0 的字段段最后才交付（事件 36）。所以这条见证同时说明：被阻塞的流不会挡住别的流继续通信，而完成顺序可以与请求顺序相反。

## 四、两端都合规

四条派生加上 SETTINGS 的宣告与采纳、单一控制流、放弃后的读取义务，以及「读到对端 SETTINGS 之前只按默认值写」，合成两端各自的 `HFXBudget.H3Budgeted`（`HSH3Mix.mix_client_conforms`、`HSH3Mix.mix_server_conforms`）。于是

```
HSH3Mix.mix_is_a_pair : exists s, HSH3Fit.H3Fit mix_t s 128 1 128 1
```

HS660 的执行域因此有了第二个成员，而且是异质并发的那一种。域的结论随之适用：两方向解释一致（`HSH3Mix.mix_consistent`），两条请求的交付各自有来源（`HSH3Mix.mix_second_request_origin`、`HSH3Mix.mix_first_request_origin`）。

## 五、本域的三项固定报告

域仍是 HS660 的 `HSH3Fit.H3Fit`。按 F315、F336：

**可以登记的局部性质**：

- `∃e∈D, Heterogeneous(e) ∧ ReverseOrder(e)`：域里有一条异质并发、反序完成的执行（`HSH3Mix.mix_is_a_pair` 与第三节）。
- `∀e∈D`，域原有的结论不变：两方向解释一致、交付有来源、同一位置至多交付一次（HS661）、位置的字节区间互不重叠（HS662）。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 六、本轮**没有**建立什么

- 没有消息实例层面的结论：本轮仍是字段段与交付事件，不同区间对应不同的读取单元实例，它们是否属于同一条 HTTP 消息由消息语法与实例切分决定（F337）。
- 没有带放弃或取消的流：这条执行不放弃任何流，HS661 的第四点在它上面仍是空真的。
- 没有把阻塞状态与读方的驻留表对应起来（F334）。
- 没有两条以上的并发流，也没有反复交错的交付顺序：本轮是「一条阻塞、一条不阻塞、反序完成」这一种形状。
- 本轮说的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规，0-RTT 不在范围内。

## 七、下一轮

HS664 按评审的安排收口：直接给出一条组合定理，把 `HSH3Once.delivered_once`、`HSH3Byte.place_bytes`、`HSH3Byte.place_once` 与 `HSH3Fit.fit_origin_client`／`fit_origin_server` 接起来，使 SD 可以直接引用「字段交付的唯一字节来源」；字节层到此收敛，重心转向消息与事务。带取消的见证（P1）、F334（P1）、消息实例切分（P1）接在其后。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Byte HSH3Dom HSH3Fit HSH3Inst HSH3Mix HSH3Once HSH3One HSH3Same HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2799 -->
