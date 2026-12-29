# HS-VI-C／HS659：同一条执行里，两端对消息的解释一致

本轮的文件是 `theories/HSH3Same.v`（11 条）。HS655 到 HS658 都停在字段以下：传输承载 lane（`HSH3Dom.read_is_prefix`）、单元就是写出的单元（`HSH3Dom.units_carried`）、帧就是写出的帧（`HSH3Inst.frames_carried`）。一个 HEADERS 帧**是什么意思**一直没碰，因为在 HTTP/3 里那由 QPACK 决定，而 QPACK 走自己的 lane。本轮把这一步接上，前提全部摆在明处。结论只针对形式化协议模型。

## 一、执行域（`HSH3Same.H3Both`）

```
H3Both t s w m :=
  H3Dom t s                                   (* HS655 的纯 HTTP/3 执行域 *)
  ∧ ∃ p q b o, Out p q m b w t o              (* 写方按 HF 的规则出 *)
  ∧ ∃ p q b i, In_ p q m b (opposite w) t i   (* 读方按 HF 的规则入 *)
  ∧ CountWindow m w t                         (* 读方的插入计数在写帧时计数的窗口里 *)
```

三点要说清楚：

1. 域是**按方向**给的。两个方向各有自己的表，所以 `H3Both t s AtClient m` 与 `H3Both t s AtServer m` 是两个命题，`both_directions` 才把它们合起来。
2. 两端的最大表容量 `m` 必须相同，这是 `HFXH3Plays.fields_agree` 的要求，不是本轮新加的。
3. `CountWindow` 是**前提**，在执行上逐条核对，本轮没有从别处推出它。`HFXH3Joint.count_window` 给了充分条件，接进来是 HS660 的事。

## 二、本轮证明了什么

- `HSH3Same.units_prefix`：域内每条 lane 上，读到的**单元序列**是写出单元序列的开头。这比 HS655 的 `read_is_prefix` 强一层：后者说的是八位组，单元一层要两端都按规则走。
- `HSH3Same.fields_as_declared`：读方交付的每一个字段段，都是写方在该段所指的那条流上、在交付所指的那个位置上，作为 HEADERS 帧写出的，而且写方认定它携带的字段**恰好**就是交付的那些字段。所以同一条执行里，一个字段段只有一种读法。
- `HSH3Same.delivered_frame_was_said`、`HSH3Same.delivered_frame_in_record`：那个块在写方自己的记录里，而且在 HS656 意义下的帧里（`HSH3Inst.said_frames`）。这把 QPACK 一层的结论接回了 HS657、HS658 用的帧记录。
- `HSH3Same.delivery_unique`：同一条流的同一个位置上的两次交付，携带的字段相同。
- `HSH3Same.both_directions`：一条执行里请求方向与响应方向各带自己的表、各带自己的最大容量（`m_req`、`m_rsp`），两边同时成立。两个方向的容量是分别协商的，所以陈述里不共用一个参数（F326）。

## 三、非空性（F318）

`HSH3Same.ex_is_both`：`HFXH3Ex.ex_t` 落在本轮加强后的域里（`H3Dom` 的部分由 `example_run` 与流号 0、2 合法给出，两端的部分由 `client_writes`、`server_reads` 给出，窗口由 `ex_window` 给出）。`HSH3Same.ex_fields_agree` 再把本轮的定理用在它上面，得到的正是 HF-X 手工算出的那条结论（`HFXH3Ex.example_agrees`）。

按 F318 的要求，这条见证跟随的是**本轮**的域，不是更弱的域。但要同时说明它还缺什么：`ex_t` 上只有一条请求方向的字段段，**没有完整的 HTTP 交换**，所以 `H3Dom ∧ UnitsOK ∧ QpackOK ∧ ExchangeOK` 这条更强的非空性仍未建立，它和 HS657、HS658 两条执行的 QPACK 合规见证一起留给 HS660。

## 四、本域的三项固定报告

执行域：`H3Both t s w m`。

- `∀e∈D, Safe`：**OPEN**。本轮仍然没有在 `XRun` 上定义任何安全判据。
- `∀e∈D, ¬Viol`：**OPEN**。同上。
- `∃e∈D, Gap`：**OPEN**（照 F315 的裁决登记）。本轮加的是非空性与解释一致性，不是缺口。

## 五、本轮**没有**建立什么

- **不是归属。** 字段解释一致不等于「这条响应是为该流上的那条请求生成的」，后者仍是 OPEN（F311）。
- **HS657、HS658 的执行不在本域内。** 它们是按帧层构造的（F316、F319），给它们配上合规的 `Out`、`In_` 是 HS660 的任务。本轮的 `H3Both` 没有、也不该为了把它们纳入而放宽。
- **`CountWindow` 没有被推导。** 它在 `ex_t` 上是核对出来的；一般的充分条件在 `HFXH3Joint.count_window`，其中要求读方不再读自己已放弃的流，否则有反例（`HFXH3JointEx.jx_diverge`）。
- **读方何时认定消息完整没有建模。** `XRun` 里 FIN 只进写方的状态，读方没有「得知流已结束」的事件。这一项已按 SD-2.0 的 F32 交由 HF 线补齐（`RecvFin` 与 `DeclareEnd` 分开表达），HS661 的消息切分等它落地。
- **动态表的依赖只到窗口这一层。** 阻塞、解除阻塞与取消义务（`HFXH3Life.wait_iff`、`HFXH3Life.cancel_owed`）本轮没有定理。

## 六、下一轮

HS660：QPACK 动态表、阻塞与解除阻塞、字段来源索引，以及**真正满足双向 QPACK 合规的执行见证**（按裁决，这是 HS660 验收的硬条件）。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Inst HSH3One HSH3Same HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2657 -->
