# HS-VI-C／HS661：一个字段段只被交付一次

本轮的文件是 `theories/HSH3Once.v`（22 条）。HS659 的 `HSH3Same.delivery_unique` 说的是「同一流同一位置的两次交付携带相同字段」，评审（HS-F331）指出那不等于「只被交付一次」：字段相同的两份副本仍然是两条消息，而重复的消息正是失步分析要排除的。本轮把「至多一次」做成命题，并按评审要求把队列不变式的四点分别写成公开定理。结论只针对形式化协议模型。

## 一、从哪里证

这一条只用 `HFXH3Plays.In_`——一端的读取侧，对另一端不作任何假设。读方维护一条队列 `i_src`，里面是「已经开始、尚未交付」的字段段，每一项带着读到那张 HEADERS 帧时它在流上的位置；`HFXH3Plays.take_src` 从队列里取出该流的第一项，而 `HFXH3Plays.In_deliver` 要求交付事件的位置正好是那一项的位置。所以问题落在队列上：**一个位置进过一次队列、出队一次，就不会再进来**。

## 二、队列不变式 `HSH3Once.src_inv`

四项一起归纳（`In_` 的 13 条规则）：

| 不变式 | 内容 |
|---|---|
| `HSH3Once.Bound` | 队列里每个位置都严格小于该流已读单元数 |
| `HSH3Once.Keyed` | 没有两项带着相同的（流，位置） |
| `HSH3Once.Below` | 每一次已发生的交付，其位置在交付那一刻严格小于该流已读单元数 |
| `HSH3Once.Fresh` | 队列里没有哪一项的位置是该流已经交付过的位置 |

`Bound` 与 `Below` 把「位置」和「已读单元数」锁在一起，`Keyed` 管住同一时刻的队列，`Fresh` 管住队列和过去之间的关系。两次交付要落在同一（流，位置），第二次就得在队列里重新找到那个位置，而 `Fresh` 说它不在——这就是 `HSH3Once.delivered_once`。

## 三、评审要求的四点，各自成命题

评审要求不变式覆盖四点，并且不要只作为归纳的中间步骤。本轮各给了一条公开定理：

1. **同流位置严格递增**。`HSH3Once.queue_below_next`：队列里该流的每个位置都严格小于 `length (heard w sid t)`，而那正是下一个字段段开始时会拿到的位置。`HSH3Once.begun_above_queue`：读到一张 HEADERS 帧之后，队列里确实多了这个位置，而且该流的每一项都不高于它。两条合起来就是「后开始的段位置更大」。
2. **交付即出队**。`HSH3Once.deliver_dequeues`：一次交付之后，它找到的那一项不在新状态的队列里。证明用 `HSH3Once.take_src_split`（取出的项把队列切成两段，剩下的是两段相接）加 `Keyed`（同一键只有一项，所以剩下的那部分里没有它）。
3. **已交付位置不回队**。`HSH3Once.delivered_not_requeued`：这是 `Fresh` 的公开形式。
4. **放弃流后不再交付**。见下一节。

## 四、放弃的流（第四点）

`HFXH3Life.abandon_forgets` 说的是放弃那一刻之后队列里没有该流的项。它没有说以后也没有：队列还能再加项。本轮补上这一步 `HSH3Once.stays_gone`——

```
Gone id t i := 对 t 的每种分解 t = t1 ++ XDec w (Abandon id f) j :: t2，
  只要 t2 里没有该流的 HEADERS 帧读取，队列 i_src i 里就没有该流的项
```

归纳的要点只有一处：队列唯一变大的规则是读到 HEADERS 帧（`In_rhead`），而它加进去的那一项的流就是被读的流。如果那是被放弃的流，这张帧就落在放弃之后的 `t2` 里，与前提矛盾。其余规则要么不动队列，要么只让它变小（交付出队、放弃过滤）。

那个「不再读 HEADERS 帧」的前提不是本轮额外加的假设：它就是 `HFXH3Joint.Final`，读方自己的义务（RFC 9204 §2.2.2.2，放弃过的流保持放弃）。于是有 `HSH3Once.abandoned_not_delivered`：在满足 `Final` 的读取执行里，放弃之后不会再交付这条流上的任何字段段。

## 五、在 HS660 的交换上

`HSH3Once.fit_delivered_once`：在 HS660 的双向合规交换 `HSH3Fit.fit_t` 上，服务器在流 0 位置 0 交付请求字段段之后，不会再有同一位置的第二次交付。（这条交换本身不放弃任何流，`HSH3Fit.fit_no_abandon`，所以第四点在它上面是空真的；第四点要用在带放弃的执行上。）

## 六、本域的三项固定报告

本轮说话的对象是「一端的读取执行」D = `{t | ∃i, In_ p q m b w t i}`。按 F315、F336 的裁决，局部性质与整体 SD 判定要分开写，不能把前者登记成后者：

**可以登记的局部性质**：

- `∀e∈D, NoDuplicateDelivery(e)`：同一流同一位置至多交付一次（`HSH3Once.delivered_once`）；在满足 `HFXH3Joint.Final` 的执行上另有「放弃过的流此后不再交付」（`HSH3Once.abandoned_not_delivered`）。

**三项固定判定**：

- `∀e∈D, Safe`：**OPEN**。本轮只排除了一种重复，而安全性要走到消息实例与 SD-2.0 的判定，不能由这一条局部性质代替。
- `∀e∈D, ¬Viol`：**OPEN**。排除「同一位置交付两次」不等于 D 里没有任何违规。
- `∃e∈D, Gap`：**OPEN**。D 只管一端的读取，看不到另一端的记录——两端是否对同一位置有同样的理解是 HS659 的 `HSH3Same.delivery_unique` 管的；而「缺少另一端的记录」本身不构成 Gap 的证明。

## 七、本轮**没有**建立什么

- 没有说「同一流不同位置的两个段」是重复：它们本来就是两条消息。相同字段内容出现在不同位置也不构成重复消息——两个合法的中间响应可以携带完全相同的字段。
- **没有判定「同一条物理字节区间能否被读两次并登记成两个位置」（F335）。** 本轮的 D 只有 `In_`，不含传输层约束，所以在这里看不到答案；但也不能据此说完整的 HTTP/3 执行模型允许它。`XS_read` 从当前的 `x_took` 偏移开始读、并把它前推实际读到的字节数，`HFXH3Units.unit_nonempty` 又排除了合法单元使用空字节串，所以在 `HFXH3Free.XRun` 与 `In_` 之下，同一接收端同一流的位置很可能已经覆盖**互不重叠且非空**的字节区间（`j₁ < j₂ ⇒ end(j₁) ≤ start(j₂)`，以及 `start(j) < end(j)`）。把这一条证出来，就把「单元位置唯一」加强成「字节区间不重叠」，是 HS662 的第一项。
- 没有说交付一定发生：`In_` 允许读方把段留在队列里不交付，这是 HS657 的驻留问题，不在本轮。
- 没有跨连接、跨中间件的唯一性：只在一端的一条执行内部。
- 没有把第四点用在带放弃的具体执行上（HS660 的交换不放弃流），所以它目前是一条定理，还没有配套见证。

## 八、下一轮

HS662，按评审定下的优先级：

- P0 字节区间与单元位置的对应（F335，见第七节）。
- P0 异质并发、反序完成的双向 `HFXBudget.H3Budgeted` 合规执行（须满足 HS660 的 SETTINGS 约束，含 `SETTINGS_QPACK_BLOCKED_STREAMS`）。
- P1 带放弃与取消的非空见证，让第四点落在具体执行上。见证里最好有两条流：一条在字段段等待期间被放弃，另一条正常完成，这样取消义务、禁止重复交付与其他流继续通信能一起检验。
- P1 实际解码器状态与阻塞解除的对应（F334）。
- P1 消息实例的切分及其生命周期。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Dom HSH3Fit HSH3Inst HSH3Once HSH3One HSH3Same HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2741 -->
