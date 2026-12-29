# HS-VI-C HS653：切分与执行的对应（F307）

`HSH2Core.said_living` 说的是**切分算法产生的序列具有什么形状**，不需要执行。F307 要的是另一半：切分交回来的那些消息，确实是执行里实际的响应实例。本轮新建 `theories/HSH2Cut.v`（说的一侧）并把原 HS652 草稿 `theories/HSH2Layer.v` 归入本轮（读的一侧）。

不新增公理，不修改 HF、HF-X、HCC-X、SD-2.0 或其他研究线的任何文件。

## 一、说的一侧：三项要求逐条

**（1）没有东西被漏掉。** `HFXH2Msg.parts_all` 已经给出：一条流的那些消息拼回去就是这条流，所以一端在那里说过的每个单元都落在**恰好一条**消息里。

**（2）两条独立的最终响应不会被并成一条——在一个确切的意义上，也只在那个意义上。** 分两步：

- `HSH2Cut.one_final_part`：切分交回的消息里，**种类为最终的至多一条，而且是最后一条**（对任意单元列表都成立）；`HSH2Cut.at_most_one_final` 由此得出两条最终消息必是同一条。
- `HSH2Cut.nothing_after_whole`：在执行上，**结束该流的那个单元之后，这条流上不再说任何东西**（把 HF-X 的 `HFXH2Msg.after_fin` 从「项」抬到「实例」）。所以第二条响应不可能跟在一条**已经结束流**的响应后面。

**限定（必须写明）**：这**没有**排除另一种情形——第一条最终响应**还没有结束流**时，同一条流上又出现一个字段段。`HSH2Cut.nothing_follows_an_end` 是它的锐形式：在那条流上**有后继的单元必定没带 END_STREAM**，所以被并成一条的那种配对只可能出现在「尚未结束」之前。排除它靠的是**消息语法**（一条响应是一个字段段、其正文，之后至多一个尾部字段段），而 `HFXH2Unit` 按设计把消息语法略去了（见该文件头注释），所以这不是本层的事实。HF 自己有语法（`HFH2Message.response`、`HFH2Message.informational`），把它接到切分上是下一轮的工作；在那之前，**合并只在 END_STREAM 之后被排除，之前没有**。

**（3）消息结束之后的事件不会被隐藏。** 同一条定理：那之后没有东西可隐藏。

`HSH2Cut.cut_on_a_run` 把这四件事（含 HS644 的 `parts_head`）写成一个语句，供 SD 一侧直接引用。

## 二、F306 等着的那一步：前缀保持不再留条件

`HSH2Core.subs_front` 的前提是「结束该流的单元之后不再说话」。`HSH2Cut.subs_front_run` 用执行本身把它消掉：

$$\text{WRun}(t \mathbin{+\!\!+} t') \Longrightarrow \exists r,\ \mathrm{Subs}(t \mathbin{+\!\!+} t') = \mathrm{Subs}(t) \mathbin{+\!\!+} r$$

于是在任何增长的执行上，一条流上读出的承诺只会追加，**提取保持执行前缀，没有留给读者的旁条件**。辅助引理 `HSH2Cut.said_units_more`（说过的单元随轨迹只增）与 `HSH2Cut.ends_split`。

## 三、读的一侧：没有静默丢弃

`theories/HSH2Layer.v`（原 HS652 草稿，本轮归入）：

- `HSH2Layer.no_silent_drop`：任一执行、任一条流上，**要么这一端把读到的全部保留了，要么它自己在这条流上发过 RST_STREAM**。所以读的一端不会悄悄丢掉一条它没有重置过的流上的消息。
- `HSH2Layer.layers_and_their_gaps`：三层与两个缺口写成一个语句，第一个缺口带上述重置义务。
- `HSH2Layer.gives_up_drop_forces_reset`：用这条一般定理把 HS646 已知的事实重新取回来，自己不做任何计算。
- `HSH2Layer.gaps_are_different`：两个缺口各有见证——`gives_up`（读了没留，而且确实重置过）与 `lost`（什么都没丢，但还有没读到的），所以谁也不是谁的副产物。
- 辅助：`HSH2Layer.pairs_of`、`in_combine_map`、`hears_event`、`kept_when_none`、`read_pairs`。

对判据的意义：被丢弃的消息在「已交付」记录里看不见，所以只读保留层的判据根本看不到它；但按 `no_silent_drop`，那一端自己的重置就在连接上，而那正是 `HSH2Stop.reset_said` 与 `XOneH2.reset` 读的东西。**信息是在的，只不过在控制事件里，不在消息里。**

## 四、本轮仍未证明的

切分是「这条流上说过什么」的切分。**端点自己心目中的响应实例是否就是这个切分**，本轮没有证，也不应从上面任何一条读出来：一端若在一条流上写出两条最终响应，先违反的是协议（`nothing_after_whole`），这不是关于端点内部的事实。

## 执行域的三项固定报告

### 纯 HTTP/2 单连接（`HSH2Origin.H2Normal`）

| 命题 | 判定 | 依据 |
|---|---|---|
| 域非空 `∃e∈D` | **YES** | `HSH2One.one_normal`、`HSH2Two.two_normal` |
| 切分不漏、结束后不隐藏 | **YES（执行上）** | `HSH2Cut.cut_on_a_run` |
| 两条最终响应不被并成一条 | **部分**：END_STREAM 之后已排除；之前未排除 | `HSH2Cut.nothing_after_whole`、`HSH2Cut.nothing_follows_an_end`，需消息语法 |
| 提取保持执行前缀 | **YES（无旁条件）** | `HSH2Cut.subs_front_run` |
| 读到而不保留必有本端重置 | **YES（一般）** | `HSH2Layer.no_silent_drop` |
| 端点内部的响应实例即此切分 | **OPEN** | 本轮未证，见第四节 |
| `∀e∈D, Safe(π(e))` | **OPEN** | `Evidence`、`Finished` 的其余分量 |
| `∀e∈D, ¬Viol(π(e))` | **OPEN** | 同上 |
| `∃e∈D, Safe(π(e))` | **YES** | `HSH2Proj.one_safehf`、`HSH2Proj.two_safehf` |
| `∃e∈D, Gap(π(e))` | **OPEN** | `gives_up` 上已有 `¬Complete`，`¬Conflict` 还没证 |

### HCC-X v0.1 单跳 H1

| 命题 | 判定 | 依据 |
|---|---|---|
| `∀e, HSafe(π_X(e))` | **NO** | `HSXHead.head_viol` |
| `∀e, ¬HViol(π_X(e))` | **NO** | 同上 |
| `∃e, HSafe(π_X(e))` | **YES** | `HSXFirst.first_xf_safe`、`HSXPipe.two_xf_safe`、`HSXMixed.mix_xf_safe` |
| `∃e, HGap(π_X(e))` | **OPEN** | 有判据，尚无落在判据上的执行 |

H1 一侧不动，第一组已冻结。

## 本轮的定理

`theories/HSH2Cut.v`（新建）：`one_final_part`、`at_most_one_final`、`said_items`、`nothing_after_whole`、`nothing_follows_an_end`、`ends_split`、`said_units_more`、`subs_front_run`、`cut_on_a_run`。

`theories/HSH2Layer.v`（原 HS652 草稿，本轮归入）：`pairs_of`、`in_combine_map`、`hears_event`、`kept_when_none`、`read_pairs`、`no_silent_drop`、`layers_and_their_gaps`、`gives_up_drop_forces_reset`、`lost_has_unread`、`gaps_are_different`。


<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2573 -->
