# HS-VI-C／HS669-A＋B：按读取位置重建读方实例，以及「有没有实例」（F347–F350）

本轮两个文件：`theories/HSH3Read.v`（15 条，F347 与 F348）与 `theories/HSH3Hold.v`（10 条，F349 与 F350）。HS668 把读方实例写成「交付的字段列表 ＋ 读到的 DATA 列表」一对，评审指出这一对**丢掉了两类事件的相对位置**，所以不能作为 SD 2.0 的一般事实来源。本轮把实例建在读取位置上。**待用户评审。**

## 一、交付是按位置登记的

`HSH3Read.Delivered w sid j t fs` 说读方 `w` 为这条流上**第 `j` 个读取单元**交付了字段 `fs`；`HSH3Read.dlv_of` 是在执行里把它找出来的函数，`HSH3Read.dlv_of_sound` 说函数找到的就是关系成立的。这个 `j` 不是新造的：它正是 HS664 用的那个下标，也是 `HFXH3Life.Consistent3` 与 `HFXH3Plays.In_` 已经在用的下标。

## 二、读方实例：按读取顺序，不按交付顺序

`HSH3Read.reads_as w sid t` 把这条通道上读到的单元**按读取顺序**变成帧事件表：HEADERS 单元填入**为那个位置交付的**字段，DATA 单元给出它的载荷。`HSH3Read.reads_as_sound` 把它对到关系 `HSH3Read.ReadsAs` 上——每一个字段段都确实是为它所在的位置交付的，每一段 DATA 都是在它自己的位置上读到的。

于是：

| 执行 | 流与方向 | 读方实例（读取顺序） |
|---|---|---|
| `HSH3Fit.fit_t` | 流 0 请求 | `HFH3Examples.qstream`＝`[Headers query]` |
| 同上 | 流 0 响应 | `XH3.rs0`＝`[Headers answer; Data (B "a"); Data (B "b")]` |
| `HSH3Mix.mix_t` | 流 0、流 4 两向 | 同上，以及 `[Headers q2]`、`[Headers a4]` |

`HSH3Read.fit_reader_streams`、`HSH3Read.mix_reader_streams`。**读方按读取顺序重建出来的事件表，就是写方那一侧的事件表**，这比 HS668 的「两份列表相等」强。

**交付时间单独记**：`HSH3Read.fit_delivery_after_data` 给出 HS660 执行里的四个下标——42 读 HEADERS、43 与 44 读两个 DATA、45 才交付解码后的响应字段。所以结构按位置、时间另记：**按交付时间重排消息是错的**，这正是 F347 指出的那一点。

## 三、未交付、部分消息、完整消息

`HSH3Read.ReaderNone`（这条通道的读取装不出消息）、`HSH3Read.ReaderPart`（装出了消息，但写方还没结束这条通道）、`HSH3Read.ReaderWhole`（装出了消息且写方已结束）。三者互斥：`HSH3Read.reader_part_not_whole`、`HSH3Read.reader_none_not_part`、`HSH3Read.reader_none_not_whole`。

- 完整：`HSH3Read.fit_reader_whole`（流 0 两向）。
- 未交付：`HSH3Read.cut_reader_zero_none`——HS666 被取消的流 0，读方**根本没有事件表**（`reads_as = None`），因为那个 HEADERS 单元从未被交付。
- **部分消息在本域里没有见证**：这三条执行里，写方的 FIN 都在字段交付之前就已经写出，所以只要实例存在，通道就已经结束。要造部分消息的见证得有一条「正在收主体」的响应，本轮按裁决不新增执行，**如实登记为未给出**。

## 四、切分唯一（F348）

`HSH3Read.split_cases` 是一条通用的列表分解引理；`HSH3Read.split_unique` 说两个「尾部不含字段段」的切分必然相同（位置、首个字段段、尾部都相同）。于是 `HSH3Read.one_instance_unique`：只要 `HFH3Frames.scan` 装配出一条消息，满足 HS668 条件的切分**唯一**（`exists!`）。HS668 报告里「存在唯一的切分」这句话现在有定理支撑了。

## 五、带 trailer 的终态（F349）

`HFH3Frames.accepted` 同时允许 `Content` 与带 trailer 的 `Ended`，HS668 只切了前者。本轮补上后者：

- `HSH3Hold.ended_quiet`、`HSH3Hold.ended_pieces`：trailer 之后**既没有字段段也没有 DATA**；
- `HSH3Hold.content_to_ended`：带着消息的方向读到 trailer 时，它之前的 DATA 就是主体片段；
- `HSH3Hold.await_ended`：一个以 trailer 结束的方向切成「若干中间响应段 → 首个字段段 → 其 DATA → trailer → 此后与消息无关的帧」。

至此主要定理覆盖了 `accepted` 允许的两种终态。

## 六、中间响应各自的身份（F349 的第二半）

`HSH3Hold.read_heads`／`HSH3Hold.heads_read` 给出读方交付的字段段**连同它被读到的位置**；`HSH3Hold.head_positions_rise` 说这些位置两两不同（`NoDup`），所以**两个字段内容相同的段仍然是两个实例**，中间响应不再只是 `is` 里的一串字段内容。`HSH3Hold.read_heads_are_heads` 把它和第二节的事件表接上：实例里的字段段正是这些，按读取顺序。

## 七、「有没有实例」是一个谓词了（F350）

`HSH3Hold.ReaderMessageExists d w sid t`：这条通道的读取按读取顺序装配出一条消息（`Content` 或带 trailer 的 `Ended` 都算）。

`HSH3Hold.cut_zero_writer_whole_reader_none` 把 SD 2.0 事实提取的那条约束写成一条定理：HS666 的取消执行里，

- 客户端在流 0 上写出的事件装配成完整请求 `Content [] query []`；
- 客户端写出了 `XFin AtClient 0`；
- 服务端**读到了**那个 HEADERS 帧（`XRead AtServer 0 qhead …` 在执行里）；
- 服务端交付的字段段一个也没有（`heads_read AtServer 0 cut_t = []`）；
- 并且 `~ ReaderMessageExists`。

也就是说 `WriterComplete(i) ⇒ ReaderMessageExists(i)` 这条无条件蕴涵**不成立**，而「读过字节、持有待决字段段」这些事实都还在（待决那一条在 `HSH3Blk.cut_blocked_state`、`HSH3Cut.cut_waiting_when_abandoned`）。**取消本身是不是失步，本轮不作判断**，那要按 SD 2.0 的定义独立判定。

## 八、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336，这三项自此作为历史登记保留：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 九、本轮**没有**建立什么

- **部分消息没有见证**（第三节），域里三条执行都做不出来。
- 读方实例等于写方事件表仍只在三条执行上验算，**不是一般定理**。
- `ReaderMessageExists` 只看这条通道的读取与交付，**不问归属**：这条响应是为哪条请求生成的仍在模型之外（F311、F312）。
- 带 trailer 的终态有了切分，但域里没有带 trailer 的执行，也没有带 1xx 的执行。
- 本轮的「合规」仍限于形式化模型里的那几项义务，不等于完整的 RFC 合规。

## 十、下一轮

HS669-C：把这一层接到 SD 2.0 的事实提取上——`TRUnits3.Src3` 是冻结的 HTTP/3 提取，`TRUnits3.src3_core` 要求连接满足 `TRExact3.Full_frames`、`TRExact3.One_way` 与 `TRExact3.Done_then`，这三项要从两端自己的义务里取，不外填。然后 HS670 逐项判定五项核心性质，HS671 裁决事务归属。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Read HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2904 -->
