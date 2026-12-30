# HS-VI-C／HS669-C-1：消息生命周期——写方结束、读方读完、消息语义（F351–F353）

本轮两个文件：`theories/HSH3Live.v`（生命周期的定义与一般性质）与 `theories/HSH3Part.v`（专门的部分消息执行，按裁决新增的一条）。HS669-A 把读方实例建在读取位置上之后，评审指出**生命周期判定**还有两个缺口：写方的 FIN 被当成了读方的消费（F351），「没有实例」与「有实例」在带 trailer 的消息上同时成立（F352），而未交付的后续字段段会抹掉已经形成的实例（F353）。本轮逐条回应。**待用户评审。**

## 一、三件事分开（F351）

| 判定 | 说的是什么 | 看哪里 |
|---|---|---|
| `HSH3Live.WriterEnded w sid t` | 写方在这条通道上写出了 FIN | 事件表 |
| `HSH3Live.ReadComplete w sid s` | 读方取走了它的每一个字节，并且它已结束 | **状态**（`HFXH3End.Drained`） |
| `HSH3Live.ReaderMessage d w sid t` | 读方读到的东西装配成一条带内容的消息 | 读取记录 |

`HSH3Live.read_complete_is` 把第二项化成可判定的 `read_complete_b`。第二项不是任何单个事件的事实：`HFXH3Free.XS_fin` 不要求对端已经读完，所以**写方结束与读方读完必须分开看**。

`HSH3Live.fin_not_read` 把这一点写成最小的见证：执行 `[XSay AtServer 0 … (FData …); XFin AtServer 0]` 里写方已经写完并 FIN，而读方一个字节都还没读，`~ ReadComplete AtClient 0`。所以 HS669-A 的 `HSH3Read.ReaderWhole` 在证明与 `ReadComplete` 的对应关系之前，**不能当作 SD 2.0 的「完整消费」事实**。

## 二、「没有实例」就是「有实例」的否定（F352）

HS669-A 的 `HSH3Read.ReaderNone` 只排除 `Content`，而 `HSH3Hold.ReaderMessageExists` 把 `Content` 与带 trailer 的 `Ended` 都算作消息——于是带 trailer 的消息同时满足两者。`HSH3Live.ended_breaks_old` 把这个不一致写成定理：只要读取装配出 `HFH3Frames.Ended`，两条旧判定就同时成立。

本轮换成一条判据：`HSH3Live.carries` 认 `Content` 与 `Ended`、不认 `Await`，`HSH3Live.ReaderMessage` 就是「装得出一个带内容的终态」，`HSH3Live.has_message` 是它的布尔版（`HSH3Live.has_message_is`）。三态由此而来：

- `HSH3Live.LifeNone`＝`~ ReaderMessage`；
- `HSH3Live.LifePart`＝`ReaderMessage` 且 `~ ReadComplete`；
- `HSH3Live.LifeWhole`＝`ReaderMessage` 且 `ReadComplete`。

`HSH3Live.life_cases`（任一通道必居其一）、`HSH3Live.life_apart`（两两互斥）、`HSH3Live.life_none_iff`（`LifeNone ⟺ ~ ReaderMessage`，按定义即得）。带 trailer 的消息现在落在部分或完整里，不再同时落进「没有实例」。

## 三、已经形成的实例不会被抹掉（F353）

评审问的性质是：`t ⪯ t' ∧ ReaderMessageExists(t) ⇒ ReaderMessageExists(t')`。

**按 HS669-A 的读法不成立。** `HSH3Read.read_evs` 一遇到未交付的字段段就返回 `None`，整张事件表消失：

- `HSH3Live.pending_erases`：读取记录里只要出现一个未交付的 HEADERS 单元，`reads_as` 就是 `None`，**不管它前面已经读到过什么**；
- `HSH3Live.later_pending_erases`：于是存在 `t`、`t'`，`t` 是 `t'` 的前缀、`t` 上有实例、`t'` 上没有——按旧读法单调性**为假**。这正是「已交付初始字段段、随后读到未解码 trailer」的那一类。

**按本轮的读法成立。** `HSH3Live.read_upto` 在遇到第一个未交付的字段段时**停下来并记住位置**，返回「已经形成的事件表 ＋ 仍在等待解码的位置」一对，`HSH3Live.reads_upto` 是它在执行上的版本。两件事分开保存之后：

- `HSH3Live.upto_is_reads_as`：没有待决位置时，它与旧读法给出同一张事件表（`reads_upto … = (evs, None) ⟺ reads_as … = Some evs`），所以 HS669-A 的结果一条都不丢；
- `HSH3Live.dlv_mono`：交付只会累积，后来的事件不会取消一次交付；
- `HSH3Live.instance_never_erased`：对任意执行追加 `u`，`fst (reads_upto … (t ++ u))` 都以 `fst (reads_upto … t)` 为前缀。**已经形成的实例在任何后续执行里都还在**。

## 四、专门的部分消息执行（A／B／C）

按裁决新增一条执行 `HSH3Part.par_t`：它是 HS660 执行**挪动两个事件**的结果——客户端一读到 HEADERS 帧就交付响应字段，服务端在客户端读两个 DATA 帧之间才结束通道。其余一律不动。三个阶段是**同一条执行的连续前缀**：

| 阶段 | 前缀 | 写方 FIN | 字段已交付 | 主体读完 | 判定 |
|---|---|---|---|---|---|
| A | `HSH3Part.par_a`＝`firstn 44 par_t` | 否 | 是 | 否 | `LifePart` |
| B | `HSH3Part.par_b`＝`firstn 45 par_t` | **是** | 是 | **否** | `LifePart` |
| C | `HSH3Part.par_c`＝`firstn 46 par_t` | 是 | 是 | 是 | `LifeWhole` |

`HSH3Part.par_stage_a`、`HSH3Part.par_stage_b`、`HSH3Part.par_stage_c` 各自给出该前缀的运行状态与三项判定；`HSH3Part.par_b_and_c_differ` 把 B 与 C 摆在一起，并指出两者只差最后那一个读取事件。

**B 与 C 确实被区分开了，而旧判定区分不了**（`HSH3Part.par_old_whole_at_b`）：在 B 上

- HS669-A 的 `HSH3Read.ReaderWhole (Reply get) AtClient 0 par_b [] answer [B "a"]` **已经成立**——虽然还有一个 DATA 帧没读；
- 而 `HSH3Read.ReaderPart` 在 B 上**不可能成立**，因为它要求通道尚未结束。

所以旧的三分法里根本没有「写方已结束、读方未读完」这个状态，而本轮的 `LifePart`／`LifeWhole` 把它分开。`HSH3Part.par_upto_stages` 还说明：A 与 B 的**消息结构完全相同**，区别只在 FIN；B 与 C 的区别只在读方自己的进度。**结构里看不出消费**。

## 五、这条执行在域里

`HSH3Part.par_is_a_run`（是一条传输层运行）、`HSH3Part.par_client_conforms` 与 `HSH3Part.par_server_conforms`（两端的 `HFXBudget.H3Budgeted` 义务：`Out`、`In_`、`Final`、`OneControl`、`AnnouncesBoth`、`AdoptsBoth`、`EarlyStatic`）、`HSH3Part.par_is_a_pair`（`HSH3Fit.H3Fit`）。**三个阶段是协议自己的状态，不是放宽后的状态。**

HS666 的取消执行作为独立回归保留：`HSH3Part.cut_life_none` 说在新定义下那条被取消的流 0 落在 `LifeNone`，与 HS669-B 的 `HSH3Hold.cut_zero_writer_whole_reader_none` 一致。

## 六、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336，这三项自此作为历史登记保留：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 七、本轮**没有**建立什么

- `ReadComplete` 是「取走了每一个字节且通道已结束」，**不是**「读方把消息按语义消费完毕」：后者还要字段段都已交付、主体长度与 `content-length` 相符等，本轮不涉及。
- `instance_never_erased` 说的是**事件表只增不减**，不是「待决位置最终一定会被解开」：一个段可以永远等下去（HS667 `HSH3Blk`）。
- 本轮没有判定 B 这种状态本身是否构成失步，那要按 SD 2.0 的定义独立判定。
- 带 trailer 的消息有了判定，域里仍**没有**带 trailer 的执行，也没有带 1xx 的执行。
- 归属仍在模型之外（F311、F312）：这条响应是为哪条请求生成的，生命周期判定一概不问。

## 八、下一轮

HS669-C-2：从 HF 的真实执行里提取 SD 2.0 所需的事实——`TRUnits3.Src3` 是冻结的 HTTP/3 提取，`TRUnits3.src3_core` 要求连接满足 `TRExact3.Full_frames`、`TRExact3.One_way` 与 `TRExact3.Done_then`，这三项要从两端自己的义务里取，不外填；逐项登记哪些能直接得到、哪些依赖额外假设、哪些当前无法表达。然后 HS670 逐项判定五项核心性质，HS671 裁决事务归属。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2948 -->
