# HS-VI-C／HS669-C-3：保住什么，什么仍可能失效（F354–F356）

本轮一个文件：`theories/HSH3Keep.v`。回应 PR #1003 评审新提的三条——存在性见证尚未给出（F354）、新读法还没有接进生命周期判定（F355）、消息结构与消息语义合法要分开（F356）。三条都落在**可达的执行**上，不是抽象事件表。**待用户评审。**

## 一、旧读法确实会丢实例（F354）

`HSH3Live.later_pending_erases` 只说了「以未交付字段段结尾的读取记录装不出消息」。本轮把存在性补齐：

`HSH3Keep.pend_t` = `HSH3Part.par_a`（A 阶段：响应字段已交付、第一个 DATA 已读）再加四个事件——服务端在流 0 上**再写一段字段段**（字节与 `HSH3Fit.rhead` 相同，对传输层而言就是一个 trailer），客户端读完剩下的 DATA 又读到这一段，而**没有任何事件交付它**。于是：

- `HSH3Keep.pend_is_a_run`：这是传输层的一条运行（`HFXH3Free.XRun`）；
- `HSH3Keep.pend_before`：`par_a` 上读方有实例；
- `HSH3Keep.pend_loses`：`pend_t` 上读方**没有**实例；
- `HSH3Keep.old_reading_not_monotone`：于是 `∃ t u. ReaderMessage(t) ∧ ¬ReaderMessage(t ++ u)`，并附该执行的可达性。

**证明层次**：`XRun`（传输层运行）已证；这条执行**没有**再证 `HSH3Fit.H3Fit` 的域内义务，如实登记。

## 二、新读法接进生命周期（F355）

`HSH3Keep.ReaderMessageUpto` 直接读 `HSH3Live.reads_upto` 装出来的事件表（待决位置另放），`HSH3Keep.has_message_upto_is` 是它的布尔版；三态 `HSH3Keep.Life2None`／`Life2Part`／`Life2Whole` 由 `HSH3Keep.life2_cases`（必居其一）与 `HSH3Keep.life2_apart`（两两互斥）给出，`HSH3Keep.upto_agrees` 说没有待决位置时它与旧判定一致。

**同一条扩展下新读法保住了实例**：`HSH3Keep.pend_keeps`——`pend_t` 上 `ReaderMessageUpto` 仍然成立，而旧判定已经失效（第一节）。读方手里是什么、在哪里等，`HSH3Keep.pend_upto` 写明：`([Headers answer; Data "a"; Data "b"], Some 3)`。

**但它不是单调的**，评审这一点说对了：一条消息以 trailer 结束后，`HFH3Frames.step` 把其后的 DATA 帧与 HEADERS 帧都变成 `None`（`Unknown` 帧则保持原状态，所以不是「任何帧」）。`HSH3Keep.pend2_t` 就是这样——交付那个待决段（它是 trailer），再读一个 DATA 帧：

- `HSH3Keep.pend2_breaks`：事件表是 `[Headers answer; Data "a"; Data "b"; Headers answer; Data "b"]`，`HFH3Frames.scan` 给 `None`，`~ ReaderMessageUpto`；
- `HSH3Keep.pend2_formed`：而**早先形成过的实例仍是这条执行的事实**。

所以按评审的建议分成两件事：

| 判定 | 说的是 | 单调性 |
|---|---|---|
| `HSH3Keep.MessageFormed` | 这条执行的某个前缀上读方装出过实例 | **单调**：`HSH3Keep.formed_mono` |
| `HSH3Keep.ReaderMessageUpto` | 当前的事件表仍是一条消息 | 不单调：`HSH3Keep.pend2_breaks` |

`HSH3Keep.upto_formed` 把前者由后者得到，`HSH3Keep.formed_without_current` 给出「曾经形成、当前不是」的那条执行。连同 HS669-C-1 的 `HSH3Live.instance_never_erased`（事件表只增不减），**待决字段段单独不会把判定打回 `Life2None`**，而消息结束之后再读到帧仍然会。

## 三、消息结构不是消息语义合法（F356）

- `HSH3Keep.upto_is_shape`：`ReaderMessageUpto` 恰是 `HFH3Frames.complete_shape`（装出了一个非 `Await` 的终态）——**一个形状，不是对消息的判断**；
- `HSH3Keep.accepted_is_more`：`HFH3Frames.accepted` 要形状**加上** `HFH3Frames.whole`；
- `HSH3Keep.pend3_t`：把 `pend_t` 的待决段交付（它是 trailer），读方的事件表变成 `[Headers answer; Data "a"; Data "b"; Headers answer]`，`HSH3Keep.pend3_has_shape` 说结构成立，而 `HSH3Keep.pend3_malformed` 说这条消息是模型自己定义的 `HFH3Frames.malformed`——因为那个 trailer 带着 `:status`（用的是 `HFH3Frames.second_response`）。`HSH3Keep.pend3_is_a_run` 给出可达性。

于是四项事实**需要分别记录**，其中两条蕴涵已经成立（F360）：

| 事实 | 依据 | 与其它事实的关系 |
|---|---|---|
| 写方结束 | `HSH3Live.WriterEnded` | 被下一项蕴涵 |
| 读方完整消费 | `HSH3Live.ReadComplete` | **蕴涵写方结束**：`HSH3Keep.read_complete_gives_ended`（经 `HSH3Keep.fin_flag_event`：`x_fin` 只能由 `XFin` 置位） |
| 消息结构形成 | `ReaderMessageUpto`＝`complete_shape` | 被下一项蕴涵 |
| 消息语义合法 | `HFH3Frames.accepted` | **蕴涵结构形成**：`HSH3Keep.legality_gives_shape` |

反方向都不成立，本轮给出的正是其中一条：`HSH3Keep.shape_without_legality`——结构是一条消息，而这条消息不合法。另两条反方向的见证分别是 `HSH3Part.par_stage_b`（写方已结束、读方未读完）与 `HSH3Keep.pend_keeps`（有待决段仍有结构）。

**语义合法没有进入任何实例判定的前提**，这正是评审要的：SD 2.0 要能描述不合法消息上的真实通信行为。

## 四、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336，这三项自此作为历史登记保留：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 五、本轮**没有**建立什么

- `pend_t`、`pend2_t`、`pend3_t` 三条执行只证到传输层 `XRun`，**没有**证 `HSH3Fit.H3Fit` 的域内义务（HS660、HS661、HS666 与 HS669-C-1 的 `HSH3Part.par_t` 四条才有）。所以它们是「传输层可达的见证」，不是「域内执行」。
- `MessageFormed` 说的是「某个前缀上装出过」，**不记是哪一条**：同一条通道上先后两条消息的身份要靠 HS669-B 的读取位置区分，本轮没有把两者接起来。
- 结构与合法分开了，但**合法性本身仍没有在域里判定**：没有证明域内执行读到的消息都 `accepted`，也没有登记 `malformed` 在域内是否可达（`pend3_t` 不是域内执行）。
- 归属仍在模型之外（F311、F312）。

## 六、下一轮

HS670：按 HS669-C-2 搭好的桥（`HSH3Core.fit_core_iff` 等），逐项给出 SD 2.0 五项核心性质的事实提取清单——哪些可从 HF-X 执行直接提取、哪些要靠现有 HS 定理推导、哪些目前无法表达、哪些只能靠附加安全假设，并在此基础上判定 `TRUnits3.Desync3`。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3029 -->
