# HS-VI-C／HS669-C-2：从 HF 的执行提取 SD 2.0 所需的事实（不外填）

本轮一个文件：`theories/HSH3Core.v`。目标是用户定下的那一条——**HS 能否直接从 HF 的真实执行中提取 SD 2.0 所需事实**。SD 2.0 已冻结：HTTP/3 的提取是 `TRUnits3.Src3`，等价式是 `TRUnits3.src3_core`，它要求连接满足 `TRExact3.Full_frames`、`TRExact3.One_way` 与 `TRExact3.Done_then`。本轮把这三项**从两端自己的义务和执行本身取出来**，并逐项登记还差什么。**待用户评审。**

## 一、执行就是连接

SD 2.0 的连接是 `HFXH3End.CRun`，它的字节事件 `HFXH3End.xs` 恰好是一条 HF-X 执行。两端还要能**声明**：`CEnd w i` 是 `w` 得知它在流 `i` 上读的那一半已结束，`CDone w i` 是 `w` 宣告那里的消息完整。两者都不改状态。

`HSH3Core.acts` 把若干声明排在**全部字节事件之后**，`HSH3Core.lift_ends` 给出结果：

> 执行 `t` 是一条运行、声明清单里每一项都可声明（`HSH3Core.Can_end`）时，`map CX t ++ acts l` 是一条连接，**持有同样的字节**（`HSH3Core.lift_xs`），`HFXH3End.Prompted` 与 `TRExact3.Done_then` 按构造成立（`HSH3Core.lift_prompted`、`HSH3Core.lift_done_then`）。

## 二、`One_way` 来自读方自己的义务

`TRExact3.One_way` 说同一个读方在同一个下标上、同一条流上交付的字段只有一种。本轮不假设它：`HSH3Core.one_way_in` 从读方义务 `HFXH3Plays.In_` 推出它，用的是 HS 线早就有的 `HSH3Once.delivered_once`（同一下标上的两次交付必在不同流），配一条列表引理 `HSH3Core.in_two`。`HSH3Core.one_way_pair` 把两端的 `In_` 合成连接一级的 `One_way`。**这一项完全来自域里的义务，没有外填。**

## 三、声明消息完整，要的正是读方读完（接 HS669-C-1）

`HSH3Core.can_end_is_read_complete`：

> `Can_end s (w, i)` ⟺ `w` 存活 ∧ 它读的那一半未被重置 ∧ `HSH3Live.ReadComplete w i s`。

所以在这个提升里，**SD 2.0 的「宣告消息完整」落在 HS669-C-1 分出来的那个事实上**，不是写方的 FIN。两条定理把它写死在那条分阶段执行上：

- `HSH3Core.stage_b_cannot_declare`：B 阶段（写方已 FIN、读方主体未读完）客户端**不能**声明；
- `HSH3Core.stage_c_can_declare`：C 阶段可以。

HS666 的取消执行同理：`HSH3Core.cut_zero_no_declaration` 说那条流上两端都不能声明——服务端停读了客户端的流 0，而它自己的流 0 从未结束。

## 四、四条执行都接上了冻结的等价式

| 执行 | 连接 | 声明 | 核心等价 |
|---|---|---|---|
| HS660 `HSH3Fit.fit_t` | `HSH3Core.fit_c` | 流 0 两半 | `HSH3Core.fit_core_iff` |
| HS669-C-1 `HSH3Part.par_t` | `HSH3Core.part_c` | 流 0 两半 | `HSH3Core.part_core_iff` |
| HS661 `HSH3Mix.mix_t` | `HSH3Core.mix_c` | 流 0、流 4 各两半 | `HSH3Core.mix_core_iff` |
| HS666 `HSH3Cut.cut_t` | `HSH3Core.cut_c` | 仅流 4 两半 | `HSH3Core.cut_core_iff` |

每一条的四项前提分别是：`CRun`（由 `HFXH3End.xrun_c` 与 `HSH3Core.acts_run`）、`Full_frames`（`HSH3Core.full_frames_of` ＋ 该执行不写空单元）、`One_way`（第二节）、`Done_then`（第一节）。于是对这四条执行都有

> `Core (Src3 c) ⟺ ~ Desync3 c`。

**五项核心是否真的成立，等价于这条执行有没有 SD 2.0 的失步——这是下一轮（HS670）的问题，本轮不作判断。**

## 五、逐项登记

### 可以直接得到（本轮已证）

| SD 2.0 要的 | 从哪里来 |
|---|---|
| 连接 `CRun`，且字节与执行一致 | `HFXH3End.xrun_c` ＋ `HSH3Core.lift_xs` |
| `HFXH3End.Prompted` | 按构造（声明排在全部字节事件之后） |
| `TRExact3.Done_then` | 按构造（同上） |
| `TRExact3.One_way` | 读方义务 `In_` ＋ `HSH3Once.delivered_once` |
| `TRExact3.Full_frames` | 逐执行验算「不写空单元」 |
| 宣告消息完整的条件 | `Can_end` ⟺ 存活 ∧ 未重置 ∧ `ReadComplete` |
| 冻结等价式对这四条执行适用 | 上述四项 ＋ `TRUnits3.src3_core` |

### 依赖额外假设

- **`Full_frames` 不是域的推论**：`HSH3Fit.H3Fit` 的义务里没有「不写空单元」这一条，本轮是在四条执行上逐一验算的。要对域里任意执行成立，得从 `HFXH3Plays.Out` 推出这条，或在域上添一条，本轮都没有做。
- **声明的位置是构造上的选择**：本轮把 `CEnd`／`CDone` 全排在字节事件之后，`Prompted` 与 `Done_then` 才按构造成立。真实的连接里声明可以穿插在字节之间，那时这两项要另证。
- **`One_way` 要两端都有 `In_`**：对任意 `cev` 列表不成立，它用的是域给的读方义务。
- **声明清单是手给的**：每条执行的 `acts` 是按它末状态挑出来的，不是从执行自动算出来的函数。

### 当前无法表达

- **事务归属由流号给定**：`TRConn3.Conn3` 的 `N_for`／`N_none` 把响应段归到**同一流号**的请求上（`(i, false)` 与 `(i, true)` 两条半线），附带的只有一个时序条件（`TRConn3.Unasked_at`：响应开始时请求是否已到）。**归属本身不是从 HTTP 语义推出的**。HS671 要裁决的正是这一点：纯 HTTP/3 的事务归属能否就按流号成立。
- **「按语义消费完毕」**：本轮能表达的只有 `ReadComplete`（取走全部字节且通道已结束）。字段层面的消费、主体长度与 `content-length` 相符等，模型里还没有。
- **中间响应与 trailer 在 `Conn3` 的消息切分里如何体现**，本轮没有核对，HS669-A／B 的切分与 `TRConn3.msgs` 之间还没有桥。
- **是否 `Desync3`**：HS670。

## 六、本域的三项固定报告

域仍是 `HSH3Fit.H3Fit`。按 F315、F336，这三项自此作为历史登记保留：

- `∀e∈D, Safe`：**OPEN**。
- `∀e∈D, ¬Viol`：**OPEN**。
- `∃e∈D, Gap`：**OPEN**。

## 七、下一轮

HS670：逐项判定五项核心性质在这四条连接上成立与否，也就是判定 `Desync3`；判定要落在 SD 2.0 冻结的定义上，不预设安全性质。HS671：事务归属——`Conn3` 按流号配对够不够，纯 HTTP/3 的归属能否由现有 HF-X 表达并证明。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 2995 -->
