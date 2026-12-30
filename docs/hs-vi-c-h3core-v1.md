# HS-VI-C／HS669-C-2：从 HF 的执行提取 SD 2.0 所需的事实（不外填）

本轮一个文件：`theories/HSH3Core.v`。目标是用户定下的那一条——**HS 能否直接从 HF 的真实执行中提取 SD 2.0 所需事实**。SD 2.0 已冻结：HTTP/3 的提取是 `TRUnits3.Src3`，等价式是 `TRUnits3.src3_core`，它要求连接满足 `TRExact3.Full_frames`、`TRExact3.One_way` 与 `TRExact3.Done_then`。本轮把这三项**从两端自己的义务和执行本身取出来**，并逐项登记还差什么。**待用户评审。**

## 一、执行就是连接

SD 2.0 的连接是 `HFXH3End.CRun`，它的字节事件 `HFXH3End.xs` 恰好是一条 HF-X 执行。两端还要能**声明**：`CEnd w i` 是 `w` 得知它在流 `i` 上读的那一半已结束，`CDone w i` 是 `w` 宣告那里的消息完整。两者都不改状态。

`HSH3Core.acts` 把若干声明排在**全部字节事件之后**，`HSH3Core.lift_ends` 给出结果：

> 执行 `t` 是一条运行、声明清单里每一项都可声明（`HSH3Core.Can_end`）时，`map CX t ++ acts l` 是一条连接，**持有同样的字节**（`HSH3Core.lift_xs`），`HFXH3End.Prompted` 与 `TRExact3.Done_then` 按构造成立（`HSH3Core.lift_prompted`、`HSH3Core.lift_done_then`）。

## 二、`One_way` 来自读方自己的义务

`TRExact3.One_way` 说同一个读方在同一个下标上、同一条流上交付的字段只有一种。本轮不假设它：`HSH3Core.one_way_in` 从读方义务 `HFXH3Plays.In_` 推出它，用的是 HS 线早就有的 `HSH3Once.delivered_once`（同一下标上的两次交付必在不同流），配一条列表引理 `HSH3Core.in_two`。`HSH3Core.one_way_pair` 把两端的 `In_` 合成连接一级的 `One_way`。**这一项完全来自域里的义务，没有外填。**

## 三、传输层通知与读方自行声明是两件事（F357）

`HFXH3End` 分得很清楚：

| 事件 | 含义 | 前提 |
|---|---|---|
| `CEnd w i` | 传输层通知 `w`：它读的那一半已结束且已读完 | 存活、未停读、对端 FIN、字节全部取走 |
| `CDone w i` | HTTP 读方**自行宣告**那里的消息完整 | **只要求存活**（`HSH3Core.declare_needs_only_life`） |

`HSH3Core.can_end_is_read_complete` 说 `Can_end`（也就是 `CEnd` 的前提）恰是「存活 ∧ 未重置 ∧ `HSH3Live.ReadComplete w i s`」——接 HS669-C-1 分出来的那个事实。于是：

- `HSH3Core.stage_b_no_end_notice`：B 阶段（写方已 FIN、读方主体未读完）**拿不到** `CEnd`；
- `HSH3Core.stage_c_end_notice`：C 阶段拿得到。

**但 B 阶段仍然可以提前声明。** HF 专门保留了这个能力（`HFXH3End.done_anywhere`），本轮把它证出来：

- `HSH3Core.early_done_run`：对任意执行，只要声明方存活，`map CX t ++ [CDone w i]` 就是一条合法连接，且持有同样的字节；
- `HSH3Core.stage_b_early_done`：B 阶段的 `CDone AtClient 0` 确实是一条 `CRun`，字节不变，**且不满足 `HFXH3End.Prompted`**；
- `HSH3Core.early_done_not_prompted`：一般地，前面没有 `CEnd` 的声明一律不满足 `Prompted`；
- `HSH3Core.cut_zero_early_done`：HS666 的取消执行同样——服务端停读了客户端的流 0，却仍可在那条流上宣告请求完整，同样不满足 `Prompted`。

**提前声明是否构成 SD 2.0 失步，本轮不判定**，那要按冻结的 `TRUnits3.Desync3` 独立判断（HS670）。本轮能说的只是：这种执行存在，并且它被 `Prompted` 排除在第四节的等价式之外——所以第四节的结论覆盖的是「声明都在传输层通知之后」的那一类连接。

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
| `TRExact3.One_way` | 读方义务 `In_` ＋ `HSH3Once.delivered_once`，**两端各用自己的限制与预算**（`HSH3Core.one_way_pair`） |
| `TRExact3.Full_frames` | **由执行域直接推出**（F358）：`HSH3Core.full_frames_from_fit` |
| 宣告消息完整的条件 | `Can_end` ⟺ 存活 ∧ 未重置 ∧ `ReadComplete` |
| 冻结等价式对这四条执行适用 | 上述四项 ＋ `TRUnits3.src3_core` |

`HSH3Core.out_says_nonempty` 是 F358 的核心：`HFXH3Plays.Out` 的每一个写出分支都要求 `HFXH3Units.read_unit` 在所写文本上成功，而 `HFXH3Units.unit_nonempty` 说空输入上不可能成功，所以**合规的一端永远不会写出空单元**。`HSH3Core.full_frames_from_fit` 把它提到 `HSH3Fit.H3Fit` 一级，`HSH3Core.domain_gives_full_frames` 用它重新得到四条执行的 `Full_frames`——**不需要给执行域添加任何新条件**。

### 依赖额外假设

- **声明是附加构造，不是提取出来的事实**（F359）：本轮「不外填」只限于**原始字节事件与由它们推出的事实**。`CEnd`／`CDone` 不在执行里，是本轮为了得到一条 SD 2.0 连接而**加上去的**：每条执行的声明清单按它的末状态手选，并统一排在全部字节事件之后。所以第四节证明的是「**存在**满足要求的声明扩展」（`∃ c. xs c = t ∧ CRun c s ∧ …`），**不是**「参与方实际发生的声明就是这些」。
- **声明的位置也因此是构造上的选择**：`Prompted` 与 `Done_then` 按这个排法成立；第三节已经给出不这样排的合法连接（提前声明），那时 `Prompted` 不成立。HS670 要把「声明存在性」与「任意允许的声明下的安全性」分开研究。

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

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Same HSH3Src HSH3Two HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3003 -->
