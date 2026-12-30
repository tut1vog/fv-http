# HS-VI-C／HS672：提前声明的直接判定（HS-F362），以及一项前提的消除（HS-F363）

本轮一个文件：`theories/HSH3Early.v`。HS670 把提前声明登记为 OPEN，理由是冻结的等价式不适用（`part_early` 既不满足 `HFXH3End.Prompted` 也不满足 `TRExact3.Done_then`）。用户的 F362 要求**直接展开冻结的 `Desync3` 判定**，不要让等价式的不适用替代结论。本轮照做，**判出来了**。

**结论**

| 命题 | 判定 | 定理 |
|---|---|---|
| `Desync3 part_early` | **YES（有失步）** | `HSH3Early.part_early_desync3` |
| `Core (Src3 part_early)` | **NO（核心不成立）** | `HSH3Early.part_early_not_core` |

这是 HS 在 HTTP/3 上的**第一个执行层面的 NO**。它说的是：**读方提前宣告消息完整，本身就构成 SD 2.0 所定义的失步**，不需要任何额外假设，也不需要等价式。

**这属于哪一层执行域**：`declare_short_desync` 对**任意** `list cev` 成立；`part_early` 的判定属第四层（具体执行）。**待用户评审。**

## 一、判定点在哪里

冻结的 `TRDesync.Desync` 的第一支是 `D_message`，它的 `DM_short` 一条说：写方做了一条从 `a` 到 `z` 的消息，而读方把从 `a` 到 `z'` 的部分取作**整条**消息，且 `z' < z`——两端对这条消息到哪里结束的看法不一致。

`part_early` 正好落在这里：

| 一侧 | 事实 | 来源 |
|---|---|---|
| 服务器 | `Put (0, false) 0 12 Open_`：流 0 上的响应是 12 个八位组 | `HSH3Early.part_early_put`（`TRDesyncThree.T_put`） |
| 客户端 | `Got (0, false) 0 9 true`：**把读到的 9 个八位组当作整条消息** | `HSH3Early.part_early_got`（`TRDesyncThree.T_done`） |

关键在 `T_done` 这条规则：读方的 `CDone` 声明使它那一侧的读取记录按**已结束**（`msgs up true`）来切，于是读到的 9 个八位组被记成一条完整消息。而服务器在那之前已经把 12 个八位组全部写出（B 阶段的定义就是「写方已结束、读方未读完」）。`9 < 12`，`DM_short` 成立。

读方的解码见证用 `HSH3Read.dlv_of`（`HSH3Early.decodes_dlv`：读方交付过的字段段正是 `TRConn3.Decodes` 要的那个解码函数），所以这不是挑了一个方便的解码，而是这条执行里客户端**实际**交付的那一个。

## 二、一般形式

`HSH3Early.declare_short_desync` 把这件事从这条执行里拿出来：在**任何**连接里，只要

- 读方在某条流上宣告了完整（`c = t1 ++ CDone (rdr up) i :: t2`），
- 写方在该流上的消息是 `(f, z, …)`，
- 读方按已结束切出的那条消息是 `(f, z', …)`，且 `f < z' < z`，

就有 `Desync (deeds3 c)`。准确的说法是（F368）：**读方把一段消息宣告为完整，而同一起点的写方消息实际延伸到了读方所认定的终点之外，则构成 SD 2.0 的消息边界失步。** 三种情形要分开：

| 情形 | 本轮判定 |
|---|---|
| 提前声明，实际消息终点更远（`f < z' < z`） | **失步** |
| 提前声明，实际消息恰好在同一位置结束 | **本定理不判定**（此前已裁决：缺少声明依据本身不足以认定失步） |
| 写方已经结束、读方尚未读完就宣告完整 | `part_early` 已证**失步**（就是上面第一种的实例） |

## 三、`Core` 这一侧为什么也能判

`TRExact3.exact_no_desync` 的前提只有 `HFXH3End.CRun` 与 `TRExact3.Full_frames`——**没有** `Done_then`，**没有** `One_way`。两项 `part_early` 都有：`CRun` 来自 `HSH3Safe.part_early_run`，`Full_frames` 由执行域给出（`HSH3Early.part_early_full_frames`，经 `HSH3Core.full_frames_from_fit`）。于是由「有失步」反推「核心不成立」：

`Core (Src3 part_early)` → `Core (Conn3 part_early)`（`TRUnits.With_units` 的 `U_old` ＋ `TRCommon.core_less` ＋ `TRGate.re_core`，与冻结的 `TRUnits.units_core` 内部用的是同一条路）→ 与 `part_early_desync` 矛盾。

所以 HS670 里登记为 OPEN 的那一格，本轮**关闭为 NO**。等价式不适用并不妨碍判定，只是要走它的前向那一半。

## 四、HS-F363 第一项：`One_way` 不是额外条件

`HSH3Early.one_way_from_fit`：`H3Fit t s c b d e` 加 `xs c = t` 就给出 `TRExact3.One_way c`。证明只是把 `HFXBudget.H3Budgeted` 里两端各自的 `HFXH3Plays.In_` 取出来喂给 `HSH3Core.one_way_pair`（F358 之后它允许两端各用自己的参数）。

于是 `HSH3Safe.verdict_from_domain` 的剩余条件里，**`One_way` 与 `Full_frames` 都已经是域内义务的推论**。还要额外给的是三项，不是两项（F369）：

| 条件 | 状态 |
|---|---|
| `Full_frames` | 已由执行域推出 |
| `One_way` | **本轮**已由执行域推出 |
| `Prompted` | 尚需提供 |
| `Done_then` | 尚需提供 |
| `TRConn3.In_turn` | **尚需提供**（响应开始之前是否读取过请求单元，正是 HS671 的核心问题之一，不能从剩余义务里消失） |

F363 的第二项（`Prompted` 在相应执行条件下能否推出 `Done_then`，经 `HFXH3End.end_grounds`、`drained_step` 与读取单元非空性）本轮没有做，留下一轮。

## 五、HS-F367：取消流上没有任何响应段

HS671 证了 HS666 的取消执行在首流上没有 `Answers`，报告还顺带说了没有 `Stray`，但当时没有定理。本轮补上，并且给出两者共同的理由：

- `HSH3Early.cut_zero_no_span`：那条流上服务器根本没有消息段（`msgs false false 0 (full3 cut_c false 0) = []`）；
- `HSH3Early.cut_no_stray_zero`：所以也没有 `Stray`。

两条规则（`N_for` 与 `N_none`）都要先有一个响应段，段都不存在，归属与失源两种事实就都不存在。

## 六、本轮没有做什么

- 没有判定「任意域内执行里的任意提前声明」：一般形式要的是「读方切出的消息短于写方的消息」这一条前提，哪些域内执行一定满足它还没有证。
- 没有说提前声明违反了 HTTP/3 的哪条规范义务。这是 SD 2.0 定义下的失步判定，不是规范违反判定；`HFXH3End.CStep` 的 `CS_done` 只要求存活，HF 专门保留了这种执行能力。
- 没有碰 HS671 的第三问（生成来源），也没有改任何冻结定义。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDIdle HSDInterp HSDOne HSDTwo HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3153 -->
