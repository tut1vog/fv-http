# HS-VI-C／HS673：冻结提取与真实生成来源的对照（HS-F365、HS-F366）

本轮一个文件：`theories/HSH3Made.v`，接上 HF 线的 G10（`theories/HXMade3.v`，PR #1013）。HS671 只登记了缺口，本轮按用户要求**把对照证成定理**。

**编号对应**：用户本轮对 1019 提的两项意见与 1018 里已用掉的 HS-F368、HS-F369 重名，按协调者的要求改用下一个空闲编号——**HS-F370** 是「`ahead_c` 很可能可以直接证明不满足 `H3Fit`」，**HS-F371** 是「来源标签还缺少与实际响应的直接绑定」。两项本轮都已整改。

**结论**

| G10 的来源标注 | 同流已读取时的冻结提取 | 同流未读取时的冻结提取 |
|---|---|---|
| 本流请求 `Some 0` | `Answers ((0,false),0) ((0,true),0)` | `Stray ((0,false),0)` |
| **另一个请求流编号** `Some 4` | 同上 | 同上 |
| 无请求来源 `None` | 同上 | 同上 |

定理是 `HSH3Made.read_then_answers` 与 `HSH3Made.unread_then_stray`：对**任意**满足 `HXMade3.Named` 的来源，都存在一条 `HXMade3.MRun`，其连接投影 `HXMade3.under` 恰为那一条执行、**且该条响应的来源就是这个标注**（`HXMade3.Source_of t 0 0 src`，经 `HXMade3.wire_blind`，F371），而冻结提取给出的事实与来源无关。**三种标注的来源事实不同，提取出的事实相同。**

**第二行的表述按 F371 收紧了**：在 `fit_c` 里根本没有流 4 的请求，`Named (Some 4)` 只保证 4 是合法的请求流编号，所以那是「指向另一个请求流编号的来源标注」，不是「另一个真实存在的请求」。真实存在的那一条见 `HSH3Made.mix_other_request`：在 HS663 的双流执行上，**服务器在流 0 上开始作答之前确实已经读到过流 4 请求的一个帧**（`HXMade3.Heard_of 4`），而同一条投影同样容纳任意来源标注，提取出的仍是同一个 `Answers`。

**这属于哪一层执行域**：`HSH3Made.any_source_over` 对任意 `HFXH3End.CRun` 成立；`fit_c` 是域内执行（`HSH3Fit.H3Fit`），`ahead_c` **只证到传输层可达**（`xgo`／`XRun`），没有证域内义务。**待用户评审。**

## 一、未读取一侧要一条新执行

G10 现有的见证（`HXMade3Ex.ahead`、`HXMade3Ex.both`）在冻结提取下**得不到任何响应段**：它们的 `XSay` 不带字段声明（`None`），而 `TRConn3.full3` 经 `TRConn3.written` 只认已声明字段的那一项（HF 线的 F347 也点了这组见证的格式限制）。所以本轮自己造了一条：

`HSH3Made.ahead_events` 就是 HS660 的事件表，**只把服务器读请求的那一步移到它写完响应之后**，字节一个没改。于是：

- `HSH3Made.ahead_is_a_run`：可达（经 `HFXH3Free.xgo` 与 `HFXH3End.xrun_c`，传输层）；
- 响应段还是那 12 个八位组；
- `HSH3Made.ahead_unread`：服务器开始写响应时，该流一无所读（`TRConn3.Asked_by` 不成立）；
- `HSH3Made.ahead_stray`：所以冻结提取把这条响应记为 `Stray`（经 HS671 的 `HSH3Why.stray_from_any_unread`）。

**它已经被证明不在合规域里（F370）**：`HSH3Made.ahead_not_in_domain` 说 `~ exists st c b d e, H3Fit ahead_t st c b d e`。原因正是用户指出的那一处——挪动读取之后，服务器在事件 23 交付了请求的解码字段，而要到事件 33 才读到这些字段所在的 HEADERS，这与 `HSH3Src.delivery_source`（合规执行必须先读到对应位置的 HEADERS）直接冲突。所以报告此前写的「尚未证明合规」改为 **「已证明被合规域排除」**：它是**传输层对照见证**，有价值，但**不能承担 HTTP/3 合规执行域反例的任务**。

已读取一侧直接用 HS660 的 `HSH3Core.fit_c` 与 HS671 的 `HSH3Why.fit_answers`。

## 二、为什么三种来源都能配上同一条投影

`HXMade3.any_labels` 把任意来源标注配到任意 `CRun` 上。`HSH3Made.any_source_over` 是它的一个薄封装：给定 `CRun c s` 与任意 `Named src`，就有 `MRun t s`、`under t = c`、`makes t = [src]`。

于是同一条连接投影上，三种来源各有一条 G10 执行，而 `TRConn3.Conn3` 只看投影——**冻结的 HTTP/3 提取在定义上就无法区分它们**。这正是 SD2-F53 作为提取约定与 G10 来源模型之间的缺口，现在是定理而不是说明。

## 三、HS-F365：写出之前读过，和生成之前读过

两个问题要分开：

| 问题 | 谓词 | 本轮状态 |
|---|---|---|
| 响应**开始写出**之前是否已读取请求单元？ | 冻结的 `~ TRConn3.Unasked_at`（看 `TRConn3.Starts_at`，即 `XSay` 的位置） | HS671 已有条件结论（限已提取为 `Answers` 的响应） |
| 响应**生成**之前是否已读取其来源请求的单元？ | G10 的 `HXMade3.Grounded`（看 `MMake`） | 由 G10 回答，**不由投影决定** |

`HSH3Made.grounded_not_from_wire` 把第二行的「不由投影决定」证了出来：HF 线的 `HXMade3Ex.ahead_all` 给出同一条投影上两种判定——`Grounded (ahead (Some 4))` 成立而 `Grounded (ahead (Some 0))` 不成立。所以「生成之前读过」**不是投影的函数**，而冻结提取的条件是。两个问题因此不能相互替代。

## 三之二、三层证据现在各自到哪一步（F371）

| 证据 | 状态 | 依据 |
|---|---|---|
| 来源标签无法由连接投影恢复 | **已证** | `read_then_answers`、`unread_then_stray`、`grounded_not_from_wire` |
| 实际存在的另一条请求可以作为来源标注的对象 | **已补具体见证** | `mix_other_request`（流 4 的请求真实存在且已被读到） |
| 合规执行中发生独立定义的事务失步 | **OPEN** | 本轮的未读取见证已被证明不在合规域（`ahead_not_in_domain`） |

关于 `Grounded`：`HXMade3.any_labels` 把所有 `MMake` 排在最前面，所以用它配出的执行对 `Some j` 一律不满足 `Grounded`（`None` 则空真满足）。要给「流 4 的请求确实先被读到，然后才为它生成响应」配一条 `Grounded` 的执行，需要能把 `MMake` 放在指定位置的构造，G10 目前只有示例里的手工构造（`HXMade3Ex.with_`），没有一般引理。本轮因此只证到「那条请求真实存在且已被读到」，把一般放置引理作为对 HF／SD 线的请求登记。

## 四、登记为 SD 的维护事项（冻结定义不动）

用户的裁决是：现阶段已有投影表达能力不足的证据，但**尚未**证明冻结 SD 2.0 的五项核心本身有缺陷，冻结定义保持不变。本轮按此登记：

- **已证**：存在两条 G10 执行，连接投影相同而生成来源不同，冻结提取给出同一事实（`read_then_answers`、`unread_then_stray`、`grounded_not_from_wire`）。
- **未证**：两条执行的**独立事务失步判定不同**。要严格证明「当前投影不足以判定这类事务失步」，还需要一个不只依赖投影的独立判定，再证它在这两条执行上取不同值。G10 的来源模型给了这个判定的材料，但 SD 2.0 一侧还没有对应的失步定义，所以这一步不在本轮。
- **不做**：不改 `TRConn3.Unasked_at`，不改五项核心，不把 G10 的来源塞进冻结提取。

## 五、顺带做了 HS-F363 的简化路线

用户批准优先试的那条更短的路线成立：`HSH3Made.no_desync_from_domain`

> `xs c = t` ＋ `HFXH3End.CRun c s` ＋ `HSH3Fit.H3Fit t …` ＋ `HFXH3End.Prompted c` ＋ `TRConn3.In_turn c` ⟹ `~ Desync3 c`

**不要 `TRExact3.Done_then`，也不要 `TRExact3.One_way`。** 步骤就是用户列的那几条：`HSH3Safe.sound3_from_fit` 给两端 `Sound3`，`HSH3Core.full_frames_from_fit` 给 `Full_frames`，`TRConn3.conn3_core` 给 `Core (Conn3 c)`，`TRExact3.exact_no_desync` 把它变成连接事实层面无失步，单元层面用 `HSH3Safe.no_unsourced`，两半由 `TRUnits.desync_u_is` 合起来。

**它给不出 `Core (Src3 c)`**：那条回路要用等价式，因而仍要 `Done_then`。用户建议再试一条路线——直接用 `TRUnits.units_core` 把 `TRConn3.conn3_core`、`TRExact3.exact_no_desync` 与 `HSH3Safe.no_unsourced` 三者组合起来，绕开 `TRUnits3.src3_core` 对 `Done_then` 的依赖。**本轮没有做，也不据此宣称 `Core (Src3 c)` 已成立**，留作下一轮的待验证路线。所以「独立失步定义」这一侧的剩余条件已经只剩 `Prompted` 与 `In_turn` 两项（F369 提醒的 `In_turn` 在内），而「五项核心成立」那一侧还要 `Done_then`。`Prompted ⟹ Done_then` 因此降为次要任务，但没有消失。

## 六、本轮没有做什么

- `ahead_c` **没有**证域内义务（`HSH3Fit.H3Fit`），所以它是「传输层可达的见证」而不是「域内执行」；用户已裁定「流已存在但尚无请求字节到达的提前响应」是**有条件允许**，具体合规见证仍 OPEN，这条执行也还不是那个见证（它只说明提取与来源无关）。
- 没有判定这两条执行里哪一条「真的」失步——那要等上面说的独立判定。
- 没有碰 HS672 判出的提前声明结论，也没有改任何冻结定义。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDIdle HSDInterp HSDOne HSDTwo HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3167 -->
