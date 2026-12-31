# HS-VI-D／HS682–HS684：形式化连接投影决定什么，什么必须有端点内部证据

本轮一个文件：`theories/HSH3Seen.v`。HS678–HS679 给了一条连接的两种执行，形式化连接投影分不开，而 SD 2.1 判定相反（`HSH3Lanes.mix_two_verdicts`）。本轮把那一个反例变成关于**性质**的陈述：给定一种「看执行」的方式，一个性质被它**决定**，当且仅当这种方式分不开的两条执行在这个性质上一致。由此得到三层，并且三层严格可分。

## 验收四问

**一、本轮获得了什么新的 HTTP 安全知识？**

HTTP/3 的事务同步判定里，有一部分是形式化连接投影本身决定的，有一部分无论怎么看这份投影都定不下来，而且这条界线可以精确画出来：SD 2.1 的失步判定分成四项（`TRMade3.desync_is`），前三项是连接投影的函数，第四项（归属，`TRMade3.Astray`）不是；在 HS678 的那对执行上前三项都不成立，所以两个相反判定之间的**全部**差别就是归属一项（`HSH3Seen.mix_part_free`）。因此「响应是为哪一个请求生成的」不是模型记少了的偶然缺口，而是任何只看这份投影（及其函数，见第二节 F382）的判据都填不上的缺口。

**二、这个结论适用于哪些现实软件、版本、配置和行为？**

适用范围与 HS678 相同，不扩大：HF-X 的 HTTP/3 联合模型（`HFXH3End` 的事件层）、`HSH3Core.mix_c` 那条两流连接的执行域，以及 SD 2.1（`TRMade3`）的判定。判定框架本身（`HSSeen.Settles` 及其三条引理）不涉及 HTTP，对任何「有运行、有等价关系」的层都成立，HTTP/2 的层也在内；但 HTTP/2 的实例化本轮**没有**做（见第四节）。结论不针对任何具体实现、版本或配置，它是关于这份投影的信息量的。

**三、哪些经过数学证明，哪些依赖源码审查、实验或外部假设？**

全部经 Rocq 9.3.0 证明，无 `Admitted`、无公理、无 `Axiom`。见证全部复用已合入 main 的 HS678–HS679 结果，没有新增外部假设。

**四、尚未证明的假设有没有可能直接改变安全结论？**

会，而且方式是**换执行域**，不是推翻本轮的证明。不可确定性是对一个执行域说的：`E' ⊆ E` 时，`¬Settles(E, 视角, P)` **推不出** `¬Settles(E', 视角, P)`，因为 `E'` 上可能根本没有那对见证。所以本轮的结论按域分别登记（F383）：

| 执行域 | 形式化连接投影（＋使用事实）能否决定 SD 2.1 | 依据 |
|---|---|---|
| 当前 HTTP/3 `TRMade3.WRun` 模型 | **NO** | `HSH3Seen.plus_not_on_use` |
| 再要求 `HXMade3.Grounded` 的子域 | **NO** | `HSH3Seen.plus_not_on_use_g`、`grounded_table` |
| 特定真实实现的执行域 | **OPEN** | 见证是否在该域内，未证 |
| 已证明来源不变量的实现域 | 需要单独证明 | 该域上的见证要重造 |

方向是单向的：形式化投影**能**决定的性质，缩小域后仍然能决定（`HSSeen.settles_domain`，`grounded_table` 的前两条就是这样搬下来的）；**定不下来**的性质缩小域后要重新给见证。所以「真实实现只能产生两条见证中的一条」这个尚未排除的可能，不会推翻第一、二行的 NO，但会让第三行从 OPEN 变成 YES——那时安全含义就从「必须取得端点内部证据」减弱为「可以靠实现不变量补足」。消除它要靠 DELTA、IV 两线的实现侧来源义务，这是本轮最该优先消除的假设。

## 一、HS682：一种看执行的方式决定一个性质

（这一组一般引理本轮写在 `theories/HSH3Seen.v` 里，HS685 把它们原样搬进了 `theories/HSSeen.v`，好让 HTTP/2 一侧共用；定理与证明没有变，下面按搬家后的名字写。）

`HSSeen.Settles run same P` 说：`same` 等同的两条运行在 `P` 上一致。`same` 写成关系而不是投影函数，是为了让「使用事实相同」这种以集合给出的视角也能表达。三条一般引理，都与 HTTP 无关：

| 定理 | 内容 |
|---|---|
| `HSSeen.view_settles` | 从 `same` 决定的值上读出来的性质，被 `same` 决定 |
| `HSSeen.settles_read` | 反过来：被决定的性质，在运行上与一个**只看视角**的性质一致（`same` 自反、对称、传递时） |
| `HSSeen.settles_finer` | 粗的视角决定的，细的视角也决定 |

`settles_read` 是这组定义有意义的理由：被决定不只是「两条运行碰巧一致」，而是等价于「存在一个只依赖视角的判据，在所有运行上与它同真假」。

## 二、HS683：两种视角，三层

两种视角：

- **形式化连接投影**（`HSH3Seen.Same_record`）：`TRMade3.conn` 相同。**它不是「实际网络观测」**：它保留的是 HF 联合执行的 `cev`，其中含 `CEnd`、`CDone` 这类模型事件，本项目没有证明这些都能从实际抓包恢复。所以本报告一律称「形式化连接投影」，凡涉及现实可观察性的地方分开说（F382）。
- **形式化连接投影＋使用事实**（`HSH3Seen.Same_use`）：投影相同，且 `TRMade3.Takes` 的集合相同——客户端把哪个响应字节当成了哪个请求的答复。使用事实不在投影里，但客户端知道自己的。

两者与现实观测的关系是单向的，而且对本轮的**否定**结论有利：若实际观测是形式化投影的函数（投影相同则观测相同），那么由 `HSSeen.settles_finer` 的逆否，形式化投影定不下来的性质，实际观测同样定不下来。反过来——实际观测能定的事形式化投影也能定——**没有**证明，本报告不用。

本轮把使用事实取为 `Takes` 的**集合**（与 HS679 的 F380 验收口径一致）；两条见证执行实际上连 `WTake` 列表都逐项相同。

| 层 | 性质 | 定理 |
|---|---|---|
| 一、投影就决定 | `TRConn3.In_turn`、SD 2.1 判定的前三项（`HSH3Seen.Wire_part`） | `turn_on_record`、`part_on_record`、`message_on_record` |
| 二、投影＋使用事实才决定 | 客户端取了哪个响应（`TRMade3.Takes`） | `take_on_use`，而 `take_not_on_record` 说投影不够 |
| 三、两者都不决定 | 归属 `TRMade3.Astray`、SD 2.1 判定 `TRMade3.Desync_plus`、来源登记 `HXMade3.Own_stream` | `astray_not_on_use`、`plus_not_on_use`、`own_not_on_use` |

三层严格可分：第二层不落在第一层（`take_not_on_record`，见证是 `mix_c` 上一条不含 `WTake` 的提升执行 `mix_lift` 与 HS679 带 `WTake` 的执行）；第三层不落在第二层（`mix_two_verdicts`、`mix_two_sources`）。汇总在 `HSH3Seen.seen_table`。

整张表在 `HXMade3.Grounded` 子域上同样成立（`HSH3Seen.grounded_table`）：四条否定结论本轮都是**先在子域上证**（`take_not_on_record_g`、`astray_not_on_use_g`、`plus_not_on_use_g`、`own_not_on_use_g`，两条见证执行都满足 `Grounded`），一般域的版本由 `HSSeen.settles_domain` 推出；两条肯定结论则相反，是从一般域搬下来的。这样「`Grounded` 下也定不下来」这条重要结论就有了自己的定理，而不只是上游见证的一个前提（F383）。

## 三、HS684：SD 2.1 判定的四项拆分

`HSH3Seen.plus_split`：对任何 SD 2.1 执行，

```
Desync_plus t  ⟺  Wire_part (conn t) ∨ Astray t
```

其中 `Wire_part c := D_message (deeds3 c) ∨ D_state (deeds3 c) ∨ D_unsourced (Took3 c) (Unsent3 c)`，三项都只看投影，所以第一层（`part_on_record`）。这不是新证明，是把 `TRMade3.desync_is` 按「看得见／看不见」重新分组。

`HSH3Seen.mix_part_free` 据此定位 HS678 那对执行的差别：两条执行的投影都是 `mix_c`，`Wire_part mix_c` 对两条都不成立，所以

- 第一条：`~ Astray`，判定为不失步；
- 第二条：`Astray`，判定为失步。

也就是说，**两个相反判定之间的全部差别就落在归属一项上**。配合 `TRMade3.sound_desync`（在 `Sound3` 与 `Prompted` 下 `Desync_plus ⟺ Astray`）可以进一步说：在健全且有请求的连接上，SD 2.1 的判定**整个**落在第三层。

端点内部证据足够时判定就回来了，这一侧已有，前提要写全（F384）：`TRMade3.own_fine` 的完整陈述是

```
WRun t s  ∧  (∀ w, Sound3 w (xs (conn t)))  ∧  Grounded (inner t)
          ∧  Own_stream (inner t)  ∧  By_stream t
   ⟹  ~ Astray t  ∧  In_turn (conn t)
```

`Sound3`（线路健全）不能省。再要由此宣布「SD 2.1 无失步」，还要 `TRMade3.sound_desync` 的前提：`Sound3` 与 `HFXH3End.Prompted`，它们把 `Desync_plus` 收缩成 `Astray`。本轮用到这条完整形式的地方是 `HSH3Lanes.mix_w_own_fine`（那里 `Sound3` 由 `HSH3Safe.sound3_from_fit` 给出）。所以第三层不是「无解」，是「需要记录以外的证据，并且连接层本身要健全」。

## 四、HTTP/2 这一侧

同一个问题在 HTTP/2 上就是 `HSH2Src` 自 HS644 登记的 **P3c**：「响应确实是为那个请求的事务生成的」，当时的理由是「这是服务器自己处理过程的事实，HF-X 不记这种事实」。本轮的结果把这个缺口的性质改写了一半：在 HTTP/3 上已经证明它**不是**记少了，而是任何基于记录的视角都定不下来。

HTTP/2 上还没有证。差的不是框架（`Settles` 一组引理与协议无关），而是 HTTP/2 层没有生成来源的登记——没有 `HXMade3` 的 `MMake` 那样的事件，所以「两种来源登记、同一投影」这对见证在 HTTP/2 上还无法构造。下一步要做的就是这一件：在 HTTP/2 的联合层上加来源登记，再把 `HSH3Seen` 的三层表实例化过去。本轮**不**声称 HTTP/2 的结论。

## 五、本轮没有做什么

- 没有扩充 HTTP/3 的局部来源理论（按 1053 评审的建议）。本轮不碰 `HXMade3`、`HSH3Lanes` 的任何定义，只在它们之上分层。
- 没有证明 `HXMade3.Grounded` 本身是否被形式化连接投影决定（`blind_c` 上需要一条明确非 `Grounded` 的执行，`HSH3Lanes.blind_answer_elsewhere` 只给了「来源不是流 0」）。登记为未来工作。
- 没有证明真实实现能产生那两种业务因果历史（第四问的限定）。
- 没有改冻结定义，没有改 SD、HF、DELTA、IV 各线的文件，HTTP/3 的正式判定表不变。
- 没有在 HTTP/2 上实例化，也没有改 HTTP/2 的任何文件。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSd21 HSDSent HSDStraight HSDStrict HSDTwo HSDUnasked HSDVerdict HSDWire HSDWireSem HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Lanes HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Seen HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3628 -->
