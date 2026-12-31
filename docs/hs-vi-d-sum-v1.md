# HS-VI-D／HS690：三个 HTTP 版本的判定边界总结

本轮一个文件：`theories/HSVers.v`。HTTP/3（HS682–HS684）、HTTP/2（HS685–HS689）各自答完之后，本轮把 HTTP/1.1 也放进同一个框架（`HSSeen.Settles`），然后把三条结论放进一条定理（`HSVers.versions_table`），并按用户要求把四件事分开登记：协议本身给出的消息身份与关联保证、判定事务来源还需要的语义事实、SD 2.1 无失步的充分条件、真实实现尚未完成的来源忠实性义务。HS-VI-D 到此收尾。

## 验收四问

**一、本轮获得了什么新的 HTTP 安全知识？**

HTTP/1.1 上的同一条结论，现在也是关于**性质**的，而不只是一个反例。HSD-IV-A 早就在一条 HTTP/1.1 连接（`HSDH1.head8z`）上摆出了四种登记（`HSDSd21.zt src j`：服务器说那个被取用的八位组是为请求 `src` 写的，客户端说它把它用在请求 `j` 上），并证明 SD 2.1 恰在 `src <> j` 时有失步（`HSDSd21.zt_is`）。本轮把它读成两条不可确定性：

- `HSVers.h1_take_not_on_conn`：形式化连接投影（`TRMade1.conn`）定不下客户端把某个八位组用在哪条请求上（`zt 0 0` 与 `zt 0 1` 投影相同、使用事实相反）；
- `HSVers.h1_plus_not_on_use`：投影**加上**客户端的使用事实，仍然定不下 SD 2.1 判定（`zt 1 0` 与 `zt 0 0`：同一条线路、同一组使用、相反判定）。

于是三个版本第一次落在同一个形状上，并且写进了一条定理 `HSVers.versions_table`。这条定理回答的是**信息是否充分**，不是说三个协议都有失步：每一行说的是「某个判定不是该视角的函数」，而不是「该版本存在失步」。

**二、这个结论适用于哪些现实软件、版本、配置和行为？**

每一行都绑在一个形式化执行域上，没有一行是关于某个真实程序的：

| 版本 | 执行域 | 连接 |
|---|---|---|
| HTTP/1.1 | `TRMade1.RRun`（规则 `QARead.std origin_late`，客户端 `HSIdle.cl_should`，服务器 `HSRefuse.origin_late`） | `HSDH1.head8z`，一个请求、一条响应、一个被取用的八位组 |
| HTTP/2 | `TRMade2.RRun`（建在 `HFXH2Free.IRun` 上） | `TRMade2Ex.two_c`，HS642 两流交换经 `HFXH2Into.shape` 的投影 |
| HTTP/3 | `TRMade3.WRun` | `HSH3Lanes` 的两源混合执行（`TRMade3.conn`） |

都没有中间代理，都只有一条连接。所谓「形式化连接投影」是模型里的事件表，不是实际抓包所见（HS-F382）：投影里还留着 `TRMade3.CEnd`、`TRMade3.CDone` 这类模型事件，本轮也没有证明它能从真实网络观测恢复。只能这样用：如果实际观测可由该投影得到，那么它同样不足以决定判定。

**三、哪些经过数学证明，哪些依赖源码审查、实验或外部假设？**

`theories/HSVers.v` 全部经 Rocq 证明，无 `Admitted`、无公理；H1 的见证取自已在 main 的 `HSDSd21`，H2、H3 的两条直接取自 `HSH2Made`、`HSH3Seen`（本批 PR）。没有任何一条依赖源码审查或实验。

真实程序的来源登记是否忠实——也就是 `RMake`／`RSay`／`WSay` 这些登记是否真的对应程序内部「这段字节是为那条请求产生的」——没有证明，也没有源码依据，仍是 OPEN（见第四节第四项）。

**四、尚未证明的假设有没有可能直接改变安全结论？**

会改变的只有一类：见证是否落在某个真实实现的执行域内。按 HS-F383 的规矩，否定结论只对给出了见证的域成立，不自动继承到子域，也不自动继承到更大的域：

| 执行域 | 投影（＋使用事实）能否决定 SD 2.1 | 依据 |
|---|---|---|
| HTTP/1.1 的 `TRMade1.RRun`（上表那条连接） | **NO** | `HSVers.h1_plus_not_on_use` |
| HTTP/2 的 `TRMade2.RRun` | **NO** | `HSH2Made.plus_not_on_use2` |
| HTTP/2 再要求 `TRMade2.Grounded2` 的子域 | **NO** | `HSH2Made.plus_not_on_use2_g` |
| HTTP/3 的 `TRMade3.WRun` | **NO** | `HSH3Seen.plus_not_on_use` |
| HTTP/3 再要求 `HXMade3.Grounded` 的子域 | **NO** | `HSH3Seen.plus_not_on_use_g` |
| 任何特定真实实现的执行域 | **OPEN** | 见证是否在该域内，未证 |

## 一、协议本身给出的消息身份与关联保证

这一栏是「只看连接上放了什么字节就能确定的事」。三个版本都有，强弱不同：

| 版本 | 投影决定的事 | 依据 |
|---|---|---|
| HTTP/1.1 | 客户端把每个八位组记在服务器写它时所在那条请求的号下（`TRMade1.Counted_alike`），在 `ZRule ZNone`＋`TRLinkOld.H1` 的域上 | `HSDSd21.s21_counted` |
| HTTP/2 | 某端在某流上生成的第 k 条消息是谁生成的（`HFXH2Msg.Generated`）；消息边界与状态失步、`In_turn` 的那一块 | `HSH2Seen.generated_on_wire`、`HSH2Made.turn_on_conn`、`HSH2Made.part_on_conn` |
| HTTP/3 | 同上的三项（轮次、消息边界、状态），外加 `D_unsourced` 的那一块 | `HSH3Seen.turn_on_record`、`part_on_record`、`message_on_record` |

HTTP/1.1 的那一条最强，因为顺序本身就是关联：一条连接上请求与响应按序一一对应，所以「第几条」是线路上的事。HTTP/2、HTTP/3 用流号代替顺序，流号也在线路上，但**流号说的是在哪条流上说，不是为哪条请求而产生**；两者在单一来源下重合，在多来源（代理拼接、推送、服务器自己生成的错误页）下不再重合。

## 二、判定事务来源还需要的语义事实

这一栏是「必须由端内部提供、线路上没有的事」。三个版本是同一组事实的三种写法：

| 版本 | 需要的事实 | 不足的证据 |
|---|---|---|
| HTTP/1.1 | `TRMade1.Made_in_turn`（服务器的登记说每个八位组是为它被记在其下的那条请求写的）、`TRMade1.Used_as_filed`（客户端把每个八位组用在它归档的那条请求上） | `HSDSd21.s21_need`、`HSVers.h1_plus_not_on_use` |
| HTTP/2 | `TRMade2.Own_source`、`TRMade2.By_filing`；以及客户端的使用事实本身（`TRMade2.Takes`） | `HSH2Made.take_not_on_conn`、`astray_not_on_use2`、`HSH2Seen.delivery_not_on_wire` |
| HTTP/3 | `HXMade3.Own_stream`、`TRMade3.By_stream`；以及使用事实本身（`TRMade3.Takes`） | `HSH3Seen.take_not_on_record`、`astray_not_on_use`、`own_not_on_use` |

两层分离在三个版本上都已两面证齐：加上使用事实就能确定使用事实（`HSH2Made.take_on_use2`、`HSH3Seen.take_on_use`），只有投影则不能（`HSVers.h1_take_not_on_conn`、`HSH2Made.take_not_on_conn`、`HSH3Seen.take_not_on_record`）。而归属（`Astray`）与完整判定在加上使用事实之后仍然定不下来，这就是三个版本共同的那一行。

## 三、SD 2.1 无失步的充分条件

这一栏按 HS-F384 的规矩**把前提写全**，不省略任何一条：

| 版本 | 充分条件 | 结论 | 依据 |
|---|---|---|---|
| HTTP/1.1 | `TRMade1.RRun` ∧ `ZRule ZNone`(conn) ∧ `TRLinkOld.H1`(conn) ∧ `Made_in_turn` ∧ `Used_as_filed` | 无 SD 2.1 失步 | `HSDSd21.s21_safe` |
| HTTP/2 | `TRMade2.RRun` ∧ （∀who，`TRMade2.Consistent` who conn）∧ `Grounded2` ∧ `Own_source` ∧ `By_filing` | `~ TRMade2.Astray`，再由 `TRMade2.sound_desync`（同一个 `Consistent` 前提）得 `~ Desync_plus` | `TRMade2.own_fine`＋`TRMade2.sound_desync` |
| HTTP/3 | `TRMade3.WRun` ∧ （∀w，`TRMade3.Sound3` w）∧ `HXMade3.Grounded` ∧ `Own_stream` ∧ `By_stream` | `~ TRMade3.Astray` ∧ `In_turn`，再由 `TRMade3.sound_desync`（`Sound3` ∧ `Prompted`）得 `~ Desync_plus` | `TRMade3.own_fine`＋`TRMade3.sound_desync` |

三条都不与本轮的否定结论冲突：否定结论说的是「不能只凭投影和使用事实算出判定」，充分条件说的是「只要端内部确实满足这些登记要求，判定就是无失步」。前者是关于证据的，后者是关于条件的。

## 四、真实实现尚未完成的来源忠实性义务

这是整条 HS-VI-D 唯一的外部义务，三个版本共有，一条都没有完成：

| 义务 | 状态 | 说明 |
|---|---|---|
| 来源登记相对下层执行的保守性 | **已完成（HTTP/2、HTTP/3）** | `TRMade2.lift_run`、`TRMade2.rrun_i`；HTTP/3 同形。登记层不排除任何下层执行 |
| 任意 `HFXH2Wire.WRun` 与 `TRMade2.RRun` 的无条件双向对应 | **未建立** | 两层之间隔着 `HFXH2Into.shape`，`from_wire` 带 `sized`、`Behaves` 等条件（HS-F387） |
| 真实程序的来源登记忠实性 | **OPEN** | 没有任何一条证明说某个真实程序写出的字节确实是为它登记的那条请求产生的 |
| 形式化连接投影与实际网络观测的关系 | **未证** | 投影里留着模型事件；只做了对否定结论有利的单向使用（HS-F382） |

第三条是最重要的一条：本轮所有的否定结论都在说「线路不够，要端内部的事实」，而「端内部的事实」在真实程序上目前只能靠假设。这条假设如果被证伪——也就是某个实现的登记与它实际的产生关系不符——受影响的不是本轮的否定结论（它们只会更强），而是第三节那三条充分条件在该实现上的可用性。

## 本轮没有做什么

- 没有建立一般的信息论或可观察性元理论，只在三个版本上实例化同一个框架（`HSSeen.Settles`）。
- 没有证明任何版本的形式化连接投影可以从实际网络观测恢复，也没有证明它可逆。
- 没有给 HTTP/1.1 新建执行或见证，全部取自 `HSDSd21`。
- 没有判断三个版本的合规执行域在什么条件下能保证 SD 2.1 无失步——那是下一阶段的问题，本轮只把「需要哪些端内部事实」列清楚。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSd21 HSDSent HSDStraight HSDStrict HSDTwo HSDUnasked HSDVerdict HSDWire HSDWireSem HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2Made HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Seen HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Lanes HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Seen HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSeen HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVers HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3673 -->
