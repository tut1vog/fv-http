# HS-VI-D／HS688–HS689：HTTP/2 的判定落在哪一层

本轮一个文件：`theories/HSH2Made.v`。HS685 说 HTTP/2 的联合层没有生成来源的登记，要四件接口；HF 线核对后给出：SD-2.1-B 的 `theories/TRMade2.v` 已经全部提供，与 `TRMade3` 同形。本轮据此在那一层上做 HS688（实例化三层）与 HS689（HTTP/2 的 SD 2.1 判定能否由投影决定），**没有改 HF 的任何文件，也没有再造一套登记**。

## 验收四问

**一、本轮获得了什么新的 HTTP 安全知识？**

HTTP/2 与 HTTP/3 落在同一处，而且各有自己的见证：SD 2.1 的失步判定分成「只看形式化连接投影的部分」与「归属」两块（`HSH2Made.plus_split2`），后者不被投影决定，**连客户端的使用事实也补不上**（`HSH2Made.plus_not_on_use2`、`astray_not_on_use2`）。见证是 SD-2.1-B 的 `TRMade2Ex.normal_fine` 与 `other_seen`：同一条连接（HS642 两流交换的投影 `two_c`）、同一组 `RTake` 使用事实、两张来源表、相反判定，两条都满足 `TRMade2.Grounded2`（`HSH2Made.two_part_free` 还说明这对执行上投影那一块本来就不成立，所以差别全在归属）。

第二件：HS685 用的较粗投影 `HSH2Seen.wire_of`，**经 `HFXH2Into.shape` 映射之后**，是这份投影的函数（`HSH2Made.shape_wire`）。所以 HTTP/2 的否定结论不是「把读取事件扔掉」换来的。要说清楚的是（F385）：这**不**等于「知道 `TRMade2.conn` 就能还原 `HFXH2Wire.wev` 的事件表」——`shape` 丢掉了每个 `WSay`、`WRead` 的一部分（位置、帧自身的八位组、表的选择），本轮没有、也不打算证明它可逆。

**二、这个结论适用于哪些现实软件、版本、配置和行为？**

SD-2.1-B 的 HTTP/2 执行层（`TRMade2.RRun`，建在 `HFXH2Free.IRun` 上）与 `TRMade2Ex.two_c` 那条两流连接；`two_c` 是 HS642 执行（`HFXH2Wire.WRun`）经 `HFXH2Into.shape` 的投影，所以这条连接本身来自真实构造的 HTTP/2 交换。不针对任何实现、版本或配置。

**三、哪些经过数学证明，哪些依赖源码审查、实验或外部假设？**

全部经 Rocq 证明，无 `Admitted`、无公理。见证取自已在 main 的 SD-2.1-B 结果，本轮没有新增见证，也没有新增外部假设。

**四、尚未证明的假设有没有可能直接改变安全结论？**

与 HTTP/3 同形的两条，按 F383 的规矩按域登记：

| 执行域 | 形式化连接投影（＋使用事实）能否决定 SD 2.1 | 依据 |
|---|---|---|
| HTTP/2 的 `TRMade2.RRun` 模型 | **NO** | `HSH2Made.plus_not_on_use2` |
| 再要求 `TRMade2.Grounded2` 的子域 | **NO** | `HSH2Made.plus_not_on_use2_g` |
| 特定真实实现的执行域 | **OPEN** | 见证是否在该域内，未证 |

另外，`two_c` 之外的任意连接上能否也造出这样一对，本轮没有证（HTTP/3 那边由 `HXMade3Put.grounded_lanes` 给出一般构造，HTTP/2 还没有对应的一般存在定理）。这不影响上表，只影响结论的覆盖面。

## 一、HS688：HTTP/2 上的三层

两种视角与 HTTP/3 同名同形：`HSH2Made.Same_conn`（`TRMade2.conn` 相同）、`HSH2Made.Same_use2`（投影相同且 `TRMade2.Takes` 的集合相同），判定记作 `On_conn`、`On_use2`，`Grounded2` 子域上记作 `On_conn_g`、`On_use2_g`。框架引理直接取自 `HSSeen`（HS685 拆出来的那一份）。

| 层 | 性质 | 定理 |
|---|---|---|
| 一、投影就决定 | `TRFreeRun.In_turn2`、判定的投影那一块 `HSH2Made.Wire_part2` | `turn_on_conn`、`part_on_conn`（都经 `conn_of`） |
| 二、投影＋使用事实才决定 | 客户端取了哪个八位组（`TRMade2.Takes`） | `take_on_use2`，而 `take_not_on_conn`、`take_not_on_conn_g` 说只有投影不够（F386） |
| 三、两者都不决定 | 归属 `TRMade2.Astray`、判定 `TRMade2.Desync_plus` | `astray_not_on_use2(_g)`、`plus_not_on_use2(_g)` |

第二层的两半都已证（F386）：加上使用事实就能定（`take_on_use2`），只有投影则不能——`TRMade2Ex.normal` 与 `TRMade2Ex.swapped` 是同一条连接 `two_c`、同一张来源表（`[Some 3; Some 1]`）、都满足 `Grounded2` 的两条执行，差别只在客户端用了哪些八位组，于是 `Takes t 0 3` 在一条上成立、在另一条上不成立（`HSH2Made.take_not_on_conn_g`，一般域的版本 `take_not_on_conn` 由 `HSSeen.settles_domain` 推出）。注意这与 PR 1070 的 `HSH2Seen.delivery_not_on_wire` 不是一回事：那条说的是另一层（`HFXH2Wire.WRun`）上的另一个性质（`HFXH2Msg.Delivered`）。

`HSH2Made.use2_is_finer` 与 `HSSeen.settles_domain` 把方向写明：投影能决定的，加上使用事实、或缩小到 `Grounded2` 子域都还能决定；定不下来的要在各自的域上给见证——本轮的四条否定结论都是先在 `Grounded2` 子域上证的。

## 二、HS689：判定的拆分与定位

`HSH2Made.plus_split2`：对任何 `RRun` 执行，

```
Desync_plus t  ⟺  Wire_part2 (conn t) ∨ Astray t
```

其中 `Wire_part2 c := Desync_u (wire_deeds c) (Took2 c) (Unsent2 c)`，只看投影。这是把 `TRMade2.desync_is` 按「看得见／看不见」重新分组，与 HTTP/3 的 `HSH3Seen.plus_split` 一一对应。

`HSH2Made.two_part_free` 定位那对见证：两条执行的投影都是 `two_c`，`Wire_part2 two_c` 对两条都不成立（经 `TRMade2.same_quiet` 与 `TRMade2Ex.two_ends` 的 `Consistent`），一条 `~ Astray`、一条 `Astray`，使用事实相同、两条都 `Grounded2`。所以**两个相反判定之间的全部差别就是归属一项**。

这一条与 main 上已有的 `TRMade2Ex.frozen_loses`（没有只看 `conn` 的性质能判定 `Astray`）的关系：那条说的是「投影决定不了」，本轮多出来的是「加上客户端使用事实仍然决定不了」，以及把它放进三层框架、与 HTTP/3 用同一套语言表述。

## 三、两份投影的关系

`HSH2Made.shape_wire`：`map shape (wire_of h) = filter on_iwire (map shape h)`，逐事件由 `HSH2Made.on_iwire_shape`（`on_iwire (shape e) = on_wire e`）。

读法要严格按定理的字面（F385）：HS685 那份只留「把字节放上连接」的投影，**在 `shape` 映射之下**是 `TRMade2.conn` 的函数。因此 HTTP/2 的三层结论不依赖于「扔掉读取事件」这一步。它没有说 `conn` 能还原原始的 `wev` 事件表：`HFXH2Into.shape` 把 `WSay`、`WRead` 的位置、帧自身的八位组与表选择都丢掉了，本轮不证它可逆，也不需要——HS689 的否定结论用不到这一步。

## 四、本轮没有做什么

- 没有改 HF 的任何文件，没有新增来源登记，也没有碰 SD-2.1-B 的定义。
- 没有在 `two_c` 以外的连接上造这对见证，也没有证 HTTP/2 版的一般存在定理（`HXMade3Put.grounded_lanes` 的对应）；需要时请 HF 或 SD 线补。
- 没有证明形式化连接投影等于实际网络观测（F382 的同一条限定，HTTP/2 同样适用）。
- 没有动 HTTP/3 的结论与 HS685 的文件。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSd21 HSDSent HSDStraight HSDStrict HSDTwo HSDUnasked HSDVerdict HSDWire HSDWireSem HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2Made HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Seen HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Lanes HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Seen HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSeen HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3667 -->
