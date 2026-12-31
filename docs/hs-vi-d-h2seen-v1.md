# HS-VI-D／HS685：HTTP/2 的联合执行给出哪些来源事实，哪些留给端点

本轮两件事：把与协议无关的判定框架拆出来（`theories/HSSeen.v`），再在 HTTP/2 的 HF-X 联合层上做第一次实例化（`theories/HSH2Seen.v`）。HTTP/3 一侧的结果（HS682–HS684）不变，只是 `Settles` 一组引理改从 `HSSeen` 取。

## 验收四问

**一、本轮获得了什么新的 HTTP 安全知识？**

HTTP/2 上，「这条响应是谁在哪条流上生成的」由连接上的字节决定，而「客户端有没有拿到整条响应」不由它决定。前者是 `HSH2Seen.generated_on_wire`：任何一端说过什么，是线路投影的函数（`HSH2Seen.said_wire`）。后者是 `HSH2Seen.delivery_not_on_wire`：HS641 的交换与 `HSH2Seen.one_unread`（同样的动作，只少了客户端最后一次读）在连接上放的字节**完全相同**（`HSH2Seen.one_same_wire`），而前者客户端拿到了整条响应，后者客户端手里只有字段段，不构成 `HFXH2Msg.Whole_`。这与 HTTP/3 的第二层结论同形：使用事实不在记录上。

**二、这个结论适用于哪些现实软件、版本、配置和行为？**

HF-X 的 HTTP/2 联合执行层（`HFXH2Wire.WRun`，策略 `lim`／`top`），见证是 HS641 的单次 GET 交换与它去掉末次读的变体。不针对任何实现、版本或配置；它说的是这一层的事件记录里有什么、没有什么。

**三、哪些经过数学证明，哪些依赖源码审查、实验或外部假设？**

全部经 Rocq 证明，无 `Admitted`、无公理。`one_unread` 由 `HFXH2Ex` 的驱动器逐步计算（`goes one_unread = true` 由 `vm_compute` 得出），不是假设出来的执行。

**四、尚未证明的假设有没有可能直接改变安全结论？**

本轮的两条结论各自绑定在 `HFXH2Wire.WRun` 这个执行域上，按 F383 的规矩：**否定**结论（交付不在线路上）不自动搬到更小的域；**肯定**结论（生成在线路上）搬得过去（`HSSeen.settles_domain`）。真正会改变后续结论的，是 HTTP/2 层**还没有**生成来源登记这一事实本身，见第三节。

## 一、把框架拆出来：`theories/HSSeen.v`

`HSSeen` 里只有 HS682 中与 HTTP 无关的部分：`HSSeen.Settles`（一种视角决定一个性质）、`HSSeen.view_settles`、`HSSeen.settles_read`、`HSSeen.settles_finer`、`HSSeen.settles_domain`。`HSH3Seen` 现在从这里取，HTTP/3 的结论与名字一个都没变；`HSH2Seen` 取的是同一组，所以 HTTP/2 的文件不必把 HTTP/3 的依赖闭包拖进来。

## 二、HTTP/2 的线路投影，与它决定的事

`HSH2Seen.wire_of` 留下把字节放上连接的事件（`WSay`、`WWrite`、`WArrive`），去掉一端拿它们做什么（`WRead`、`WStop`、`WEnd`、`WLeave`）。视角是 `HSH2Seen.Same_wire`（投影相同），判定记作 `HSH2Seen.On_wire`。

| 性质 | 线路投影能否决定 | 定理 |
|---|---|---|
| 从投影读出来的任何性质 | 能 | `HSH2Seen.wire_view` |
| 某端在某流上生成的第 k 条消息 | 能 | `HSH2Seen.generated_on_wire`（经 `said_wire`、`said_units_wire`） |
| 客户端是否持有整条响应 | **不能** | `HSH2Seen.delivery_not_on_wire` |

见证一对：`HSH2One.one` 与 `HSH2Seen.one_unread`。后者的动作表只把末一帧的 `pass_` 换成 `out_`，也就是服务器照样写出 DATA、字节照样到达，客户端不读它。两条都是真执行（`one_unread_goes`、`one_unread_runs`），投影逐项相同（`one_same_wire`），而 `HSH2One.one_exchange` 给出交付、`HSH2Seen.one_unread_undelivered` 给出不交付。

## 三、这一层给的来源事实，到此为止

`HSH2Seen.h2_origin_facts` 把现有的两条收在一处（`HSH2Src.resp_origin`、`req_origin`）：客户端在某流上持有整条消息，它就是服务器在那条流上框出的那一条，请求方向同理。**交付指名了生成者，但没有指名「为哪个请求而生成」。**

HTTP/2 层没有生成来源的登记：`HFXH2Wire.wev` 的事件带着端、位置、流号与条目，没有 `MMake` 那样的事件。所以 HTTP/3 那对「同一投影、两种来源登记」的见证在这一层**根本造不出来**，不是难造。这正是 `HSH2Src` 自 HS644 起登记为 OPEN 的 P3c。本轮只把这件事说清楚，不绕过它。

接下来要的接口（HS686，属 HF 的执行语义，HS 只提需求与验收）：

1. 一个与 `MMake` 同形的登记事件，落在生成的那一步上，内容是「这条响应是为哪条流的请求生成的」或「无来源」；
2. 保守性：加了登记之后，原有的执行与投影一个不少、一个不多（对应 HTTP/3 的 `TRMade3.mrun_w`、`wrun_m`）；
3. 一个与 `HXMade3.Grounded` 同形的条件，说登记的来源在生成之前已有读取依据；
4. 客户端使用事实的事件（对应 `TRMade3.WTake`），否则第二层与第三层分不开。

**这四项已由 SD-2.1-B 的 `theories/TRMade2.v` 提供**（HF 线核对 main 后给出，HS 复核属实）：`TRMade2.RMake`／`RSay` 是第 1 项与归档，`TRMade2.lift_run`、`rrun_i` 是第 2 项，`TRMade2.Grounded2` 是第 3 项，`TRMade2.RTake` 是第 4 项。所以 HS686 不另造机制，**按实际采用的 `HFXH2Free.IRun` 接口验收**；第 2 项的范围要照字面登记（F387）：

| 证明义务 | 状态 |
|---|---|
| `TRMade2.RRun` 相对 `HFXH2Free.IRun` 的保守性（`rrun_i`、`lift_run`） | 已完成 |
| HS642 的具体交换接入 `RRun`（`TRMade2Ex.two_c`、`two_ends`） | 已完成 |
| 任意 `HFXH2Wire.WRun` 与 `RRun` 的无条件双向对应 | **未建立**——两层之间隔着 `HFXH2Into.shape`，现有的 `HFXH2Into.from_wire` 带 `sized`、`Behaves` 等条件 |
| 真实程序的来源登记忠实性 | **OPEN** |

也就是说，本轮及 HS688–HS689 的结论都是在 `IRun`／`RRun` 这一层上说的；把它们原样搬到 `HFXH2Wire.WRun` 需要上一行那条无条件对应，本项目还没有。

## 四、本轮没有做什么

- 没有改 HF 的任何文件，也没有在 HTTP/2 上引入任何来源登记；第三节的四项需求由 SD-2.1-B 已有的 `theories/TRMade2.v` 满足，本轮只做登记与复核。
- 没有建立任意 `HFXH2Wire.WRun` 与 `TRMade2.RRun` 的无条件双向对应（F387），所以这一侧的结论都挂在 `HFXH2Free.IRun` 这一层上。
- 没有在 HTTP/2 上判定 SD 2.1（HS689），因为缺第三节的 1 与 4。
- 没有证明 HTTP/2 的线路投影等于实际网络观测（与 HTTP/3 同一条限定，F382）：`wire_of` 留下的 `WWrite`、`WArrive` 是模型里的写出与到达，不是抓包。
- 没有碰 HTTP/3 的结论：`HSH3Seen` 只改了引理来源，定理与证明照旧。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSd21 HSDSent HSDStraight HSDStrict HSDTwo HSDUnasked HSDVerdict HSDWire HSDWireSem HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Seen HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Lanes HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Seen HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSeen HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3639 -->
