# HS-VI-C／HS681：合规域里一条没读就作答的执行

本轮一个文件：`theories/HSH3Blind.v`。HS675 把域内违反 `TRConn3.In_turn` 的形状收窄成「服务器没读也没解码这条请求就作答」，本轮把这样一条执行**建了出来并证明它在形式化合规域里**。

**判定登记**（按用户裁决，不改 HTTP/3 的正式判定表）

| 研究命题 | 判定 |
|---|---|
| `HSH3Fit.H3Fit` ⟹ `TRConn3.In_turn` | **NO**，待机检验收 |
| `HSH3Fit.H3Fit` ⟹ 无冻结 SD 2.0 失步 | **NO**，待机检验收 |
| 完整 RFC 合规 ⟹ 无冻结 SD 2.0 失步 | **OPEN** |
| 完整 RFC 合规 ⟹ 无 SD 2.1 失步 | **OPEN** |
| `blind_t` 是否证明 HTTP/3 协议存在设计缺陷 | 未确立 |

`blind_t` 证明的是 `In_turn` 推不出来、删掉它之后的安全命题不成立；**没有**证明 `In_turn` 是最弱的必要条件，本轮也不把它写进合规义务。

## 一、执行：字节一个没改，只换了三步的次序

`HSH3Blind.blind_events` 由 HS660 的 `HSH3Fit.fit_events` 重排而成，**没有改动任何一个字节**：把服务器**读请求**（原 18）、**交付请求字段**（原 24）与**段确认的两步写出**（原 25、26）作为一整块，移到服务器写完响应、结束该流之后。于是事件次序是：

| 事件 | `blind_events` 下标 | 内容 |
|---|---|---|
| 客户端写请求 | 14 | `XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query)` |
| 客户端结束该流 | 15 | `XFin AtClient 0` |
| 请求八个八位组到达服务器 | 17 | `XArrive AtClient 0 8` |
| **服务器写出响应头部** | **26** | `XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer)`（200，content-length 2） |
| 服务器写正文、结束该流 | 27–29 | 两个 DATA 与 `XFin AtServer 0` |
| 服务器读请求 | 30 | `XRead AtServer 0 qhead (UFrame (FHeaders qblk))` |
| 服务器交付请求字段 | 31 | `XDec AtServer (Deliver qsec query (Some (Ack 0))) 0` |
| 服务器写段确认 | 32–33 | `XSay AtServer 7 …(UType 3)`、`XSay AtServer 7 [x80] (UFeed (Ack 0))` |

下标与内容由 `HSH3Blind.blind_order` 逐条核对。

**响应开始写出时请求字节是否已经到达：已经到达，而且是全部。** `HSH3Blind.blind_request_arrived` 证明在下标 26 之前的前缀里已经有客户端的写出、`XFin AtClient 0` 与 `XArrive AtClient 0 8` 三件事，而 `heard AtServer 0` 仍是空表。所以三种接收状态在这条执行上是这样的：

| 情形 | 传输到达 | HTTP 读取 | 字段解码交付 | 本执行 |
|---|---|---|---|---|
| 真正尚未接收 | 否 | 否 | 否 | 不是 |
| 已到达、未读取 | **是** | **否** | **否** | **就是这一格** |
| 正常处理 | 是 | 是 | 是 | 不是 |

对应用户此前的提前响应裁决表：**哪一格都不是**。「请求未收全」（明文允许）与「流已创建但无字节到达」（有条件允许）都要求请求尚未全部送到，而这条执行里请求已经全部送到，只是服务器还没有读。这一格此前没有裁决过，要请用户单独裁。

## 二、QPACK 段确认的次序（用户第三节的待核验项）

`HSH3Blind.blind_order` 回答了这一项：解码交付在下标 31，段确认的写出在 32、33，**确认在解码之后**，符合 RFC 9204 §4.4.1 把段确认与字段段解码完成关联的要求。原因是本轮把读取、交付与确认**作为一整块一起移动**，没有把确认留在原位。

需要登记的是：**`HFXBudget.H3Budgeted` 并不约束这三者的因果次序**。本轮没有依赖它来保证次序，次序是构造时自己摆对的；`HSH3Src.delivery_source` 只保证「交付之前读到过对应位置的 HEADERS」，确认与解码的先后不在它的覆盖范围内。这一条是形式化合规域的已知缺口，登记在限制里。

## 三、它在域里

`HSH3Blind.blind_is_a_pair`：`exists s, H3Fit blind_t s 128 1 128 1`。域内义务逐条补齐，用的是 `theories/HSH3Fit.v` 自己的那套策略：

- `HSH3Blind.blind_is_a_run`（`HFXH3Free.xgo` 走完 50 步）、`HSH3Blind.blind_ids`；
- 两侧的 `HFXH3Plays.Out` 与 `HFXH3Plays.In_`（`blind_writes_client`、`blind_reads_server`、`blind_writes_server`、`blind_reads_client`）；
- `HFXH3Joint.Final`、`HFXConform.OneControl`、`HFXH3Cap.AnnouncesBoth`、`HFXH3Cap.AdoptsBoth`、`HFXBudget.EarlyStatic`；
- 合起来是 `HSH3Blind.blind_client_conforms` 与 `HSH3Blind.blind_server_conforms`。

`HSH3Blind.blind_is_a_connection` 再用 `HSH3Core.lift_ends` 把它变成连接 `HSH3Blind.blind_c`，`HFXH3End.Prompted` 与 `TRExact3.Done_then` 都成立。

## 四、冻结 SD 2.0 的判定

- `HSH3Blind.blind_unasked`：响应从该流的第 0 个八位组开始写出，而那时 `heard AtServer 0` 是空的，所以 `TRConn3.Unasked_at blind_c 0 0`。
- `HSH3Blind.blind_not_in_turn`：于是 `In_turn blind_c` 不成立。**这就是 `H3Fit ⟹ In_turn` 的反例。**
- `HSH3Blind.blind_stray`：冻结提取把这条响应记为 `Stray ((0,false),0)`。
- `HSH3Blind.blind_desync3`：客户端把那 12 个八位组当作自己请求的答复取用（`T_used`，解码由 HS672 的 `HSH3Early.decodes_dlv` 给出），于是 `DA_none` 成立——`Desync3 blind_c`，归属失步。

所以在当前形式化合规域里，`In_turn` 是承重前提：HS675 的 `HSH3Turn.settled_no_desync` 去掉它就不成立。

## 五、SD 2.1 候选提取下的判定

与 SD-2.1-A 线核对过（PR #1022 的分支，尚未进 main，本 PR 不 `Require` 它，只引用定理名）：

**SD 2.0：`Desync3 blind_c`（已证，本文件）。SD 2.1（候选，尚未成为正式版本）：取决于来源登记；同形状的执行已证，`blind_c` 本身未单独证明。**

SD 2.1 的判法是按**生成时登记的来源**判，不看服务器读没读：响应登记为请求 0 并被用于请求 0，就没有归属失步；登记为无来源、或为别的请求生成却被取用，才是归属失步。同形状的 `TRMade3Ex.early_c`（请求已到、服务器在写出响应之后才读）已经证了四条：`early_old`（SD 2.0 判失步、核心不成立）、`early_fine`（来源为请求 0 时 2.1 无失步）、`early_none`（来源为无时 2.1 判失步）、`early_open`（只认「已读」为证据则来源定不下来）。`blind_c` 的实例化留作 HS679 的工作，两种来源分别给判定，不预选结果。

## 六、本轮没有做什么

- **没有判定这条执行是否满足完整 RFC 合规**。用户已裁决暂不接受它作为完整 RFC 合规域的 NO 见证：带两字节正文的 200 响应要解释服务器如何确定请求方法、目标资源与「成功处理」的语义（RFC 9110 §5.3、§15.3.1），这一项本轮没有做，也不是形式化域能回答的。
- 没有把 `In_turn` 写进合规义务，也没有宣称它是最弱的必要条件。
- 没有接入 G10 的来源登记（HS679），没有动任何冻结定义，也没有改别的研究线的文件。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3128 -->
