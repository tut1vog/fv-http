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

**响应开始写出时请求字节是否已经到达：已经到达，而且是全部。** `HSH3Blind.blind_request_arrived` 证明在下标 26 之前的前缀里已经有客户端的写出、`XFin AtClient 0` 与 `XArrive AtClient 0 8` 三件事，而 `heard AtServer 0` 仍是空表。

**作答时刻的实际状态（F376）**，由 `HSH3Blind.blind_state_at_answer` 从 `HFXH3Free.xgo` 算出的状态逐项读出，lane 是 `(AtClient, 0)`：

| 状态项 | 值 | 含义 |
|---|---|---|
| `length (x_txt s1 AtClient 0)` | 8 | 客户端在流 0 上已写出 8 个八位组 |
| `x_come s1 AtClient 0` | 8 | 8 个八位组都已到达服务器 |
| `x_took s1 AtClient 0` | 0 | 服务器一个都没取走 |
| `x_fin s1 AtClient 0` | `true` | 写方已结束该方向 |
| `x_reset s1 AtClient 0` | `false` | 没有重置 |
| `x_stop s1 AtClient 0` | `false` | 没有叫停 |
| `heard AtServer 0 blind_before` | `[]` | 该请求流上一个报文帧都没读 |
| `length (heard AtServer 2 blind_before)` | 4 | **服务器已经读了客户端 QPACK 编码器流上的 4 条指令** |

另有 `HSH3Blind.blind_no_delivery_yet`：作答之前没有发生这条请求字段段的解码交付。

两点需要讲清楚：

- **发送方执行 FIN 与接收方获知最终流长度，HF 不分开表达。** `x_fin` 是 lane 上的一个位，由写方的 `XFin` 置真，读方「获知最终长度」在 HF 里没有独立事件，也没有独立字段。所以本执行只能说「写方已结束该方向、字节已全部到达」，不能另外断言读方已经获知最终长度。这是形式化覆盖的一个缺口，登记在限制里。
- **不能说「服务器没有任何请求相关信息」。** 它已经读了编码器流上的 4 条动态表指令（那正是它后来解码要用的）。准确的说法是：**尚未读取该请求流的报文帧，尚未解码该请求的字段段**。

所以三种接收状态在这条执行上是这样的：

| 情形 | 传输到达 | HTTP 读取 | 字段解码交付 | 本执行 |
|---|---|---|---|---|
| 真正尚未接收 | 否 | 否 | 否 | 不是 |
| 已到达、未读取 | **是** | **否** | **否** | **就是这一格** |
| 正常处理 | 是 | 是 | 是 | 不是 |

对应用户此前的提前响应裁决表：**哪一格都不是**。「请求未收全」（明文允许）与「流已创建但无字节到达」（有条件允许）都要求请求尚未全部送到，而这条执行里请求已经全部送到，只是服务器还没有读。

用户已就这一格裁决：**请求字节已全部到达、HTTP 层尚未读取时，允许有条件地提前响应；但不能据此认定一条未经请求语义处理的 200 成功响应符合 HTTP 标准。** 并正式保留两种规范解释：

| 解释 | 「收到完整请求头部」的含义 | 地位 |
|---|---|---|
| R₀ | 完整编码字段段已经到达传输端 | 平行候选 |
| R₁ | HTTP 层已经取得完整、可解释的请求字段 | **主要研究解释** |

完整 RFC 合规域暂以 R₁ 为主要解释，R₀ 保留为平行候选；本执行在 R₁ 下不满足 RFC 9110 §5.3 的前提，在 R₀ 下则要另行判断。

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
- `HSH3Blind.blind_settled`（F375）：这条执行**满足** HS675 的 `HSH3Turn.Settled`（经 `HSH3Turn.lift_settled`），已接入 `HSH3Blind.blind_verdict`。

所以在当前形式化合规域里，`In_turn` 是承重前提，而且可以精确地说：

$$CRun \land H3Fit \land Settled \not\Rightarrow \neg Desync_3$$

`HSH3Blind.blind_verdict` 一条就给出 `H3Fit`、`CRun`、`Prompted`、`Settled`、`~ In_turn`、`Stray` 与 `Desync3` 七项，HS675 的 `HSH3Turn.settled_no_desync` 去掉 `In_turn` 就不成立。

## 四之二、200 的生成依据：义务表（F377）

沿用 HSD-F05 的审计方法，先列义务，不要求 HS 自己扩展 HF 的响应生成语义。作答时刻（下标 26）的情况如上表。

| 义务 | 作答时能否确定 | 依据与缺口 |
|---|---|---|
| 请求方法 | **否** | `:method` 在未解码的字段段里；`heard AtServer 0 = []`，`blind_no_delivery_yet` |
| 目标资源 | **否** | `:authority`、`:path` 同上。本执行最终的请求是 GET、`https`、authority `a`、path `//`，但那是作答之后才读到的 |
| 字段语义 | **部分** | 已读编码器流的 4 条动态表指令（解码要用的表已就绪），但这条请求的字段段未解码，影响处理的字段（条件请求、认证凭据、重复字段）一概未取得 |
| 成功依据 | **模型不表达** | RFC 9110 §15.3.1：200 表示请求已成功处理，内容含义取决于方法；HF 的域内义务里没有对应条款 |
| 表示对应 | **模型不表达** | `answer` 的两个字节与目标资源的对应关系，HF 不表达 |
| 其他合规义务 | **未满足／需模型外假设** | `HFH3Examples.answer` 只有 `:status` 与 `content-length`；若源站有时钟，RFC 9110 §6.6.1 要求 200 带 Date，无时钟则不得生成。本执行没有 Date，也没有登记时钟假设 |

所以第一项「服务器可以在这个时间点写出响应」在形式化域里可达（本 PR 已证），**第二项「可以判定这个请求已经成功」与第三项「写出的表示确实对应所请求的目标资源」都尚未建立**，这正是形式化合规域缺少 RFC 9110 请求处理语义的地方。

## 五、SD 2.1 候选提取下的判定

与 SD-2.1-A 线核对过（PR #1022 的分支，尚未进 main，本 PR 不 `Require` 它，只引用定理名）：

**SD 2.0：`Desync3 blind_c`（已证，本文件）。SD 2.1（候选，尚未成为正式版本）：取决于来源登记；同形状的执行已证，`blind_c` 本身未单独证明。**

SD 2.1 的判法是按**生成时登记的来源**判，不看服务器读没读：响应登记为请求 0 并被用于请求 0，就没有归属失步；登记为无来源、或为别的请求生成却被取用，才是归属失步。同形状的 `TRMade3Ex.early_c`（请求已到、服务器在写出响应之后才读）已经证了四条：`early_old`（SD 2.0 判失步、核心不成立）、`early_fine`（来源为请求 0 时 2.1 无失步）、`early_none`（来源为无时 2.1 判失步）、`early_open`（只认「已读」为证据则来源定不下来）。`blind_c` 的实例化留作 HS679 的工作，两种来源分别给判定，不预选结果。

## 六、本轮没有做什么

- **没有判定这条执行是否满足完整 RFC 合规**。用户已裁决暂不接受它作为完整 RFC 合规域的 NO 见证；上面的义务表列出了缺什么。这一项不是形式化域能回答的。
- 没有把 R₀／R₁ 的选择当作 IETF 已有明确规定来处理：这是项目的研究裁决。
- 没有把 `In_turn` 写进合规义务，也没有宣称它是最弱的必要条件。
- 没有接入 G10 的来源登记（HS679），没有动任何冻结定义，也没有改别的研究线的文件。
<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSent HSDStraight HSDTwo HSDUnasked HSDVerdict HSDWire HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3519 -->
