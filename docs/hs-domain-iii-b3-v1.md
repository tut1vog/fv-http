# HSD-III-B（第三部分）：H₁ 下的判定表补全与 H₁ 的化简

> **适用范围（2026-12-31，FS-I-A 的 [D3、D4](fs-i-a.md#rulings)）。** 本文写于这两项裁决之前，原文与当时的评审记录保留不改。文中的 H₁ 约束**生成的文本**，现为 Unresolved；主解释是约束**发送字节**的 H₁-发送。以决定时刻判断的 S₂ 也是 Unresolved。所以本文的 YES 是历史限定域上的结论，不再代表完整 RFC 合规域。现行结论见[三类结论](fs-i-a.md#h1-status)。

**状态：用户评审 A，通过（2026-12-30）；批准 HTTP/1.1（HSD-III-B）阶段性冻结。HSD-F19、F20 两项非阻塞整改已在本 PR 完成。** 本文做第二部分评审后留下的两项 P1：S₀、S₁ 配严格客户端的四格（H₁ 下），以及 H₁-wire 与 H₁-sem 的关系。HF 的执行语义、冻结的 SD 2.0、H₀、`AnswersFor` 都没有改动，没有引入公理。Rocq 源码：`theories/HSDStrict.v`、`theories/HSDWireSem.v`。

**结论先行。**

- S₀、S₁ 配严格客户端，在 H₁ 下 MUST、SHOULD 两层都是 **NO**（`HSDStrict.h1_strict_counter`）。
- 所以 H₁ 下的整张表是：S₂（决定时判定）每格 YES，S₀、S₁ 每格 NO（`HSDStrict.h1_table`）。判定只取决于服务器解释，与层级、客户端选择都无关。
- HF 运行上 H₁-wire 推出 H₁-sem（`HSDWireSem.wire_sem`），所以 H₁ 等价于 H₁-wire 一项（`h1_is_wire`）。`head8k` 仍说明单有 H₁-sem 不够（`wire_only`）。

## 一、S₀、S₁ 配严格客户端

第一部分里，H₀ 下严格各格的 NO 来自 `HSDSent.head8w`，它用的是 HEAD，H₁ 把它排除了。严格客户端（`HSDInterp.ClientStrict`）只在恰有一个未答请求时拒用 408。

见证 `HSDStrict.pipe_` 是 `TRNeed.stray_` 加上第二个 GET：

1. 客户端登记并写完两个 GET。
2. 服务器在什么都没收到时决定空闲（`Idled`，第 0 项），生成带关闭标志（`Connection: close`）的 408 响应；客户端读取它后进入关闭状态（`MClosed`）。`pipe_` 止于客户端的这次读取，没有服务器关闭事件 `XsShut`，完整的关闭延伸没有证明（HSD-F19）。
3. 客户端此时有两个未答请求，所以严格规则不适用，它把 408 读成第一个 GET 的最终响应。

| 定理 | 内容 |
| --- | --- |
| `pipe_run`、`pipe_xrun`、`pipe_trace` | 这是一条 HF 运行，两层都准入（无拒绝） |
| `pipe_zrule` | `ZAny`（S₀）与 `ZFirst`（S₁）都准入它 |
| `pipe_strict`、`pipe_strict_sent` | 按 `c_wait` 计数和按已完整发送的请求计数（HSD-F10），客户端都是严格的 |
| `pipe_h1` | 没有 HEAD，H₁ 空真成立 |
| `pipe_desync`、`pipe_desync1` | 冻结 SD 2.0 的失步（`DA_none`，与 `stray_` 相同） |
| `h1_strict_counter` | S₀、S₁ + H₁ + 严格客户端，两层 NO |
| `h1_table` | 整张 H₁ 表 |

**正式判定表（H₁、HF 单连接 HTTP/1.1 执行模型、冻结 SD 2.0；用户评审通过，十二格全部二值判定）。**

| 服务器 | 宽松 MUST | 宽松 SHOULD | 严格 MUST | 严格 SHOULD |
| --- | --- | --- | --- | --- |
| S₀ | NO | NO | **NO** | **NO** |
| S₁ | NO | NO | **NO** | **NO** |
| S₂（决定时判定） | YES | YES | YES | YES |

新增的四项 NO 是 HF 模型上的结论：`pipe_` 没有提供与 #1028 相同强度的完整 RFC 报文与关闭审查（例如 F05 的字段义务）。这个 NO 还依赖流水线。不流水线的严格客户端配 S₀、S₁ 没有单独判定：那样的客户端在空闲 408 到达时只有一个未答请求，按定义会拒用它。

## 二、H₁-wire 推出 H₁-sem

`HSDH1.sem_not_wire` 已经说明 H₁-sem 推不出 H₁-wire。反方向在每条 HF 运行上成立：

| 定理 | 内容 |
| --- | --- |
| `gen_text` | 服务器生成的每个响应实例，都是它按自己读到的方法写出的文本：`RspOctets` 或 `ByClose`（来自 `HFXInst.gens_layout`） |
| `rbody_nil` | 从空字节读出的响应正文为空，无论方法和成帧字段 |
| `octets_head_empty`、`close_head_empty` | 文本在自己的头部结束处结束（`WireHead`），正文就为空（经 `TRStandard.head_twice`：头部结束的位置唯一） |
| `wire_sem` | HF 运行上 `H1wire` ⇒ `H1sem` |
| `h1_is_wire` | HF 运行上 `H1` ⇔ `H1wire` |
| `wire_only` | 上面两项，加上 `head8k` 满足 H₁-sem 而违反 H₁-wire |

所以第二部分的 YES 可以只用一项条件来说：服务器为 HEAD 请求生成的响应文本在头部结束处结束。两项义务不是各自必要的条件。

## 三、生成文本与实际发送（HSD-F17，仍 OPEN）

`wire_sem` 和 `H1wire` 一样只读服务器生成的文本（`ri_text`、`ri_rsp`），没有改变 F17 的状态。能说的只有方向：

- 服务器发送的字节都落在它生成的文本里（`HFXOctets.mades_tile`：生成文本的拼接是已发送字节加上待发送字节），所以生成文本的约束推出“HEAD 响应发出的字节里没有正文字节”。
- **反方向（待形式化的判断，不是定理，HSD-F20）：** 我们判断反方向不成立：服务器生成了带正文的文本、在写出正文前就关闭的运行，应满足只看已发送字节的读法而不满足 H₁-wire，并且应没有失步。本 PR 没有给出这条分离见证的定理，所以这一条只是推断。即使成立，它也只说明 YES 的域可能更大，不威胁现有的 YES。
- **后续结果（FS-I-A）：** 分离见证已经证明（`FSHead.sent_weaker`）。上一条中“应没有失步”对冻结的定义不成立：该执行的线路字节一致，但 SD 2.0 与 SD 2.1 都判为失步（`FSHead.sent_counter`、`FSHead21.sent21`）。见 [FS-I-A 第四节](fs-i-a.md#head)。本文的 YES 不变。
- 本文完成时，只看已发送字节的读法下 S₂ 是否仍是 YES，没有证明。按评审意见，不再扩展当前 YES 的辅助理论，这一项留作 HTTP/1.1 冻结后的覆盖审计问题。

## 四、HTTP/1.1 当前最强的结果（用户审定）

$$XRun(e)\land S_2(e)\land H_{1,\mathrm{wire}}(e)\Rightarrow\neg Desync_{2.0}(e)$$

（`HSDVerdict.s2_h1_run` 与 `HSDWireSem.h1_is_wire`。）整个解释集合的判定是

$$Safe_{H_1}(L,S,C)\iff S=S_2$$

（`HSDStrict.h1_table`。）这个充要关系只针对已定义的三个服务器选择（S₀、S₁、S₂）、两个客户端选择和两个合规层级；它没有证明 S₂ 是所有可能安全策略中的最弱条件。

## 五、阶段性冻结后保留的覆盖问题

按用户裁决，HTTP/1.1 不再追逐新的服务器解释或客户端策略，只保留三项覆盖问题：

- F17：实际发送字节与生成文本的区别（含 F20 的待形式化判断）。
- 非流水线严格客户端配 S₀、S₁ 的独立判定。
- 到 SD 2.1 的正式迁移。

## 六、其他仍然 OPEN

- F17：只约束实际发送字节的 H₁-wire 读法下的判定。
- 不流水线的严格客户端配 S₀、S₁。
- 作答时判定的 S₂ 配严格客户端（F18）。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSent HSDStraight HSDStrict HSDTwo HSDUnasked HSDVerdict HSDWire HSDWireSem HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3540 -->
