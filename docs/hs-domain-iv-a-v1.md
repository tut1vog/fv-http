# HSD-IV-A：HTTP/1.1 的 S₂ + H₁ 迁移到 SD 2.1

> **适用范围（2026-12-31，FS-I-A 的 [D3、D4](fs-i-a.md#rulings)）。** 本文写于这两项裁决之前，原文与当时的评审记录保留不改。文中的 H₁ 约束**生成的文本**，现为 Unresolved；主解释是约束**发送字节**的 H₁-发送。以决定时刻判断的 S₂ 也是 Unresolved。所以本文的有条件 YES 只属于同一个历史限定域，不能推广到正式认可的多解释执行域。现行结论见[三类结论](fs-i-a.md#h1-status)。

**状态：用户评审有条件通过（2026-12-30）；HSD-F21、F22 已在本 PR 完成。合入后 HTTP/1.1 线收尾。** 本文按用户 2026-12-30 的裁决（PR 1053 复验第四节第 1 项）把 HTTP/1.1 的一般安全定理 `HSDVerdict.s2_h1_run` 迁到正式发布的 SD 2.1 接口上，回答旧的 YES 能否保留。HSD-III-B 仍然冻结：没有新增服务器解释或客户端策略。SD 2.0 的裁决不变，SD 2.1 的结论另立定理。没有引入公理。Rocq 源码：`theories/HSDSd21.v`。

**结论先行。**

- **旧的 YES 在 SD 2.1 下是有条件的 YES。** 线路能看见的那一部分原样保留；另外需要两项端点内部的来源前提，线路事实推不出它们（`HSDSd21.s21_safe`）。
- 在同一条 S₂ + H₁ 的线路执行上，只改来源登记或使用登记，SD 2.1 的判定就能从无失步变成失步（`s21_need`）。所以连接投影不能决定来源与使用事实，也不能决定 SD 2.1 的判定；保留另一项前提时，去掉任一项都不能保证安全。但这**不**说明两项前提分别是无失步的必要条件：来源 1、使用 1 的登记也没有失步（`s21_both_off`，HSD-F21）。
- 有条件的 YES 不是空真：有一条执行，两项前提都成立，客户端确实使用了响应字节，并且没有失步（`s21_fine`）。

## 一、使用的 SD 2.1 接口

与 SD 2.1 线核对过（2026-12-30）：

- 没有代理的一条 HTTP/1.1 连接，SD 2.1 的判定是 `TRRelay.Desync_on (TRLinks.pledge1 (std d) c d rt)`。执行是 `TRMade1.RRun`，它的连接事件 `TRMade1.conn rt` 就是一条 HF 运行。不需要 `TRLink.JRun`。
- `rt` 在连接事件之外登记两件事：每个写出的八位组是为哪个请求生成的（`RMake`、`RWrite`），客户端把它用于哪个请求（`RTake`）。SD 2.1 不要求这些登记正确。`RMake` 只要求它所指的请求已经开始，这是 HTTP/1.1 执行的规则，不是对程序的证明。
- 用 `pledge1`，不用 `TRSides.side1`（SD21-F03）。

## 二、定理

| 定理 | 内容 |
| --- | --- |
| `s21_rest` | S₂（决定时判定，`ZRule ZNone`）与 H₁ 下，SD 2.1 中线路可见的部分（`TRLinkOld.Rest_on Http1`，即带边界承诺的线路行为的失步）不成立。由 `HSDVerdict.s2_h1_run` 经 `TRLinkOld.one_split` 得到 |
| `s21_is` | 所以在那里，SD 2.1 有失步当且仅当有八位组被错用（`TRMade1.Astray`），经 `TRLinkOld.new_split` |
| `s21_counted` | 客户端把每个八位组归到服务器生成它时所在请求的编号下（`TRMade1.Counted_alike`），由 `HSDStraight.h1_s2_ends` 与 `TRNumber.same_number` 得到。这一项属于连接，所以是推出来的，不是前提 |
| `s21_safe` | **有条件的 YES**：再加上服务器的登记说每个八位组是为它被计入的那个请求生成的（`Made_in_turn`），客户端把每个八位组用于它归档的那个请求（`Used_as_filed`），就没有 SD 2.1 失步 |
| `s21_fine` | 非空：`HSDH1.head8z` 上的一条登记，两项前提都成立，有一次 `RTake`，没有失步 |
| `s21_need` | 同一条线路执行 `head8z` 上的三种登记：使用按归档、来源错，失步；来源对、使用错，失步；两者都对，无失步。每种都有一次 `RTake` |
| `s21_cells`、`s21_both_off` | 四种登记（HSD-F21），见下表 |
| `s21_agree` | 在 `s21_safe` 的全部前提下，SD 2.0 与 SD 2.1 都判无失步，所以两者在这个域上一致（HSD-F22） |

`head8z` 上被使用的那个八位组（客户端归档为请求 0），四种登记的 SD 2.1 判定（`s21_cells`）：

| 来源编号 | 使用编号 | SD 2.1 |
| --- | --- | --- |
| 0 | 0 | 无失步 |
| 1 | 0 | 失步 |
| 0 | 1 | 失步 |
| 1 | 1 | 无失步（`s21_both_off`：使用不按归档，来源也不对，但两者一致） |

`zt_run` 允许来源指向已经登记、尚未写出的第二个请求，这是当前 `RRun` 登记的自由度。

## 三、这个 YES 依赖的范围与前提

第二部分报告（`hs-domain-iii-b2-v1.md`）第一节列出的范围全部沿用：HF 单连接执行模型、客户端只发严格文法的请求、无中介拓扑、S₂ 在决定时判定、H₁。此外：

| 前提 | 性质 | 说明 |
| --- | --- | --- |
| `Made_in_turn` | 服务器内部的事实 | 每个响应字节确实是为它被计入的那个请求生成的。线路上看不到，见 `s21_need` |
| `Used_as_filed` | 客户端内部的事实 | 客户端把每个字节用于它自己归档的那个请求。线路上看不到，见 `s21_need` |

这两项不是合规条件，线路事实推不出它们。它们与真实程序的关系属于来源忠实性问题，由 IV 负责，没有证明。SD 2.1 线关于这一点的方案见共享文件夹 `sd2-1-source/sd2-1-source.md`，那是提案，还没有评审。

`Used_as_filed` 约束的是每一次已登记的使用，不保证所有字节都被使用。`Made_in_turn` 仍需来源忠实性证明，才能对应真实程序行为。

**新旧版本的一致性（HSD-F22）。** 在 `s21_safe` 的全部前提下，SD 2.0（`s2_h1_run`）与 SD 2.1（`s21_safe`）都判无失步，所以两者在这个域上一致（`s21_agree`），不需要另外引入 `TRLinkOld.Rule_on`；`Rule_on` 是一般比较定理 `side_old` 的充分条件。只有 S₂、H₁ 时，新旧版本的一般一致性已被 `s21_need` 否定。

**判定登记（用户评审建议）。**

| HTTP/1.1 执行域 | SD 2.0 无失步 | SD 2.1 无失步 |
| --- | --- | --- |
| S₂ + H₁，允许当前全部合法登记 | YES | NO |
| S₂ + H₁ + 两项端点前提 | YES | YES |
| S₂ + H₁，要求登记忠实于真实程序 | YES（原 HF 投影范围内） | OPEN |

这里的 NO 仅针对当前形式化登记域，不能推广为 RFC 自身存在安全缺陷。核心成果是 `s21_is`：在 S₂、H₁ 和 HF 执行域下，SD 2.1 失步当且仅当 Astray，线路层证明完整复用，剩余问题收敛为事务来源与实际使用的一致性。真实程序的来源忠实性归 IV，HS 不自行证明。

## 四、仍然 OPEN

- 来源登记与真实服务器、客户端行为的对应（IV）。
- 1049（HSD-III-B 第三部分）的 S₀、S₁ NO 迁到 SD 2.1。它们的失步属于 SD 2.0 的归属部分（`DA_none`），SD 2.1 不自动继承，需要另行判定。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDBound HSDClose HSDEnds HSDEndsH HSDH1 HSDH1Frame HSDHead HSDHead2 HSDHop HSDIdle HSDIdle2 HSDInterp HSDLate HSDLateH1 HSDOne HSDOut HSDPledge HSDSd21 HSDSent HSDStraight HSDStrict HSDTwo HSDUnasked HSDVerdict HSDWire HSDWireSem HSDZero HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blind HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Early HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Lanes HSH3Live HSH3Made HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Turn HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3602 -->
