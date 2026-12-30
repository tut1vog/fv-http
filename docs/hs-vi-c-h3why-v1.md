# HS-VI-C／HS671：事务来源与流号归属

本轮一个文件：`theories/HSH3Why.v`。用户要求把三个问题**分别**回答，并且**第三问不得引用前两问**。本轮就是这么做的，三问的答案并不一致。

**结论**

| 问题 | 答案 | 依据 |
|---|---|---|
| 响应是否在请求所属的流上传输？ | **是**（按构造即如此） | `HSH3Why.answers_same_stream` |
| 响应产生前是否已经收到请求？ | **是**，但只在冻结定义的意义上：响应开始时服务器已读到该流的一个 HEADERS 或 DATA 单元 | `HSH3Why.answers_request_first` |
| 响应是否确实为该请求生成？ | **本轮无法回答，登记为 HF 表达能力缺口** | `HSH3Why.answers_from_any_request` ＋ HF 线确认 |

**这属于哪一层执行域**：`answers_same_stream`、`answers_request_first`、`answers_from_any_request`、`asked_by_needs_one_unit` 对**任意** `list cev` 成立（第一层以下，纯粹是冻结定义的性质）；`fit_answers` 等具体归属事实属**第四层**，即 HS670 的四条执行。**待用户评审。**

## 一、第一问：流号

`TRConn3.Conn3` 的 `Answers` 事实，其两条线由规则 `N_for` 一次给出，`((i, false), f)` 是服务器这一侧第 `f` 个八位组起的响应段，`((i, true), 0)` 是同一个 `i` 上客户端这一侧的请求起点。`answers_same_stream` 把这件事从事实本身反演出来：**同一个流号出现两次**，模型里不存在把一条流的响应配到另一条流的请求上的事实。

这一问之所以「按构造即如此」，正说明它的证据力有限：它不是从执行里查出来的，而是归属事实的写法决定的。

## 二、第二问：时序

`answers_request_first` 不引用第一问，走的是 `TRConn3.made_asked`：从冻结的旁条件 `~ TRConn3.Unasked_at` 反推出「响应开始的那个时刻 `t1`」与「那时 `TRConn3.Asked_by i t1` 成立」。

这里必须把 `Asked_by` 的强度说准（这一条经 HF 线更正）：它要求服务器**已读到该流的一个 HEADERS 或 DATA 帧单元**，未知帧不算；**读到而尚未解码的 HEADERS 算**。所以第二问的「已经收到请求」是弱义的：

- 不要求请求全部到达；
- 不要求请求已被解码；
- 不要求服务器已宣告请求读完。

最后一点有定理：`asked_by_without_done` 说在只有字节事件、没有任何声明的历史上，`TRConn3.Asked_whole` 不成立而 `Asked_by` 成立——**归属事实可以立在一段「请求还没读完」的历史上**。

## 三、第三问：生成来源

第三问不是「还没证」，而是**现有模型无法表达**。

`answers_from_any_request` 给出 `N_for` 的充分条件：有一个响应段，且在它开始之前服务器在该流上读到过**任意一个** HEADERS 或 DATA 单元，归属事实就成立。这个单元的字节、字段、在请求中的位置都不进入前提，响应的字节同样不进入。**前提里没有任何把两者联系起来的条件，所以这条事实不能读作「该响应是为该请求生成的」。**

HF 线已确认并接下这个缺口：

- 缺口范围：**HTTP/3 直连、由源站作答**。`HFXH3Free.XRun`、`HFXH3End.CRun`、`HFXBackH3.h3_back` 都不记录响应由什么制成。
- 代理一侧不缺：`theories/HFXBack.v` 的 `BGive` 逐条记了响应由什么制成（`Own`、`OfHand`、`InPlace`）；HTTP/1.1 已有 `HXOrder.Made_for`。所以缺口只登记在 HTTP/3 直连这一条路径上。
- HF 线已经把接口开出来了：[PR #1013](https://github.com/tut1vog/fv-http/pull/1013)，`theories/HXMade3.v`——执行 `MRun` 建在 `HFXH3End.CRun` 之上，事件分别记「为流 `j` 的请求或无来源生成」与「写出属于第 n 条响应的帧」，来源是执行中的事实 `Source_of`，**不由流号或读取时序推出**；`no_wire_source` 说连接上的事件确定不了来源，`Heard_of`（读到过）、`Source_of`（为谁生成）、`Own_stream`（写在自己请求的流上）三者分开。它与 `TRConn3.Asked_by`、`TRConn3.Unasked_at` 的对应**还没有证**，HS 接入留到下一轮（等该 PR 评审与合入，或从它的分支叠加）。那一轮才可能给第三问一个判定，而不是一个缺口。

在那之前，HS **不**用前两问去关闭第三问，也**不**在 HS 里预设正确归属。

## 四、四条执行的具体归属事实

| 连接 | 流 0 | 流 4 | 定理 |
|---|---|---|---|
| `HSH3Core.fit_c` | 有：`Answers ((0,false),0) ((0,true),0)`，12 个八位组 | — | `fit_answers` |
| `HSH3Core.part_c` | 有，同上 | — | `part_answers` |
| `HSH3Core.mix_c` | 有，同上 | 有：5 个八位组 | `mix_answers_zero`、`mix_answers_four` |
| `HSH3Core.cut_c` | **没有任何归属事实** | 有：5 个八位组 | `cut_no_answer_zero`、`cut_answers_four` |

`cut_no_answer_zero` 是本轮的一个附带结果：HS666 的合法取消执行在首流上**连一个响应段都没有**，重置在服务器写出消息之前就结束了该次交换，所以那条流上既没有 `Answers` 也没有 `Stray`。这与 HS670 判出的 `cut_c` 无失步一致，但它说的是另一件事——不是「归属正确」，而是「没有需要归属的东西」。

## 五、规范裁决与本轮的登记

用户已就「HTTP/3 尚未读取该流任何请求内容就作答」作出裁决（2026-12-30，随 PR #1013 的 G10 评审给出），本轮按此登记，**不再**使用「服务器没有读取本流请求，所以响应没有来源」这条推论：

| 情形 | 裁决 |
|---|---|
| 请求尚未完整收到，响应不依赖剩余部分 | 明文允许（RFC 9114 §4.1） |
| 请求字节已到达，但 HTTP 层尚未读取 | 分具体处理行为判断 |
| 请求流已创建，该流尚无任何请求字节到达 | **有条件允许**的规范解释；具体合规见证 **OPEN** |
| 客户端尚未创建该流 | 适用 QUIC 流状态限制 |
| 响应没有任何请求来源 | 与正常 HTTP 交换语义不符，具体违反哪些规范义务仍需证明 |

依据包括 RFC 9000 §3.1、§3.2（对端发起的双向流在接收方向创建后发送方向即 Ready，且创建某条流前所有较小编号的同类型流都必须已创建，所以流 0 可以在只收到流 4 数据时就已存在）与 RFC 9110 §5.3（收到完整请求头部之前，**不得**将该请求应用于目标资源）。因此「提前返回 408／503 一类错误响应」与「据尚未收到的方法、路径或字段生成响应」必须分开，前者有条件允许，后者不满足提前响应的独立性条件。HF 线 `ahead_all` 见证的 RFC 合规性仍为 **OPEN**。

**本轮的结论因此是 OPEN，不是 NO，也不是 YES。**

## 六、`Unasked_at` 与 G10 的对应缺口（登记，不修改冻结定义）

冻结的提取把「响应开始时该流未读到任何单元」记成 `TRConn3.Stray`，也就是「不为任何请求」。`HSH3Why.stray_from_any_unread` 给出它的充分条件——有一个响应段，加上在它开始前该流什么都没读到——**与来源无关**。所以用户要求分别检验的三种情形：

| 情形 | 冻结提取给出的事实 |
|---|---|
| `¬HeardOf(i) ∧ SourceOf(r) = Some(i)`（为本流那个还没读到的请求生成） | `Stray` |
| `¬HeardOf(i) ∧ SourceOf(r) = None`（无来源） | `Stray` |
| `¬HeardOf(i) ∧ SourceOf(r) = Some(j)`，`j ≠ i`（为别的流的请求生成） | `Stray` |

**三者的来源事实不同，而冻结提取给出同一个事实**。这正是 SD2-F53 作为提取约定与 G10 的来源模型之间的缺口，本轮**登记**在此，并且：

- **不修改已冻结的五项核心**，`TRConn3.Unasked_at` 的定义一字未动；
- SD2-F53 继续作为原冻结域中的提取约定使用，但凡引用它推「无来源」的地方都应改为「该流未读到单元」；
- 对应关系（`Heard_of` ↔ `Asked_by`、`Source_of` ↔ `Unasked_at`）在 HF 的 `theories/HXMade3.v` 里还没有证，HS 接入留到下一轮，那一轮才可能把三种情形分开判定。

## 六、本轮没有做什么

- 没有证明归属正确。第三问未决。
- 没有把第一、二问的结果当作第三问的证据。
- 没有给归属加任何新前提，没有收窄执行域。
- 没有判定「流已存在但尚无请求字节到达时的提前错误响应」是否合规：用户已裁定这类情形**有条件允许**，但具体合规见证仍 OPEN，而本轮没有构造这样的见证（下一轮的首要工作）。
- 没有把三种来源情形分开判定，只登记了冻结提取分不开它们这件事。

<!-- hs-count: HSAfter HSAhead HSAlign HSAnswer HSAsm HSAttrib HSBlind HSBody HSBoth HSBridge HSBrief HSCases HSChain HSClient HSClose HSCond HSConn HSCons HSConverge HSCover HSDomRun HSDomain HSDomains HSDrift HSEnd HSEvent HSExec HSFiled HSFinal HSFixed HSFramed HSFree HSFull HSGap HSGot HSGroups HSH2Both HSH2Bound HSH2Cond HSH2Core HSH2Cut HSH2Face HSH2Layer HSH2Line HSH2One HSH2Origin HSH2Pair HSH2Proj HSH2Src HSH2Stop HSH2Two HSH2Weave HSH3Blk HSH3Byte HSH3Core HSH3Cut HSH3Dom HSH3Fin HSH3Fit HSH3Hold HSH3Inst HSH3Keep HSH3Live HSH3Mix HSH3Msg HSH3Once HSH3One HSH3Part HSH3Read HSH3Safe HSH3Same HSH3Src HSH3Two HSH3Why HSHcc1 HSHccFix HSHead HSHeadTail HSIdle HSIdleAnswer HSIdleFrozen HSIdleHead HSIdlePre HSInduct HSJoint HSJudge HSKeep HSKeepBut HSKeepStrict HSLayers HSLayout HSLife HSLimit HSLocal HSLow HSMain HSMinv HSNeed HSNeeded HSNoViol HSObl HSObs HSOct HSOnce HSOne HSOneRun HSPair HSParse HSPartial HSPath HSPipe HSPlace HSPre HSPrefix HSProjConn HSProjDiff HSProjEx HSProjFix HSProjIc HSProjIg HSProjJoin HSProjMeet HSProjNone HSProjOut HSProjRead HSProjReq HSProjResp HSProjSeq HSProjWf HSProto HSQrun HSQstart HSQview HSRHead HSRange HSRead HSRecv HSRefuse HSRegress HSRel HSResolve HSResp HSRok HSRview HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6 HSSeam HSSend HSShould HSSides HSSpan HSSpec HSSplit HSStart HSStatus HSStrong HSTail HSTimeout HSTrack HSTrip HSVtab HSXBegun HSXConv HSXFirst HSXHead HSXIdx HSXJoin HSXLife HSXMixed HSXNormal HSXObs HSXPin HSXPipe HSXSem HSXTile HSXViews = 3052 -->
