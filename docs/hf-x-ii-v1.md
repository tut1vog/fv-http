# HF-X-II：代理双连接执行历史（HFX11–HFX20）

> 状态：2026-12-28 评审有条件通过，HFX-F04 正式闭合；评审提出的 HFX-F05、HFX-F06 已整改（第九节）。

本轮给「一个代理和它的各条连接」建立**一条共同的执行历史**。历史记录每条连接上发生了什么、按什么次序发生，以及代理在两侧之间做了什么。HF 的协议定义没有改动，HF-X-I 的 `HFXRun.XRun` 原样使用。

结论分五句：

1. 下面三个关系分别从不同一方的事件读出，定义互不引用：`GeneratedFor`（上游服务器为哪条请求生成）、`SelectedByProxy`（代理取用了哪一条）、`DeliveredAs`（下游客户端记在哪条请求名下）。三者是否对得上，定义里没有要求。
2. 对得上和对不上的执行都存在，而且**两条执行在所有连接上可以逐字节、逐步骤完全相同**（`HFXPairEx.wire_blind`）。所以仅凭连接事件无法一般地判定配对是否正确（`HFXPairEx.no_wire_test`），代理的选择必须单独记录。这说的是来源信息的缺失，没有证明两条执行有不同的外部安全影响。
3. 已有的三种代理执行都接进来了：`HFInterleave.run`、REF 参考代理的 `RefRelayJoint.Joint`、RT 的 `RTSys.Exec`，每一条执行都有对应的历史。
4. 「正确配对」现在是这些历史上的定理或待证性质，不再是准入条件。
5. HFX-F04 要求区分的「生成、写出、到达、读取」已分别定义，评审列出的五项性质全部证明，不附带任何执行条件；并给出「响应没写完、服务器就关闭、客户端却读成一条完整响应」的具体执行。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXEvents HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun = 6412 -->都受公理检查。本轮新增九个文件共 200 条结论，都不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXOctets.v` | HFX-F04 | 消息生成、写出、到达、读取四个阶段，字节来源定理 |
| `theories/HFXOctetsEx.v` | HFX-F04 | 没写完就关闭的响应 `cut_short` |
| `theories/HFXProxy.v` | HFX12–HFX16、HFX18 | 代理的事件 `pev`、联合执行 `PRun`、投影、擦除、提升、各项记录 |
| `theories/HFXHops.v` | HFX13–HFX17 | 三个关系与 `SentFor`，实例的唯一性，连接结束之后留下的东西 |
| `theories/HFXLink.v` | HFX11、HFX18 | `HFInterleave.run` 与历史的双向联系 |
| `theories/HFXPairEx.v` | HFX14–HFX17 | 四组具体执行 |
| `theories/HXRt.v` | HFX19 | 适配：RT 的执行与事件 |
| `theories/HXRef.v` | HFX20 | 适配：REF 参考代理的执行 |
| `theories/HXPair.v` | HFX20 | 适配：两条连接各自有序时，不匹配只可能来自代理的选择 |

以 `HF` 开头的六个文件受 `scripts/hf-imports.py` 检查，依赖都在 RFC 层，不含任何安全定义。面向其他研究线的转换放在三个 `HX` 文件里，执行层不依赖它们。

## 一、已有代理执行的盘点（HFX11）

| 已有定义 | 记录了什么 | 归属从哪里来 | 本轮的处理 |
| --- | --- | --- | --- |
| `HFInterleave.run` | 上下游各一条连接的交错执行 | `route`、`origin` 两个事先给定的函数；状态只在 `aligned` 成立时才允许，即**配对正确是准入条件** | 每条运行都有历史（`interleave_history`）；反过来，`aligned` 可以由历史推出（`history_aligned`） |
| `HFRelayFlow` | 一条响应边收边发 | 单条响应内部，不涉及选取 | 未接，见第七节 |
| `HFJoinedRelay` | 协议切换之后两侧字节的搬运 | 不再有请求与响应 | 未接：切换之后不属于请求响应归属 |
| `RefRelay`、`RefRelayJoint.Joint` | HTTP/1.1 参考代理的程序与各条连接 | 程序自己的账本 `w_ups`、`w_org`；每条上游连接只发一条请求 | 每条执行都有历史，账本与历史逐项一致 |
| `RTSys.Exec` | HTTP/2 客户端、网关、HTTP/1.1 源站 | 自带事件 `EFwd`、`EGot`、`ERelay` 等 | 每条执行都有历史，事件表与历史逐项、同序相等 |
| `RefH2Origin` | HTTP/2 源站 | 没有代理 | 不适用 |

## 二、联合执行（HFX12、HFX18）

`HFXProxy.PRun` 是一串事件 `pev`：

| 事件 | 含义 |
| --- | --- |
| `PDown e` | 下游连接的一步，没有生成响应 |
| `PGive e srcs` | 下游连接的一步，生成了响应；`srcs` 逐条说明每个响应由什么做成 |
| `POpen` | 多开一条上游连接 |
| `PUp c e` | 上游连接 `c` 的一步，没有开始新请求 |
| `PSend c e src` | 上游连接 `c` 上开始一条请求；`src` 说明它由哪条已取用的请求做成 |
| `PHold i v` | 代理取用下游第 `i` 条请求：整条，或只有请求头 |
| `PPick h` | 代理取用一条上游响应：已读完的，或只到了响应头的 |

连接上的步骤就是 `HFXRun.XStep`。上游可以有任意多条连接。下游通过接口 `front` 接入，HTTP/1.1 的实例是 `h1_front`，RT 的 HTTP/2 一侧是另一个实例。

**来源不是自由填写的字段。** `PGive` 与 `PSend` 只能指向此前已经取用的东西；`PHold` 要求这条请求此刻确实摆在代理面前；`PPick` 要求这条响应确实是该连接上的那次读取，区间也相同。`program` 只说代理能把一条消息做成什么样，不说该用哪一条。**没有任何一条规则提到「应当对应的请求」**，这正是避免循环论证的位置。

| 定理 | 结论 |
| --- | --- |
| `down_proj`、`h1_down`、`up_proj` | 联合历史在每条连接上的部分，就是那条连接自己的执行；还没有打开的连接上没有事件 |
| `erase` | 去掉代理自己的动作，得到各条连接的交错执行，次序与状态不变 |
| `lift` | 各条连接的任意交错执行都有一条历史 |
| `sends_begun`、`gives_puts` | 上游的每条请求、下游的每条响应都有来源记录，没有遗漏 |
| `hold_cause`、`pick_cause`、`send_cause`、`give_cause` | 记录里的每一项，所指的事情在它之前发生过 |
| `records_kept` | 执行继续时，已有记录不变，只在末尾增加 |

`lift` 用的是一个「一切都由自己生成」的代理。它说明联合执行没有排除任何连接行为，不说明每条连接行为都能解释成转发。

## 三、三个关系（HFX13–HFX16）

以下定义在 `theories/HFXHops.v`，适用于两侧都是 HTTP/1.1 的执行。

| 关系 | 定义的内容 | 来自谁的事件 |
| --- | --- | --- |
| `GeneratedFor t c g j` | 上游连接 `c` 的服务器生成了实例 `g`，它属于第 `j` 组 | 上游服务器 |
| `SelectedByProxy t c g x` | 代理用取用的那条响应做成了 `x`，而那条响应是从 `g` 所在的字节位置读到的 | 代理 |
| `DeliveredAs t x i` | 下游客户端从 `x` 的字节区间读出一条响应，并记在自己的请求 `i` 名下 | 下游客户端 |
| `SentFor t i c j` | 连接 `c` 的第 `j` 条请求是用下游第 `i` 条请求做成的 | 代理 |

安全证明最终关心的是 `HFXHops.Paired`：`GeneratedFor t c g j`、`SelectedByProxy t c g x`、`DeliveredAs t x i` 同时成立时，有 `SentFor t i c j`。**它是单独的一条性质，没有写进执行的任何定义，也没有声称它对一般代理成立。**

**单独使用时的边界。** `SelectedByProxy` 按连接编号和起点找 `g`，`DeliveredAs` 按区间找 `x`，两者单独成立都不说明那个实例确实生成过。`g` 的存在由 `GeneratedFor` 给出；`x` 的存在由 `SelectedByProxy` 给出，因为它要求 `x` 在代理给出的响应之中。所以三个关系要一起使用，`Paired` 就是这样写的。

支撑这些关系有意义的定理：

- `sent_once`：上游的一条请求最多由下游的一条请求做成，所以 `SentFor` 里的 `i` 由连接和请求编号唯一确定。
- `one_origin`、`one_client`：同一处字节最多对应一个生成实例，所以「取用了哪一条」「客户端读到哪一条」不会有歧义。
- `hold_begun`：代理取用的请求，方法、目标与版本都与客户端开始的同编号请求一致，只有请求头时也成立。
- `pick_sent`：代理取用的响应，是为一条确实在那条连接上开始过的请求而读的。

**代理自己产生的响应（HFX16）** 分三种来源，写在同一张表 `gives` 里：`OfHand k` 是由第 `k` 条取用的响应做成，`InPlace k` 是用来替换它的（例如 502），`Own` 与任何收到的响应无关。

### 具体执行

`theories/HFXPairEx.v` 里的客户端连续发出 `/a`、`/b` 两条请求，代理各用一条上游连接转发，两边都收到 200。

| 定理 | 内容 |
| --- | --- |
| `paired` | 代理用 `/a` 的响应回答第一条请求，四个关系成立且对得上 |
| `crossed` | 代理用 `/b` 的响应回答第一条请求。响应原本为 `/b` 生成，客户端却记在 `/a` 名下，并且证明了那条上游请求**不是**由 `/a` 做成（`~ SentFor`） |
| `same_wire` | 上面两条执行在所有连接上的事件完全相同，只有代理的选择不同 |
| `wire_blind` | 合在一起的结论：同一个代理程序有两条执行，连接投影相同，一条满足 `Paired`，另一条不满足 |
| `no_wire_test` | 推论：对这个代理程序，没有任何只看连接事件的性质与 `Paired` 等价 |

这是模型里的执行，说明关系之间确实相互独立，不涉及任何真实软件。

## 四、没有走完的过程（HFX17）

| 情形 | 怎样表示 | 定理 |
| --- | --- | --- |
| 只收到请求头就开始转发 | `PHold i (Headed q)` | `head_first`：`HFInterleaveEx.expect_relay` 的历史里，上游请求由请求头做成，此时下游请求还没有被读完 |
| 响应头到了、正文没到 | `h_view = Arriving hd` | `arriving_read`：如果之后读完，读的就是同一条请求的响应，头部也是这一份 |
| 上游响应读到一半连接就断了 | `Unfinished`、`Unanswered` | `cut_off`、`never_answered`：连接关闭以后，这两个状态永远不会改变 |
| 代理用自己的响应代替 | 来源 `InPlace` | `broken_off`：响应收到一半，连接丢失，客户端得到 502；历史中没有把那半条响应记成完整响应 |
| 代理已停止向下游写 | 下游服务器一侧不再是 `WOpen` | `shut_gives`：此后不会再给出任何响应 |

提前响应（1xx）沿用 HF-X-I 的实例身份，每一条都单独有来源记录。

## 五、HFX-F04：从生成到读取

对每个方向（响应方向 `ToClient`、请求方向 `ToServer`），`theories/HFXOctets.v` 分别定义：

| 阶段 | 定义 |
| --- | --- |
| 生成 | `Generated w t m` |
| 写出 | `WrittenPrefix w t m n`（至少前 `n` 个字节）、`WrittenWhole w t m` |
| 到达 | `ArrivedPrefix w t m n`、`ArrivedWhole w t m` |
| 读取或越过 | 事件的区间 `overs w t` |
| 提交或放弃 | 沿用 HF-X-I 的 `HFXInst.Committed`、`XsDrop` 与读取事件 |

各阶段可以交错：到达的条件只是「已写出的开头」，读取的条件只是「已到达」。对端开始读取时，消息不必已经完整写出。**生成仍是一步完成的**：HF 在开始一条请求、回答一条请求或给出提前响应时，一次确定整条消息的文本，之后才逐段写出。所以这里支持的是「边写边读」，不是「边生成边写」；流式生成不在本模型内。

| 评审要求 | 定理 | 内容 |
| --- | --- | --- |
| 1. 写出的字节有确定的生成来源 | `put_origin`、`out_origin` | 每个写出的字节属于唯一一条消息，而且这条消息在写出之前已经生成 |
| 2. 到达的字节有确定的写出来源 | `got_origin`、`in_origin` | 每个到达的字节都由此前的一次写出给出，值相同，并由此追到所属消息 |
| 3. 读取区间可追溯到到达历史 | `over_origin`、`read_input` | 读取或越过的区间在那之前已全部到达，每个字节都能指出到达、写出与所属消息；客户端的判定只依据已到达的字节 |
| 4. 部分写出、提前响应与关闭不会补全消息 | `part_only`、`stopped_unwritten`、`arrived_written`、`fin_all` | 没有写完的消息，对端不可能越过它的最后一个字节；写方停止之后永远如此；看到正常结束时，收到的恰好是已写出的，不是已生成的 |
| 5. 来源关系稳定 | `stages_kept`、`origin_kept` | 执行继续时各阶段的事实保持成立，每个字节的来源不变也不增加 |

这些定理的条件只有 `XRun`。它们说明字节**从哪条消息来**，不说明对端把它**当成哪条消息**。`HFXOctetsEx.cut_short` 说明两者可以不同：服务器生成了正文五个字节、以关闭连接定界的响应，只写出三个就关闭，客户端读到一条正文为三个字节的完整响应。原响应始终没有写完，而客户端的读取没有任何错误迹象。

这也回答了上一轮关于 `HXTail.tr_whole` 的问题：没有 HF 规则排除这种情况，所以保留这个条件有理由。这里没有证明在 HS610 其余前提都成立时，去掉它主定理就一定不成立。

## 六、与 RT、REF 的对应（HFX19、HFX20）

**RT（PR #844）。** `HXRt.exec_history`：`RTSys.Exec` 的每条执行都有一条联合历史，走到同一个状态，而且 RT 的事件表正好是从历史读出的表 `told`，逐项相等、次序相同。因此 RT 的事件不是第二套「发生了什么」的说法。

| RT 的记录 | 在历史里的含义 | 定理 |
| --- | --- | --- |
| `EFwd i j a b` | 上游请求 `j` 由流 `i` 的请求做成 | `fwd_record` |
| `ERelay i n` | 流 `i` 的回答由第 `n` 次读到的响应做成 | `relay_record` |
| `RTGen.mispaired t i n` | 上面两件事对不上：给了流 `i` 第 `n` 条响应，而请求 `n` 不是由流 `i` 做成 | `exec_mispaired` |

`exec_generated` 补上生成一侧：代理取用的第 `n` 条响应，一定有源站为请求 `n` 生成的实例，起点就在读取的位置。

**REF。** `HXRef.joint_history`：参考代理与客户端、与每条上游连接的服务器组成的每条执行，都有一条覆盖**全部连接**的历史，历史中的来源与程序账本 `w_ups`、`w_org` 一致。此前 `RefRelayJoint.joint_runs` 是逐条连接给出运行，来自其他连接的响应只能算作本地生成；现在是同一条执行，每条响应都指出来自哪条连接。`HXRef.ref_pairs` 说明在这样的历史上，给请求 `i` 的响应要么是代理自己的，要么读自一条连接，而那条连接上的请求都由请求 `i` 做成。参考代理不会配错，是从历史和账本推出的，不是历史的准入条件。

**不匹配只可能出现在一处。** `HXPair.chain`：如果两条连接各自满足 `HXRead.read_gen` 的条件（合称 `InOrder`：`SteadyT`、`Framings`、`reads`），并且讨论的响应不是仍在等待最终响应的那一组，那么代理取用的响应确实是为它所属的上游请求生成的，下游客户端也确实记在它所属的下游请求名下。剩下没有保证的只有代理的选择，也就是上游那条请求是不是由下游这条请求做成的。没有 `InOrder`，连接自身也会出错（`HXRead.cross_apart`）。

## 七、限制

- 三个关系的定义针对两侧都是 HTTP/1.1 的执行。RT 的下游是 HTTP/2，这一侧只用到「哪条流得到了哪个回答」，没有给出 HTTP/2 客户端按字节读取的 `DeliveredAs`。
- `PRun` 允许任何选择，因此它本身不保证任何安全性质；`crossed` 就是它允许的执行。
- 消息在生成时文本已经完整，不支持流式生成。
- `HXPair.chain` 需要 `InOrder`、已经推进过去的请求编号与完整读取的响应，没有证明任意两条合规连接组合后都只剩代理选择问题。
- `program` 记录代理能把消息做成什么样，只在各个适配里具体给出。`PPick` 的「只到了响应头」目前只有 `broken_off` 使用；一条响应边收边发的过程（`HFRelayFlow`）没有接入，由 `Arriving` 做成的下游响应仍是整条生成。
- RT 的中止与重置（RT-III-A 的 `RTAbort`）在本轮没有接入，已由 [HF-X-III](hf-x-iii-v1.md) 接入。
- `InOrder` 是条件，不是一般执行的性质；它是否由 `DomRange` 推出仍未判定，属于 HS 线登记的同一问题。
- 与 HF-X-I 一样，执行层的定理不能证明 HF 规则对 RFC 的解释正确。这由与原有规则的对应、具体执行与人工审查承担。
- 协议切换之后的字节、HTTP/3 与统一接口不在本轮。
- 没有发现需要修正的协议语义。

## 八、供其他研究线使用的接口

| 需要的事实 | 接口 |
| --- | --- |
| 代理与全部连接的共同执行 | `HFXProxy.PRun`、`HFXProxy.lift` |
| 某条连接自己的执行 | `HFXProxy.up_proj`、`HFXProxy.h1_down` |
| 代理用了什么 | `HFXProxy.sends`、`HFXProxy.gives`、`HFXProxy.give_cause`、`HFXProxy.send_cause` |
| 三个关系 | `HFXHops.GeneratedFor`、`HFXHops.SelectedByProxy`、`HFXHops.DeliveredAs`、`HFXHops.SentFor` |
| 两条连接有序时剩下的一环 | `HXPair.chain` |
| 字节来自哪条消息 | `HFXOctets.over_origin`、`HFXOctets.origin_kept` |
| 消息没有写完 | `HFXOctets.WrittenWhole`、`HFXOctets.stopped_unwritten` |
| RT、REF 的执行 | `HXRt.exec_history`、`HXRef.joint_history` |

## 九、评审整改

| 意见 | 处理 |
| --- | --- |
| HFX-F05：错配要有严格的否定证明 | `HFXHops.sent_once` 证明来源唯一；`HFXPairEx.crossed` 明确给出 `~ SentFor`；`HFXPairEx.wire_blind` 把两条执行合并为一个不可区分性定理，另有推论 `no_wire_test` |
| HFX-F06：收紧关系与完整性的表述 | 第三节写明两个关系单独使用时的边界；第五节与第七节写明生成是一步完成的，不支持流式生成 |
