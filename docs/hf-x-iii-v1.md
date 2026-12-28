# HF-X-III：中止、重置与未完成通信（HFX21–HFX30）

> 状态：评审有条件通过，三项整改（HFX-F07 至 F09）已完成，见第九节。

本轮回答一个问题：通信无法继续时，哪些通信义务已经完成，哪些已经明确放弃，哪些仍然无法确定。只写执行中发生了什么、此后什么不可能再发生，不涉及 `Safe`、`Gap`、`Viol`。HF 的协议定义、`HFXRun.XRun`、`HFXProxy.PRun` 与 RT 的 `RTAbort` 都没有改动。

结论分五句：

1. 「已完成」「不可能再发生」「仍可能发生」在一条合法执行上两两互斥。「不可能」在执行继续时不变；「已完成」在这件事一旦成立就保持成立时不变；「仍可能」没有这个性质，只说明现在还不能下结论。三者没有被声称穷尽一切情形。
2. **「不可能」与「放弃」是两回事。** 不可能由连接的状态推出；仅凭当前的连接事实和一般的代理执行规则，无法推出代理已经作出放弃的决定：客户端已经关闭之后，代理仍然可以把请求发往上游（`HFXEndsEx.sent_after_all`）。具体实现的状态机可以证明它；在一般模型里，放弃必须单独记录，记录之后是否遵守，又是另一条性质。
3. RT 的 `RTAbort` 的**每一条执行**都有联合历史，事件表与通知表都从历史读出，各自逐项、同序相等（`HXRtAbort.cut_history`）。流重置与源站关闭都没有破坏响应的来源（`HXRtAbort.cut_generated`）。
4. RT 十二条合法中止执行中，六条关闭了源站连接，其中四条在这条连接上留下了永远完成不了的消息；另外六条只重置了流，源站连接仍然开着，这条连接上没有任何义务因此终止。
5. 请求已经完整写出、源站却没有读取就关闭，与源站读取之后没有回答就关闭，**客户端一侧的状态可以完全相同**（`HFXEndsEx.same_client`）。只看客户端无法判断是哪一种。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXEnds HFXEndsEx HFXEvents HFXFate HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 6537 -->共 6537 条。本轮新增结论 195 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXEnds.v` | HFX22、HFX25–HFX28 | 一条连接上的八类动作、各自的终止条件，`Never` 与 `Open`，三类终止事实 |
| `theories/HFXEndsEx.v` | HFX25–HFX29 | 具体执行：未读就关闭、读后不答就关闭、两者不可区分、单侧丢失、提前回答后关闭、客户端关闭后仍转发 |
| `theories/HFXFate.v` | HFX22、HFX25、HFX28 | 推广到整个代理；放弃的记录 `LLeave`、`LDrop` 与遵守放弃 `Kept` |
| `theories/HFXStatus.v` | HFX30 | 供裁决使用的谓词：未消费、读方放弃、代理对一条请求的处置，及其不变性 |
| `theories/HFXStatusEx.v` | HFX30 | 上述谓词的具体执行 |
| `theories/HFXWhole.v` | HFX-F07 至 F09 | 完整接收 `Complete`、放弃发生在何时、`Forsaken`；请求归属忠实性 `Faithful`；三种事实能否穷尽 |
| `theories/HFXWholeEx.v` | HFX-F07 | 四种情形的具体执行 |
| `theories/HXRtFaithful.v` | HFX-F08 | `RTAbort` 的丢弃记录在什么条件下归属正确，以及一条归属错误的执行 |
| `theories/HXRtAbort.v` | HFX23、HFX24 | 适配：`RTAbort` 的执行、事件、通知与来源 |
| `theories/HXRtAbortEx.v` | HFX29 | RT 十二条执行的历史与上游连接的状态 |

以 `HF` 开头的七个文件依赖都在 RFC 层，不含任何安全定义；`HX` 开头的三个引用 RT 的执行，不引用它的判定。

## 一、已有事件的盘点（HFX21）

| 事件 | RT-III-A | IV-X | HF-X |
| --- | --- | --- | --- |
| 服务器关闭连接 | `AClose`：只置标志 `x_shut`，不在事件表里 | nginx 自己的关闭标志 | `XsShut`（停止写出）、`XsGone`（不再接收），两步 |
| 对端读到连接结束 | `ASeeEnd`：只置标志 `x_end` | HAProxy 的模型没有这个事件 | `XcEnd EFin`（正常结束）、`XcEnd ELost`（丢失），`XsEnd` |
| 客户端关闭 | 上游一侧没有 | 没有 | `XcClose` |
| 流重置 | `ACancel`、`AReset`：帧 RST_STREAM | 不适用 | HTTP/1.1 没有；作为下游接口的一步 |
| 放弃读取正文 | 没有 | 丢弃正文、延迟关闭 | `XsDrop`、`XsPass` |
| 不再有后续响应 | 没有 | 没有 | `XsAnswer` 带关闭标记 |
| 因连接关闭而自己回答 | `AFail`，通知 `NFail` | 没有 | 来源为 `Own` 的响应 |
| 丢弃已读到的响应 | `ADrop`，通知 `NDrop` | 没有 | 本轮新增 `LDrop` |
| 不再转发已读到的请求 | 没有（`RTAbort` 中重置之后仍可转发） | 没有 | 本轮新增 `LLeave` |

RT 的两个通知说的是「做了」，不说「此后不再做」：丢弃过的响应仍可以再用来回答同一条流（第五节）。

## 二、四件不同的事（HFX22）

一条 HTTP/1.1 连接上有八类动作：开始请求、生成响应、两个方向各自的写出、到达、读取。`HFXEnds.Over a b` 是「在状态 `b`，动作 `a` 已经终止」。终止之后这类动作不再出现，执行怎样继续都一样（`HFXEnds.over_step`、`HFXEnds.over_run`）。`Over` 只是充分条件：它不成立，不说明这类动作还会出现。

| 发生的事 | 随之终止 | **不**随之终止 | 定理 |
| --- | --- | --- | --- |
| 服务器停止写出 `XsShut` | 写出响应、生成响应、读取请求 | 请求字节仍可到达；已写出的响应仍可到达和被读取 | `HFXEnds.shut_over` |
| 服务器完全关闭 `XsGone` | 上面三类，再加请求的到达 | 已写出的响应仍可到达和被读取 | `HFXEnds.gone_over` |
| 客户端关闭 `XcClose` | 开始请求、写出请求、响应的到达与读取 | 服务器仍可读取已到的请求、生成并写出响应 | `HFXEnds.client_closed_over` |
| 客户端看到结束 `XcEnd e` | 响应的到达、开始请求 | 已到的字节仍可读取；`ELost` 时服务器可能仍在正常工作 | `HFXEnds.end_seen_over`、`HFXEndsEx.loss_alone` |
| 服务器放弃剩余正文 `XsDrop`、带关闭标记的回答 | 读取后续请求；后者还终止生成 | 已生成的响应仍要写出 | `HFXEnds.drop_over`、`HFXEnds.last_over` |

`XcEnd EFin` 比 `XcEnd ELost` 多说一件事：对端在此之前已经停止写出，并且它写出的字节全部到达（`HFXEnds.fin_made`）。`loss_alone` 是单侧丢失的执行：客户端已经失去连接，服务器随后仍然读取请求并写完响应，这条响应永远到不了。

另外两件事不在这张表里：

- **流重置**是 HTTP/2 一侧一条流的事，不终止同一连接上的其他流，更不终止上游连接（第六节）。
- **放弃**是代理对它手里的某条消息的决定，见第四节。

## 三、已完成、不可能、未确定（HFX25–HFX28）

`Never t P`：从历史 `t` 出发的任何继续都不满足 `P`。`Open t P`：`P` 还没有成立，并且有一种继续使它成立。

| 定理 | 结论 |
| --- | --- |
| `HFXEnds.never_not_done`、`HFXEnds.open_not_never` | 在合法执行上，三种事实两两互斥（`Open` 与「已完成」按定义互斥；合并陈述见 `HFXWhole.three_apart`） |
| `HFXEnds.never_stays` | 不可能的事，执行继续之后仍然不可能 |
| `HFXEnds.done_stays` | 已完成的事保持完成，不会变成不可能；**前提是这件事一旦成立就保持成立**（`Stays`） |
| `HFXEnds.never_begun`、`never_taken`、`never_answered`、`never_received` | 对应动作已终止而事情还没有发生，则永远不会发生 |
| `HFXEnds.never_written`、`never_arrived`、`never_read` | **写出动作已经终止**而消息还没有写完，则永远写不完；到达终止而没有到齐、读取终止而没有读完同理；依次向后传递。只知道「现在还没有写完」不够 |
| `HFXFate.up_never`、`HFXFate.down_never` | 一条连接上的「不可能」，对整个代理的任意继续都成立，无论它在其他连接上做什么 |

最后一行就是「不可继续的义务不会在执行扩展后重新出现」在代理层面的形式。它说的是**这条连接上的这条消息**；代理把同一个请求另开一条连接重新发送，是一条新的上游请求，不受它限制。

### 三种事实是否穷尽

本轮没有声称对任意的事三者必居其一，也没有为此引入公理：

| 定理 | 结论 |
| --- | --- |
| `HFXWhole.three_cover` | 若能判定「现在是否成立」与「以后是否可能成立」，则三者必居其一 |
| `HFXWhole.three_not_not` | 没有任何条件时，只能证明「三者都不成立」是矛盾的 |
| `HFXWhole.cover_classical` | 若对**一切**事三者都必居其一，就能推出排中律；反过来排中律也给出它。所以无条件的三分结论等价于一条经典公理 |
| `HFXWhole.taken_or_never`、`HFXWhole.written_or_never` | 相应动作已经终止时，「请求被读取」「消息写完」只有已完成与永远不会两种，不需要经典逻辑 |

三类终止事实：

| 任务 | 定义 | 含义 | 不变性 | 具体执行 |
| --- | --- | --- | --- | --- |
| HFX25 | `HFXEnds.Answerless` | 请求已读取，没有最终响应，服务器不再生成响应 | `answerless_stays` | `HFXEndsEx.read_closed` |
| HFX26 | `HFXEnds.Unread` | 请求已完整写出，服务器没有把它读完并提交，也不再读取；此后永远不会提交。请求头可能已经读过，要排除这一点用第七节的 `Unconsumed` | `unread_stays` | `HFXEndsEx.unread_closed` |
| HFX27 | `HFXEnds.settled` | 某方向的写出、到达、读取都终止后，每条消息写出和到达的字节数、读取的区间不再改变。例外：零长度的越过区间仍可新增（`HFXWhole.empty_pass`），它不含任何字节 | 同左 | 第六节的 `early_cut`、`half_cut` |

未确定的情形也有执行：请求已写出、尚未读取、连接仍开着时，既有继续使它被读取，也有继续使它永远不会被读取（`HFXEndsEx.undecided`）。

`same_client` 把 HFX25 与 HFX26 的两条执行放在一起：客户端一侧的状态完全相同，一条中请求被读取，另一条中没有。

## 四、放弃是单独的一件事

`HFXFate.LRun` 在代理的历史上增加两种动作：`LLeave k`，手里的第 `k` 条请求不再转发；`LDrop k i`，手里的第 `k` 条响应不再使用，并**声明**它是请求 `i` 的响应。

| 定理 | 结论 |
| --- | --- |
| `HFXFate.l_erase`、`HFXFate.l_lift` | 去掉放弃动作得到原来的历史；原来的每条历史都可以这样看 |
| `HFXFate.leave_cause`、`HFXFate.drop_cause` | 只能放弃此前已经取用的东西 |
| `HFXFate.kept_leave`、`HFXFate.kept_drop` | 若历史遵守放弃（`Kept`），用到它的地方都在放弃之前 |
| `HFXFate.kept_prefix` | 遵守放弃的历史，每一段前缀也遵守 |

### 声明的归属与可证明的归属

`LDrop k i` 的条件只要求第 `k` 条响应在手里，对 `i` 没有约束。一般的执行因此允许标签写错，就像 `HFXProxy` 允许代理选错响应。标签是否正确是单独的性质：

| 名称 | 含义 |
| --- | --- |
| `HFXWhole.Declared h k i` | 历史中有 `LDrop k i`，即代理声明的归属 |
| `HFXWhole.PickedFor t k i` | 代理作为客户端把第 `k` 条响应记在某条上游请求名下，而那条上游请求由下游请求 `i` 做成，即执行上可证明的归属。源站实际为谁生成是另一个关系（`GeneratedFor`） |
| `HFXWhole.Faithful h` | 每个放弃响应的声明，在作出时都是可证明的归属 |
| `HFXWhole.declared_true`、`declared_once` | 在忠实的历史上，声明就是事实，一条响应至多归于一条请求 |
| `HXRtFaithful.cut_faithful` | `RTAbort` 的执行中，若每个通知 `NDrop i n` 所指的一对 `(i, n)` 确实转发过，则历史忠实 |
| `HXRtFaithful.correct_faithful` | 满足 RT 的正确性条件 `CorrectAbort` 的执行都有忠实的历史 |
| `HXRtFaithful.cut_unfaithful`、`wrong_label` | 只要有一个通知不满足上面的条件，具有这些通知的历史都不忠实；`RTAbort` 允许这样的执行，例如唯一的响应是为流 1 取的，却记成流 3 的 |

`Kept` 是性质，不是准入条件。`LRun` 不要求放弃有理由，也不要求代理遵守。同一条消息可能被取用多次，所以 `Kept` 比较的是消息本身（请求按下游编号，响应按连接与起始位置），换一个编号再取用也算违反。

## 五、提升 RT 的执行（HFX23、HFX24）

`HXRtAbort.cut_history`：`RTAbort.Run jobs t u x` 的每一条执行，都有一条走到同一状态 `x` 的历史，历史中读出的事件表等于 `t`，通知表等于 `u`。

| RT 的动作 | 历史中的事件 |
| --- | --- |
| HTTP/2 一侧的帧动作（写出、重置、读取） | 下游接口的一步 |
| `AStep m` | 与 HF-X-II 的 `HXRt` 相同 |
| `AClose` | `XsShut`、`XsGone` |
| `ASeeEnd` | `XcEnd EFin`；它的条件（服务器已停止写出、字节全部到达）由 RT 的条件推出 |
| `AFail i st` | 生成流 `i` 的响应，来源为 `Own` |
| `ADrop i n` | 取用第 `n` 次读到的响应，随即 `LDrop` |

RT 把事件与通知记在两张表里，没有记录两者之间的先后；历史里有统一的次序（`tell`）。

来源保持：

| 定理 | 结论 |
| --- | --- |
| `cut_fwd` | `EFwd i j` 当且仅当上游请求 `j` 由流 `i` 的请求做成 |
| `cut_relay`、`cut_replace` | `ERelay i n`、`EReplace i n` 所指的回答，由第 `n` 次读到的响应做成，或放在它的位置上 |
| `cut_fail`、`cut_drop` | `NFail i` 当且仅当流 `i` 有一条因连接关闭而给出、不由任何收到的消息做成的回答；`NDrop i n` 指的是确实读到过的第 `n` 条响应 |
| `cut_generated` | 代理取用的第 `n` 条响应，有源站为请求 `n` 生成的实例，起点就在读取的位置 |
| `cut_stand` | 状态中的计数与字节，就是历史上请求的开始、读取与两个方向的写出和到达 |
| `cut_closed`、`cut_ended` | 源站关闭之后，四类动作终止；代理读到结束之后，再有两类终止 |

`HXRtAbort.cut_noted` 补充：历史里每个 `LDrop` 都在通知表里有一条对应的 `NDrop`。

`HXRtAbort.not_kept`：只要丢弃过第 `n` 条响应，之后又用它回答或替换，就有一条走到同一状态的历史不满足 `Kept`。`HXRtAbortEx.used_after_drop` 是 `RTAbort` 允许的这样一条具体执行。这与 RT-III-B 的发现一致：`RTAbort` 本身不约束这件事。它只说明 `RTAbort` 允许有这样一条提升后的历史不满足 `Kept`，既不是说所有历史都不满足，也不是说真实软件有安全问题。RT-III-B 的 `RTSettled` 记录「不再使用」的决定，并要求此后不使用（PR #860），这样的执行不在其中。

## 六、对照（HFX29）

### RT 的十二条执行

`HXRtAbortEx.twelve_histories` 给出每条执行的历史和结束时上游连接的状态。下表的数字都来自该定理；请求共 44 字节，响应共 38 字节。

| 执行 | 请求写出 | 源站读取 | 响应写出 | 代理读取 | 源站连接 | 上游连接上的事实 |
| --- | --- | --- | --- | --- | --- | --- |
| `closed_after` | 44 | 是 | 38 | 是 | 已关闭 | 全部完成 |
| `closed_between` | 44 | 是 | 38 | 是 | 已关闭 | 全部完成；第二条流的请求没有在这条连接上开始，也不可能再开始，代理自己回答 |
| `closed_early` | 44 | 是 | 10 | 否 | 已关闭 | 响应永远写不完（`early_cut`） |
| `closed_reset` | 44 | 是 | 0 | 否 | 已关闭 | 同上，一个字节也没有写出（`reset_cut`） |
| `closed_untaken` | 44 | 否 | 无 | 否 | 已关闭 | HFX26：请求永远不会被读取（`untaken_unread`） |
| `closed_half` | 20 | 否 | 无 | 否 | 已关闭 | 请求永远到不齐（`half_cut`） |
| `cancel_half`、`cancel_unsent` | 无 | 无 | 无 | 无 | 开着 | 没有开始请求；没有任何动作终止 |
| `cancel_sent` | 44 | 是 | 38 | 是 | 开着 | 交换已完成；响应被放弃，有通知 |
| `cancel_settled`、`cancel_reading`、`cancel_late` | 44 | 是 | 38 | 是 | 开着 | 交换已完成；响应已用于回答 |

三点说明：

- `closed_early` 与 `closed_reset` 中源站已经**生成**了完整响应，所以不属于 HFX25。区别在于没有写完，这是 HFX27 的事实。
- `cancel_unsent` 中代理读完了请求而没有转发。上游连接开着，因此「以后不会转发」不是执行的事实，除非代理留下放弃的记录。`RTAbort` 没有这种记录；RT-III-B 的 `RTSettled` 增加了「离开」，含义与 `LLeave` 相同，目前没有形式对应。
- 流重置的后果发生在 HTTP/2 一侧，由 RT-III-B 按帧处理，这里没有重复。

### IV-X 的关闭案例

IV 的执行来自 nginx 与 HAProxy 的实现模型，没有接到 HF-X。下表只比较**形状**，不是精化结论。状态的含义见 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。

| IV-X 的状态 | HF-X 中的事实 | 依据 |
| --- | --- | --- |
| `a`、`d` 已回答，正文未到 | 未确定：读取尚未终止 | `XsDrop` 之前没有动作终止 |
| `b`、`c`、`f` 正文到达后被丢弃 | 已完成：响应已生成；请求内容被越过而不是被提交 | HF-X-I 的 `HFXInst.dropped_not_taken` |
| `e` 正文已写出，未到达 | 未确定，形状同 `HFXEndsEx.undecided` | `HFXEndsEx.undecided` |
| `g` 已回答，正文未读完就关闭 | 响应已完成；请求没有被读取，并且永远不会被读取 | `HFXEndsEx.early_closed` 给出同一形状的合法执行 |
| 延迟关闭 | 服务器已停止写出，字节仍在到达 | `HFXEnds.shut_over`：到达不随 `XsShut` 终止 |

`g` 与延迟关闭这两种情形，正是 IV-X 报告说「无法表达余下的部分永远不会再读」的地方。现在这句话在执行一侧有了准确的陈述：`Never t (fun u => Taken u j)`。

## 七、统一接口（HFX30）

一个使用者需要三样东西：历史 `t`、关心的事 `P`、三种事实之一。

| 问题 | 已完成 | 永远不会 | 需要的终止条件 |
| --- | --- | --- | --- |
| 请求 `j` 开始了吗 | `HFXEnds.Begun` | `never_begun` | `Over Begins_` |
| 请求 `j` 被读取了吗 | `HFXEnds.Taken` | `never_taken`、`Unread` | `Over (Reads ToServer)` |
| 请求 `j` 有最终响应了吗 | `HFXEnds.Answered` | `never_answered`、`Answerless` | `Over Generates` |
| 客户端读到请求 `j` 的最终响应了吗 | `HFXEnds.Received` | `never_received` | `Over (Reads ToClient)` |
| 消息写完、到齐、读完了吗 | `HFXOctets.WrittenWhole`、`HFXOctets.ArrivedWhole`、`HFXEnds.ReadThrough` | `never_written`、`never_arrived`、`never_read` | 对应方向的 `Over` |
| 代理还会用它手里的东西吗 | `HFXProxy.sends`、`HFXProxy.gives` | 只有 `Kept` 且已放弃时：`kept_leave`、`kept_drop` | 无法由连接推出 |

### 供裁决使用的谓词

SD-II 有三个完整性候选需要执行层的终止事实。对应的谓词在 `HFXStatus`，都不涉及安全判定：

| 候选需要的事实 | 谓词 | 包含的事实 | 此后不变 |
| --- | --- | --- | --- |
| V-C7：请求完整发出，读方从未消费，此后不再读 | `HFXStatus.Unconsumed` | 已完整写出；请求头没有读过；请求没有提交；它的任何字节都没有被越过；读取已终止 | `HFXStatus.unconsumed_stays` |
| V-C1：读方只读了一部分，决定放弃，此后不再读，并写出了最终响应 | `HFXStatus.GivenUp` | 有放弃正文的事件 `XsDrop`（由此推出请求头已读，`given_up_head`）；请求没有提交；读取已终止；最终响应已完整写出 | `HFXStatus.given_up_stays` |
| V-C6：代理完整接收后放弃，没有转发，没有回答 | `HFXWhole.Forsaken` | 放弃时请求已经完整接收（`LeftWhole`）；没有由它做成的上游请求；没有给它的响应；历史遵守放弃（`Kept`） | `HFXWhole.left_whole_final`（继续遵守即不会转发）、`HFXWhole.forsaken_stays`（服务器一侧又已停止生成时，也不会再回答） |

V-C1 所说的最终响应必须是**这条请求的**：`GivenUp` 的最终响应按服务器的响应组归属于请求 `i`，而不是连接上随便一条已写完的响应。客户端把它记在谁名下是另一件事（HF-X-II 的 `DeliveredAs`）。

**V-C6 不能用 `Idle` 加 `Left` 代替。** `Held` 只要求请求在手里，仅读到请求头也算，所以 `Idle` 与 `Left` 推不出完整接收。`HFXWhole.Complete` 表示代理作为服务器读完并提交了这条请求；它推出请求的全部字节都已到达、并且被这次读取覆盖（`HFXWhole.complete_arrived`）。放弃的记录按发生时是否已经完整接收分为两种，二者合起来就是 `Left`（`HFXWhole.left_when`）：

| 情形 | 谓词 | 具体执行 |
| --- | --- | --- |
| 只取用请求头就放弃 | `LeftEarly` | `HFXWholeEx.idle_left_early`：同时满足 `Idle` 与 `Left`，但不满足 `Complete` |
| 完整接收后放弃 | `LeftWhole` | `HFXWholeEx.whole_forsaken` |
| 完整接收后仍可能转发 | `Complete` 且 `MaySend` | `HFXWholeEx.whole_open`；一般条件见 `HFXWhole.may_send` |
| 完整接收、明确放弃、遵守放弃，没有转发也没有回答 | `Forsaken` | `HFXWholeEx.whole_forsaken`：不再满足 `MaySend` |

次序不能忽略：`HFXWholeEx.whole_after_left` 先凭请求头放弃，正文随后才到齐并被读完。它最后同时满足 `Complete`、`Idle` 与 `Left`，仍然不是「完整接收后放弃」。

代理对一条请求的处置由四个记录组合而成：`Held` 已取用、`Sent` 已转发、`Replied` 已回答（`RepliedOwn` 是不由任何收到的消息做成的回答）、`Left` 已放弃。每个记录一旦成立就保持成立（`HFXStatus.disposed_stays`）。「未转发且未回答」（`Idle`）与「完全没有处理」（`Unhandled`：既没有取用也没有回答）互斥，见 `HFXStatus.idle_or_not`。

三点边界：

- `GivenUp` 与 `Unconsumed` 互斥（`HFXStatus.given_up_consumed`），`Unread` 不能区分它们：`HFXStatusEx.read_then_left` 是一条同时满足 `GivenUp` 与 `Unread` 的执行。
- 没有放弃的记录时，`Idle` 不是终止事实：`HFXStatusEx.held_idle` 中代理随后仍然转发了请求。留下记录并遵守之后，才永远不会转发（`HFXStatusEx.left_idle`）。
- HF 的服务器一次取走整个正文，因此「读了一部分」只能精确到「读过请求头而没有读完正文」，没有正文内部的字节数。流重置本身是 HTTP/2 帧层的事实，由 RT 提供。

各研究线的用法：

- **SD-II**：直接引用上面三个谓词；V-C6 用 `Forsaken`，不用 `Idle` 加 `Left`。`Aborted`、`Abandoned` 一类标记可以要求有对应的执行事实。`Answerless`、`never_written` 说明余下的部分不会再出现；`undecided` 说明没有终止事实时，记为中止没有依据。`same_client` 说明两种结局在客户端一侧无法区分，需要服务器一侧的观察。是否接受为安全由 SD-II 决定。
- **HS**：`settled` 与 `never_written` 给出没有写完的消息最终停在哪里，可与 HF-X-II 的 `cut_short` 合用。
- **IV**：若把实现模型的关闭映射为 `XsShut` 与 `XsGone`，「不再读取」由 `never_taken` 得到，不需要另外的论证。
- **RT**：`cut_history` 可以直接引用；RT-III-B 的「离开」对应 `LLeave`。

## 八、限制

- 终止事实只针对 HTTP/1.1 连接。HTTP/2 一侧的流重置作为下游接口的一步出现，没有按帧或字节给出终止事实。
- `Over` 是动作终止的充分条件，没有证明它是必要的：可能有某个状态，动作实际上不会再发生而 `Over` 不成立。例如连接正常结束后，剩下的字节已经凑不成一条响应，`Over (Reads ToClient)` 仍然不成立。
- `Open` 只说明存在一种合法的继续，不说明它会发生；没有活性或公平性结论，也没有超时。
- 一般执行不保证 `LDrop` 的请求标签正确，需要在适配中证明 `Faithful`；目前只对 `RTAbort` 做了。`LLeave k` 的请求编号由 `k` 决定，没有这个问题。
- `Forsaken` 的完整接收与 `MaySend` 只对下游为 HTTP/1.1 的代理定义。
- `LLeave` 目前没有执行来源：`RTAbort` 与 REF 都没有「不再转发」的记录。`HXRtAbort` 的提升中只出现 `LDrop`。
- `not_kept` 说的是有一条这样的历史，不是说该执行的所有历史都不满足 `Kept`。
- 「放弃之后不再使用」不适用于会把响应存入缓存的代理；这里的代理没有缓存。
- RT-III-B 的 `RTSettled` 没有接入，留到 HF-X-IV（HFX39）。
- IV-X 的对照只比较形状。
- 消息仍在生成时确定全部文本；流式生成、HTTP/2 下游按字节读取（HF-X-IV）与 HTTP/3 不在本轮。
- 没有发现需要修正的协议语义。

## 九、评审整改

| 编号 | 要求 | 结果 |
| --- | --- | --- |
| HFX-F07 | V-C6 需要明确的完整接收条件，并区分四种情形 | `HFXWhole.Complete`、`LeftEarly`、`LeftWhole`、`MaySend`、`Forsaken`；第七节的四条执行 |
| HFX-F08 | 区分声明的请求归属与可证明的请求归属 | 一般执行不变，新增 `HFXWhole.Faithful`；`RTAbort` 的适配在 `HXRtFaithful`，含一条归属错误的执行 |
| HFX-F09 | 收紧三种事实与终止结论的陈述，不引入公理 | 第三节；`HFXWhole.three_apart`、`three_cover`、`cover_classical`、`empty_pass` |
