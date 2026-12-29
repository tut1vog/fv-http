# HF-X-IX：对称的上游执行语义与接收方结束事件（HFX81–HFX92）

> 状态：HFX81–HFX89 评审通过（PR #948）；HFX90–HFX92（HFX-F07 至 F09）评审通过（PR #950），HFX-F10、F11 的措辞调整见第十一节。HF-X 恢复冻结，下游提出具体缺失的执行能力时再重启。来源：SD-2.0-IX 获批，评审要求「对于现有 HF-X 无法表达的组合，明确给出缺失的执行语义，交由 HF 补齐」。HF-X 已冻结，本轮按下游的具体需求恢复扩展，全部以新增文件实现，已合入的定义与定理没有改动。接收方结束事件（SD2-F32）见第八节，它把 `TRConn3` 中的定义原样移到 HF-X，供 HF-X 与 SD 共用。

结论分六句：

1. **代理的上游一侧有了与下游对称的接口。** 此前 `HFXProxy.PRun` 的下游一侧经接口 `front` 接入，上游固定为 HTTP/1.1。现在上游经接口 `HFXBack.back` 接入，合并执行 `HFXBack.BRun` 适用于任意的下游与上游。HTTP/1.1、HTTP/2、HTTP/3 三种上游各有一个实例。
2. **HTTP/1.1 上游的实例就是原来的执行。** `HFXBackH1.into_b` 与 `out_of_b` 给出两个方向，`there_and_back` 与 `back_and_there` 说明来回转换得到同一条历史，连接事件与四种记录也相同（`same_wires`、`same_records`）。
3. **执行不预设代理选对了响应，也不预设两侧耦合。** 规则里没有「这条响应是为这条请求生成的」「交给了正确的流」「响应已经完整」这样的条件。一侧的流被重置、被 GOAWAY 拒绝或连接断开，都不要求另一侧有任何变化（`down_alone`、`up_goes`、`up_alone`）。
4. **每条上游请求恰有一条来源记录。** 一条连接上开始的请求与来源记录逐项同序相同（`sends_asked`）。三个实例都满足「同一位置至多开始一条请求」（`h1_once`、`h2_once`、`h3_once`），所以一个位置只有一条记录、一个来源（`send_once`、`one_source`）。
5. **三种上游上都有完整的错配见证。** 正确配对与错配的两条执行在两侧连接上的事件逐项相同，只有代理的选择不同（`HFXBackEx.any_wires`、`h2_whole`、`h3_whole`、`h3_wrong`）。上游流在响应读完之前被重置时，代理仍可把已看到的开头用作任一条流的回答（`h2_reset`、`reset_never`）。
6. **接收方得知流结束与宣告消息完整是两个共用的事件。** `HFXH3End.CEnd` 是传输层的通知，`CDone` 是 HTTP 一方自己的宣告，后者不要求已得知结束，所以提前宣告的执行没有被规则排除。加入两个事件对 `XRun` 是双向保守的。以 `CDone` 为完整依据的 HTTP/3 上游是 `HFXBackH3Done.h3_done_back`。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXBack HFXBackEx HFXBackH1 HFXBackH2 HFXBackH3 HFXBackH3Done HFXConform HFXEnds HFXEndsEx HFXEvents HFXFate HFXH2Accept HFXH2Ends HFXH2Ex HFXH2Free HFXH2FreeEx HFXH2Front HFXH2Into HFXH2Msg HFXH2PairEx HFXH2Refuse HFXH2Same HFXH2Tables HFXH2Unit HFXH2Wire HFXH3Cap HFXH3End HFXH3Ex HFXH3Free HFXH3Joint HFXH3JointEx HFXH3Life HFXH3Need HFXH3Plays HFXH3Static HFXH3Table HFXH3Units HFXHeadAt HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 7260 -->共 7260 条。本轮新增结论（含适配层） 156 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXBack.v` | HFX81–HFX83 | 上游接口 `back`；合并执行 `BRun`；两侧投影、擦除与提升；来源记录的唯一性、先后与稳定；两侧独立继续 |
| `theories/HFXBackH1.v` | HFX84 | HTTP/1.1 上游 `h1_back`，与 `HFXProxy.PRun` 的双向对应 |
| `theories/HFXBackH2.v` | HFX85 | HTTP/2 上游 `h2_back`，代理是 `HFXH2Wire.WRun` 的客户端；看到的响应与对端所说的关系 |
| `theories/HFXBackH3.v` | HFX86 | HTTP/3 上游 `h3_back`，代理是 `HFXH3Free.XRun` 的客户端；字段须已解码 |
| `theories/HFXBackEx.v` | HFX87–HFX89 | HTTP/2 下游配 HTTP/2、HTTP/3 上游的具体执行；流重置；两条说明 HTTP/3 实例边界的见证 |
| `theories/HFXH3End.v` | HFX90 | 共用的接收方事件 `CEnd`、`CDone`；与 `XRun` 的双向扩展；`Prompted`；得知结束后的事实不再改变 |
| `theories/HFXBackH3Done.v` | HFX91 | HTTP/3 上游，响应完整以代理自己的宣告为准；已解码字段是否全部反映的独立性质；提前宣告的两条见证 |
| `theories/HXBackSpan.v` | HFX92 | 适配层：代理取用的 HTTP/3 响应对应到 SD-TR 的响应区间与声明 |

七个 `HFX` 文件都只依赖 RFC 层与 HF-X 的执行层，没有引用安全判定、SD-TR 或 REF。适配层 `HXBackSpan` 引用 SD-TR 的 `TRConn3`，没有 HF 文件依赖它。

## 一、上游接口（HFX81）

| 字段 | 含义 |
| --- | --- |
| `b_st`、`b_ev`、`b_new`、`b_step` | 一条上游连接的状态、事件、初态与步骤；连接执行是 `BConn` |
| `b_asks` | 给定此前的事件，这个事件是否开始一条请求，是哪一条 |
| `b_at` | 这条请求开始的位置 |
| `b_shows` | 给定事件与状态，代理此刻能看到哪些响应；可以不完整 |
| `b_from` | 看到的响应开始的位置 |

三个实例的位置：

| 上游 | 请求的位置 | 响应的位置 | 看到的部分 |
| --- | --- | --- | --- |
| HTTP/1.1 | 连接上的字节序号 | 连接上的字节序号 | `HFXProxy.rview`：已读完的一条，或已到达的头部 |
| HTTP/2 | （流，0） | （流，在该流各单元中的序号） | 字段、正文、尾部字段、是否完整 |
| HTTP/3 | （流，0） | （流，在该流上的字节偏移） | 同上；字段须已解码 |

HTTP/2 与 HTTP/3 的位置与 SD-TR 的 `spans`、`place` 一致，所以上游的来源记录可以直接对到传输层的区间。1xx 响应与最终响应各有自己的位置。

## 二、合并执行（HFX82）

`BRun` 的事件与 `PRun` 相同：下游事件（`BDown`、`BGive`）、打开上游连接（`BOpen`）、上游事件（`BUp`、`BSend`）、取得请求（`BHold`）、取得响应（`BPick`）。代理的程序写成 `plan`，它的五个字段是任意关系，由使用者给定。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `down_part`、`up_part` | 每条连接上的部分是该连接的执行 | `BRun` |
| `erase_b`、`lift_b` | 去掉代理动作得到两侧连接的交错执行；反过来，每条交错执行都能补上历史 | 后者的代理程序是 `alone_b`，它允许代理自己发起一切 |
| `sends_asked`、`asked_sent` | 一条连接上开始的请求与来源记录逐项同序相同 | `BRun` |
| `send_once`、`one_source`、`made_of_one` | 一个位置只有一条记录、一个来源 | `Once B`，三个实例都已证 |
| `gives_put` | 下游生成的响应与来源记录逐项同序相同 | `BRun` |
| `hold_before`、`pick_before`、`send_before`、`give_before`、`send_after_hold`、`give_after_pick_b` | 记录所指的事情在它之前已经发生，发生时条件成立 | `BRun` |
| `records_stay` | 执行继续时，各种记录只增加 | 无 |

`BRun` 只记录来源，不判定归属是否正确。归属是历史上的性质，由 HS、SD-II、SD-TR 定义和判定。

## 三、两侧独立（HFX83）

| 定理 | 结论 |
| --- | --- |
| `down_alone` | 从任一状态起，下游可以单独继续任意多步（不生成响应），上游状态不变 |
| `up_alone` | 上游一条连接可以单独继续任意多步（不开始请求），下游与其他上游连接不变 |
| `up_goes` | 上游一条连接可以单独继续，其中开始的每条请求只需要给出来源 |

因此以下情形都在执行之内，且一侧发生时另一侧可以照常继续：客户端重置下游的流，代理重置上游的流，上游重置流或发 GOAWAY，任一连接关闭。代理应当怎样联动（例如下游取消后是否重置上游的流）是代理程序的行为，本层不规定。

## 四、HTTP/1.1 上游（HFX84）

`h1_back` 取 HTTP/1.1 的双端执行 `HFXRun.XRun`。对任意下游 `front` 与任意 `HFXProxy.program`：

| 定理 | 结论 |
| --- | --- |
| `into_b`、`out_of_b` | `PRun` 的每条执行转成 `BRun` 的执行，反向也成立 |
| `there_and_back`、`back_and_there` | 两个转换在执行上互为逆 |
| `same_wires`、`same_records` | 两侧连接的事件相同；取得、发送、给出的记录相同 |

所以 HF-X-II 至 HF-X-IV 关于 `PRun` 的结论都能搬到以 `h1_back` 为上游的 `BRun` 上，不需要重证。

## 五、HTTP/2 上游（HFX85）

代理是 `HFXH2Wire.WRun` 的客户端。请求由代理在一条流上写出的第一个消息帧开始；响应取自代理在该流上保留的单元，所以流被重置之后仍能看到此前读到的部分。

| 定理 | 结论 |
| --- | --- |
| `h2_once`、`h2_all_asked`、`h2_headed` | 一条流至多开始一条请求；代理写过消息帧的每条流都有请求；请求由头部开始 |
| `shown2_said` | 看到的响应是对端在同一条流、同一序号上所说消息的开头；标为完整时就是整条消息 |
| `shown2_asked` | 看到响应的流上一定开始过请求（由 `client_first`：服务器不会先说话） |

`HFXH2Wire.WRun` 要求读方与说方对同一帧理解相同。两端独立合规时这条要求由 HF-X-V 推出（`HFXH2Into.into_wire`）。

## 六、HTTP/3 上游（HFX86）

代理是 `HFXH3Free.XRun` 的客户端，两端各自解释。请求由代理在客户端双向流上写出的第一个 HEADERS 或 DATA 帧开始。响应取自代理在该流上读到的帧，其中的字段只有在代理已经交付（QPACK 解码完成）后才可见，所以还在等待编码器指令的响应头看不到。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `h3_once`、`h3_all_asked` | 一条流至多开始一条请求；代理写过消息帧的每条请求流都有请求 | 无 |
| `shown3_said` | 看到的响应从对端所写某条响应的同一位置开始，内容是它的开头；标为完整时内容相同 | 响应方向 `Consistent3`，对端写出的单元非空 |

`Consistent3` 不是执行规则的一部分，两端各自合规时由 HF-X-VII、HF-X-VIII 推出。「完整」目前按传输事实判断（`Over3`）：对端已经写出 FIN，并且它写的字节代理都读到了。它不表示代理已经得知流结束，也不表示代理认定响应完整；这两件事见第八节。

## 七、见证（HFX87–HFX89）

下游都是 HTTP/2，流 1 请求 `/a`，流 3 请求 `/b`。代理把两条请求发往同一条上游连接，取得两条响应，把第 `n` 条交给流 1。

| 见证 | 上游 | 内容 |
| --- | --- | --- |
| `any_run`、`any_there`、`any_made`、`any_wires` | 任意 | 上游接口给出两条请求与两条响应时：`n = 0`（正确）与 `n = 1`（错配）都是执行；客户端都在流 1 上完整读到响应；来源记录明确；两条执行在两侧连接上的事件相同 |
| `goes_without` | 任意 | 客户端在代理取得响应后重置下游的流，上游照常继续 |
| `h2_whole` | HTTP/2 | 两条响应都完整，正确与错配都是执行 |
| `h2_reset`、`reset_never` | HTTP/2 | 代理取得两条响应的开头之后，上游重置流 1 并发 GOAWAY，流 3 继续并完成；流 1 的响应在那里不完整，而代理此后仍可用任一条的开头作答 |
| `client_gone` | HTTP/2 | 下游的流 1 被客户端重置，上游对应的响应仍完整读到 |
| `h3_whole`、`h3_wrong` | HTTP/3 | 响应完整，流 4 上先有 103 再有 200，响应的位置是字节偏移 5；错配时给流 1 的响应来自由流 3 的请求做成的上游请求 |

这些是模型里的执行，不涉及任何真实软件。它们说明：把上游换成多路复用的协议后，仅凭连接事件仍然看不出配对是否正确，流标识只说明响应在哪条流上，不说明代理把它交给了谁。

另有两条见证说明 `h3_back` 没有承诺什么：

| 见证 | 内容 | 后果 |
| --- | --- | --- |
| `unasked` | `XRun` 允许服务器在客户端尚未写过的请求流上写响应，代理能看到它 | HTTP/3 没有与 `shown2_asked` 对应的定理；需要时应作为服务器的义务另加 |
| `misplaced` | 读方切帧错误时，看到的响应可以从对端没有写过响应的位置开始 | `shown3_said` 的 `Consistent3` 不能去掉 |

## 八、接收方的结束事件（SD2-F32，HFX90、HFX91）

`XRun` 记录发送方结束流（`XFin`），没有记录读方得知结束，也没有记录读方何时认定消息完整。`HFXH3End` 补上两个事件：

| 事件 | 含义 | 执行规则的要求 |
| --- | --- | --- |
| `CEnd`（评审中的 RecvFin） | 传输层通知：对端的这个方向已结束 | 对端已结束，且全部字节已经读完 |
| `CDone`（评审中的 DeclareEnd） | HTTP 一方自己宣告：正在读的消息已经完整 | 只要求它仍在参与连接 |

定义来自 SD-2.0-VIII 的 `TRConn3`，条件没有改动，`TRConn3` 改为引用这里。

| 定理 | 结论 |
| --- | --- |
| `crun_x`、`xrun_c` | 去掉两个事件是 `XRun` 的执行；`XRun` 的每条执行原样就是扩展后的执行 |
| `end_anywhere`、`done_anywhere` | 在条件成立的任何时刻都可以插入两个事件，其余事件与状态不变 |
| `end_grounds` | 得知结束之后，「对端已结束且全部字节已读完」一直成立 |

`h3_back` 按传输事实判断完整。`h3_done_back` 改以代理自己的 `CDone` 为准，内容取宣告时已经读到、已经解码的部分，之后的事件不影响它：

| 定理 | 结论 |
| --- | --- |
| `asks_done`、`h3_done_once` | 请求与 `h3_back` 相同，一条流至多开始一条 |
| `whole_declared` | 看到的最终响应标为完整，则代理此前宣告过 |
| `prompted_shown` | 代理总是先得知结束再宣告（`Prompted`）时，看到的响应都是 `h3_back` 在当时或更早看到的，`shown3_said` 因此适用 |
| `too_soon` | 服务器尚未结束流，代理就把响应当作完整的取用；此后服务器不需要有任何动作，而 `h3_back` 在任何时刻都不给出这条完整的响应 |
| `cut_short` | 上一条之后，服务器继续写出正文并结束流；代理宣告完整的那条缺少这段正文 |

**所用字段的依据与已解码字段的全部（HFX-F08）。** 以下是不同的性质：

| 性质 | 含义 | 由谁提供 |
| --- | --- | --- |
| `HFXBackH3.Decoded_on` | 采用的字段此前已经解码；允许略去一些已解码的字段 | `h3_back` 与 `h3_done_back` 的取用都要求它，只看取用时的前缀 |
| `All_on` | 每个此前已解码的位置都有一个被记录的结果，不单独要求它等于哪一次的解码结果 | 执行不要求；需要时用观察谓词 `Shown_all`，它同时要求前一性质 |
| `One_decoding` | 同一位置的解码结果没有互相矛盾 | `XRun` 本身不保证，作为定理的显式条件 |

`Decoded_on` 保证采用的值有依据，`All_on` 保证位置覆盖。三者合在一起，才得到每个位置的实际解码结果都被如实反映（`all_faithful`）。

`all_shown` 说明 `Shown_all` 比 `Shown3` 强，`all_there` 说明覆盖全部位置的观察总是存在，`all_most` 说明只采用部分字段时看到的是采用全部字段时的开头（条件 `One_decoding`）。`some_left` 是代理略去已解码的最终响应头、只看到 103 的执行，所以前一性质不蕴含后一性质。

## 九、与 SD-TR 响应区间的对应（HFX-F09，HFX92）

`HFXBackH3.responses3` 与 `TRConn3.spans3` 都把读到的帧切成响应，用途不同。`HXBackSpan` 给出两者的关系：

| 方向 | 定理 | 结论 | 条件 |
| --- | --- | --- | --- |
| HF 到 SD | `same_begin` | 已解码字段相同时，`responses3` 的每条响应都有 `spans3` 中起点相同的区间 | 无；不要求格式合规 |
| HF 到 SD | `shown_span` | 看到的每条响应，都有 `spans3` 中起点相同的区间；最终响应对应最终区间，1xx 对应临时区间 | `Shown3` |
| HF 到 SD | `shown_claim` | 代理在取用时对这个区间的声明就在 `TRConn3.Conn3` 的事实之中 | 取用时刻是连接执行的一个前缀 |
| HF 到 SD | `declared_claim` | 宣告完整后取用的最终响应，对应一条「完整」声明 | `h3_done_back` 的取用 |
| SD 到 HF | `span_shown` | `spans3` 的每个区间，要么是起点相同的一条响应，要么由正文帧开始 | 同一组帧与已解码字段 |

反方向不是无条件成立的。`content_first` 是见证：服务器在任何头部之前写出 DATA，SD 有一个响应区间，HF 没有可见的响应。所以反方向只在排除正文先于头部时成立，这由 `span_shown` 直接给出。RFC 9114 §4.1 把正文先于头部的消息视为格式错误，但本轮没有形式化消息格式合规，也没有从它推出这一排除。

对应的范围是起点、临时或最终的分类，以及相应的声明。没有证明两种表示的全部内容、结束位置或其他解释事实等价。

## 十、边界与后续

- 一条执行里的上游连接都是同一种协议。同时混用不同协议的上游没有接入。
- 服务器推送、协议切换之后的字节不在内。
- 在头部之前出现的正文帧（HTTP/3 的 DATA 先于 HEADERS）不算任何响应的开始，因而不可见。
- 上游可见的响应由接口给出，代理此后怎样保存和修改由 `plan` 描述。响应内容在代理作出决定时一次确定，不支持边收边发的单条响应。
- 没有活性、公平性或超时；「可以继续」只说明存在一种合法的继续。
- 结束事件只加在 HTTP/3 上。HTTP/1.1 与 HTTP/2 的结束由连接的事件本身给出，没有另设宣告事件。
- 宣告是否有充分依据（`Prompted` 或更一般的性质）不由执行层判定，交给 SD。
- `TRConn3` 的 `N_read`、`N_done` 允许用声明之后才出现的解码事件解释声明（SD2-F35），由 SD-TR 处理；`shown_claim` 只在解码依据取自当时前缀的取用上使用它们。

给下游的引用接口：

| 用途 | 接口 |
| --- | --- |
| 任意下游、任意上游的执行 | `HFXBack.back`、`HFXBack.BRun`、`down_part`、`up_part` |
| 来源记录 | `sends_asked`、`one_source`、`made_of_one`、`pick_before`、`give_before`、`records_stay` |
| 两侧独立 | `down_alone`、`up_goes`、`up_alone` |
| 三种上游 | `HFXBackH1.h1_back`、`HFXBackH2.h2_back`、`HFXBackH3.h3_back`、`HFXBackH3Done.h3_done_back` |
| 接收方的结束与宣告 | `HFXH3End.CRun`、`CEnd`、`CDone`、`Prompted`、`crun_x`、`xrun_c`、`end_anywhere`、`done_anywhere` |
| 看到的与写出的 | `HFXBackH2.shown2_said`、`HFXBackH3.shown3_said` |
| 与 SD-TR 的对应 | `HXBackSpan.same_begin`、`shown_span`、`shown_claim`、`declared_claim`、`span_shown` |

## 十一、评审整改

| 编号 | 评审意见 | 整改 |
| --- | --- | --- |
| HFX-F07 | 接入公共结束事件，提前宣告完整的执行必须仍可表达 | `HFXH3End` 与 `h3_done_back`（第八节）；`TRConn3` 改为引用公共事件；`too_soon`、`cut_short` 是提前宣告的执行 |
| HFX-F08 | 区分「使用的字段有此前的依据」与「已解码的字段全部反映」 | `All_on`、`Shown_all`、`all_most`、`some_left`（第八节） |
| HFX-F09 | 代理取用的响应能映射到 SD 的响应区间，反方向单独登记 | `HXBackSpan`（第九节）；反方向由 `span_shown` 与 `content_first` 登记 |
| HFX-F10 | 准确描述 `All_on`，补推论 | 第八节改写；`HFXBackH3Done.all_faithful` |
| HFX-F11 | 准确描述反方向 | 第九节收窄为「排除正文先于头部时成立」 |

`unasked` 与 `misplaced` 两条反例按评审意见保留，`XRun` 没有改动。
