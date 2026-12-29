# HF-X 补充：把阻塞流上限与 SETTINGS 绑定（HS-F333）

PR 959 的评审指出，`HFXConform.H3Conforms` 没有要求 QPACK 的阻塞流上限取自 SETTINGS。本文以新增条件的方式补上，证明在 `theories/HFXBudget.v`（HFX109–HFX111）与 `theories/HFXBudgetEx.v`（HFX112、HFX129），没有未完成的证明，不依赖公理。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXBack HFXBackEx HFXBackH1 HFXBackH2 HFXBackH3 HFXBackH3Done HFXBudget HFXBudgetEx HFXConform HFXEnds HFXEndsEx HFXEvents HFXFate HFXH2Accept HFXH2Ends HFXH2Ex HFXH2Free HFXH2FreeEx HFXH2Front HFXH2Into HFXH2Msg HFXH2PairEx HFXH2Refuse HFXH2Same HFXH2Tables HFXH2Unit HFXH2Wire HFXH3Cap HFXH3End HFXH3Ex HFXH3Free HFXH3Joint HFXH3JointEx HFXH3Life HFXH3Need HFXH3Plays HFXH3Static HFXH3Table HFXH3Units HFXHeadAt HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 7327 -->共 7327 条。

## 一、缺口

`H3Conforms w t c d` 把表容量 `c`、`d` 与 SETTINGS 的标识 1 绑定，但阻塞流上限写成 `exists b`，任何数都可以。RFC 9204 §2.1.2 要求编码器始终把可能阻塞的流数限制在 SETTINGS_QPACK_BLOCKED_STREAMS（标识 0x07）之内，§5 规定默认值为 0。所以对端没有允许任何阻塞流时，编码器冒阻塞风险的执行仍满足 `H3Conforms`。

`HFH3ControlSettings.default_value` 与 `HFQpackState.emit` 原本就是对的，缺的只是两者之间的连接。

## 二、新增条件

`HFXBudget.H3Budgeted w t c b d e`，在 `H3Conforms` 的基础上：

| 义务 | 内容 | 来源 |
| --- | --- | --- |
| 写 | 以容量 `c`、阻塞流上限 `b` 编码 | RFC 9204 §2.1.2 |
| 读 | 以容量 `d`、阻塞流上限 `e` 解码 | RFC 9204 §2.1.2 |
| 宣告 `AnnouncesBoth` | 自己的 SETTINGS 中，标识 1 为 `d`，标识 7 为 `e`；没有写出的按 0 | RFC 9204 §5 |
| 采用 `AdoptsBoth` | 读到的 SETTINGS 中，标识 1 为 `c`，标识 7 为 `b`；没有写出的按 0 | RFC 9204 §5 |
| 读到对端 SETTINGS 之前 `EarlyStatic` | 两项上限都按 0 编码，即只用静态表和字面量 | RFC 9114 §7.2.4.2、RFC 9204 §3.2.3 |

最后一项同样是原条件没有写出的义务：原条件允许一端在读到 SETTINGS 之前就使用动态表。

## 三、结论

| 定理 | 结论 |
| --- | --- |
| `HFXBudget.budgeted_conforms` | 新条件推出 `H3Conforms` |
| `HFXBudget.budgeted_both` | 两端都满足新条件时，两个方向都解释一致 |
| `HFXBudget.limits_agree` | 每一端编码所用的容量与阻塞流上限，正是对端宣告并据以解码的数 |
| `HFXBudget.omitted_is_zero` | SETTINGS 没有写标识 7，宣告的就是 0 |
| `HFXBudget.writer_bounded`、`reader_bounded` | 执行的每一时刻，可能阻塞的流数、实际阻塞的流数都不超过各自的上限 |
| `HFXBudget.early_empty` | 两项上限都为 0 时，编码器始终停在初始状态 |
| `HFXBudget.no_budget_no_block` | 上限为 0 且还没有读到反馈时，写出的字段段不引用动态表条目 |
| `HFXBudget.no_allowance_no_wait` | 上限为 0 且还没有读到编码器指令时，接受的字段段不引用动态表条目 |

`theories/HFXBudgetEx.v` 给出两条只在服务器 SETTINGS 上不同的执行：

| 执行 | 服务器宣告 | `H3Conforms` | `H3Budgeted` |
| --- | --- | --- | --- |
| `good_t` | 容量 64，阻塞流 1 | 两端成立 | 两端成立（`good_client_budgeted`、`good_server_budgeted`） |
| `gap_t` | 只有容量 64 | 两端成立 | 取任何数都不成立（`gap_client_not_budgeted`、`gap_server_not_budgeted`） |

`HFXBudgetEx.old_condition_is_weaker` 把第二条写成一个结论：原条件严格弱于新条件。

**`EarlyStatic` 不能由其余义务推出**（评审 HF-F337）。`late_t` 与 `good_t` 的事件逐项相同，SETTINGS、八位组与两项上限也相同，只是次序不同（`late_same`）：客户端先使用动态表，后读到允许它这样做的 SETTINGS。

| 执行 | 服务器 | 客户端除 `EarlyStatic` 外的义务 | 客户端的 `EarlyStatic` |
| --- | --- | --- | --- |
| `good_t` | 满足 `H3Budgeted` | 全部成立 | 成立（`good_client_early`） |
| `late_t` | 满足 `H3Budgeted`（`late_server_budgeted`） | 以同样的数全部成立（`late_client_rest`） | 不成立（`late_client_not_early`） |

`HFXBudgetEx.early_static_needed` 把这一对写成一个结论。

## 四、受影响的定理

`H3Conforms` 及以它为前提的定理没有改动，仍然成立。受影响的是读法：在本文之前，“两端 `H3Conforms`”不能读成“两端完整遵守 RFC 对 QPACK 的要求”。

| 名称 | 是否仍成立 | 影响 |
| --- | --- | --- |
| `HFXConform.H3Conforms` | 定义不变 | 弱于 RFC，见第一节 |
| `HFXConform.h3_both`、`h3_origin` | 成立，条件更弱所以结论更强 | 不需要重证；要表达合规时，前提改用 `H3Budgeted`，经 `budgeted_conforms` 得到同样结论 |
| `HFXConform.control_same`、`HFXH3Cap.consistent_both`、`capacity_agrees` | 成立 | 只涉及容量，不受影响 |
| 用 `H3Conforms` 说明“合规的两端也会出现某种执行”的存在性结论 | 需要逐条检查 | 见证须改为满足 `H3Budgeted`。main 上的 HF 文件没有这样的结论；HS 的 `HSH3Fit`（PR 959）属于这一类 |

在本次改动所基于的版本中，只有 `theories/HFXConform.v` 与本次新增的两个文件使用 `H3Conforms`。

HS 改用新条件时，见证的 SETTINGS 要写出标识 7，并证明 `AnnouncesBoth`、`AdoptsBoth` 与 `EarlyStatic`；`HFXBudget.early_until` 把最后一项归结为 SETTINGS 被读到的那一刻。

## 五、边界

- 新条件覆盖 QPACK 的两项 SETTINGS，不是 HTTP/3 的全部要求。消息格式、流的生命周期、其他 SETTINGS 由各自的定义负责。
- 不覆盖 0-RTT：那时客户端按上次连接记住的值编码。
- 与 `H3Conforms` 相同，条件只在双方都已读到对端 SETTINGS 的执行上成立。更早的阶段用 `HFXH3Static.static_phase`。
- 没有证明“编码器不超过上限时，对端一定不会因阻塞流过多而报错”；`limits_agree` 只说明两端用的是同一个数。
