# HF-X-VIII：收尾与接口冻结（HFX71–HFX80）

> 状态：开发完成（2026-12-28），待评审。这是 HF-X 冻结前的最后一轮。HFX71（HF-X-VII 的整改 HFX-F01 至 F03）已在 PR #887 中完成并合入，本轮其余各项见下文。

结论分五句：

1. **静态表阶段不需要任何附加条件。** 写方容量为 0 时，它不发编码器指令，每个字段段的 Required Insert Count 都是 0，任何容量的读方都还原成 0。所以只要两端各自合规，读方就解出写方的原意，不需要 `Final`、容量一致或另一方向的条件（`HFXH3Static.static_consistent`）。
2. **SETTINGS 到达之前的约束只关乎指令（HFX-O3）。** 写方在发出第一条编码器指令之前，不论它将采用什么容量，都同时是容量为 0 的写方（`before_instructions`）。所以到第一条指令为止的执行都在静态阶段，解释一致（`static_phase`）。反过来，容量为 0 的写方也是任意容量的写方（`static_lifts`）：先用静态表、读到 SETTINGS 后改用宣告容量的写方，就是一个以宣告容量扮演 `Out` 的写方，跨切换的一致性由 `HFXH3Cap.consistent_settled` 覆盖。这也闭合了 0-RTT 中记住容量为零的情形（HFX-O5）。
3. **两种协议的独立端点合规谓词有了同一形式。** `HFXConform.H2Conforms` 与 `H3Conforms` 都只说一端自己做了什么；两端各自合规、传输契约成立时，两个方向都解释一致（`h2_both`、`h3_both`）。HTTP/3 多出的义务是 QPACK 机制本身带来的：放弃之后不再读、采用对端宣告的容量、只有一条控制流。
4. **解释一致、完整交付、响应归属是三件事。** 解释一致说读到的就是写出的（`h3_origin` 进一步说它写在交付之前）；它不推出完整交付，读方什么都没读的执行也一致（`agree_without_delivery`）；它也不推出代理链上的响应归属，两条在所有连接上逐字节相同的执行可以有不同的归属（HF-X-II、HF-X-IV 的见证）。
5. **HF-X 可以冻结。** 第六节列出给 HS、SD-II、SD-TR 的稳定引用接口，第七节列出开放命题与可信边界。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXConform HFXEnds HFXEndsEx HFXEvents HFXFate HFXH2Accept HFXH2Ends HFXH2Ex HFXH2Free HFXH2FreeEx HFXH2Front HFXH2Into HFXH2Msg HFXH2PairEx HFXH2Refuse HFXH2Same HFXH2Tables HFXH2Unit HFXH2Wire HFXH3Cap HFXH3Ex HFXH3Free HFXH3Joint HFXH3JointEx HFXH3Life HFXH3Need HFXH3Plays HFXH3Static HFXH3Table HFXH3Units HFXHeadAt HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 7114 -->共 7114 条。本轮新增结论 18 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXH3Static.v` | HFX73–HFX75 | 容量为 0 的写方不发指令（`static_quiet`）；Required Insert Count 0 与表无关（`same_parse_zero`）；静态阶段的一致（`static_consistent`）；第一条指令之前等同容量 0（`before_instructions`、`static_phase`）；容量 0 可提升为任意容量（`static_lifts`） |
| `theories/HFXConform.v` | HFX72、HFX76、HFX77 | 统一的合规谓词 `H2Conforms`、`H3Conforms` 与 `h2_both`、`h3_both`；消息来源 `h3_origin`；解释一致不等于交付 `agree_without_delivery` |

两个文件都只依赖 RFC 层与 HF-X 的执行层，没有引用安全判定或 REF。HF 的定义与此前各轮的执行定义都没有改动。

## 一、HFX71：HF-X-VII 的整改

见 [`hf-x-vii-v1.md`](hf-x-vii-v1.md) 第十节：Increment 的规范依据按及时、充分、如实三层改写；执行见证补上了服务器的 SETTINGS，满足 `consistent_settled` 除 `Final` 外的全部前提；0-RTT 分成三种情形。

## 二、统一的独立端点合规谓词（HFX72）

| | HTTP/2（`H2Conforms who t`） | HTTP/3（`H3Conforms w t c d`） |
| --- | --- | --- |
| 写 | `HFXH2Free.SenderConforms`：写出的是帧，每帧的含义按 HF 的规则，从空的头表开始 | `HFXH3Plays.Out`：QPACK 编码器，容量 `c` |
| 读 | `HFXH2Free.ReceiverConforms`：读到的切成帧，每个头块都解码 | `HFXH3Plays.In_`：QPACK 解码器，容量 `d` |
| 容量 | 不需要：理解错与容量无关（HF-X-V） | 在 SETTINGS 中宣告 `d`（`Announces`），从读到的 SETTINGS 采用 `c`（`Adopts`），RFC 9204 §3.2.3 |
| 放弃一条流 | 仍须解码它的头块（`HFXH2FreeEx.skipped` 说明不解码会读错） | 之后不再读它的字段块（`Final`，RFC 9204 §2.2.2.2 的操作含义） |
| 控制流 | 无 | 只有一条（`OneControl`，RFC 9114 §6.2.1） |
| 结论 | `h2_both`：两个方向的 `HFXH2Free.Consistent` | `h3_both`：两个方向的 `Consistent3` |

两个谓词都不提另一端。`h3_both` 用 `OneControl` 把一端采用 SETTINGS 的那条流认定为对端唯一的控制流（`control_same`），再用 `HFXH3Cap.consistent_both`。

HTTP/2 与 HTTP/3 对放弃读取的要求方向相反：HTTP/2 的压缩状态由所有头块共享，所以即使不再保留一条消息，也要处理它的头块；HTTP/3 的取消释放了引用保护，所以取消之后不能再依赖这些引用解释旧字段段。两者都是从各自的压缩状态机制推出的。

## 三、SETTINGS 之前、静态阶段与切换（HFX73–HFX75）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `static_quiet` | 容量为 0 的写方不发编码器指令 | `Out` 的 `update` 要求最大容量非零 |
| `same_parse_zero` | Required Insert Count 为 0 的字段块，用任意两张表解析结果相同 | 无 |
| `static_consistent` | 容量为 0 的写方与任意容量的合规读方解释一致 | `XRun`、`Out`（容量 0）、`In_`（容量任意） |
| `before_instructions` | 尚未发指令的写方，在同一串事件上也扮演容量为 0 的 `Out` | 无 |
| `static_phase` | 到写方第一条指令为止的执行解释一致 | `XRun`、`Out`、`In_`，容量各自任意 |
| `static_lifts` | 容量为 0 的写方也扮演任意容量的 `Out` | 无 |

HFX-O3（1-RTT 中读到 SETTINGS 之前不使用动态表）因此只是关于指令的义务：在第一条指令之前，写方用什么容量都一样。`Out` 没有检查这条义务，但检查与否不改变任何一致性结论。

切换的边界：

| 阶段 | 覆盖的定理 | 需要的条件 |
| --- | --- | --- |
| 写方第一条指令之前 | `static_phase` | 两端各自合规 |
| 之后，写方用读到的 SETTINGS 中宣告的容量 | `consistent_settled`（`static_lifts` 说明切换前的部分也是同一个写方） | 另加 `Final`、`Announces`、`Adopts` |
| 0-RTT，记住的容量非零 | `remembered_agrees` 加 `consistent_independent` | 服务器履行 §3.2.3 的义务（显式前提） |
| 0-RTT，记住的容量为零 | 与 1-RTT 相同：切换前是静态阶段，切换后用宣告的容量 | 同 1-RTT |

HFX-O5 由此闭合。不在覆盖范围内的只有一种：客户端用了非零的记住容量，服务器却宣告了别的值。§3.2.3 禁止这种行为，它是服务器的违规，不是解释一致的反例。

## 四、消息来源（HFX76）

| 协议 | 定理 | 结论 |
| --- | --- | --- |
| HTTP/2 | `HFXH2Msg.kept_said`、`HFXH2Msg.delivered_said` | 一端在一条流上保留的内容是对端在这条流上所说内容的开头；完整读到的消息就是对端在这条流、这个方向上生成的同一编号的消息 |
| HTTP/2 | `HFXH2Free.consistent`、`HFXH2Into.into_wire` | 两端独立合规时，以上结论适用，不必预设两端理解相同 |
| HTTP/3 | `HFXConform.h3_origin` | 读方在一条请求流上交付的字段，是对端在交付之前、在这条流同一位置的 HEADERS 帧里想表达的字段 |

`h3_origin` 比 `Consistent3` 多说了一件事：来源写在交付之前，而不只是写在整条执行的某处。证明在交付时刻的前缀上用 `consistent_independent`，容量相等由 `capacity_agrees` 在整条执行上得出。

## 五、解释一致、完整交付与响应归属（HFX77）

| 性质 | 说的是什么 | 与解释一致的关系 | 见证或定理 |
| --- | --- | --- | --- |
| 解释一致 | 已读、已解出的就是对端写出、想表达的 | 本身 | `h2_both`、`h3_both` |
| 完整交付 | 写出的最终都被读到并交付 | 解释一致推不出它；它取决于传输与读方后来是否读 | `agree_without_delivery`；流的结束与重置见 HF-X-III、HF-X-IV（`HFXEnds.Never`、`HFXH2Ex.answered_early`） |
| 响应归属 | 代理链上，客户端收到的响应是为它的请求生成的 | 每一跳解释一致也推不出它：归属取决于代理选了哪条，连接事件里没有这个信息 | `HFXPairEx.wire_blind`、`no_wire_test`；`HFXH2PairEx.stream_wrong` |

所以三者之间只有一个方向的关系：完整交付加上解释一致，才得到「写出的消息被对端完整、原样地理解」；响应归属还要另加代理的选择记录。代理链是否仍可能违反请求边界、转换语义或响应归属，是 HS、SD-II、SD-TR 的问题。

## 六、稳定引用接口（HFX78）

下表的名称在 HF-X 冻结后保持不变。改动它们的陈述需要单独评审。

| 下游 | 用途 | 接口 |
| --- | --- | --- |
| HS | HTTP/1.1 执行与请求、响应、归属的事实 | `HFXRun.XRun`、`HFXEvents.xrun_authentic`、`HXTail.TailRun`、`HXTail.tail_facts`、`HFXHeadAt.headed_span` |
| HS、SD-TR | 代理双连接历史与来源 | `HFXProxy.pev`、`HXRef.joint_history`、`HFXPairEx.wire_blind`、`HFXPairEx.no_wire_test` |
| SD-II | 中止、不可能与放弃 | `HFXEnds.Over`、`HFXEnds.Never`、`HFXEndsEx.same_client`、`HXRtAbort.cut_history` |
| HS、SD-TR | HTTP/2 消息的来源 | `HFXH2Msg.kept_said`、`HFXH2Msg.delivered_said`、`HFXH2PairEx.stream_wrong` |
| 全部 | 独立端点的解释一致 | `HFXConform.H2Conforms`、`h2_both`、`HFXConform.H3Conforms`、`h3_both`、`h3_origin` |
| 全部 | HTTP/3 的细分结论 | `HFXH3Plays.units_agree`、`HFXH3Joint.count_window`、`HFXH3Cap.capacity_agrees`、`HFXH3Static.static_phase` |
| 评审参考 | 合规谓词缺一个方向的义务 | `HFXH2FreeEx.skipped`、`HFXH3JointEx.final_needed`（与 REF-T3 同类） |

接口层不依赖安全判定；判定是否 `Safe`、`Gap` 或 `Viol` 仍由 SD-II 负责。

## 七、开放命题与可信边界（HFX79）

| 编号 | 命题 | 状态 |
| --- | --- | --- |
| HFX-O1 | 同一方向的容量一致 | CLOSED（HF-X-VII） |
| HFX-O2 | 由两端合规推出 `CountWindow` | CLOSED（HF-X-VII，另需 `Final`） |
| HFX-O3 | SETTINGS 到达之前不使用动态表 | CLOSED：只关乎指令，不影响一致（`before_instructions`） |
| HFX-O4 | REF 的完整执行逐事件投影到 `XRun` | 暂缓，等下游需要时启动 |
| HFX-O5 | 0-RTT 中记住容量为零时的静态编码与切换 | CLOSED（`static_phase`、`static_lifts`） |
| HFX-O6 | 任意真实实现满足上述合规谓词 | OPEN，不在 HF-X 内 |
| HFX-O7 | 跨代理的响应归属正确 | OPEN，交给 HS、SD-II、SD-TR |

可信边界：

| 边界 | 内容 |
| --- | --- |
| 传输契约 | QUIC 与 TCP 只以「按流有序、无丢失、只在写出之后到达」出现；流控制、丢包恢复、连接迁移不在内 |
| 规范的取法 | `Final` 与 Increment 如实来自操作与指令的语义，没有独立的 BCP 14 关键词（HF-X-VII 第八节） |
| 范围 | HTTP/3 的服务器推送、优先级与扩展帧不在内；拒绝之后的连接终止没有展开 |
| 证明工具 | Rocq 内核与 Stdlib；所有 HF 结论不含公理（`scripts/check-hf.sh`） |

## 八、HF-X 总验收（HFX80）

| 轮次 | 主题 | 结论的位置 |
| --- | --- | --- |
| HF-X-I | HTTP/1.1 双端执行与通信历史 | [`hf-x-i-v1.md`](hf-x-i-v1.md) |
| HF-X-II | 代理双连接执行历史 | [`hf-x-ii-v1.md`](hf-x-ii-v1.md) |
| HF-X-III | 中止、重置与未完成通信 | [`hf-x-iii-v1.md`](hf-x-iii-v1.md) |
| HF-X-IV | HTTP/2 通信执行与流生命周期 | [`hf-x-iv-v1.md`](hf-x-iv-v1.md) |
| HF-X-V | HTTP/2 独立解释与压缩状态一致性 | [`hf-x-v-v1.md`](hf-x-v-v1.md) |
| HF-X-VI | HTTP/3 独立通信执行与 QPACK 一致性 | [`hf-x-vi-v1.md`](hf-x-vi-v1.md) |
| HF-X-VII | 由 RFC 9204 端点义务推出 QPACK 解释一致 | [`hf-x-vii-v1.md`](hf-x-vii-v1.md) |
| HF-X-VIII | 收尾与接口冻结 | 本文 |

可以正式陈述的结论：在当前形式化覆盖的范围内，HTTP/2 与 HTTP/3 两端各自履行协议义务、传输契约成立时，对双方已读的共同字节前缀，帧边界与字段含义一致，无须另外公设两端理解相同。HTTP/3 用到的义务都可追溯到 RFC 9204 与 RFC 9114，其中两条来自操作语义而非关键词。

冻结之后，HF-X 只做维护与证明支持：下游提出具体需求时再恢复扩展。
