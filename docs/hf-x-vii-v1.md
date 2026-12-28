# HF-X-VII：从 RFC 9204 的独立端点合规义务推出 QPACK 解释一致性（HFX61–HFX70）

> 状态：开发完成（2026-12-28），评审接受 B 类结论；HFX-F01 至 F03 的整改见第十节。HF-X-VI 的开放命题 HFX-O1（容量一致）与 HFX-O2（由合规推出 `CountWindow`）在本轮闭合，各自依赖一条可追溯到 RFC 的义务，见第二节与第八节。

结论分五句：

1. **`CountWindow` 不再是前提。** 写方 `Out`、读方 `In_` 在同一方向用相同的最大容量，另一方向也由这两端扮演，再加上读方的一条义务 `Final`：放弃一条流之后，不再读这条流上的字段块。在这些条件下，`CountWindow` 由对整条执行的联合归纳推出（`HFXH3Joint.count_window`），解释一致随之成立（`HFXH3Joint.consistent_independent`）。
2. **`Final` 是形式化遗漏，不是协议缺口（B 类）。** 现有 `In_` 允许放弃之后继续读。`HFXH3JointEx.final_needed` 给出一条完整执行，它满足 `HFXH3Cap.consistent_settled` 除 `Final` 外的全部前提：两端都按 `Out` 与 `In_` 合规，两个方向都合规，传输契约成立，写方的容量就是读方在 SETTINGS 中宣告、写方读到并安装的 64；读方放弃流 0 并发出 Stream Cancellation，写方据此驱逐了被引用的条目；读方随后又读了流 0 的旧 HEADERS，把编码的 Required Insert Count 1 还原成 5，交付了另一个字段，没有任何错误。RFC 9204 §2.2.2.2 规定，放弃读取一条流时发出 Stream Cancellation，它告诉编码器这条流上的引用「不再未完成」；之后再读这条流，就不是「放弃读取」。RFC 没有用一条独立的 MUST NOT 写出 `Final`，它是从这个操作的含义中提取出的义务。
3. **同一方向的容量一致由 SETTINGS 推出（HFX-O1）。** 读方在控制流上发出的 SETTINGS 给出 `SETTINGS_QPACK_MAX_TABLE_CAPACITY`，写方读到并安装同一个 SETTINGS 帧。两端合规时两者相等（`HFXH3Cap.capacity_agrees`）。双向的一致定理是 `HFXH3Cap.consistent_both`。0-RTT 中客户端用记住的值：记住的值非零时，两端一致只来自 RFC 9204 §3.2.3 对服务器的义务（`remembered_agrees`），本轮把它保留为显式前提；记住的值为零的情形见第二节，登记为开放范围。
4. **解释一致依赖反馈如实，不依赖反馈及时或充分。** 要区分三种强度：及时（最终会发 Increment）、充分（每次推进到实际处理的插入总数，`reported + n = actual`）、如实（不高估，`reported + n <= actual`）。§2.2.2.3 让解码器自行决定何时发送，可以延迟、合并，或由 Section Acknowledgment 代替；§4.4.3 的小写 should 说的是取值，即把 Known Received Count 推进到迄今已处理的总数，也就是充分。推导（`case_notify`）只用到如实。它的依据是 §2.1.4 对 Known Received Count 的定义和这条指令的语义，没有 BCP 14 关键词，第一节单独列出。
5. **裁决：B（形式化遗漏，模型已补）。** 补上 `Final` 与 SETTINGS 对容量的约束之后，两端合规的执行不会读错。本轮没有找到 E 类证伪。第八节列出仍然保留的两条义务及其依据。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXEnds HFXEndsEx HFXEvents HFXFate HFXH2Accept HFXH2Ends HFXH2Ex HFXH2Free HFXH2FreeEx HFXH2Front HFXH2Into HFXH2Msg HFXH2PairEx HFXH2Refuse HFXH2Same HFXH2Tables HFXH2Unit HFXH2Wire HFXH3Cap HFXH3Ex HFXH3Free HFXH3Joint HFXH3JointEx HFXH3Life HFXH3Need HFXH3Plays HFXH3Table HFXH3Units HFXHeadAt HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 7096 -->共 7096 条。本轮新增结论 115 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXH3Joint.v` | HFX63–HFX68 | 一个 QPACK 方向的联合不变式 `JInv`，它在执行的每一步保持（`jinv_step`、`jinv_run`）；`window_now`、`count_window`、`consistent_independent` |
| `theories/HFXH3JointEx.v` | HFX67 | 放弃之后再读的完整执行：两端合规，`CountWindow` 不成立，交付的字段不是写方想表达的字段 |
| `theories/HFXH3Cap.v` | HFX62、HFX69 | `Announces`、`Adopts`；容量一致 `capacity_agrees`；单向 `consistent_settled` 与双向 `consistent_both`；0-RTT 的 `remembered_agrees` |

三个文件都只依赖 RFC 层，没有引用安全判定或 REF（`scripts/hf-imports.py`）。HF 的协议定义与 `Out`、`In_`、`XRun` 都没有改动，执行准入条件没有收紧。

## 一、`Out` 与 `In_` 对照 RFC 9204 的义务（HFX61）

| RFC 9204 | 义务 | 模型中的位置 | 等级 |
| --- | --- | --- | --- |
| §2.1.1 | 编码器不得驱逐未确认的条目，也不得驱逐仍被未确认字段段引用的条目 | `HFQpackState.update` 的 `legal_evictions`（`evictable`） | A，已有 |
| §2.1.2 | 被阻塞的流数不超过对端允许的上限 | `emit` 的 `within_limit`、`enqueue` 的 `allowance` | A，已有 |
| §2.1.4 | Known Received Count 是解码器已确认的插入总数 | `respond` 中 `known` 的更新；`decoder_step` 的 `notify` 要求 `reported + n <= actual` | A，见第四节 |
| §2.2.2.1、§4.4.1 | 解码一个 Required Insert Count 非零的字段段后必须发 Section Acknowledgment；它确认该流上最早的未确认字段段 | `acknowledge`、`respond` 的 `take_first` | A，已有 |
| §2.2.2.2、§4.4.2 | 收到复位或放弃读取一条流时，发 Stream Cancellation（动态表容量为零时可以不发） | `emit_cancel`、`HFXH3Life.cancel_owed` | A，已有 |
| §2.2.2.2 | 放弃读取之后不再读这条流的字段块 | `In_` 中没有 | **B，遗漏**；本轮写成 `HFXH3Joint.Final` |
| §3.2.3 | 编码器使用解码器 SETTINGS 中的最大容量；MaxEntries 由它算出 | `Out` 与 `In_` 的参数 `m` 由定理直接给出 | **B，遗漏**；本轮写成 `HFXH3Cap.Announces`、`Adopts` |
| §3.2.3 | 1-RTT 中，收到 SETTINGS 之前，编码器的最大容量视为 0 | `Out` 允许读到 SETTINGS 之前就插入 | 遗漏，但不影响解释一致：只要写方最终采用的容量等于读方宣告的容量，第三节的结论就成立。登记为 HFX-O3 |
| §3.2.3 | 0-RTT 中客户端用记住的值；记住的值非零时，服务器必须发出相同的非零值 | 不在 `XRun` 内 | C，范围调整；保留为显式前提 `Remembered` |
| §4.3.1 | Set Dynamic Table Capacity 不超过最大容量 | `apply_instruction` | A，已有 |
| §4.4.3 | Increment 为零或超过已发出的插入数，编码器必须当作连接错误 | `respond` 返回 `None` | A，已有 |
| §2.2.2.3 | 解码器自行决定何时发 Increment（及时） | `In_notify` 可做可不做 | 不需要 |
| §4.4.3 | 小写 should：Increment 把 Known Received Count 推进到迄今已处理的总数（充分） | `notify` 允许推进得更少 | 不需要 |
| §2.1.4、§4.4.3 | Increment 不高估已处理的插入数（如实） | `notify` 的 `reported + n <= actual` | 需要；依据是指令语义，见第四节 |
| §4.5.1 | 按模 `2 * MaxEntries` 还原 Required Insert Count，越界是解压错误 | `reconstruct` | A，已有 |

两条 B 类遗漏都是「缺了一个方向的义务」，与 REF-T3 同一类（REF-T3 缺的是「回答了 CONNECT，则它格式正确」）。`Final` 缺的是「发出了 Stream Cancellation，则不再读这条流」；容量缺的是「用来编码的容量，就是对端宣告的容量」。

## 二、同一方向的容量与 0-RTT（HFX62）

| 定义或定理 | 内容 |
| --- | --- |
| `Announces r sid t m` | `r` 在流 `sid` 上先写流类型 0（控制流），再写一个 SETTINGS 帧；这个帧按 `HFH3ControlSettings.send_settings` 发出，标识 1 的值是 `m`，没有标识 1 时 `m` 为 0 |
| `Adopts w sid t m` | `w` 读到流 `sid` 上的流类型 0 与 SETTINGS 帧，按 `process_settings` 安装，标识 1 的值是 `m` |
| `capacity_agrees` | 另一方向由这两端扮演时，宣告的值与采用的值相等 |
| `remembered_agrees` | 0-RTT 中，若服务器履行 §3.2.3 的义务，客户端记住的非零值等于服务器宣告的值 |

证明只用了两件事。第一，读到的单元是写出单元的前缀（`HFXH3Plays.units_agree`，用于另一方向），所以读到的 SETTINGS 就是写出的 SETTINGS。第二，`send_settings` 不允许重复的标识，所以 `process_settings` 只有一个值可装。模数 `2 * (m / 32)` 随容量确定，所以同一方向的模数也相同。两个方向的容量各自独立，不必相同。

0-RTT 的范围分三种情形：

| 情形 | RFC 9204 §3.2.3 | 本轮 |
| --- | --- | --- |
| 记住的容量非零 | 服务器必须发出相同的非零值 | `remembered_agrees`：服务器履行这条义务时，记住的值等于宣告的值；不证明服务器会履行 |
| 记住的容量为零，客户端尚未读到新的 SETTINGS | 客户端不能使用动态表，只用静态表编码 | 没有定理；登记为 HFX-O5 |
| 记住的容量为零，服务器在本次 SETTINGS 中宣布非零容量，客户端读到后切换 | 允许 | 没有跨阶段的一致定理；登记为 HFX-O5 |

本轮的一致定理覆盖写方使用自己读到的 SETTINGS 的情形，以及第一种情形。

## 三、联合不变式（HFX63–HFX66）

`HFXH3Joint.JInv` 把一个方向的写方状态 `o`、读方状态 `i` 和执行 `t` 联系起来。它的各项是：

| 字段 | 内容 | RFC 依据 |
| --- | --- | --- |
| `j_enc`、`j_kept` | 编码器状态合法；表中最早的条目不早于已确认计数，也就是只驱逐已确认的条目（HFX63：条目数、插入计数、驱逐次序） | §2.1.1 |
| `j_pend` | 读方解码器的待交付队列，就是它记下的已读字段段 | §2.1.2 |
| `j_sound` | 读方解码器合法，其中报告的计数不超过它实际处理的插入数（HFX65 的上界） | §2.1.4、§4.4.3 |
| `j_odl`、`j_idl`、`j_idl2` | 写方读的解码器流，就是读方写的那一条 | RFC 9204 §4.2；传输契约 |
| `j_cancel`、`j_aband` | 读方发出或欠下的每条 Stream Cancellation 都针对它已放弃的流；放弃的流没有待交付的字段段 | §2.2.2.2 |
| `j_secs` | 写方写出的字段段都标着自己的流，Required Insert Count 就是它引用所需的计数 | §4.5.1 |
| `j_join` | 写方读完读方已写和欠写的全部反馈之后，已确认计数等于读方的报告计数；每条未放弃的流上，未完成的字段段就是读方尚未完成的字段段（HFX64、HFX66） | §2.1.4、§2.2.2.1 |

HFX64 是 `j_join` 与 `j_kept` 合起来的结论：未确认的插入数不超过 MaxEntries，因为编码器只驱逐已确认的条目，表中最多 MaxEntries 个条目（`entries_few`）。HFX66 是 `j_join` 的第二部分：尚未被读方完成的字段段，在写方仍是未完成的，它引用的条目不会被驱逐（`evictions_kept`）。

## 四、确认次序、取消、复位与迟到的读（HFX65、HFX67）

- **反馈的三种强度（HFX65）。** `decoder_step` 的 `notify` 要求 `0 < n` 且 `reported + n <= actual`。

| 性质 | 写法 | RFC | 一致性证明是否需要 |
| --- | --- | --- | --- |
| 及时 | 最终会发出 Increment | §2.2.2.3：何时发送由解码器决定，可以延迟、合并，或由 Section Acknowledgment 代替 | 不需要：`In_notify` 是可选的一步 |
| 充分 | `reported + n = actual` | §4.4.3 的小写 should：推进到迄今已处理的总数 | 不需要：`notify` 允许推进得更少 |
| 如实 | `reported + n <= actual` | §2.1.4：Known Received Count 是解码器已确认的插入数；§4.4.3 对这条指令含义的描述 | 需要：`case_notify` 用它保持 `j_sound` |

  如实是推导中唯一来自解码器报告值的约束：它保证编码器的已确认计数不超过读方实际处理的插入数，从而写方插入的总数不超过读方的计数加 MaxEntries。RFC 没有对它写 MUST NOT，它的依据是指令语义：超出已处理数的 Increment 不是这条指令所定义的含义。编码器一侧能检查的只有不超过它自己发出的插入数（§4.4.3 的 MUST），这比如实更弱。所以准确的说法是：解释一致不依赖反馈及时，也不要求每次反馈都推进到实际插入总数，但依赖反馈不高估实际处理的进度。
- **确认次序。** Section Acknowledgment 确认该流上最早的未确认字段段（§2.2.2.1），模型中两端都用 `take_first`，`j_join` 在交付与读到确认两步都保持（`case_deliver`、`case_rfeed`）。
- **取消与复位。** 放弃一条流时读方欠 Stream Cancellation（`cancel_owed`）；写方读到它之后，该流不再有未完成的字段段（`case_rfeed`），条目可以被驱逐。复位、FIN、STOP_SENDING 不改变 QPACK 状态（HF-X-VI 的 `lanes_quiet`）。
- **迟到的读（HFX67）。** 放弃之后再读，正是 `Final` 排除的情形。`HFXH3JointEx` 的执行共 53 个事件：

| 步骤 | 客户端（写方，容量 64，表中最多一个条目） | 服务器（读方，容量 64） |
| --- | --- | --- |
| 0 | 读服务器控制流 7 上的流类型与 SETTINGS，安装最大容量 64 | 在控制流 7 上写流类型 0 与 SETTINGS（`SETTINGS_QPACK_MAX_TABLE_CAPACITY` 为 64） |
| 1 | 编码器流类型、SetCapacity 64、插入 `v x31`；流 0 上写 HEADERS，Required Insert Count 1（线上编码为 2），引用 `v x31` | |
| 2 | | 读三条指令；写解码器流类型；Notify 1；放弃流 0；写 Increment 1 与 Stream Cancellation 0 |
| 3 | 读到这两条反馈：已确认 1，流 0 不再未完成 | |
| 4 | 依次插入 `v x32` 到 `v x35`，每次驱逐上一个条目；每次都等到读方的 Increment | 每次读指令并 Notify 1 |
| 5 | | 读流 0 的旧 HEADERS：插入数为 5，编码值 2 还原为 5；解出 `v x35` |

| 定理 | 结论 |
| --- | --- |
| `jx_run`、`jx_writer`、`jx_reader`、`jx_back` | 这是 `XRun`；客户端按 `Out`、服务器按 `In_` 扮演这一方向，另一方向也由两端合规地扮演 |
| `jx_announces`、`jx_adopts` | 两端的容量 64 就是服务器在 SETTINGS 中宣告、客户端读到并安装的值 |
| `jx_not_final` | 服务器在放弃流 0 之后读了流 0 的 HEADERS |
| `jx_no_window` | `CountWindow` 不成立 |
| `jx_diverge` | `Consistent3` 不成立：交付的是 `v x35`，写方想表达的是 `v x31` |
| `final_needed` | 以上合在一起 |

这条执行满足 `consistent_settled` 除 `Final` 外的全部前提，说明 `Final` 不能去掉。它的范围也要说清：执行中只有服务器发出 SETTINGS，客户端自己的 SETTINGS、0-RTT 与第一节中其余不进入定理前提的义务都不在内，所以它不是「除 `Final` 外满足 RFC 9204 全部义务」的见证。它还说明 `Final` 不是 `CountWindow` 的改写：`Final` 只说读方放弃之后做什么，不涉及任何计数。

## 五、联合归纳推出 `CountWindow`（HFX68）

`OStep` 与 `IStep` 把 `Out`、`In_` 的每条规则写成单步。`jinv_step` 对执行的最后一个事件分情况：写方的插入、HEADERS、读到反馈；读方的读指令、读 HEADERS、交付、放弃、Notify、写反馈；以及与这一方向无关的事件。每种情况各有一条引理（`case_ins`、`case_head`、`case_rfeed`、`case_rhead`、`case_deliver`、`case_abandon`、`case_notify`、`case_sfeed` 等），再由 `jinv_run` 归纳到整条执行。

`window_now` 是不变式在读 HEADERS 那一刻的推论。读方插入数的下界：未完成的字段段引用的条目都还在写方表中，而写方的插入数不超过已确认计数加 MaxEntries，已确认计数又不超过读方的插入数。上界：写方表中最早的条目不晚于字段段引用的最小条目，表中最多 MaxEntries 个条目。两者合起来就是 `Window`。

读和合法交付分开处理：读 HEADERS 时检查窗口（`read_window`、`case_rhead`）；交付时只检查待交付的字段段仍在写方的未完成集合中（`case_deliver`）。`count_window` 的结论是 HF-X-VI 中 `CountWindow` 的原样陈述，没有改写。

`count_window` 的前提是 `XRun`、`Out`、`In_`（同一个 `m`）、另一方向的 `Back`（由 `SenderConforms (opposite w)` 与 `ReceiverConforms w` 得到，`back_of`），以及 `Final`。

## 六、去掉外部窗口假设之后的一致性（HFX69）

| 定理 | 前提 | 结论 |
| --- | --- | --- |
| `HFXH3Joint.consistent_independent` | `XRun`；该方向写方 `Out`、读方 `In_`，容量都是 `m`；另一方向两端合规；`Final` | `Consistent3` |
| `HFXH3Cap.consistent_settled` | 同上，但两端的容量各自是 `m1`、`m2`，并由 `Announces` 与 `Adopts` 绑定到执行中的 SETTINGS | `Consistent3` |
| `HFXH3Cap.consistent_both` | 两个方向各自如上 | 两个方向都 `Consistent3` |

与 HF-X-VI 的 `consistent3` 相比，`CountWindow` 与共享的 `m` 都不再是前提。新增的前提 `Final`、`Announces`、`Adopts` 都只说一端自己做了什么，各有 RFC 条款（第一节），都不涉及两端的计数距离，也不预设两端解释一致。

## 七、与 REF 的对照

REF-X 的 `RefH3Joint.joined` 与本轮的 `JInv` 是独立建立的，对照如下。

| REF 的不变式 | 本轮的对应 | 是 RFC 义务还是 REF 的实现选择 |
| --- | --- | --- |
| `jn_kept`：`dropped <= known` | `j_kept` | RFC 义务（§2.1.1），HF 的 `update` 已有 |
| `jn_lag`：`reported <= actual` | `j_sound` | 来自 Increment 的含义（§2.1.4、§4.4.3），HF 的 `notify` 已有 |
| `jn_heard`：读完反馈后，已确认计数等于报告计数，未完成的就是对端尚未读的 | `j_join` | 联合模型的推论，不是额外义务 |
| `jn_due`、`jn_pending` | `j_secs`、`j_pend` | 联合模型的推论 |
| `joined_ceases`：放弃时把该流的待读字段段清空；REF 读方的 `l_quit` 让放弃的流不再被读（`RefH3Dynamic.came_request`） | `Final` | REF 的实现本来就满足；对一般端点，它是 §2.2.2.2 的义务，`In_` 原先缺这一条 |
| 两端同一个 `max` | `Announces`、`Adopts` | REF 在 SETTINGS 到达时建立编码器（`RefH3Dynamic`）；对一般端点，是 §3.2.3 的义务 |

所以 REF 用到的不变式没有超出 RFC 的一般义务。它比 HF 的 `In_` 多出的那一条，正是本轮补上的 `Final`。

REF 实例路线（把 `RefH3Twin.deep3` 逐事件投影到 `XRun`，再推出 `CountWindow`）本轮没有做。两条路线仍保持独立：本轮的一般路线没有引用 REF，REF 的 `ref_window` 也没有引用本轮的结论。由于一般路线已经成功，比较两条路线的差异时，可以直接对照上表。REF-X 的 `RefFinal.tables_meet`（PR #883）给出的是联合状态的存在见证，接入时还需把它对应到执行中的事件，这一点与 REF-F32 一致。

## 八、裁决（HFX70）

| 问题 | 等级 | 依据 |
| --- | --- | --- |
| `CountWindow` 能否由两端合规推出 | **B** | 补上 `Final` 后推出（`count_window`）；不补则有两端合规而读错的执行（`final_needed`），所以这是 `In_` 的遗漏，不是协议缺口 |
| 同一方向的容量一致 | **B**（1-RTT）、**C**（0-RTT） | 1-RTT 由 SETTINGS 推出（`capacity_agrees`）；0-RTT 依赖服务器的 §3.2.3 义务，保留为显式前提 |
| Increment 如实（`reported + n <= actual`） | **A** | §2.1.4 的定义与这条指令的语义；没有 BCP 14 关键词。若只承认带关键词的义务，这一条应改记为 D，定理保持条件形式 |
| 反馈及时（§2.2.2.3）与充分（§4.4.3 的小写 should） | 不需要 | 一致性证明不用它们 |
| 是否存在 E 类证伪 | 没有 | 两端都满足第一节全部义务时，`consistent_both` 排除读错 |

保留的、不可再消去的义务：

| 义务 | 依据 | 在定理中 |
| --- | --- | --- |
| 读方放弃一条流之后不再读它的字段块 | RFC 9204 §2.2.2.2 的操作含义（无独立的 MUST NOT） | `Final` |
| 编码器用对端 SETTINGS 中的最大容量 | RFC 9204 §3.2.3；RFC 9114 §7.2.4 | `Announces`、`Adopts` |
| 0-RTT 中服务器发出与记住的值相同的非零容量 | RFC 9204 §3.2.3 | `Remembered` |
| Increment 不高估已处理的插入数 | RFC 9204 §2.1.4 与指令语义（无关键词） | `In_` 中 `notify` 的条件 |

## 九、开放命题与局限

| 编号 | 命题 | 状态 |
| --- | --- | --- |
| HFX-O1 | 同一方向的容量一致 | CLOSED（1-RTT，`capacity_agrees`）；0-RTT 依赖服务器义务 |
| HFX-O2 | 由两端合规推出 `CountWindow` | CLOSED，另需 `Final`（`count_window`） |
| HFX-O3 | 1-RTT 中写方在读到 SETTINGS 之前不使用动态表（§3.2.3）；`Out` 目前不检查 | OPEN；不影响解释一致 |
| HFX-O4 | REF 实例路线：`RefH3Twin.deep3` 投影到 `XRun` 并满足 `CountWindow` | 暂缓，等下游需要时再启动 |
| HFX-O5 | 0-RTT 中记住的容量为零时：读到 SETTINGS 之前只用静态表编码，读到之后切换到宣告的容量；跨这两个阶段的一致定理 | OPEN |

局限：`Announces` 与 `Adopts` 指定同一条控制流 `sid`，没有用到「一端只有一条控制流」（RFC 9114 §6.2.1）。QUIC 仍只以传输契约出现。服务器推送、优先级与扩展帧不在内。

## 十、评审整改

| 编号 | 评审意见 | 整改 |
| --- | --- | --- |
| HFX-F01 | 「§4.4.3 的 should 只约束发送时机」不对：§2.2.2.3 管时机，§4.4.3 的小写 should 管取值；应区分及时、充分、如实 | 第一节审计表拆成三行，第四节加三种强度的表，第八节相应修改。定理与 `notify` 的约束不变，如实的依据写明是指令语义 |
| HFX-F02 | `final_needed` 的执行没有 SETTINGS，只能说明 `consistent_independent` 的其余前提不够 | 给执行补上服务器控制流 7 上的 SETTINGS 与客户端的读取（`jx_announces`、`jx_adopts`），`final_needed` 现在也给出 `Announces` 与 `Adopts`，即满足 `consistent_settled` 除 `Final` 外的全部前提；第四节写明它不是「除 `Final` 外满足 RFC 9204 全部义务」的见证 |
| HFX-F03 | 0-RTT 要分非零记忆容量、零记忆容量期间的静态编码、收到新 SETTINGS 后的切换 | 第二节加三种情形的表；后两种登记为开放范围 HFX-O5，第九节同步 |
| 其他 | `Final` 没有独立的 MUST NOT | 第一句结论与第八节写明它是从操作含义中提取出的义务 |

整改后新增结论 115 条（执行见证多了 `jx_announces`、`jx_adopts`）。
