# HF-X-V：HTTP/2 独立解释与压缩状态一致性（HFX41–HFX50）

> 状态：预评审原则通过（2026-12-28）；HFX-F11 至 HFX-F14 的回答在第七节，待代码级复审。

HF-X-IV 的执行规则要求读方对一帧的理解与说方相同。本轮去掉这条要求，让两端各自解释，再问一致性从哪里来。执行准入条件没有收紧；HF 的协议定义与 HF-X-I 至 IV 的执行都没有改动。

结论分五句：

1. **评审给出的命题成立。** 在两端独立解释的执行里，说方合规、读方合规，则读方得到的含义就是说方的含义（`HFXH2Free.consistent`）。准确的表述是：在当前形式化覆盖的 HTTP/2 分帧与 HPACK 语义中，可靠传输下，分别履行解码义务的两端，对双方成功解释的共同字节前缀具有一致的帧边界和字段含义。两个合规条件都只谈一端自己的八位字节，不提对端的理解，也不提一致。
2. **两件事要分开：理解错，与拒绝。** 前者只需要「同一初始表、按次序、每个头块都解码」就能排除，与 SETTINGS 容量是否同步、两端各自的限制都无关（`HFXH2Same.same_prefix`）。后者需要容量在确认处同步，并且读方自己的限制足够宽（`HFXH2Tables.next_frame`）。
3. **两端流状态的时差不会造成拒绝。** 只要说方的 GOAWAY 编号不上升，说方能说的下一项，读方总能接受：保留，或者在已经结束的流上读取而不保留（`HFXH2Accept.can_read`）。
4. **`WRun` 预设的条件对合规的两端是多余的。** 两端各自合规的执行，逐事件就是 HF-X-IV 的一条执行（`HFXH2Into.into_wire`）；反过来，HF-X-IV 的执行都是两端各自合规的执行（`HFXH2Into.from_wire`）。
5. **不合规时确实会静默读错。** 服务器丢弃一条已结束流的帧而没有解码头块，后面一条请求就被读成客户端从未发出的另一条，全程没有错误（`HFXH2FreeEx.skipped`）。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXEnds HFXEndsEx HFXEvents HFXFate HFXH2Accept HFXH2Ends HFXH2Ex HFXH2Free HFXH2FreeEx HFXH2Front HFXH2Into HFXH2Msg HFXH2PairEx HFXH2Refuse HFXH2Same HFXH2Tables HFXH2Unit HFXH2Wire HFXHeadAt HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 6834 -->共 6834 条。本轮新增结论 120 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXH2Free.v` | HFX41–HFX43、HFX47 | 两端独立解释的执行 `IRun`，`SenderConforms`、`ReceiverConforms`、`Consistent` |
| `theories/HFXH2Same.v` | HFX44、HFX46、HFX47 | 两个独立解码器读同样的帧：含义相同、压缩表相同 |
| `theories/HFXH2Tables.v` | HFX45、HFX46、HFX48 | SETTINGS 的容量与确认历史 `Sized`；两端解码器完全相同；下一帧能否接受 |
| `theories/HFXH2Accept.v` | HFX48 | 两端流状态有时差时，下一项总能接受 |
| `theories/HFXH2Into.v` | HFX49 | 各自合规的一端 `Behaves`；与 `WRun` 的双向关系；流错误不会出现 |
| `theories/HFXH2Refuse.v` | HFX-F11–HFX-F14 | 合规只依赖自己的事件；拒绝前后的对应；属实的拒绝原因 |
| `theories/HFXH2FreeEx.v` | HFX45、HFX48 | 漏解头块、容量提前与推迟、自身限制、GOAWAY 编号上升的执行 |
| `theories/HFXHeadAt.v` | SD-II 需求 | 放弃的请求，它的请求头占服务器输入的哪一段 |

八个文件都只依赖 RFC 层，没有引用任何安全判定。

## 一、当前执行定义预设了什么（HFX41）

逐条列出 `HFXH2Wire.WRun` 里属于「两端一致」的条件，以及它们在本轮的去向。

| 预设 | 在哪里 | 去向 |
| --- | --- | --- |
| 读方解出的单元与说方所说的相同 | `HFXH2Wire.Hears` 经 `HFXH2Unit.US_read`、`US_late`、`US_told` 要求 | 由合规推出（`HFXH2Into.next_meaning`） |
| 读方拿到的就是说方切好的那一帧 | `WS_read` 直接取对端的第 n 帧 | 由字节推出（`HFXH2Into.next_piece`、`HFXH2Same.same_piece`） |
| 两端使用同一份解码限制 `pol` 和同一个最大帧长 `limit` | `WRun` 的参数 | 去掉，两端各有一份 |
| 读方总能接受下一帧，没有拒绝事件 | `WStep` 没有这样的规则 | 增加拒绝事件 `IRefuse`；何时可能拒绝见第四节 |

SETTINGS 容量在 `WRun` 里本来就由两端各自选择，不是预设。HF-X-IV 的 `same_seen` 已经说明一致性不依赖它。

## 二、独立解释的执行（HFX42、HFX43）

`HFXH2Free.IRun` 的状态只有八位字节的计数，没有共享的帧或消息：

| 事件 | 含义 | 条件 |
| --- | --- | --- |
| `ISay w b x` | 一端写出字节 `b`，它自己的意思是 `x` | 仍可写 |
| `IRead w b x k` | 一端从已到达的字节里取走 `b`，把它理解成 `x` | `b` 是紧接着的字节，并且全部到达 |
| `IRefuse w y` | 一端停止读取，记下理由（是否属实见第七节） | 仍在接收 |

写出、到达、停止、连接结束与 HF-X-IV 相同。`x` 是什么、`b` 切在哪里，执行都不过问，所以两端可以各说各话。物理上仍然成立的只有一条：读到的字节是对端写出字节的开头（`HFXH2Free.read_octets`）。

合规只对一端定义：

- `SenderConforms w t`：`w` 所说的各段字节，按 HF 的规则从初始压缩表起依次是合法的帧，含义就是它自己所说的；
- `ReceiverConforms w t`：`w` 所读的各段字节，按 HF 的规则从初始压缩表起依次是合法的帧，含义就是它自己所理解的。

两者各自带着自己的解码限制、最大帧长和每次确认时采用的表容量，互不引用。

| 定理 | 结论 |
| --- | --- |
| `HFXH2Free.consistent` | `IRun`、说方合规、读方合规，则读方理解的各帧就是说方所说的前若干帧，字节与含义都相同 |
| `HFXH2Free.same_cuts` | 两端切出的帧相同，与各自允许的最大帧长无关 |
| `HFXH2Free.tables_follow` | 读完全部时，两端的压缩表相同 |
| `HFXH2Free.conforms_before` | 合规对更早的每个时刻也成立，所以上面的结论在执行的每一刻成立 |

## 三、压缩状态（HFX44–HFX47）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH2Same.same_block` | 同一头块、同一张表：两个解码器都接受时，字段相同，之后的表也相同 | 两边的限制和容量可以不同 |
| `HFXH2Same.same_frames`、`HFXH2Same.same_prefix` | 对一串帧同样成立；一方读得较少时，它的含义是另一方的开头 | 两边都从初始状态起 |
| `HFXH2Tables.same_sizes` | 两端解码器完全相同：表、允许的容量、尚欠的容量更新 | 两端都按 `Sized` 采用容量 |

原因是：头块里的容量更新写在字节里，两端读到同样的更新；SETTINGS 的容量只是上限，决定接受还是拒绝，不改变含义。

`HFXH2Tables.Sized w` 写出 SETTINGS 的历史：发往 `w` 的第 n 次确认，采用 `w` 的第 n 个 SETTINGS 之后的容量，其他帧不改变容量。说方从自己读到的 SETTINGS 得到这个值，读方从自己说过的 SETTINGS 得到，各自只看自己一侧的记录。`same_sizes` 证明两份记录给出同一个值。

| 执行 | 事实 |
| --- | --- |
| `HFXH2FreeEx.too_early` | 读方在确认到达之前就采用较小的容量，合法头块被拒绝 |
| `HFXH2FreeEx.too_late` | 读方在确认处没有采用较大的容量，合法头块被拒绝 |

两种错误都只造成拒绝，不会造成另一种含义。

## 四、解码、拒绝与连接错误（HFX48）

`HFXH2Free.refusal` 区分四种理由。对合规的说方，读方在下一帧上只有以下可能：

| 读方的结果 | 何时出现 | 依据 |
| --- | --- | --- |
| 正常解码并保留 | 其余情形 | `next_frame`、`no_stream_error` |
| 解码但不保留 | 这条流在读方已经结束，这一帧当时已在途中 | `HFXH2Accept.can_read` |
| 合法拒绝 `TooMuch` | 整数或字符串超过读方自己的限制 | `HFXH2Tables.only_limits`；实例 `HFXH2FreeEx.own_limits` |
| 帧或头块不成立 `NoFrame`、`NoFields` | 说方不合规，或两端容量不同步，或帧长超过读方允许 | `HFXH2Tables.next_frame` 的条件不满足 |
| 流错误 `NoStream` | 说方不合规 | `HFXH2Into.no_stream_error` |

`can_read` 是流级的结论：两端的流状态本来就有时差，例如一端已经重置而对端还在说。它证明这种时差从不构成错误，条件只有一条，即说方的 GOAWAY 编号不上升（`HFXH2Accept.Descends`，RFC 9113 §6.8）。HF-X-IV 没有要求它，`HFXH2FreeEx.last_goes_up` 说明它不能省略。

拒绝之后读方不再读取，已读的部分仍与说方一致。所以拒绝会中断通信，不会产生两种解释。

## 五、从独立执行推出 `WRun`（HFX49）

`HFXH2Into.Behaves` 描述一端：按自己的解码器说与读，按自己的流状态行事，从不知道对端的意思。它自动合规（`behaves_conforms`）。

| 定理 | 结论 |
| --- | --- |
| `HFXH2Into.into_wire`、`into_run` | 两端各自 `Behaves` 的执行，去掉拒绝事件后，逐事件就是一条 `WRun`；字节、位置、含义、是否保留都相同 |
| `HFXH2Into.from_wire` | 每条 `WRun` 都是两端各自 `Behaves` 的执行，条件是各次确认的容量在 32 位之内，SETTINGS 的字段本来如此 |
| `HFXH2Into.no_stream_error` | 在这样的执行里，读方能解出的下一帧，它的流状态总能接受 |

所以 HF-X-IV 的 `delivered_said`、`h2_origin` 等结论，对两端各自合规的执行都成立，不再依赖解释一致的假设。得到的 `WRun` 用无限制的 `pol` 和最大的容量；这只放宽了接受条件，含义不变。

## 六、裁决（HFX50）

**一致性是协议推论，不需要额外假设。** 它的前提是两端各自履行以下义务：

| 义务 | 谁 | RFC | 缺少时 |
| --- | --- | --- | --- |
| 从约定的初始表开始，按次序处理各帧 | 两端 | 7541 §2.2、9113 §4.3 | 可能静默读错 |
| 每个头块都解码，包括将被丢弃的帧 | 读方 | 9113 §4.3、§5.1 | **静默读错**（`skipped`） |
| 写出的字节解码后就是要表达的内容 | 说方 | 7541 §6 | 说方自己说错，读方无从得知 |
| 在确认处采用 SETTINGS 的容量 | 两端 | 9113 §6.5.3、7541 §4.2 | 拒绝，不会读错 |
| 帧长不超过对端允许的最大值 | 说方 | 9113 §4.2 | 拒绝，不会读错 |
| GOAWAY 的编号不上升 | 说方 | 9113 §6.8 | 拒绝，不会读错 |

表中的「缺少时」只有以下几项有执行为证：漏解头块（`skipped`）、容量提前与推迟（`too_early`、`too_late`）、编号上升（`last_goes_up`）。其余各项是现有证明用到的前提，没有证明它们不可删除。

前三项决定**含义是否一致**，后三项只决定**能否继续**。评审提出的三选一，回答是：语义一致性是协议推论；不被拒绝是实现义务；没有任何一项要作为额外假设写进执行。

可供安全审计参考的只有第二项：在流已结束、请求被取消或超过自身限制时，实现若跳过头块解码又继续使用这条连接，就满足 `skipped` 的条件。这是模型里的执行，不是对任何真实软件的结论。

## 七、定向复审的回答（HFX-F11–HFX-F14）

### HFX-F11：合规条件不循环

| 检查点 | 结果 |
| --- | --- |
| 是否依赖对端的理解 | 否。`HFXH2Refuse.conforms_own`：两条执行里某一端自己的事件相同，则它在两者中的合规与否相同。`HFXH2Refuse.behaves_own`：`Behaves` 同样只由自己的事件决定 |
| 是否共享帧切分 | 否。`IRun` 只核对字节；两端的切分各在自己的记录里，相同是结论（`HFXH2Free.same_cuts`） |
| 是否共享解码限制 | 否。两个合规条件各自存在一份限制、最大帧长和各次容量；`HFXH2FreeEx.own_ways` 是两端限制不同而理解相同的执行 |
| 存在量词是否事后挑选 | 是，但方向安全。合规条件只要求存在某组限制与容量，条件更弱，所以 `consistent` 更强。需要与自身历史对应时，用 `HFXH2Tables.Sized`：说方的容量来自自己读到的 SETTINGS，读方的来自自己说过的 SETTINGS |

两端共享的只有传输的字节、初始压缩表和 HF 的解码规则本身。

### HFX-F12：两种执行的对应范围

不宣称两个执行空间等价。

| 方向 | 定理 | 条件 | 改变了什么 |
| --- | --- | --- | --- |
| `IRun → WRun` | `HFXH2Into.into_wire` | 两端各自 `Behaves` | 去掉拒绝事件；限制、最大帧长和确认时的容量放宽到两端都够用的值 |
| `WRun → IRun` | `HFXH2Into.from_wire` | 各次确认的容量在 32 位之内 | 两端都取 `WRun` 的那一份限制 |

- **拒绝前后的事实**：`HFXH2Refuse.into_prefix` 说明执行在任一处切开，前后两段分别对应，次序不变。`HFXH2Refuse.refused_quiet` 说明拒绝之后这一端不再读取，也不再有字节到达它；它仍可说话，对端也不受影响，这些事件照常对应。在得到的 `WRun` 里，拒绝表现为这一端此后不再读取，原因不留下记录。
- **GOAWAY 条件**：`Descends` 没有出现在 `into_wire`、`into_prefix` 与 `from_wire` 的条件里，只用于 `can_read`、`no_stream_error` 和由它们得到的 `refused_for_limits`。

### HFX-F13：拒绝原因是否属实

`HFXH2Refuse.Justified` 是一端在拒绝时的谓词，取它自己的解码器、自己的流状态、已到达而未读的字节，以及它自己的 SETTINGS 决定的容量（`due`）。基础 `IRun` 没有改动，仍可表达错误的记录。

| 原因 | 属实的条件 | 归类 |
| --- | --- | --- |
| `NoFrame` | 无论允许多大的帧，帧头都不合法 | 解码错误 |
| `NoFields` | 帧已到齐，不设任何限制的解码器也不接受其内容、头块或所处的次序 | 解码错误 |
| `TooMuch` | 只因超过这一端自己的帧长、整数或字符串限制 | 资源限制 |
| `NoStream` | 能解码，但这一端的流状态不允许 | 流状态错误 |
| 以上都不成立 | `Justified` 不成立 | 无依据的声明 |

- `HFXH2Refuse.one_reason`：同一时刻至多一种原因属实。
- `HFXH2FreeEx.told_truly`：`own_limits` 里的拒绝属实，原因是 `TooMuch`；换成其他三种都不属实。
- `HFXH2Refuse.refused_for_limits`：两端各自合规、各自按时采用容量（`Punctual`），并且对端的 GOAWAY 编号不上升时，**属实的拒绝只可能是 `TooMuch`**。

### HFX-F14：负面结论的证明范围

| 陈述 | 准确的范围 | 依据 |
| --- | --- | --- |
| 容量不同步不会导致错误理解 | 两个解码器都从初始表起读同样的帧，并且**都接受**时，含义与之后的表相同；各次容量可以任意不同。任一方拒绝之后不在内 | `HFXH2Same.same_frames` |
| 两端流状态时差不会导致拒绝 | 流级的合法执行，编号不上升；只涉及 HF 的流状态机，不涉及并发流数、流量控制与消息语法 | `HFXH2Accept.can_read` |
| 未维护压缩状态可能导致不同解释 | 存在性结论，由一条具体执行证明；没有说任何遗漏都会造成误读 | `HFXH2FreeEx.skipped` |
| 拒绝不会造成语义失步 | 只对同一条连接上拒绝之前**已成功读取的部分**：它不因拒绝而改变，仍是说方所说的开头。连接终止、代理的后续处理、其他连接都不在内 | `HFXH2Refuse.agreed_to_the_end` |

## 八、引用范围

- 可以说：两个各自遵守 HTTP/2 分帧与 HPACK 的端点，对同一条连接的解释必然一致。HF-X-IV 报告第八节关于 `delivered_said` 的第一条限制，在两端各自 `Behaves` 时解除。
- 不能说：真实实现的解释一致。真实实现是否履行第六节的义务，要另外核对。
- 不能说：HTTP/2 的消息在代理两侧一致。本轮只有一条连接的两端；转换到 HTTP/1.1 之后的理解、响应归属都不在内。

## 九、附：放弃的请求，请求头在哪里

SD-II 需要知道：服务器读了请求头、后来放弃的 HTTP/1.1 请求，它的请求头占服务器输入的哪一段。事件 `XsHead` 不带位置，但位置是执行的事实。事件与执行没有改动，只增加定理：

| 定理 | 结论 |
| --- | --- |
| `HFXHeadAt.headed_span` | 读过请求头的请求，存在区间 `[a, z)`：`a` 是当时服务器已越过的位置，这一段八位字节恰好是该请求的请求头，并且等于客户端写出的同一段 |
| `HFXHeadAt.untaken_stays` | 请求没有被取用，则服务器此后不再越过任何字节 |
| `HFXHeadAt.given_up_span` | 对 `HFXStatus.GivenUp` 的请求，`a` 就是服务器最终的位置，此前越过的各段都在 `a` 之前 |
| `HFXHeadAt.span_stays` | 执行继续时区间不变 |

坐标是连接上的原始字节，没有使用重新序列化的文本。

## 十、限制

- 合规以 HF 的解码器为准。说方合规指它的字节解码后就是它的意思，没有另外证明某个编码算法合规。
- `IRefuse` 的理由只是记录，执行不检查它是否属实。引用拒绝原因时必须同时要求 `HFXH2Refuse.Justified`。
- `Sized` 是性质，不是执行条件。流量控制、并发流数、优先级、服务器推送仍没有写入，因这些限制而产生的错误不在第四节之内。
- 消息语法不检查。语法不合法的消息两端仍会一致地理解，是否合法由 `HFH2Message` 判断。
- 传输假定可靠：到达的字节就是写出的字节，次序不变。
- 流式生成、HTTP/2 上游与 HTTP/3 不在本轮。
- 没有发现需要修正的协议语义。
