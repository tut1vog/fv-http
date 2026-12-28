# HF-X-VI：HTTP/3 独立通信执行与 QPACK 一致性（HFX51–HFX60）

> 状态：开发完成（2026-12-28），评审有条件通过；HFX-F15、HFX-F16 的整改见第十节。HFX-O1、HFX-O2 保持开放（第九节），HTTP/3 解释一致性问题尚未闭合。

本轮按评审给出的形式，从第一版起就让两端各自解释 HTTP/3 的字节。执行只记每条 QUIC 流上的原始八位字节；两端各自用 HF 的帧、QPACK 指令与字段段规则读写，各有自己的限制、表容量和 QPACK 状态，互不引用。完整的 QUIC 没有形式化，传输只以一条明确的契约出现。HF 的协议定义没有改动，执行准入条件没有为得到结论而收紧。

结论分五句：

1. **目标命题在两个附加充分条件下成立。** `IndependentH3Execution ∧ SenderConforms ∧ ReceiverConforms ∧ TransportContract ⟹ ConsistentInterpretation` 写成 `HFXH3Life.consistent3`：读方在每条流上读到的单元，是写方在那里写出的前若干个单元；读方解出的每个字段段，就是写方用产生它的 HEADERS 帧想表达的字段。附加充分条件是：同一传输方向上，写方的编码器与读方对应的解码器采用相同的动态表最大容量参数 `m`；以及读方解析字段段时，它的插入计数落在写方编码 Required Insert Count 的窗口内（`CountWindow`）。容量按方向计算：客户端到服务器与服务器到客户端各有自己的 `m`，两个方向不必相同。
2. **这两个条件是当前证明的附加充分条件，各有表级见证。** 对两张表与一个字段块，破坏其中任何一个，同一个字段块都会被静默读成另一个字段，没有任何错误（`HFXH3Need.capacity_matters`、`HFXH3Need.window_matters`）。见证不是完整的执行：没有证明合规执行会到达这样的状态，也没有证明这两个前提不可消除；它们没有证伪合规端点的解释一致性。
3. **REF 的 QPACK 联合模型满足局部的 `Window`。** 在 REF-X 的联合不变式 `RefH3Joint.joined` 下，待处理集合中的每个字段段（已写出、对端尚未读取）都满足 `Window`，该方向两端的最大容量相同（`HXH3Ref.ref_window`）；对端若解出字段，就是原来的字段（`HXH3Ref.ref_agrees`）。这不是 REF 完整执行上的 `CountWindow`，后者尚未建立。
4. **等待、拒绝与读错是三件事。** 字段段等待当且仅当读方的插入计数小于 Required Insert Count，读到同一串指令后等待一定结束（`HFXH3Life.wait_iff`、`wait_resolves`）；属实的拒绝理由同一时刻至多一种（`one_reason3`）；两端合规且附加充分条件成立时不会读错。
5. **流的结束不改变 QPACK 状态，义务却留下。** FIN、复位、STOP_SENDING 与到达不改变任何一端的 QPACK 状态（`lanes_quiet`）；读方放弃一条流时，只要它的动态表容量非零，就欠写方一条 Stream Cancellation，并按次序写在自己的解码器流上（`cancel_owed`）；GOAWAY 等非 HEADERS 帧不改变读方持有的东西（`frames_keep`）。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXEnds HFXEndsEx HFXEvents HFXFate HFXH2Accept HFXH2Ends HFXH2Ex HFXH2Free HFXH2FreeEx HFXH2Front HFXH2Into HFXH2Msg HFXH2PairEx HFXH2Refuse HFXH2Same HFXH2Tables HFXH2Unit HFXH2Wire HFXH3Ex HFXH3Free HFXH3Life HFXH3Need HFXH3Plays HFXH3Table HFXH3Units HFXHeadAt HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 6981 -->共 6981 条。本轮新增结论 149 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXH3Free.v` | HFX52–HFX54 | 两端独立的执行 `XRun`：每条流的原始字节、到达、读取、QPACK 决定、FIN、复位、STOP_SENDING、拒绝、离开；可计算的检查器 `xgo` |
| `theories/HFXH3Units.v` | HFX53 | 每条流上一个单元怎么切：流类型、帧、编码器指令、解码器反馈；两种限制切出的单元相同 |
| `theories/HFXH3Table.v` | HFX55 | 同一串指令建成的两张表只差最大容量；条目一致；Required Insert Count 的窗口 `Window`；字段段解析与解码一致 |
| `theories/HFXH3Plays.v` | HFX54–HFX56 | 写方 `Out` 与读方 `In_`，各有自己的 QPACK 状态；`units_agree`、`fields_agree` |
| `theories/HFXH3Life.v` | HFX57、HFX58 | 等待、属实的拒绝、流的结束、Stream Cancellation 义务；目标命题 `consistent3` |
| `theories/HFXH3Ex.v` | HFX57 | 一条完整执行：读方先读到 HEADERS 而等待，读完指令后解出原来的字段 |
| `theories/HFXH3Need.v` | HFX60 | 两个附加充分条件各自的表级见证 |
| `theories/HXH3Ref.v` | HFX59 | REF 的联合不变式推出待处理字段段的局部 `Window` 与字段一致（适配层，引用 REF） |

七个 `HFXH3*` 文件只依赖 RFC 层，没有引用任何安全判定或 REF；`HXH3Ref.v` 是适配层。

## 一、接口盘点（HFX51）

| 需要的东西 | 已有的定义 | 本轮怎么用 |
| --- | --- | --- |
| HTTP/3 帧与流类型的线格式 | `HFH3ControlWire`、`HFH3Control.Encoder`、`HFH3Control.Decoder` | `HFXH3Units.read_unit` 按流的种类切下一个单元 |
| QPACK 指令、反馈与字段段的线格式 | `HFQpackWire`（`parse_section`、`put_section`、`reconstruct`） | 原样调用 |
| QPACK 编码器 | `HFQpackState`（`update`、`emit`、`respond`，只驱逐已确认且无未确认引用的条目） | 写方 `Out` 的每一步 |
| QPACK 解码器 | `HFQpackDecode`（`decoder_step`、`decode_section`、`mandatory_cancel`） | 读方 `In_` 的每一步 |
| 流的生命周期与传输 | `HFH3Transport` | 只取「可靠、有序、按流」的契约，写进 `XStep` |
| REF 的 QPACK 联合模型 | `RefH3Joint.joined`、`joined_parses`、`joined_says`，`RefH3Press.press_right` | `HXH3Ref` |

## 二、执行与传输契约（HFX52–HFX54）

`HFXH3Free.XRun` 的状态 `ist` 只有每条流（`lane = side * nat`）的字节与计数，没有共享的帧、表或消息。

| 事件 | 含义 | 条件 |
| --- | --- | --- |
| `XSay who sid txt u fs` | 一端在自己的流 `sid` 上写出字节 `txt`，它自己说这是单元 `u`，若是 HEADERS 则想表达字段 `fs` | 仍在场；该流未结束、未复位 |
| `XArrive w sid m` | 该流又有 `m` 个字节到达对端 | 未复位；不超过已写出的 |
| `XRead who sid txt u` | 一端从对端流 `sid` 已到达的字节里取走紧接着的 `txt`，自己理解为 `u` | 仍在场；它没有对该流发 STOP_SENDING |
| `XDec who op j` | 一端的 QPACK 解码器做一步（开始、更新、交付、放弃） | 仍在场 |
| `XFin`、`XReset`、`XStop` | 结束、复位一条自己的流，或要求对端停止发送 | 见 `XStep` |
| `XRefuse who why`、`XLeave who` | 停止读取并记下理由；离开连接 | 仍在场 |

传输契约就是 `XArrive` 与 `XRead` 的条件：每条流的字节按写出的次序、不丢失、只在写出之后到达，各流之间没有次序。物理上成立的只有一条：读到的字节是对端写出字节的开头（`read_octets`）。执行是确定的（`xstep_det`、`xrun_det`），FIN 与复位之后不再写（`no_more_after_fin`、`no_more_after_reset`）。`x`、`u`、`fs` 是什么，执行都不过问。

两个独立身份由 `side` 与流号区分。QPACK 的编码器流与解码器流就是一端的两条单向流，由它们的流类型字节在读方处识别，执行不事先指定（`HFXH3Plays.starts_enc_app`、`first_type`）。

## 三、两端各自的 QPACK 状态（HFX54、HFX55）

| 一端扮演的角色 | 状态 | 每一步 |
| --- | --- | --- |
| `Out p q m b w`：写 | 自己的 QPACK 编码器、各条流的种类、对端解码器流的读取进度 | 写出的单元按自己的限制 `p` 是合法单元；指令经 `HFQpackState.update`；HEADERS 的块经自己的表解析成字段段，并且是 `emit` 对它说的字段能发出的段；读到的反馈经 `respond` |
| `In_ p q m b w`：读 | 自己的 QPACK 解码器、各条流的种类、已解析待交付的字段段、欠对端的反馈 | 读到的单元按自己的限制是合法单元；指令与块经 `decoder_step`，块在读到时用当时的表解析，字段在之后交付；欠的反馈按次序写在自己的解码器流上 |

`SenderConforms w t` 是「存在限制与容量，使 `w` 在 `t` 上扮演 `Out`」，`ReceiverConforms` 同样对 `In_`。两者都只是一端自己事件的函数。

动态表（HFX55）：表的内容只取决于指令序列（`built_det`）；两端从各自的初始表、用同一串指令建成的两张表，除最大容量外相同（`built_alike`、`alike`），所以同一个绝对索引上的条目相同（`same_entry_either`）。两端的指令序列互为前缀（`prefix_either`），故读方任何时刻的表都是写方某一时刻的表的前缀状态。

字段段的引用（HFX55）：Required Insert Count 在线上以 `2 * (m / 32)` 为模编码。插入计数 `total` 落在窗口 `Window m total r` 内时，解码器还原出的就是原值（`window_back`、`encode_back`）；两个容量相同、计数都在窗口内的读法，解析出的字段段相同（`same_parse`），条目一致的两张表解出的字段相同（`same_fields`）。

阻塞（HFX55、HFX57）：字段段在读到时解析，插入计数不足时等待（`wait_iff`），读到足够的同一串指令后等待结束（`wait_resolves`）。示例执行 `HFXH3Ex` 中，服务器先读到 HEADERS，表为空而等待（`waits_first`），之后读到编码器流类型、SetCapacity 与 Insert，交付的字段就是客户端想表达的 `ab`（`example_agrees`）。

## 四、解释一致（HFX56）

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXH3Units.same_units` | 同一串字节，两种限制切出的单元互为前缀 | 两者都切得出 |
| `HFXH3Plays.units_agree` | 读方在每条流上读到的单元是写方在那里写出的前若干个 | `XRun`，写方 `Out`，读方 `In_`，限制与容量各自任意 |
| `HFXH3Plays.fields_agree` | 读方交付的字段段，就是写方用对应 HEADERS 帧想表达的字段 | 另加该方向的编码器与解码器最大容量相同，以及 `CountWindow` |
| `HFXH3Life.consistent3` | 以上两条合在一起，即评审给出的目标命题 | 同上 |

`units_agree` 不需要附加条件：帧、指令与反馈的切分与限制无关（`free_unit`、`unit_stable`），流的种类在两端由同一串字节决定。`fields_agree` 的两个附加充分条件只用于 Required Insert Count 的还原。

## 五、等待、拒绝、连接错误与理解错误（HFX57）

| 结果 | 何时出现 | 定理 |
| --- | --- | --- |
| 等待 | 读方插入计数小于 Required Insert Count；读到足够的指令后一定结束 | `wait_iff`、`wait_resolves` |
| 拒绝 | 只能是下面四种理由之一，同一时刻至多一种属实：永远切不出单元；自己的限制；表接受不了的指令；表解析不了的字段块 | `Justified3`、`one_reason3` |
| 连接错误 | 编码器流或解码器流上的拒绝；HF 已把 QPACK 错误映射到连接错误码（`HFQpackBridge.error_code`），编码器流关闭是关键流错误（`HFQpackInput.critical_end`） | 本轮不改动 |
| 理解错误 | 没有拒绝，却解出写方没有表达的字段；两端合规且两个附加充分条件成立时不会出现，条件被破坏时的读错只有表级见证 | `fields_agree`；`capacity_matters`、`window_matters` |

`XRefuse` 的理由只是记录，不进入执行条件；是否属实由 `Justified3` 判断。是否把某次拒绝或理解错误判为安全问题，交给安全判定，执行语义不作裁决。

## 六、取消、复位、GOAWAY 与未完成的消息（HFX58）

| 定理 | 结论 |
| --- | --- |
| `lanes_quiet` | 到达、FIN、复位、STOP_SENDING 都不改变任何一端的 QPACK 状态 |
| `table_of_reads` | 读方解码用的表，就是它读过的全部指令建成的表，与请求流后来怎样无关 |
| `cancel_owed` | 读方放弃一条流时，若动态表容量非零，就欠一条 Stream Cancellation，并排在已欠反馈之后 |
| `abandon_forgets` | 放弃之后，该流没有待交付的字段段 |
| `frames_keep` | 读到非 HEADERS 帧（GOAWAY 在内）不改变读方持有的东西 |

与 HTTP/2 的区别：丢弃一个未解码的 QPACK 字段段不会让两端的表失步，因为表只由编码器流上的指令决定；HTTP/2 漏解一个头块会使之后的请求被读错（`HFXH2FreeEx.skipped`）。QPACK 留下的是另一种义务：未确认的字段段必须取消，否则写方的未确认引用一直存在，驱逐被阻挡。

## 七、接入 REF（HFX59）

REF-X 已证 `RefH3Joint.joined` 在 REF 两个 HTTP/3 程序一个 QPACK 方向的每一步都保持。本轮在适配层证明：

- `ref_window`：对 REF 写出、对端尚未读取的每个字段段，对端解码器的插入计数在 `Window` 内，该方向两端的最大容量相同。直接前提是 `joined max bound e x fb d due` 与 `In (s,fs) (due id)`，即联合模型的一个状态和其中一个待处理的字段段。证明用到的正是 RFC 9204 第 2.1.1 节的规则：编码器只驱逐已被确认的条目，未确认字段段引用的条目不被驱逐。
- `ref_agrees`：对端解析这个字段块得到原来的字段段；若解出字段，就是原来的字段。

两件事要分开：

| 命题 | 状态 |
| --- | --- |
| REF 联合模型中，待处理字段段满足局部的 `Window` | 已证（`ref_window`） |
| REF 的完整执行（`RefH3Twin.deep3`）投影到 `XRun` 之后满足 `CountWindow` | 尚未建立：完整执行还没有逐事件映射到 `XRun` |

## 八、当前证明使用的条件（HFX60）

下表是当前证明用到的充分条件。没有证明这组条件最小，也没有证明其中的附加条件在完整协议执行中不可消除。

| 条件 | 用在哪里 | 条件不成立时 |
| --- | --- | --- |
| 写方合规、读方合规，各自的限制任意 | 所有结论 | 不合规的一端可以写出或读出任意东西 |
| 传输契约：按流有序、无丢失 | `read_octets` | 不在模型内 |
| 附加充分条件：同一方向的编码器与解码器最大容量相同 | Required Insert Count 的模数 | 表级见证 `capacity_matters`：读方把 5 读成 9，解出另一个字段 |
| 附加充分条件：`CountWindow` | Required Insert Count 的还原 | 表级见证 `window_matters`：读方把 5 读成 1，解出另一个字段 |
| 不需要：两端限制相同、读方及时读编码器流、各流之间的次序 | | 只影响等待与拒绝，不影响含义 |

`CountWindow` 是跨两端的条件。REF 只在联合模型中证明了局部的 `Window`（第七节）。对一般的 `Out` 与 `In_`，它能否由「编码器只驱逐已确认条目」与「读方的确认如实」推出，是开放命题 HFX-O2，这里保留为定理前提。

## 九、开放命题与局限

| 编号 | 命题 | 状态 |
| --- | --- | --- |
| HFX-O1 | 由 SETTINGS 历史与两端合规，推出同一方向的编码器与解码器采用相同的最大容量。目前 `consistent3` 中共享的 `m` 是定理参数直接给出的 | OPEN |
| HFX-O2 | 由 `XRun`、写方合规、读方合规与该方向的容量一致，推出 `CountWindow` | OPEN，下一阶段第一优先 |

两项都证明之后，才能尝试建立与 HTTP/2 同一层次的解释一致性结论。两项由 HF-X-VII（HFX61–HFX70）承接；不得把 `CountWindow` 直接写进合规定义来完成证明。

- 解释一致用到同方向最大容量相同与 `CountWindow` 两个附加充分条件，对一般合规的两端都尚未推出（HFX-O1、HFX-O2）。HFX-O2 的一个待查线索：HF 的解码器模型允许在放弃一条流之后继续在该流上开始与交付字段段，这时一条确认可能匹配到后来的未确认字段段，使编码器的已知计数偏高，从而可能破坏窗口。这只是模型层面的观察，没有证明，也没有在任何实现上验证。
- 只覆盖一个方向的 QPACK（一端写、一端读）；双向由两次实例化得到，没有合成一个定理。
- QUIC 没有形式化：流控制、连接迁移、0-RTT、丢包恢复都不在内，传输只以契约出现。
- 拒绝之后的连接终止与代理处理不在内；服务器推送、优先级、扩展帧不在内。
- REF 的完整执行没有逐事件映射到 `XRun`，HFX59 只接到 REF 的 QPACK 联合模型：那里的 `Window` 是局部的，不是完整执行的 `CountWindow`。
- 解释一致是对两个合规端点的结论，不说明任何真实实现合规。

## 十、评审整改

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| HFX-F15 | 统一使用“当前证明的附加充分条件”，消除不可省略的暗示，明确容量按方向计算 | 开头第 1、2 句，第四、五、八、九节，`HFXH3Need.v` 的说明与入口文档 |
| HFX-F16 | 区分 REF 联合模型的局部 `Window` 与完整 `XRun` 上的 `CountWindow` | 开头第 3 句，第七、八、九节，`HXH3Ref.v` 的说明与入口文档 |

整改只改说明文字，定义、定理陈述与证明没有改动。
