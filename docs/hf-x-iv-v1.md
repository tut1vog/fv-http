# HF-X-IV：HTTP/2 通信执行与流生命周期（HFX31–HFX40）

> 状态：评审通过；按要求补充了接口范围说明（HFX-F10，第八节）。

本轮把 HF-X 的执行历史扩展到 HTTP/2：一条连接上实际说出、写出、到达、读取了哪些帧，它们各属于哪条流的哪条消息，流和连接怎样结束。只建立执行事实，`Safe`、`Gap`、`Viol` 不出现在任何定义或准入条件里。HF 的协议定义、HF-X-I 至 III 的执行、REF 与 RT 都没有改动。

结论分六句：

1. **HTTP/2 的消息不是一段连续字节。** 一条消息的正文是连接上若干个互不相邻的区间，每个 DATA 帧一个（`HFXH2Msg.body_source`）；它的字段根本不是连接上的字节，而是头块解码的结果，解码依赖此前**所有流**的头块留下的压缩表（`HFXH2Msg.block_source`）。同一个帧，八位字节完全相同，在两条连接上可以有两种含义（`HFXH2Ex.table_shared`）。
2. 一端在一条流上读到并保留的内容，总是对端在这条流上所说内容的开头，由同一批帧组成（`HFXH2Msg.kept_said`）。所以完整读到的消息，就是对端在这条流、这个方向上生成的同一编号的消息（`HFXH2Msg.delivered_said`）。
3. **四种结束是四件不同的事。** END_STREAM 只结束一条流的一个方向，RST_STREAM 结束一条流的两个方向，GOAWAY 只阻止收到它的一端开新流，连接结束才终止全部（第五节）。一条流的重置不影响其他已打开的流（`HFXH2Ends.streams_apart`）。
4. 请求没有读完时，响应可以已经完整送达。此时「服务器读完请求」永远不会发生，而「客户端说完请求」仍然可能发生，因为客户端还不知道流已被重置（`HFXH2Ex.answered_early`）。
5. REF 的 HTTP/2 双端封闭系统的每条运行，都是这种执行（`HXRefH2.closed_wire`）；RT 带中止的每条执行，其 HTTP/2 一侧都是流级执行（`HXRtUnits.cut_units`）；`RTSettled` 的每条执行都有遵守放弃、归属忠实的历史（`HXRtSettled.desk_history`）。
6. **流标识只保证响应交给了哪条流，不保证它原本为谁生成。** H2→H1 的两条执行可以逐帧、逐字节相同，流 1 收到的响应在一条中由流 1 的请求得来，在另一条中由流 3 的请求得来（`HFXH2PairEx.same_frames`、`HFXH2PairEx.stream_wrong`）。

HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXEnds HFXEndsEx HFXEvents HFXFate HFXH2Ends HFXH2Ex HFXH2Front HFXH2Msg HFXH2PairEx HFXH2Unit HFXH2Wire HFXHops HFXInst HFXLink HFXOctets HFXOctetsEx HFXPairEx HFXProxy HFXRun HFXStatus HFXStatusEx HFXWhole HFXWholeEx = 6714 -->共 6714 条。本轮新增结论 252 条，全部不含公理。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXH2Unit.v` | HFX32、HFX36、HFX37 | 流级执行 `URun`：头部与正文单元、RST_STREAM、GOAWAY，两端各自的流状态 |
| `theories/HFXH2Ends.v` | HFX36、HFX37 | 六类动作的终止 `OverU`，`NeverU`、`OpenU`、`StaysU` |
| `theories/HFXH2Wire.v` | HFX32、HFX33 | 帧与字节级执行 `WRun`：生成、写出、到达、读取，两端各自的压缩表 |
| `theories/HFXH2Msg.v` | HFX34、HFX35 | 消息由哪些帧和哪些字节区间组成；`Delivered` 与 `Generated` |
| `theories/HFXH2Front.v` | HFX40 | 下游接口 `h2_front`，`DeliveredAs2`，来源 `h2_origin` |
| `theories/HFXH2Ex.v` | HFX33–HFX37 | 可计算的单步执行器与六条具体执行 |
| `theories/HFXH2PairEx.v` | HFX40 | H2→H1 的正确配对与错配 |
| `theories/HXRefH2.v` | HFX38 | 适配：`RefH2Pair.closed` |
| `theories/HXRtSettled.v` | HFX39 | 适配：`RTSettled` 的放弃与历史 |
| `theories/HXRtUnits.v` | HFX39 | 适配：`RTAbort` 的 HTTP/2 一侧 |

以 `HF` 开头的七个文件只依赖 RFC 层；`HX` 开头的三个引用 REF 与 RT 的执行，不引用它们的判定。

## 一、已有 HTTP/2 执行接口的盘点（HFX31）

| 接口 | 一步是什么 | 有字节 | 有帧 | 有两端 | 有中止 | 本轮怎样使用 |
| --- | --- | --- | --- | --- | --- | --- |
| `HFH2Envelope.extract`、`to_block` | 从字节切出一帧 | 是 | 是 | 否 | 否 | 直接使用 |
| `HFH2Frames.step` 与 `HFHpack.decode` | 一帧之后的头块状态与压缩表 | 否 | 是 | 否 | 否 | 直接使用，两端各维护一份 |
| `HFH2State` 的 `advance`、`identifier`、`write` | 一条流的状态变化 | 否 | 否 | 一端的视图 | 有重置 | 直接使用，两端各一本 |
| `HFH2AuditSession` | 一端观察到的合并次序 | 否 | 是 | 一端的视图 | 有重置、GOAWAY、在途帧 | 只采用它对在途帧的处理规则 |
| `RefH2Pair.closed` | REF 两端各自的写出、读取、结束 | 是 | 由程序状态推出 | 是 | 只有连接断开 | `HXRefH2` |
| `RTSys.Exec` | 往返的一个动作 | 否 | 是 | 是 | 否 | 已由 HF-X-II 接入 |
| `RTAbort.Run` | 同上，加重置与源站关闭 | 否 | 是 | 是 | 是 | `HXRtUnits` |
| `RTSettled` | 同上，加放弃的记录 | 否 | 是 | 是 | 是 | `HXRtSettled` |

此前没有一个接口同时具有字节、帧、两端和中止。`HFXH2Wire` 补上这一层；没有定义新的 HTTP/2 语法或状态机。

## 二、四个层次的身份（HFX32）

| 层次 | 身份 | 唯一性 |
| --- | --- | --- |
| 连接 | 一条执行 `WRun` 就是一条连接；字节以「哪一端写的、第几个八位字节」定位，客户端的起始序言计入其中 | 一个字节至多属于一个帧（`HFXH2Wire.frames_apart`） |
| 帧 | 说出它的一端，以及它在该端的次序 | 帧所占的字节区间由次序决定（`HFXH2Wire.frame_there`） |
| 流 | 流标识 | 一条流至多打开一次（`HFXH2Unit.opened_once`） |
| 消息 | 流、方向、在这条流上的次序（中间响应在前，最终响应在后） | 同一编号只有一条（`HFXH2Front.delivered_once`）；不同单元没有共同的帧（`HFXH2Msg.units_apart`） |

消息由**单元**组成：一个头部单元（HEADERS 与它的全部 CONTINUATION）或一个 DATA 帧的正文。单元记录首帧与末帧的次序，这就把流内的次序与连接上的位置联系起来，两者没有混为一谈。

本轮要求区分的五件事与定义的对应：

| 要区分的 | 定义 |
| --- | --- |
| 连接上的字节位置 | `HFXH2Wire.whole_`、`w_put`、`w_come` |
| 帧实例及其字节区间 | `HFXH2Wire.piece`、`start_of` |
| 流内的消息次序 | `HFXH2Msg.parts` |
| 构成消息的多个来源区间 | `HFXH2Msg.span` |
| HPACK 解码所依赖的连接状态 | `HFXH2Wire.dec`、`Decodes` |

## 三、帧的四个事件（HFX33）

| 事件 | 含义 | 条件 |
| --- | --- | --- |
| `WSay` | 一端生成下一帧 | 该帧按 HF 的规则成立，它对流的作用是合法的一步 |
| `WWrite` | 写出若干字节 | 只能写已生成的帧的字节，次序不变，可以停在帧的中间 |
| `WArrive` | 若干字节到达对端 | 已经写出，对端仍在接收，连接未断 |
| `WRead` | 一端解析并读取下一帧 | 这个帧的字节全部到达 |

另有 `WStop`（不再写）、`WEnd`（发现连接已结束，分正常与丢失）、`WLeave`（不再读写）。

| 定理 | 结论 |
| --- | --- |
| `HFXH2Wire.records` | 读到的帧就是对端所说的前若干帧，逐帧相同、次序相同；到达的不多于写出的，写出的不多于生成的 |
| `HFXH2Wire.read_cause` | 读到的帧此前确实生成过，它的字节此前全部写出并到达 |
| `HFXH2Wire.read_extracts` | 用 HF 的解析器在已到达的字节上切帧，得到的就是事件所指的那一帧 |
| `HFXH2Wire.unwritten`、`cut_unread` | 没有写出的帧不会被读到；一端发现连接结束时，字节还没到齐的帧此后永远不会在那里被读到 |
| `HFXH2Wire.wire_units` | 去掉帧与字节，得到流级执行 `URun`；因此流级的结论对帧级执行都成立 |

### 坐标都是原始通信字节（V-15）

V-15 要求：涉及实际边界的证明使用原始通信字节坐标，不能用重新序列化后的长度代替。对 HF-X 的核查结果如下。

| 部分 | 位置怎样得到 | 结论 |
| --- | --- | --- |
| HF-X-I 至 III 的请求与响应实例 | 实例带着连接上实际写出的文本；写出位置是此前写出文本的长度，读取位置是已到达长度减去未消费长度 | 原始坐标 |
| 本轮的帧、单元与正文区间 | 帧带着自己的原始字节（含帧头、填充、优先级字段）；位置是此前各帧原始字节的总长，客户端再加起始序言 | 原始坐标 |
| REF 与 RT 的适配 | 字节数取自执行中实际写出、读入的内容 | 原始坐标 |
| `RTAbort` 的 HTTP/2 一侧 | 模型没有字节 | 没有坐标，只有单元次序 |

HF-X 的定义与通用定理，以及全部适配文件，都没有出现请求的重新序列化函数 `ser`。它只在具体执行里用来写出一段样例文本，这段文本就是连接上的字节本身。因此没有结论依赖规范化坐标。

写出区间与读取区间来自同一条物理字节流，由执行保证，不需要额外假设：HTTP/1.1 见 `HFXOctets.over_origin`，HTTP/2 见 `HFXH2Wire.records` 与 `HFXH2Wire.read_extracts`。使用者若要把观察里的区间与执行对应起来，应当引用这些定理。

## 四、消息的来源与送达（HFX34、HFX35）

| 定理 | 结论 |
| --- | --- |
| `HFXH2Msg.block_source` | 头部单元的字段，由它的 HEADERS 与 CONTINUATION 的头块片段依次相接后解码得到；所用的压缩表是连接上此前全部帧留下的 |
| `HFXH2Msg.payload_source` | 正文单元来自一个 DATA 帧，去掉填充 |
| `HFXH2Msg.body_source` | 消息正文等于各 DATA 帧的对应区间依次相接 |
| `HFXH2Msg.same_seen` | 两端对读到的每一帧理解相同，不依赖两端各自选择的压缩表大小 |
| `HFXH2Msg.kept_said` | 读方在一条流上保留的单元，是对端在这条流上所说单元的开头 |
| `HFXH2Msg.delivered_said` | 完整读到的消息，就是对端生成的同流、同方向、同编号的消息 |

`HFXH2Ex.interleaved` 是两条请求交错的执行。流 1 的头部占两个帧（第 0、1 帧），正文占第 3、5 帧；流 3 占第 2、4 帧。流 1 的正文 `one-two` 来自连接上第 70 至 73 和第 97 至 99 个八位字节，中间隔着流 3 的帧。

HTTP/2 客户端实际读到了什么，由 `HFXH2Front.DeliveredAs2` 表示：客户端在流 `i` 上完整读到的第 `k` 条响应。它从客户端自己读到的帧得出，不参考代理的意图。

## 五、四种结束（HFX36、HFX37）

`HFXH2Ends.OverU a s` 是「在状态 `s`，动作 `a` 已经终止」。终止之后，执行怎样继续，这类动作都不再出现（`over_step`、`over_never`）。

| 发生的事 | 随之终止 | **不**随之终止 | 定理 |
| --- | --- | --- | --- |
| 一端说出 END_STREAM | 该端在这条流上说消息内容 | 另一方向；该端重置这条流 | `fin_over`、`fin_read` |
| 一端说出 RST_STREAM | 该端在这条流上说、再次重置、保留内容 | 其他流；对端在读到之前仍可继续说，这些帧会被读取而不保留 | `reset_over`、`streams_apart` |
| 一端读到 RST_STREAM | 该端在这条流上说、重置、保留内容 | 其他流 | `reset_read` |
| 一端读到 GOAWAY | 该端开新流 | 已打开的流；该端继续说与读 | `bye_over`、`goes_on` |
| 一端停止写出 | 该端说任何东西 | 该端继续读 | `stop_over`、`utters_all` |
| 一端离开 | 该端说与读任何东西 | 对端不受影响 | `leave_over`、`listens_all` |
| 一端发现连接结束 | 字节的到达 | 已到齐的帧仍可读取 | `HFXH2Wire.net_step`、`cut_unread` |

`NeverU`、`OpenU` 与 HF-X-III 的 `Never`、`Open` 同义，只是对象换成流级执行。`never_not_open`、`never_stays`、`done_stays` 与上一轮的三条对应。「已完成」保持不变，前提仍然是这件事一旦成立就保持成立（`StaysU`）。

| 定理 | 结论 |
| --- | --- |
| `never_finished` | 说的动作已终止而消息没说完，则永远说不完 |
| `never_got`、`never_got_unsaid` | 保留的动作已终止而没有读完，或者对端永远说不完，则永远读不完 |
| `reset_never_got` | 没有读完就重置这条流的一端，永远读不完它 |
| `never_started` | 读到 GOAWAY 之后，该端不会在还没打开的流上发出请求 |

具体执行（都在 `HFXH2Ex`，由可计算的执行器得到，执行器的正确性见 `drive_runs`）：

| 执行 | 事实 |
| --- | --- |
| `other_goes_on` | 客户端在响应中途重置流 1。服务器随后仍说了一帧，客户端读取而不保留。流 1 的响应永远不会完整；流 3 的响应完整送达 |
| `answered_early` | 服务器没等请求结束就完整回答，再重置。响应已送达；请求永远不会被读完；客户端此时仍可能把请求说完，说完之后这条请求已生成，却永远不会被读完 |
| `last_words` | 服务器说 GOAWAY，指明最后的流是 1。客户端不再开新流，流 1 正常完成。流 3 的请求当时已在途中，服务器说完 GOAWAY 之后仍然把它读完 |
| `cut_short` | 响应完整生成、完整写出，最后一帧十二个八位字节到达了十个，连接丢失。没有重置，也没有 GOAWAY；这一帧永远不会被读取 |

`last_words` 说明了一条边界：**GOAWAY 声明「更高编号的流不会被处理」，执行语义没有把这句声明变成限制。** 是否遵守是另外的性质，和 HF-X-III 中「放弃」与「遵守放弃」的关系相同。

## 六、接入 REF 与 RT（HFX38、HFX39）

### REF 的双端封闭系统

`HXRefH2.closed_wire`：`RefH2Pair.closed` 的每条运行都有一条 `WRun` 历史，没有附加条件；字节怎样切分、两端怎样交替、连接在何处断开都在内。`closed_execution` 给出：

- 两端在每条流上说出与保留的内容，等于两端程序自己记录的请求与响应；
- 客户端认为已经得到回答的每个请求，服务器完整读到过它，响应由服务器在同一条流上生成并完整送达；
- 两个方向写出与到达的字节数，等于运行中的写出与读入。

### RT 的中止与放弃

| 定理 | 结论 |
| --- | --- |
| `HXRtUnits.cut_units` | `RTAbort` 的每条执行，其 HTTP/2 一侧是一条流级执行：两端的流状态、重置过的流、在途的单元、说出与保留的内容都一致 |
| `HXRtUnits.cut_never` | 流在某一端已关闭而那一端没有读完消息，则它永远读不完，无论还有什么在途 |
| `HXRtSettled.desk_history` | `RTSettled` 的每条执行都有 `HFXFate.LRun` 历史：事件、通知、放弃的请求逐项对应；历史遵守放弃（`Kept`），归属忠实（`Faithful`）；执行的每个继续对应历史的继续 |
| `HXRtSettled.desk_unsent` | 放弃的请求没有转发过，在遵守放弃的任何继续中也不会转发 |

这回答了上轮交叉评审提出的核对问题：`HXRtAbortEx.used_after_drop` 与 `HXRtFaithful.wrong_label` 是 `RTAbort` 允许的执行，**`RTSettled` 把这两种情形都排除了**，因为它的每条执行都有满足 `Kept` 与 `Faithful` 的历史。`LLeave` 也因此第一次有了执行来源。这仍是模型之间的关系，不是对真实软件的结论。

## 七、H2→H1 的统一接口（HFX40）

`HFXH2Front.h2_front` 是 HF-X-II 的 `HFXProxy.front` 的一个实例。因此 `PRun`、来源记录、`LRun` 以及对任意下游接口证明的定理，原样适用于 HTTP/2 下游、HTTP/1.1 上游的代理。上游每条连接仍是 `HFXRun.XRun`，两侧都有字节。

| 事件 | 含义 |
| --- | --- |
| `HConn e` | 下游连接上的一个帧级事件 |
| `HGive i k a` | 代理决定流 `i` 的第 `k` 条响应是 `a`。只是决定，还没有说出 |

代理可以在只看到请求头时取用请求（`HHeaded`），也可以等它完整（`HWhole`）；可以在响应说到一半时停下、重置，也可以在请求结束之前回答。约束只有一条：它在一条流上说的，总是它为这条流决定的各条响应的开头。

| 定理 | 结论 |
| --- | --- |
| `generated_given`、`delivered_given` | 流上完整生成或完整送达的响应，就是代理为这条流、这个编号决定的那一条 |
| `h2_origin` | 客户端读到的响应能追到代理作出决定的时刻，以及它由什么做成 |
| `right_delivered` | 若代理的选择都正确（`Right2`），则客户端在流 `i` 上读到的响应，是上游为流 `i` 的请求所读到的 |

HTTP/1.1 下游要靠次序才能知道响应属于谁，HTTP/2 由流标识直接给出。`HFXH2PairEx` 说明这没有解决另一半问题：代理用两条上游连接分别转发流 1 与流 3，再把其中一条响应交给流 1。两种选择都是合法执行（`either_run`），客户端都在流 1 上完整读到响应（`either_there`），所有连接完全相同（`same_frames`），只有一种选择正确（`stream_right`、`stream_wrong`）。

各研究线的用法：

- **SD-II**：流级的「不会再读完」用 `NeverU` 与 `Got`，「仍可能」用 `OpenU`。GOAWAY 只能当作声明。`used_after_drop` 的核对结果见第六节。
- **RT**：`cut_units`、`desk_history` 可以直接引用。RT 的 HTTP/2 一侧没有字节，所以只接到流级，没有接到帧级。
- **HS**：HTTP/2 下游没有引用 `HXRead.GenAfterBegun`，本轮任何定理都不依赖它。

## 八、引用范围（HFX-F10）

HS、RS、SD-II 等研究线引用本轮结论时，以下四条是结论的组成部分，不能省略。

| 引用的内容 | 它说明了什么 | 它没有说明什么 |
| --- | --- | --- |
| `HFXH2Msg.delivered_said`、`kept_said`、`same_seen` | 在 `WRun` 的执行里，完整读到的消息就是对端在同一条流上生成的同编号消息 | `WRun` 的读取规则已经要求读方解出的单元与说方的相同（`HFXH2Wire.Hears`、`HFXH2Unit.US_read`）。所以这些定理**不是**「两个各自遵守 HTTP/2 与 HPACK 的端点必然解释一致」的证明，不能用来论证协议本身排除语义失步。这个证明由 [`hf-x-v-v1.md`](hf-x-v-v1.md) 给出，两者要一起引用 |
| `HFXH2Ends.bye_over`、`HFXH2Ex.last_words` | 读到 GOAWAY 的一端不再开新流；说出 GOAWAY 的一端仍可能读完在途的流 | 读取帧、解码字段、接受请求、执行应用操作、生成响应是五件不同的事。这里只有读取与解码，以及代理侧的取用与回答；GOAWAY 的声明与实际处理行为没有关联，不能由「读到了」推出「处理了」，也不能由声明推出「没有处理」 |
| `HXRefH2.closed_wire` 与 `HXRtUnits.cut_units` | REF 的双端系统接到**帧级**执行，有字节；`RTAbort` 只接到**流级**执行 | 对 `RTAbort` 没有任何 HTTP/2 字节位置的结论 |
| `HXRefH2.closed_execution` | 三件事分别成立：每条流上说出与保留的消息内容等于两端程序的记录；送达的响应由对端在同一条流上生成；两个方向写出、到达的字节**数**相等 | 它的字节部分只是计数，不能单独解释成字节序列相等。消息内容相等由它的第一部分给出，消息来源由第二部分给出 |

## 九、限制

- **两端对同一帧理解不同的执行不在其中。** `WRead` 要求读方解码的结果与说出时相同。两端因压缩表大小不同步而解出不同字段的情形因此被排除，`same_seen` 是在这个范围内的结论，不能当作 HPACK 永不失步的证明。
- 帧不合法、连接错误的情形没有事件：出错的一端只能以停止、离开或连接结束来表示，没有记录原因。
- 流量控制、SETTINGS 的内容、优先级、并发流数限制、服务器推送没有写入执行。去掉这些限制只会多出执行，所以「永远不会」一类结论对遵守它们的执行仍然成立；「仍可能」一类结论没有检查它们。
- `OverU` 是动作终止的充分条件，没有证明必要。`OpenU` 只说明有一种合法的继续，没有活性或公平性结论。
- 消息的语法（伪头部、`content-length` 与正文长度等）不是执行的条件。不合法的消息也会有执行，是否合法由 `HFH2Message` 判断。
- RST_STREAM 与 GOAWAY 的错误码没有用来区分结束的原因。
- 代理决定响应时一次确定全部内容；流式生成不在本轮。
- 只有 H2→H1。HTTP/2 上游与 HTTP/3 不在本轮。
- 没有发现需要修正的协议语义。
