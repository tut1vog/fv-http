# HF-X-I：HTTP/1.1 双端执行与通信历史（HFX01–HFX10）

> 第一次评审（2026-12-28）确认了方向与 HFX10 的核心目标，要求先整改三项再复审。整改见第八节，同日定向复审通过，事件接口可供其他研究线使用。

本轮给 HTTP/1.1 连接建立一条**可组合的通信执行历史**：从 HF 已有的双端步骤出发，把每一步记成一个事件，再从事件中读出每条请求、每个响应的来龙去脉。HF 的协议定义没有改动，HF-M2 的验收结论不受影响。

结论分三句：

1. 基础执行 `HFXRun.XRun` 的每一步都是 `HFConn.JStep`，而且就是事件所指的那个动作（`HFXRun.xstep_jstep`、`HFXEvents.xrun_authentic`）。它不要求 `HFMulti.Steady`，也不附带任何关于「客户端应该读到什么」的条件。去掉事件得到原来的运行，原来的每条运行都能补上事件。
2. 在以指定客户端响应读取事件结束的执行上，额外满足 `HXTail.TailRun` 的五个条件，即可重新建立 HS610 的条件性结论。这不等于在任意执行上与原定理等价。原定理 `HSConverge.dom_range_noviol_step` 除执行域与候选的两项条件外有十八项前提，其中十四项从这条执行推出，两项由定义成立，两项因证明重新组织而不再需要（第五节）。
3. 保留下来的条件逐项列出了原因。`HCCI(strip)`、`Agree` 不在本轮范围内，仍由 HS 线负责。

核心文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAssoc HFAuth HFAuthority HFCacheAdmission HFCacheAge HFCacheAgeEx HFCacheAgeFresh HFCacheAgeServe HFCacheAudit HFCacheCompletion HFCacheDuties HFCacheInstant HFCacheInstantGenerate HFCacheInstantUpdate HFCacheMutation HFCachePolicy HFCachePolicyEx HFCachePolicyStore HFCachePolicyUse HFCachePolicyWire HFCacheRange HFCacheRangeEx HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheRangeUnion HFCacheReceipt HFCacheReceiptDecision HFCacheReceiptGenerate HFCacheReceiptServe HFCacheReview HFCacheStatusDelivery HFCacheStorage HFCacheValidate HFCacheValidateDate HFCacheValidateEx HFCacheValidateRequest HFCacheValidateUpdate HFCheck HFClient HFClientConn HFClientRead HFClientStream HFConditional HFConditionalDate HFConditionalDateEx HFConditionalInstant HFConformance HFConn HFConnEx HFContext HFCoreAudit HFCoreCompletion HFCut HFCutEx HFDecode HFDeployment HFDesigner HFDirectTunnel HFDirectTunnelEx HFDrainHistory HFDrainQueue HFDuplex HFDuplexEx HFEndAudit HFEndCompletion HFErrata HFExact HFExchange HFExpect HFExpectConn HFExpectConnEx HFExpectEx HFExtension HFExternal HFExternalChecks HFField HFFieldPolicyDate HFFieldPolicyMeaning HFFieldPolicyRepresentation HFFieldPolicyRoute HFFieldPolicySyntax HFFlow HFFlowEx HFGatewayHost HFGatewayProjection HFGenerate HFGiven HFGoaway HFH1Channel HFH1CloseAudit HFH1CodingRegistry HFH1CoverageLifecycle HFH1CoverageSyntax HFH1CoverageTransfer HFH1CoverageWire HFH1Detail HFH1DetailEnvelope HFH1DetailEx HFH1DetailMime HFH1DetailTransfer HFH1DetailTransport HFH1DuplexPolicy HFH1FieldTiming HFH1Lifetime HFH1MimeDate HFH1PersistenceReview HFH1PersistenceReviewEx HFH1Receive HFH1Recovery HFH1Routing HFH1Sections HFH1SyntaxReview HFH1TransferEnd HFH1TransferReview HFH1TransferUse HFH2Audit HFH2AuditEx HFH2AuditSession HFH2Compression HFH2Control HFH2ControlSettings HFH2ControlSync HFH2ControlUse HFH2Credit HFH2DebtHistory HFH2DetailCodes HFH2DetailExamples HFH2DetailFlow HFH2DetailStack HFH2DetailWire HFH2Early HFH2Effects HFH2Envelope HFH2EnvelopeSignals HFH2EnvelopeTLS HFH2Examples HFH2Fields HFH2FlowHistory HFH2FrameCompletion HFH2Frames HFH2Hop HFH2Message HFH2MessageCompletion HFH2Push HFH2Recovery HFH2SendAudit HFH2StartCompletion HFH2State HFH2StateErrors HFH2StateEx HFH2StateFlow HFH2Tunnel HFH3Adapt HFH3Audit HFH3AuditControl HFH3BaseResume HFH3CancelWire HFH3Control HFH3ControlEx HFH3ControlSettings HFH3ControlWire HFH3Delivery HFH3Examples HFH3ExtensionUse HFH3Fields HFH3FrameUse HFH3Frames HFH3Lifecycle HFH3Message HFH3PushChecked HFH3PushOrder HFH3RequestPath HFH3Resumption HFH3Session HFH3SessionEarly HFH3SessionPolicy HFH3Shutdown HFH3SignalPolicy HFH3StopDelivery HFH3Transition HFH3TransitionEx HFH3TransitionPolicy HFH3Transport HFH3TunnelEx HFHpack HFHpackAudit HFHpackControl HFHpackEx HFHpackFold HFHpackLimits HFHpackReplay HFHpackTable HFHpackWire HFIncr HFIngress HFIngressChecked HFIngressCheckedEx HFIngressDecision HFIngressDecisionEx HFIngressDecisionLegacy HFIngressDecisionRun HFIngressEx HFIngressExpect HFIngressExpectEx HFIngressJoint HFIngressJointEx HFIngressLines HFIngressLinesEx HFIngressResponse HFIngressReuse HFIngressReuseEx HFIngressReview HFIngressReviewEx HFIngressRun HFIngressSwitch HFIngressSwitchEx HFIngressTotal HFIngressTransaction HFIngressTransactionEx HFInterimSeries HFInterleave HFInterleaveEx HFJoinedRelay HFJoinedRelayEx HFLengthPolicy HFLife HFLimits HFLookup HFMedia HFMessage HFMethod HFMethodsAudit HFMethodsCompletion HFMulti HFMultiEx HFMultipart HFMultiplexPolicy HFNegotiate HFNegotiated HFOctets HFOrigin HFOriginInstant HFPartial HFPercent HFPersist HFPipe HFPositions HFPositionsEx HFPrivacy HFProcessing HFProcessingDate HFProcessingDateEx HFProxy HFProxyExpect HFProxyExpectEx HFProxyRun HFProxyRunEx HFQpackAudit HFQpackBridge HFQpackCompletion HFQpackDecode HFQpackEx HFQpackInput HFQpackSection HFQpackState HFQpackTable HFQpackTransit HFQpackWire HFReceive HFRegisteredDate HFRegistry HFRegress HFRelay HFRelayConflict HFRelayFlow HFRelayFlowEx HFRelayPartial HFRelayScope HFRenegotiate HFRenegotiateEx HFRepr HFRequestFields HFRequestPolicy HFRequestPolicyFields HFResource HFResponseFields HFResponsePolicy HFResponsePolicyEx HFResponsePolicyRange HFResponsePolicyStatus HFReviewCompose HFRole HFRoles HFRouted HFSend HFSeq HFServerConn HFServerInterim HFServerRead HFStatus HFSwitch HFSwitchEx HFSwitchJoin HFSwitchJoinEx HFSwitchPath HFSyntax HFTarget HFTargetUri HFTrailer HFTrailerRelay HFTranslateContent HFTranslateEx HFTranslateFields HFTranslateIngress HFTranslateLedger HFTranslateLength HFTranslateMarks HFTranslateQueue HFTranslateQueueEx HFTranslateTarget HFTranslateTrailers HFTranslateTunnel HFTranslateTunnelEx HFTrip HFTunnelLink HFTunnelLinkEx HFTurn HFUri HFValidator HFVary HFVersion HFVia HFWaits HFWebTarget HFXEvents HFXInst HFXRun = 6260 -->：

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFXRun.v` | HFX02、HFX07 | 事件 `xev`、带事件的执行 `XRun`、擦除、提升、前缀 |
| `theories/HFXEvents.v` | HFX02 | 事件的真实性，以及旧定义允许的三类错误标签 |
| `theories/HFXInst.v` | HFX03–HFX06 | 请求与响应的实例记录、提前响应、连接级事件 |
| `theories/HXRead.v` | HFX08 | 适配：与 `SOFour.JTr`、`SORead.STRun`、`HSClose.JPathG`、响应区间的关系 |
| `theories/HXTail.v` | HFX09 | 适配：从一条执行推出 HS610 的前提 |
| `theories/HXEx.v` | HFX09 | 两条见证执行 |

前三个文件是执行层，以 `HF` 开头，因此受 `scripts/hf-imports.py` 检查：它们的全部依赖都在 RFC 层，不含任何安全定义。面向 HS 的转换放在以 `HX` 开头的三个文件里，执行层不依赖它们。六个文件的 158 条结论都不含公理。

## 一、已有执行语义的盘点（HFX01）

| 已有定义 | 记录了什么 | 缺什么 | 本轮的处理 |
| --- | --- | --- | --- |
| `HFConn.JRun` | 双端状态的可达性 | 经过了哪些步骤 | 作为基础，`XRun` 的每一步都是它的一步 |
| `HFMulti.Steady` | `JRun` 加上「服务器完成的组数不超过客户端已开始的请求数」 | 不满足该条件的执行 | 不作准入条件，改为执行上的谓词 `HXRead.SteadyT` |
| `SORead.STRun` | `Steady` 运行上的客户端读取区间 | 请求、服务器一侧、非 `Steady` 的执行 | 与 `XRun` 加 `SteadyT` 互相转换 |
| `SOFour.JTr` | 任意运行上的读取区间与状态对 | 服务器一侧的事件 | 与 `XRun` 双向转换，并保持逐步状态和原标签 |
| `HSClose.JPathG` | 服务器经过的状态 | 客户端一侧的事件 | 每条路径都是某条 `XRun` 的服务器状态 |
| `SOEvent.TRun` | 单个服务器的事件 | 对端 | 不复用：它依赖安全研究线的历史定义 |
| `HFSwitch.GRun` | 协议切换之后的字节 | 不属于 HTTP/1.1 部分 | 未接，留给后续阶段 |
| `RTSys.Exec`、`RefH2Origin` | 中继与 HTTP/2 起源端 | 各自的领域 | 未接，属于 HF-X 后续阶段 |

## 二、带事件的执行（HFX02、HFX07）

事件共二十一种，客户端九种，服务器十二种。每个事件带着它发生时的编号与字节区间，例如 `XcRead i r a e fin m` 表示客户端把输入的 `[a, e)` 读成响应 `r` 并记在请求 `i` 名下。事件里的编号和区间不是自由填写的字段：`HFXRun.xfacts` 要求它们等于执行这一步时双端状态给出的值。

**事件就是动作。** 一步（`HFXRun.EventStep`，即 `XStep`）由三部分组成：事件所指动作的全部原始条件在当前状态成立（`HFXRun.Occurs`），新状态是事件的效果（`xapply`），编号与区间正确（`xfacts`）。定义里没有「某个 `JStep` 恰好得到同样的状态」这一说法，`JStep` 是推出来的，而且用的正是事件所指的那条规则。二十一种事件逐一对应如下，没有默认放行的分支。

| 事件 | HF 规则 | 除共同条件外，当前状态必须满足 |
| --- | --- | --- |
| `XcArrive` | `K_arrive` | 输入未结束，客户端未关闭 |
| `XcEnd` | `K_end` | 输入未结束，且看到的结束方式不是「未结束」 |
| `XcStart` | `K_start` | 可发送、上一条已写完、输入未结束；文本是该请求的合法写法；持久连接的字段要求；没有等待的请求时输入为空 |
| `XcWrite` | `K_write` | 仍在读，写出的是待写字节的开头 |
| `XcRead` | `K_interim`、`K_final` | 仍在读，有等待的请求，客户端对这段输入的判定就是读出这条响应并剩下这些字节；是否最后一条、之后的模式都由规则给出 |
| `XcSkip` | `K_skip` | 仍在读，有等待的请求，客户端对这段输入的判定是拒绝，且被越过的确实是一条这个状态码的响应 |
| `XcExtra` | `K_extra` | 仍在读，没有等待的请求，处理无主字节的规则允许丢弃 |
| `XcQuiet` | `K_quiet` | 仍可发送 |
| `XcClose` | `K_close` | 规则本身没有条件 |
| `XsArrive` | `W_arrive` | 输入未结束，连接未拆除 |
| `XsEnd` | `W_end` | 同 `XcEnd` |
| `XsTake` | `W_take` | 可写，读取规则 `Reads1` 给出的正是这个日志条目与剩余字节，且 `Ends` 成立 |
| `XsHead` | `W_pass`（`R1_head`） | 可写，处于读取状态，输入开头是这条请求的头部 |
| `XsDrop` | `W_pass`（`R1_drop`） | 可写，正等着这条请求的正文 |
| `XsPass` | `W_pass`（`R1_passed`、`R1_halt`） | 可写；或者越过一条已拒绝请求的全部字节并继续读，或者一个字节也不越过并停止读取 |
| `XsAnswer` | `W_answer` | 该规则的全部条件，对象是事件里的响应与关闭标志 |
| `XsSwitch` | `W_switch` | 该规则的全部条件 |
| `XsEarly` | `W_early` | 该规则的全部条件 |
| `XsWrite` | `W_write` | 写侧未关闭，写出的是待写字节的开头 |
| `XsShut` | `W_shut` | 连接未拆除 |
| `XsGone` | `W_gone` | 写侧已关闭 |

共同条件是 `JStep` 对两端的要求：收到的是对端已写出的开头，看到的结束是对端造成的。

**真实性。** `HFXEvents.Authentic c d t1 e` 表示：在前段 `t1` 到达的状态上，事件 `e` 所指动作的条件对 `e` 携带的数据成立。`HFXEvents.xrun_authentic` 证明执行里的每个事件都满足它，`HFXEvents.authentic_xrun` 证明反过来，由这样的事件组成的序列就是执行。这里不声称一步只有一个事件：如果 HF 在同一状态允许两个效果相同的动作，记哪一个都可以，因为那个动作的条件确实成立。

这两条定理与执行的定义共用 `Occurs`，所以它们本身不能证明 `Occurs` 对 RFC 的解释正确。这部分由三件事承担：`xstep_jstep` 与 `xlift` 给出的和原 HF 规则的对应、下面的反例回归、对条件表的人工审查。

**旧定义允许的错误标签。** 评审前的定义保留为 `HFXEvents.LooseStep`，下面三类都在可达状态上用 Rocq 确认确实存在，并证明新定义排除了它们。

| 错误标签 | 旧定义下的见证 | 新定义下的定理 |
| --- | --- | --- |
| 把读取头部记成「越过零个字节」 | `loose_pass` | `pass_event`、`pass_not_head` |
| 把空写记成「越过一条 100 响应」，而客户端没有收到任何字节 | `loose_skip` | `skip_event`、`skip_needs_input` |
| 把空写记成「看到输入结束」，而输入仍未结束 | `loose_end_client`、`loose_end_server` | `end_event`、`end_event_server` |

`HFXEvents.no_false_event` 把三者合在一起，对任意执行成立。

- `HFXRun.xrun_jrun`：去掉事件就是 HF 的运行。
- `HFXRun.xlift`、`HFXRun.xlift_from`：HF 的每条运行都有事件，并且可以接在已给定的前段之后，前段的事件保持不变。
- `HXRead.jtr_xrun`：提升保留具体路径，不只是终点。给定一条带标签、带状态对的运行，存在一条执行，标签与逐步状态都与它相同。
- `HFXRun.xrun_state`：事件序列决定状态。
- `HFXRun.xrun_split`：执行的前段仍是执行，余下部分从它的终点出发。
- `HFXInst.prefix_events`：从事件逐个读出的任何记录，执行变长时只会在末尾增加。

## 三、消息实例（HFX03–HFX06）

「生成了什么」与「读到了什么」是两张互相独立的表，定义里没有声称它们一致。内容相同、同一实例、归属正确是三件事，一致性由定理给出（第四节），也有不一致的执行。

**请求。** `begun` 记录客户端开始的请求，`takes` 记录服务器从输入里取走了什么。`begun_sent`、`takes_log` 说明它们与状态一致。各阶段如下。

| 阶段 | 在执行上怎样看出 |
| --- | --- |
| 开始 | 事件 `XcStart` |
| 发送完 | `HFXInst.SentWhole`：文本末尾已在客户端写出的字节之内 |
| 头部被读 | 事件 `XsHead`（服务器分两步读的时候才有） |
| 被消费 | `XsTake` 的区间 |
| 被提交 | `HFXInst.Committed`：日志里是 `Took` |
| 被放弃 | 事件 `XsDrop`，或客户端关闭时还没有发送完 |

请求可以停在任何一步。`dropped_not_taken` 说明服务器放弃之后，这条请求和以后的请求都不会再被提交；`closed_unsent` 说明客户端关闭时没有发完的请求永远不会发完。**消费与提交在 HF 里是同一步**（`HFServerConn.W_take`），本轮没有把它拆开，拆开等于修改协议语义。

**响应。** `gens` 记录服务器生成的每一条响应：所属的组、组内次序、内容、文本、在输出中的起点。`gens_layout` 在任意执行上成立：这些实例的次序就是服务器状态里的各组，文本首尾相接正好是已写出与待写出的字节。`gens_one` 说明两个实例不会占据同一位置。

**提前响应。** `W_early` 生成的响应先放在 `s_pre`，请求回答之后并入 `s_said`。`early_kept` 说明这前后是同一个实例：编号、组、次序与起点不变，也没有别的实例占它的位置。`answer_new` 说明回答请求时只生成次序在它们之后的响应。`early_no_entry` 说明提前响应出现时，服务器还没有取走这条请求。`HXEx.early_run` 是一条具体执行：先写 100，再读正文，再回答 200，全程恰好两个实例。

**连接级事件。** 连接自己的 408 在日志里占一个编号，但它不是对任何请求的回答：`idled_alone` 说明这个编号上的请求从未被提交，此后服务器也不再取走任何输入。停止读取后剩下的字节只增不减，没有用途（服务器 `halted_rest`、客户端 `over_rest`）。

## 四、与已有观察的连接（HFX08）

- `xrun_strun`、`strun_xrun`：`STRun` 就是满足 `SteadyT` 的执行。
- `steady_begun`、`begun_steady`：`SteadyT` 的全部内容是一件事，即连接自己的 408 在客户端开始同编号的请求**之后**才生成。没有这种 408 的执行自动满足它（`steady_taken`）。
- `read_gen`：客户端在请求 `i` 名下读到的第 `n` 条响应，区间恰好是服务器在第 `i` 组生成的第 `n` 个实例的区间。前提是 `SteadyT`、`HFMulti.Framings` 与 `reads`。
- `cross_apart`：去掉 `SteadyT`，上一条不成立。服务器的 408 先于请求发出，客户端丢掉它的前一部分，开始请求，再把余下的字节当成回答。执行里记录的读取区间不是任何一个生成实例的区间。这条执行用的是宽松档的客户端（`HSIdle.cl_lax`）。它说明基础执行没有预设归属正确。

## 五、应用于 HS610（HFX09、HFX10）

`HXTail.tail_facts` 的形状是：

```
XRun t，最后一个事件是客户端读取第 i 条响应，TailRun t
  ⇒ 存在前段 t0，使得
     客户端读取事实(t0, t) ∧ 服务器写出事实(t) ∧ 布局事实(t)
```

`HXTail.tail_run_noviol` 在满足 `TailRun` 的执行上排除 `HCCv1.Viol`，状态表用的是 `stab t`，即这条执行生成的响应实例算出的表。`HXTail.tail_run_noviol_dom` 是在 HS610 的域 `HSFinal.DomRange` 上的同一结论。`HXTail.tail_run_noviol_own` 进一步把域里的服务器路径取成这条执行自己的 `spath t`。

适用范围要说准确：**在以指定客户端响应读取事件结束的执行上，额外满足 `TailRun` 的五个条件，即可重新建立 HS610 的条件性结论。** 原定理允许客户端在读取之后再做别的步骤，这里要求读取就是最后一个事件，所以两者不等价。

### 十八项前提各自的去向

下面逐项对照 `HSConverge.dom_range_noviol_step` 中执行域以外的十八项运行前提。

**从执行推出的十四项。**

| 原前提 | 怎样推出 |
| --- | --- |
| `STRun c d l0 (k0, s0)` | 由前段 `t0` 给出，其中的 `Steady` 部分用到 `tr_begun` |
| `STExt … (k0, s0) (k, s)` | 由最后一步给出 |
| `reads k0` | 由最后一步是读取推出 |
| `Framings k0 s0` | 由 `TailRun` 推出 |
| `i <= c_owner k0` | 由读取事件的编号推出，且是等式 |
| `i <= s_done s0`、`S i = s_done s` | 由客户端读到了第 `i` 组推出 |
| `vgroups s0 = vgroups s` | 最后一步不改变服务器 |
| `i = length (ir_of k s)`、`i < length (iw_of k)` | 推出 |
| `length (got_of i (c_got k)) = 1`、`ic_ev l = cpre ++ [(i, sp)]` | 推出 |
| `nth_error sts n = Some (sp, 408)` | 由读取区间等于生成区间推出 |
| 较早记录与状态表各行的对应 | 由 `read_gen` 推出 |

**由定义成立的两项。** `l = l0 ++ ls` 与 `ic_ev l0 = cpre`：标签和较早的记录直接取自这条执行，不再是单独给出的参数。

**不再需要的两项。** `ServerLayout meth s ts sts` 与文本非空（`Forall (fun t => t <> []) ts`）。它们没有被推出，而是证明重新组织之后用不到了：状态表 `stab t` 由 `gens t` 算出，`stab_table` 说明它就是 `HSLayout.table_of`。原来全连接共用一个方法 `meth` 的限制随之消失。

HS516 手写的状态表 `HSAfter.sts_after` 现在由执行算出：`HXEx.after_run` 说明 `stab t = sts_after`，并且这条执行满足定理的全部条件，所以定理不是空的。`HXEx.after_run_noviol` 是定理在它上面的实例，结论与 `HSConverge.after_noviol_step` 相同。

### 保留了什么，为什么

| 条件 | 性质 | 保留的原因 |
| --- | --- | --- |
| 第 `i` 项日志是连接自己的 408，最后一个事件是客户端读它 | 执行范围 | 定理讨论的就是这类执行 |
| `tr_took`：此前的日志都是已提交的请求 | 执行范围 | 非 408 的连接级拒绝仍是 HS-VI 的未决问题 |
| `tr_head`：第 `i` 条请求不是 HEAD | 协议事实不足 | 这是独立的 HEAD 分帧差异：408 按没有读到的请求来分帧，对 HEAD 请求两端会对正文有无看法不同；`Framings` 只剩这一处需要假设 |
| `tr_begun`：408 在请求 `i` 开始之后生成 | 因果顺序 | 现有的归属证明依赖它。去掉它的反例 `cross_apart` 用的是宽松档客户端，在 `DomRange` 内是否必需**尚未判定**，这与 HS 线登记的「`DomRange ⇒ Steady` 未判定」是同一个问题。它交给 HS 线，在同一条具体执行上研究 `DomRange ∧ XRun(t) ⇒ GenAfterBegun(t, i)`；没有把它加进域里 |
| `tr_whole`：客户端看到连接结束时，服务器没有未写出的字节 | 执行范围 | 只影响以关闭连接定界的响应：HF 允许服务器写到一半就关闭，此时客户端读到的是截短的响应，区间与生成的实例不同。带长度的 408 不受影响，但定理没有按定界方式分开陈述。要点是「已生成的完整响应」不等于「已写出的完整响应」 |
| 状态码不小于 100 | 域 | 由 `DomRange` 给出 |
| `ig o = gtab ++ [(sp, None)]` 等观察等式 | 观察的定义 | 属于 HS 线的观察构造；其中 `gtab` 由 HS 的 `HSPre.resolves_pre_run` 给出 |
| `RHccI.HCCI qok (strip …)`、`RResp5.Agree` | 候选的性质 | 不在本轮范围 |

`DomRange` 的服务器路径 `ss` 是独立参数，它的定义没有改动。`tail_run_noviol_dom` 对任意 `ss` 成立，因为用到的只有末状态的状态码。`tail_run_noviol_own` 是 `ss := spath t` 的推论，不留独立的路径。这个域条件可以直接从执行得到：`HXTail.own_dom_range` 说明，只要限额、拒绝时的条目、两端的合规档位与状态码范围符合要求，`DomRange c d b (spath t)` 就成立；它依赖的 `HXRead.xrun_path` 说明任意执行的服务器状态都是一条 `JPathG` 路径。HS516 的执行满足它（`HXEx.after_run`），`HXEx.after_run_noviol` 已改用这个推论。

### 按验收标准核对

HFX10 要求「至少实际替换掉 HS 现有的一部分手工证据」。被替换的是两条分开给出的带标签运行、手写的状态表、单一方法的布局前提，以及记录与状态表的对应关系。没有证明 `HCCI(strip)`、`Agree` 或 HS 主命题，本轮也不要求。

## 六、限制

- 只覆盖一条 HTTP/1.1 连接的两端。协议切换之后的字节、代理与 HTTP/2、HTTP/3 不在内。
- 读取与生成一致的定理需要客户端仍在 `reads`，最后一条响应单独处理。客户端已关闭的任意执行没有一般结论。
- 没有扩大 `HSFinal.DomRange`，也没有判定 `DomRange` 是否蕴涵 `Steady`。
- `tr_whole` 在不满足时会怎样，这里只有上面的说明，没有构造见证。「已生成」「已写出一部分」「已写完」的分别定义与见证（评审意见 HFX-F04）已由 HF-X-II 完成，见 [`hf-x-ii-v1.md`](hf-x-ii-v1.md) 第五节。
- 本轮没有发现需要修正的协议语义，因此没有单独登记的语义变更。

## 七、供其他研究线使用的接口

| 需要的事实 | 接口 |
| --- | --- |
| 不带 `Steady` 的事件执行 | `HFXRun.XRun`、`HFXRun.xlift` |
| 服务器一侧的请求读取记录，不依赖客户端归档 | `HFXInst.takes`、`HFXInst.takes_log` |
| 没有读完与被放弃的请求 | 事件 `XsHead`、`XsDrop`，`HFXInst.dropped_not_taken` |
| 响应实例跨提前响应的身份 | `HFXInst.gens`、`HFXInst.early_kept` |
| 读取区间与生成区间一致 | `HXRead.read_gen` |
| 以连接自己的 408 结尾的执行 | `HXTail.tail_facts` |
| 某个事件确实发生、发生时的条件 | `HFXEvents.xrun_authentic` |
| 执行自己的服务器路径 | `HXRead.spath`、`HXRead.xrun_path` |

## 八、第一次评审的整改

| 意见 | 处理 |
| --- | --- |
| HFX-F01：事件标签与实际动作没有绑定 | 重写 `XStep`，二十一种事件都带上所指动作的全部条件；三类错误标签在旧定义下确认存在，在新定义下证明不可能（第二节） |
| HFX-F02：缺少历史真实性定理 | `HFXEvents.xrun_authentic` 及其逆命题；「一一对应」改为「双向转换并保持逐步状态和原标签」 |
| HFX-F03：HS610 的范围与表述 | 范围改为准确说法；推出、由定义成立与不再需要的前提分开列出；补上使用 `spath t` 的推论（第五节） |
| HFX-F04：生成、写出与读取的区别 | 按复审裁决由 HF-X-II 优先完成 |

原有的下游结论在新定义下全部重新证明，陈述没有减弱。
