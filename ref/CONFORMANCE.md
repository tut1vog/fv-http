# REF 与 HF 最终入口的逐条对照

本文件回答 REF-F02：参考程序的每一次执行满足 HF 的哪些最终入口。依据是[角色入口清单](../docs/hf-role-entry.md)，清单中的每个名字在下文各有一个判定。`scripts/check-ref.sh` 检查清单没有漏项，并把下文引用的 REF 定理交给 Rocq 核对。证明之外的部分见[可信边界](TRUST.md)。

## 总定理

[RefHFConforms](../theories/RefHFConforms.v) 的 `ref_conforms` 对每个执行 `e` 证明：

```text
RefExec e -> Supported e -> EnvOK W ch o e -> HFConforms W ch o e
```

- `RefExec` 是一个连接控制器从启动开始的任意运行。对端可以发来任意字节，任意切分、延迟和中断，写出也可以只完成一部分。五种执行为 HTTP/1.1 源站、客户端、代理，以及 HTTP/2 和 HTTP/3 的双端。提取的程序运行的就是这些控制器。
- `Supported` 对 HTTP/1.1 恒真，没有任何输入被排除。HTTP/2 和 HTTP/3 要求控制器尚未放弃连接。遇到不支持的输入，控制器放弃连接。`unsupported` 证明这之后不再产生任何动作，此前发出的内容仍然有序合规。
- `EnvOK` 是程序看不到、只能依赖的事实。明文客户端需要连接确实通向目标源站（`HFAuthority.Located`）。HTTP/3 需要握手验证过的证书覆盖该源站（`HFAuthority.Verified`）。HTTP/1.1 源站和代理不需要环境假设。
- `HFConforms` 按角色合取下文标为“已证”的主要入口。少数结论没有放进 `HFConforms`，由单独的定理给出，表中写明定理名。

结论说的是安全性质，即做过的事都合规。它不保证任意对端下都能完成交换。各支持域内的进展另有定理，见 [README](README.md)。

## 判定的含义

| 判定 | 含义 |
| --- | --- |
| 已证 | 对任意执行成立，定理的结论使用该入口本身，或者使用经 HF 定理推出它的更强条件 |
| 部分 | 已证明一部分，缺少的部分写在说明里 |
| 未证 | 义务适用，程序按此编写，但没有定理 |
| 不适用 | 程序不提供这个功能，或者任何执行都不会触发这条义务 |
| 环境 | 由部署或传输层提供，见[可信边界](TRUST.md) |

## 1. 各角色共用部分

### 1.1 HTTP/1.1

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFIngressDecision.decision` | 已证 | 源站对任意输入由 `RefIngress.verdict_decided` 给出，代理下游由 `RefProxy.proxy_read_checked` 给出。被接受的请求另满足 `HFIngressLines.lines_checked` |
| `HFIngressTransaction.session` | 部分 | 源站的任意执行由 `RefConform.server_running` 给出。代理下游没有给出这个形式，由 `HFServerConn.SRun` 和每条请求的裁决约束 |
| `HFLimits.RfcRefusalPath` | 部分 | 源站由 `RefConform.server_running` 给出，拒绝之后的路径见 `RefConform.refused_path`。代理的拒绝状态码来自同一个读取函数，没有整条路径的定理 |
| `HFClientRead.ClientSays` | 已证 | 客户端的每步读取包含在 `HFPipe.PRun` 中，见 `RefUser.user_paced`。代理上游见 `RefProxy.proxy_back` |
| `HFIngressResponse.fatal_header` | 已证 | 客户端见 `RefHFExtras.fatal_undelivered`，分帧无法恢复的响应及其后的内容都不会交付 |
| `HFH1Receive.after_request` | 已证 | `RefEndpoint.serve_checked`、`RefProxy.proxy_read_checked` |
| `HFH1Receive.after_response`、`HFH1DuplexPolicy.processed`、`HFH1DuplexPolicy.fault_blocks_reuse` | 已证 | 客户端见 `RefEndpoint.poll_checked`、`RefEndpoint.poll_no_reuse`。代理对这类响应返回 502，每条上游连接只用一次 |
| `HFH1Receive.record_end` | 未证 | 客户端把中断的响应报告为不完整并以失败退出，HF 的记录与关闭动作没有映射到事件上 |
| `HFClientConn.KRun` | 已证 | `RefUser.user_paced`、`RefRelay.relays_up` |
| `HFServerConn.SRun` | 已证 | `RefConform.server_running`、`RefRelay.relays_down` |
| `HFH1Lifetime.client_lifetime` | 部分 | 客户端见 `RefUserLife.user_life`。代理的上游连接没有给出，每条连接只发一条请求 |
| `HFH1Lifetime.server_lifetime` | 部分 | 源站见 `RefConform.server_running` 和 `RefConform.server_last`。代理下游没有给出，复用条件见 `RefProxy.proxy_persistent` |
| `HFPipe.MayProcess` | 部分 | 源站逐条处理，见 `RefConform.server_running`。代理同样逐条处理，由控制器的顺序保证，没有单独的定理 |
| `HFPipe.Pace` | 已证 | `RefUser.user_paced` 的 `HFPipe.PRun` 每步都含 `HFPipe.Pace` 的 Should 级 |
| `HFPipe.RetryPlan` | 不适用 | 三个角色都不重试 |
| `HFClientStream.exchange` | 已证 | `RefUserSend.client_exchange`，范围是单条请求，带 Expect 时程序只接受单条 |
| `HFExpectConn.EPath` | 部分 | 100、提前拒绝和最终响应由 `RefConform.server_running` 的会话约束，会话要求期待继续的请求得到处理。没有整理成 `EPath` 的状态序列。代理用最终的 417 回答期待，见 `RefProxy.proxy_early_ok` |

### 1.2 HTTP/2

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFH2StartCompletion.start` | 未证 | 程序使用明文先验知识。连接前言由 `RefH2Conform.mux_conforms` 证明，方案与源站的关系在 `EnvOK` 中。没有推出 `start` 本身 |
| `HFH2EnvelopeTLS.basic`、`HFH2EnvelopeTLS.origin_reuse` | 不适用 | 不提供 TLS，一条连接只用于一个源站 |
| `HFH2Frames.step`、`HFH2AuditSession.run`、`HFH2AuditSession.session_exchange` | 已证 | `RefH2Conform.mux_conforms`，每条消息的交换见 `RefH2Watch.over_exchange`、`RefH2Watch.over_session` |
| `HFH2Push.send_promise` | 不适用 | 服务端不推送 |
| `HFH2Push.receive_slot`、`HFH2Push.receive`、`HFH2Push.delivery` | 不适用 | 客户端不支持推送，也没有发送 `ENABLE_PUSH=0`。服务端推送时控制器放弃连接，属于支持域之外 |
| `HFH2DebtHistory.sender_complies` | 已证 | `RefH2Conform.mux_conforms` 的 `h2_flow`，另见 `RefH2Watch.kept_flow` |
| `HFHpackAudit.run`、`HFH2Compression.transition` | 已证 | `RefH2Watch.kept_table`、`RefH2Watch.kept_settings` |
| `HFHpackLimits.accepts` | 未证 | 没有把整数与字符串的上限映射到这个入口 |
| `HFH2Fields.send`、`HFH2Fields.valid` | 已证 | `RefH2Message.section_sent`、`RefH2Message.requested_ok`、`RefH2Message.responded_ok` |
| `HFH2Push.truthful` | 不适用 | 程序不发 GOAWAY。放弃连接时直接关闭 TCP，没有执行 RFC 9113 §5.4.1 先发 GOAWAY 的建议 |
| `HFH2Early.initiate`、`HFH2Early.via` | 不适用 | 没有早期数据 |

服务端对对端 SETTINGS 和 PING 的答复顺序见 `RefH2Watch.kept_answers`。

### 1.3 HTTP/3

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFH3Session.request_on` | 已证 | `RefHFConforms.ref_conforms` 的客户端部分，来自 `EnvOK` |
| `HFH3Session.established` | 部分 | `RefH3Conform.control_right` 对每一侧给出组成它的 `HFH3Session.sender_start`，没有写成双端合并的形式 |
| `HFH3Control.transition`、`HFH3Resumption.compliant`、`HFH3BaseResume.base_ok` | 已证 | `RefH3Conform.control_right`、`RefH3Conform.defaults_ok`。双方只使用默认设置，也不恢复会话 |
| `HFH3Audit.completed_set`、`HFH3RequestPath.finished_message` | 已证 | `RefH3Conform.h3_conforms` |
| `HFH3PushChecked.reply`、`HFH3PushChecked.fulfilled`、`HFH3Audit.matched_push` | 不适用 | 服务端不推送，客户端不发 MAX_PUSH_ID，对端因此无权推送 |
| `HFH3Audit.observed`、`HFH3Audit.trace` | 已证 | `RefH3Audit.rows_audited`，包含在 `RefH3Conform.h3_conforms` 中 |
| `HFQpackTransit.history` | 未证 | 动态表容量为零，双方不发编码器指令，历史只有静态表引用。没有推出这个入口 |
| `HFH3SignalPolicy.immediate`、`HFH3SignalPolicy.reactive`、`HFH3SignalPolicy.resumed` | 不适用 | 程序不发复位和停止信号。收到对端的信号时关闭连接 |
| `HFGoaway.send`、`HFGoaway.history`、`HFH3Session.advance_notice` | 不适用 | 程序不发 GOAWAY。客户端在全部请求得到回答后用 `H3_NO_ERROR` 关闭，见 `RefH3Conform.h3_closes` |
| `HFH3SessionEarly.early`、`HFH3SessionEarly.permitted`、`HFH3SessionEarly.restart` | 不适用 | 没有早期数据 |
| `HFMultiplexPolicy.client_advice`、`HFMultiplexPolicy.server_advice` | 未证 | 两种协议的服务端都不主动关闭正常连接，客户端完成任务后才关闭。这些建议没有单独的定理 |

HTTP/3 的支持域很窄，这是已知限制。控制器只接受默认内容的控制流和请求流。对端发送 QPACK 编解码流、保留类型的流或帧、其他设置或 GOAWAY 时，控制器用错误码 0x101 关闭连接。RFC 9114 §6.2.3 不允许把未知类型的单向流当作连接错误，因此程序不能作为面向一般 HTTP/3 实现的端点使用。`Supported` 排除了这些执行，`HFConforms` 对它们没有结论。

### 1.4 缓存

程序不存储响应，本节入口全部不适用：`HFCachePolicyStore.admission`、`HFCacheStorage.storage`、`HFCacheMutation.received`、`HFCacheValidate.select`、`HFCachePolicyUse.permission_to_use`、`HFCacheReceiptServe.served`、`HFCacheAudit.serve`、`HFCacheAdmission.local_hit`、`HFCacheReceiptGenerate.generating`、`HFCacheValidateUpdate.validation`、`HFCacheRangeInvalidation.event`、`HFCacheStatusDelivery.run`、`HFCacheDuties.retention`。

## 2. 客户端

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFClientStream.outgoing`、`HFClientStream.duties` | 已证 | `RefUserSend.client_sends`，写到连接上的内容恰为这条请求的若干份，见 `RefUserText.user_text` |
| `HFClient.ClientReq` | 已证 | `RefSend.build_safe_send` 用它检查定长正文。分块上传按 `HFClientStream.outgoing` 判定 |
| `HFH3Fields.request_control` | 已证 | `RefH3Message.both_exchange` |
| `HFTranslateTarget.projected` | 未证 | HTTP/2 和 HTTP/3 的 authority 取自同一个命令行参数，没有推出这个入口 |
| `HFTargetUri.Sends`、`HFRequestFields.TargetSaid` | 已证 | `RefOutbound.target_check_ok`。`HFRequestFields.TargetSaid` 对 CONNECT 以外的请求就是 `HFTargetUri.Sends` |
| `HFFieldPolicyRoute.ProperTarget`、`HFTargetUri.form_rule`、`HFH1CoverageWire.HostFrom` | 已证 | CONNECT 的目标与 Host 见 `RefHFExtras.connect_host` |
| `HFAuthority.MaySend` | 已证 | `RefHFConforms.ref_conforms`，前提是 `EnvOK` |
| `HFAuthority.AuthoritativeAnswer` | 不适用 | 程序不宣称响应是权威回答。连接具有权威性由 `RefHFConforms.ref_conforms` 给出 |
| `HFClient.MayRetry`、`HFClient.MayPerform`、`HFH2Push.unprocessed_retry`、`HFH3Shutdown.retry` | 不适用 | 不重试，不自动跟随重定向，每条请求都由用户直接发起 |
| `HFAccess.SentAuth` | 不适用 | 不发送凭据 |
| `HFReceive.Holds206` | 不适用 | 不发 Range，也不拼接部分响应 |
| `HFTrailer.TrailerUse` | 不适用 | 尾部只计数，不并入头部 |
| `HFLengthPolicy.ua_length` | 未证 | 没有内容且方法不预期内容时不发 Content-Length，由 `SenderRules.ua_cl` 构造。这是建议，没有推出这个入口 |
| `HFClient.client`、`HFAuthority.world` | 环境 | 对端是否支持分块由用户用 `--chunk` 声明，地址与证书的事实在 `EnvOK` 中 |

客户端报告的每个响应都归属正确的请求。HTTP/2 见 `RefH2Conform.mux_reports`，HTTP/3 见 `RefH3Conform.h3_reports`。

## 3. 源站

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `Spec.host_ok`、`HFFieldPolicyRoute.ProperTarget`、`HFTargetUri.form_rule` | 已证 | `RefHFExtras.accepted_target` |
| `HFTargetUri.target_of`、`HFFieldPolicyRoute.OriginAdmission` | 部分 | HTTP/1.1 由 `RefPolicy.policy_accept` 给出更细的 `HFAuthority.RouteOk`，明文连接不接受 https 目标，没有写成 `HFFieldPolicyRoute.OriginAdmission` 的布尔形式。HTTP/2 见 `RefH2Proof.service_checked`。HTTP/3 只回答与本机 authority 相同的 https 请求，见 `RefH3Conform.h3_addressed` |
| `HFExchange.Exchange` | 部分 | HTTP/1.1 的每个最终响应见 `RefDuty.final_exchange` 和 `RefConform.final_duties`，CONNECT 的成功响应见 `RefSwitch.connect_semantics`。HTTP/2 和 HTTP/3 的服务固定，只证明响应与服务定义一致，没有推出 `Exchange` |
| `HFCacheAdmission.registered_processing` | 未证 | 程序只对标准方法求值条件，此时 `HFCacheAdmission.standard_unchanged` 说明登记限制没有新增要求。没有写出合并的定理 |
| `HFRegisteredDate.processing`、`HFOriginInstant.exchange`、`HFValidator.TagsMarked` | 不适用 | 表示没有修改时间和实体标签 |
| `HFNegotiate.Negotiates` | 不适用 | 每个资源只有一种表示，不做协商 |
| `HFRepr.EncodingSent`、`HFGenerate.OriginDate`、`HFTrailer.TrailerGen` | 已证 | `RefConform.final_duties`。HTTP/2 和 HTTP/3 按没有时钟的源站配置，见 `RefH2Date.h2_no_clock`、`RefMuxPolicy.h3_no_clock` |
| `HFAccess.Challenged`、`HFAccess.AuthExchange`、`HFAccess.guard` | 不适用 | 没有受保护的资源 |
| `HFStatus.Framed` | 已证 | `RefConform.final_duties`、`RefDuty.final_exchange` |
| `HFSwitch.SwitchedOn`、`HFIngressSwitch` | 已证 | `RefSwitch.handoff_boundary`、`RefSwitch.drive_switch` |
| `HFRenegotiate.accepted` | 未证 | 新协议能履行原请求由 `RefObligations.service_open` 证明，没有写成这个入口 |
| `HFDirectTunnel.connected` | 不适用 | CONNECT 只接到内置的回显服务，不向外建立连接 |
| `HFH3SignalPolicy.origin_action` | 不适用 | 不主动取消请求 |
| `HFMethod.app`、`HFServerConn.scfg` | 已证 | 具体取值为 `RefApp.ordinary_app` 和 `RefLife.origin`，上述定理都针对它们 |

## 4. 代理

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFProxy.FwdReq`、`HFProxy.FwdResp`、`HFRoles.Duty` | 已证 | `RefProxy.proxy_forward`、`RefProxy.proxy_back`，级别为 Should。`HFRoles.Duty` 在代理角色下就是这两个定义 |
| `HFProxy.HopOk`、`HFProxy.LoopOk`、`HFProxy.ViaOk`、`HFProxy.MfOk` | 已证 | 是 `HFProxy.FwdReq` 或 `HFProxy.FwdResp` 的字段 |
| `HFRelayScope.conditions`、`HFRelayScope.preserved`、`HFProcessing.FwdKeeps` | 已证 | `RefHFExtras.conditions_kept` 和 `RefHFExtras.conditions_same` 证明条件字段与 Range 逐行不变，前提是请求没有把它们列入 Connection。不合并字段行，因此不需要较宽的 `HFRelayScope.preserved` |
| `HFField.Combines` | 不适用 | 不合并字段行 |
| `HFFieldPolicyRoute.Removed`、`HFTrailerRelay.relay_response` | 部分 | 逐跳字段的清理由 `HFProxy.HopOk` 约束。尾部全部丢弃，由 `HFProxy.FwdReq` 和 `HFProxy.FwdResp` 的尾部条件约束。没有写成这两个入口 |
| `HFRelayPartial.envelope` | 未证 | 206 按普通响应转发，正文和端到端字段不变，见 `RefProxy.proxy_back`。没有另作复查 |
| `HFH1TransferEnd.transforms` | 不适用 | 带有 chunked 以外传输编码的消息一律拒绝 |
| `HFInterleave.run` | 部分 | `RefRelay.relay_runs` 给出两侧连接的交错执行，`RefRelay.upstream_aligned` 证明每个可达状态满足 `HFInterleave.aligned`，`RefRelay.relayed_origin` 给出每个响应的来源。每条请求使用新的上游连接，而 `HFInterleave.run` 固定一条上游连接，所以没有直接推出它 |
| `HFRelayFlow.stream` | 不适用 | 收齐后转发，不边收边发 |
| `HFTranslateIngress.checked_forward`、`HFTranslateFields.converted`、`HFTranslateMarks.covers`、`HFTranslateQueue.run`、`HFTranslateLedger.audited` | 不适用 | 代理两侧都是 HTTP/1.1。`translate` 命令只转换单条消息，不属于这个角色，见下文 |
| `HFTunnelLink.joined`、`HFTranslateTunnel.relay` | 不适用 | 代理拒绝 CONNECT |
| `HFDrainHistory.audited` | 不适用 | 上游没有 GOAWAY |
| `HFProxy.proxy` | 已证 | 具体取值为 `RefProxy.gateway` |
| `HFProxyRun.pcfg` | 不适用 | 该执行关系没有使用 |

`translate` 命令在三个版本之间转换单条消息。它的结论是 `RefBridgeWire.request_conversion`、`RefBridgeWire.response_conversion` 和 `RefBridgeProgress.all_pairs`，不在 `ref_conforms` 中。

## 5. 网关

REF 不提供网关角色。本节入口全部不适用：`HFRole.GwReq`、`HFRole.GwResp`、`HFRole.Inter`、`HFGatewayHost.routed`、`HFGatewayProjection.gateway`、`HFH3SessionEarly.gateway`。

## 6. 清单中不用于判定的名字

以下名字在清单里标为仅供局部证明、回归、对照或扩展使用。REF 不用它们作合规依据：`HFServerRead.limits`、`HFServerRead.ServerSays`、`HFIngress`、`HFIngressDecisionLegacy`、`HFClientRead.MayKeep`、`HFH2FlowHistory.history`、`HFH2SendAudit.after_reduction`、`HFH2ControlSettings.allowed_data`、`HFH2EnvelopeTLS.early_request`、`HFQpackDecode.decoder_step`、`HFQpackTransit.synchronized`、`HFHpack.plain`、`HFInterimSeries.event3`、`HFH3FrameUse.push_frame`、`HFH3CancelWire.hear`、`HFCacheValidateRequest.evaluation`、`HFRegress`、`HFReviewCompose`、`HFProcessing.exec`、`HFProcessing.Processing`、`HFClient.Tries`、`HFTurn.Turn`、`HFReceive.Direct`、`HFMulti.Steady`、`HFMulti.Framings`、`HFTrip.CheckedDirect`、`HFTrip.CheckedRelay`、`HFRelay.Relay`、`HFProxyRun.CompliantPRun`、`HFTranslateIngress.forward`、`HFInterleave.associated`、`HFH2DebtHistory.zero_never_owed`、`HFH2DebtHistory.zero_after_debt`、`HFH2DebtHistory.positive_after_debt`、`HFH2DebtHistory.strict`、`HFH2DebtHistory.strict_history`、`HFH2DebtHistory.readings_differ`、`HFH2DebtHistory.settings_repay`、`HFH2StartCompletion.permitted`、`HFH3ExtensionUse.active`。
