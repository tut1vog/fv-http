# REF 与 HF 最终入口的逐条对照

本文件说明参考程序的执行满足 HF 的哪些最终入口，以及哪些适用的入口还没有证明。依据是[角色入口清单](../docs/hf-role-entry.md)，清单中的每个名字在下文各有一个判定。`scripts/check-ref.sh` 检查清单没有漏项，检查[第 7 节](#7-适用而尚未证明的义务)与各表的判定一致，并把下文引用的 REF 定理交给 Rocq 核对。证明之外的部分见[可信边界](TRUST.md)。

**结论的强度。** 总定理证明的是 HF 适用义务的一个子集，由 `ProvedConformance` 写出。完整的 HF 适用义务尚未证明，缺少的部分全部列在第 7 节。HTTP/3 与一般实现的互操作只做过一次实验，没有结论。

## 总定理

[RefHFConforms](../theories/RefHFConforms.v) 对五种执行 `e` 证明四条定理。执行是一个连接控制器从启动开始的任意运行：对端可以发来任意字节，任意切分、延迟和中断，写出也可以只完成一部分。五种执行为 HTTP/1.1 源站、客户端、代理，以及 HTTP/2 和 HTTP/3 的双端。提取的程序运行的就是这些控制器。

```text
ref_conforms   RefExec e -> ~ Aborted e -> EnvOK W ch o e -> ProvedConformance W ch o e
ref_aborts     RefExec e -> Aborted e -> PermittedAbort e \/ InternalFailure e
ref_lives      RefExec e -> SupportedInput e -> ~ Aborted e，HTTP/3 源站还回答了每个应当回答的请求
aborted_order  RefExec e -> Aborted e -> 不再有动作，此前发出的内容仍然有序
```

- `SupportedInput` 只看输入，在运行之前就能判定。HTTP/1.1 接受任何输入。HTTP/3 源站的条件写在 `RefH3Abort` 中：控制流的帧被 HF 接受，关键流不结束，请求流的帧有序、字段段能够解码，其余单向流的类型和内容不限。HTTP/2 和 HTTP/3 客户端没有给出这样的输入族。
- `Aborted` 是运行的结果，表示控制器放弃了连接。HTTP/1.1 没有这种情形：它在定义中恒为假，拒绝和关闭都在 `ProvedConformance` 之内。因此 HTTP/1.1 的“没有放弃连接”不是活性或进展的结论，不表示每条请求都会得到回答。
- `PermittedAbort` 给出放弃的那一步和它的依据。HTTP/3 的依据用 HF 的定义写在对端实际发来的字节上，归咎于对端的错误码只在对端确有相应错误时使用（`RefH3Abort.stops_grounded`、`RefH3Abort.code_blames`）。单条请求被拒绝时同样有依据（`RefH3Abort.refused_grounded`）。HTTP/2 见下一条。
- HTTP/2 的原因由 `RefH2Abort.why_step` 按控制器的失败分支逐一给出，没有原因恰好等价于这一步成功（`RefH2Abort.why_exact`），所以正常接受并继续运行的输入不能建立任何原因（`RefH2Abort.goes_on`），同一步也不会有两个原因（`RefH2Abort.one_ground`）。原因分三类：HF 在对端的字节上停下，包括前言不符、帧格式错误和审计不接受的帧。HF 接受而超出程序声明的限制，包括不处理的帧或大于 255 的流号、过小的对端设置、超过 32 条流、不提供的消息、过大的响应总量和不合要求的方案或 authority。其余为内部失败。HF 的审计可靠而不完备，前两类不证明对端违反协议，程序也不发送任何归咎对端的错误码，只关闭连接。
- `InternalFailure` 是 HTTP/2 的内部失败：程序自己的两次检查不一致，或者即将写出、报告的内容没有通过检查。它不属于 `PermittedAbort`（`RefHFConforms.failure_not_permitted`），也不宣称协议允许这种放弃。没有证明它不会发生。
- `EnvOK` 是程序看不到、只能依赖的事实。明文客户端需要连接确实通向目标源站 `o`（`HFAuthority.Located`）。HTTP/3 需要握手验证过的证书覆盖 `o`（`HFAuthority.Verified`）。用户给出的目标、每个任务的 authority 和 HTTP/3 连接的名称都属于 `o`。HTTP/1.1 源站和代理不需要环境假设。
- 客户端的结论用同一个 `o`：从实际写出的字节读回的每条请求，其来源就是位置与证书所证明的那个源站（`RefHFConforms.asked_right`、`RefH2Conform.client_targets`、`RefH3Conform.h3_conforms`）。
- `ProvedConformance` 按角色合取下文标为“已证”的主要入口。少数结论由单独的定理给出，表中写明定理名。标为“部分”或“未证”的入口不在其中。

### HTTP/1.1 阶段定理

`RefHFConforms.http1_conforms` 对 HTTP/1.1 源站、客户端和代理的每次执行给出 `ProvedConformance`，对输入没有条件，也没有放弃连接的情形。客户端只要求连接确实通向目标源站。每个角色的结论都针对同一次执行：

- **源站**：一次程序运行、一个会话和一条 HF 服务器状态序列，三者的输入、输出、请求和响应相同，见 `RefOriginConform.origin_holds`。拒绝路径、期待、生命期和处理次序都是这条状态序列的结论（`RefWalk.walk_gives`）。带 `close` 的请求不论方法，回答之后控制器只写完这个响应就停止，不再读取，也不写出请求之后已经缓冲的内容（`RefClosing.close_decided`、`RefClosing.leaves_only`、`RefClosing.leaves_stops`）。带 `close` 的 CONNECT 以 403 拒绝，不进入隧道。
- **客户端**：一条状态序列同时给出发送节奏和生命期，见 `RefUserLife.user_life`。
- **代理**：一个两侧连接的状态，与实际收发的内容逐条连接相同，见 `RefRelayConform.relay_holds`。下游的状态序列、会话、每条上游连接及其生命期都是它的一部分。与任意合规对端共同运行时见 `RefRelayConform.joint_holds`，三个 REF 程序共同运行见[封闭系统](#封闭系统)。

处理次序 `HFPipe.MayProcess` 要求每条请求都有开始和结束，所以只对处理完成的执行成立。每条已开始的请求都有最终响应时，实际事件序列本身就满足它，不补任何事件（`RefWalk.walk_completed`）。源站在两次输出之间且没有为下一条请求先发 100 时如此（`RefOriginConform.resting`），代理在等待下一条请求时如此（`RefRelayConform.tracked_settled`）。其余情形恰好只有最后一条请求没有最终响应：它正在被读取或回答，或者连接先结束，请求被放弃。这时实际序列不满足 `MayProcess`，已证明的是它之前的请求构成完整的处理次序，随后只有它的开始（`RefWalk.walk_unfinished`）。`RefWalk.walk_process` 说的是补上这个结束之后的序列，不是实际发生的事件。

范围有两点。第一，只凭头部就拒绝的请求（源站的提前 413，代理的 417 和 403），以及带内容的 CONNECT，不构成 HF 意义上的完整交换，因为内容没有读完。它们由状态序列、期待和拒绝的结论约束，不计入会话。第二，会话只记录 100 的转发，103 等其他中间响应由转发和来源的结论约束。`RefRelayConform.joint_holds` 的对端是满足 HF 机器的任意程序，不假定来自 REF。

### 剩余入口的归类（REF-X11 起）

此前列为部分或未证的 15 个入口，回答评审提出的三个问题。

**哪些适用于 HTTP/1.1。** 九个：

| HF 入口 | HTTP/1.1 的角色 | 定理 | 现在的判定 |
| --- | --- | --- | --- |
| `HFTargetUri.target_of`、`HFFieldPolicyRoute.OriginAdmission` | 源站、代理下游 | `RefEntries.admission`、`RefEntries.entries_met` | 部分，只缺 HTTP/2 和 HTTP/3 |
| `HFExchange.Exchange` | 源站 | `RefEntries.entries_met`、`RefEntries.switch_entries` | 部分，只缺 HTTP/2 和 HTTP/3 |
| `HFCacheAdmission.registered_processing` | 源站 | `RefEntries.entries_met` | 部分，只缺 HTTP/2 和 HTTP/3 |
| `HFLengthPolicy.ua_length` | 客户端 | `RefEntries.client_length` | 部分，只缺 HTTP/2 和 HTTP/3 |
| `HFRenegotiate.accepted` | 源站 | `RefEntries.switch_entries` | 已证 |
| `HFFieldPolicyRoute.Removed` | 代理 | `RefEntries.request_cleaned`、`RefEntries.response_cleaned` | 已证 |
| `HFTrailerRelay.relay_response` | 代理 | `RefEntries.trailers_dropped` | 已证，前提见代理一节 |
| `HFRelayPartial.envelope` | 代理 | `RefEntries.part_described` | 已证 |

其余六个只涉及 HTTP/2 或 HTTP/3，本阶段没有处理：`start`、`accepts`、`established`、`history`、`client_advice`、`server_advice`，见第 1.2 和 1.3 节。

**能否纳入同一次执行的定理。** 能。九个入口都是 `RefHFConforms.http1_conforms` 的结论，与会话、状态序列、生命期等针对同一次执行。源站的每条回答见 `RefOriginConform` 的 `dutiful` 和 `RefHFConforms` 的 `serves`，切换协议见 `changes`，客户端见 `u1_length`，代理见 `p1_sections`。

**有没有不能纳入的，原因是什么。** 没有。过程中找到程序的一处偏差和 HF 的一处表达限制：

- 程序的偏差：上游的 206 若把 Content-Range 或 Content-Type 列入 Connection，代理按逐跳字段删去它，转发的 206 就无法解释。现在代理以 502 代替（`RefProxy.lost_part`，例子 `RefH1Ex.part_needs_range`）。
- HF 的表达限制：`HFTrailerRelay.relay_response` 要求整条输出消息的字段行符合发送者的语法，没有区分代理自己生成的行和原样转发的行。上游的行有错时，代理无法满足它，所以定理以上游的字段行正确为前提。HF 保持关闭，没有为此改动。

### 封闭系统

[RefClosed](../theories/RefClosed.v) 把用户、代理和代理每条上游连接上的一个源站合成一个系统。系统的每一步是其中一个程序执行自己控制器的一条命令。一个程序读到的，只能是另一端已经写出而它还没有读的内容，切分任意；只有另一端已经结束并且内容读完，才会看到正常结束；连接随时可以中断，连接上游也可以失败。没有外来的字节，也没有对调度的假设。

| 定理 | 结论 |
| --- | --- |
| `RefClosed.closed_runs`、`RefHFConforms.closed_conforms` | 每个程序在系统中的历史就是它单独的一次执行，因此三个角色的 `ProvedConformance` 全部成立 |
| `RefClosed.closed_joint` | 系统的每次执行是 HF 机器的一次联合执行：用户与代理下游满足 `HFExpectConn.EJPath`，每条上游连接与下游构成一次 `HFInterleave.run`，每个源站的状态序列与它的实际收发相同。对端满足 HF 机器这一前提由另外两个程序自己兑现 |
| `RefClosed.closed_answers` | 用户收到的每个响应，或者是代理自己的回答，或者由某个源站为代理转发的那条请求写出，且那条请求就是用户的同号请求转发所得 |
| `RefClosed.closed_answers_get` | 用户没有发送 HEAD 时，上一条不需要任何前提 |
| `RefClosedEx.two_gets_served` | 一次具体的执行：两个 GET 经代理得到两个 200，三个程序都停止 |

边界如下：

- 这是安全性质。停止状态可以到达，不意味着任意调度下都必然停止。没有任何规则要求程序必须前进，`two_gets_served` 只说明存在这样的调度。
- `closed_answers` 有一个前提：没有 HEAD 请求在方法读出之前就被拒绝。拒绝者不知道方法，写出的正文会使 HEAD 的响应边界不可辨。只在请求中途断开时才可能如此，没有证明断开之后客户端一定读不到这样的响应。
- 系统是一个用户经过一个代理。提取器、OCaml 和套接字仍在[可信边界](TRUST.md)中，系统中的传输是有序、可中断的字节流。

除 `ref_lives` 外，结论说的是安全性质，即做过的事都合规。它们不保证任意对端下都能完成交换。各输入族内的进展另有定理，见 [README](README.md)。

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
| `HFIngressTransaction.session` | 已证 | 源站见 `RefOriginConform.origin_holds`，代理下游见 `RefRelayConform.relay_holds`。会话按 `HFIngressTransaction.complete` 记录每条读完并回答的请求，代理的会话把每条请求与同号的上游连接、写出的头部、转发的 100 和最终响应对应起来（`RefRelaySession.story_forwarded`）。只凭头部就拒绝、内容从未读完的请求不是完整的交换，单独给出，见 `RefRelayConform.tracked_exchanges` 和上文的范围说明 |
| `HFLimits.RfcRefusalPath` | 已证 | 源站和代理下游都由 `RefWalk.walk_refusals` 给出，对象是该连接的整条状态序列。拒绝所用的方法由收到的字节确定，见 `RefMethod.refusal_method` |
| `HFClientRead.ClientSays` | 已证 | 客户端的每步读取包含在 `HFPipe.PRun` 中，见 `RefUser.user_paced`。代理上游见 `RefProxy.proxy_back` |
| `HFIngressResponse.fatal_header` | 已证 | 客户端见 `RefHFExtras.fatal_undelivered`，分帧无法恢复的响应及其后的内容都不会交付 |
| `HFH1Receive.after_request` | 已证 | `RefEndpoint.serve_checked`、`RefProxy.proxy_read_checked` |
| `HFH1Receive.after_response`、`HFH1DuplexPolicy.processed`、`HFH1DuplexPolicy.fault_blocks_reuse` | 已证 | 客户端见 `RefEndpoint.poll_checked`、`RefEndpoint.poll_no_reuse`。代理对这类响应返回 502，每条上游连接只用一次 |
| `HFH1Receive.record_end` | 已证 | `RefIncomplete.user_cut` 与 `RefIncomplete.user_records`：客户端报告不完整、不交付这个响应并关闭连接。`RefIncomplete.relay_cut`：代理以 502 代替它并关闭上游。`RefIncomplete.desk_cut`：源站不取出内容中断的请求，回答错误后关闭。`RefIncomplete.relay_down_course`：代理下游从中断起，控制器的任意进程只写错误响应，不连接上游，停止时它的动作满足 `record_end`。这样的进程存在（`RefIncomplete.relay_down_quits`）。命令与 HF 动作的对应写在 `RefIncomplete` 的 `user_does`、`relay_does`、`desk_does`、`down_does` 中。请求一侧不含 CONNECT，它的内容不按正文读取 |
| `HFClientConn.KRun` | 已证 | `RefUser.user_paced`、`RefRelay.relays_up` |
| `HFServerConn.SRun` | 已证 | `RefWalk.walk_run`，源站和代理下游的状态序列都是 `RefWalk` 的 `Walk` |
| `HFH1Lifetime.client_lifetime` | 已证 | 客户端见 `RefUserLife.user_life`，代理的每条上游连接见 `RefRelayConform.run_life`。事件由状态序列的每一步得到，关闭是机器自己的一步，连接已关闭时不需要补任何事件（`RefUserLife.trace_closed`） |
| `HFH1Lifetime.server_lifetime` | 已证 | 源站和代理下游都由 `RefWalk.walk_life` 给出，已关闭时见 `RefWalk.walk_closed`。代理程序结束时下游一定已关闭，见 `RefRelayConform.relay_holds` |
| `HFPipe.MayProcess` | 已证 | 源站和代理下游。处理完成时，实际事件序列直接满足它（`RefWalk.walk_completed`）。处理中或连接先结束时，最后一条请求没有结束事件，实际序列不满足它，适用的结论是 `RefWalk.walk_unfinished`，见第 1 节。次序见 `RefWalk.walk_serial`，处理的请求就是执行记录中的请求（`RefWalk.walk_begun`） |
| `HFPipe.Pace` | 已证 | `RefUser.user_paced` 的 `HFPipe.PRun` 每步都含 `HFPipe.Pace` 的 Should 级 |
| `HFPipe.RetryPlan` | 不适用 | 三个角色都不重试 |
| `HFClientStream.exchange` | 已证 | `RefUserSend.client_exchange`，范围是单条请求，带 Expect 时程序只接受单条 |
| `HFExpectConn.EPath` | 已证 | 源站和代理下游都由 `RefWalk.walk_expects` 给出，取最严的级别 `BySent`。源站的提前决定为 413，以及 100 之后内容出错时的 400、501、505。代理的提前决定为 417 和 403，准备继续读取时没有等待继续的请求（`RefRelayConform.prompt`） |

### 1.2 HTTP/2

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFH2StartCompletion.start` | 未证 | 程序使用明文先验知识。连接前言由 `RefH2Conform.mux_conforms` 证明，方案与源站的关系在 `EnvOK` 中。没有推出 `start` 本身 |
| `HFH2EnvelopeTLS.basic`、`HFH2EnvelopeTLS.origin_reuse` | 不适用 | 不提供 TLS，一条连接只用于一个源站 |
| `HFH2Frames.step`、`HFH2AuditSession.run`、`HFH2AuditSession.session_exchange` | 已证 | `RefH2Conform.mux_conforms`，每条消息的交换见 `RefH2Watch.over_exchange`、`RefH2Watch.over_session` |
| `HFH2Push.send_promise` | 不适用 | 服务端不推送 |
| `HFH2Push.receive_slot`、`HFH2Push.receive`、`HFH2Push.delivery` | 不适用 | 客户端不支持推送，也没有发送 `ENABLE_PUSH=0`。服务端推送时控制器放弃连接，依据见 `RefH2Abort.gives_up` |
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
| `HFH3Session.established` | 部分 | `RefH3Conform.control_right` 对本侧给出组成它的 `HFH3Session.sender_start`，对端的控制流由 `RefH3Door.settled` 约束。没有写成双端合并的形式 |
| `HFH3Control.transition`、`HFH3Resumption.compliant`、`HFH3BaseResume.base_ok` | 已证 | 对端控制流的每一帧见 `RefH3Door.enter_right`，任意单向流见 `RefH3Door.uni_right`。本侧只使用默认设置，也不恢复会话，见 `RefH3Conform.control_right`、`RefH3Conform.defaults_ok` |
| `HFH3Audit.completed_set`、`HFH3RequestPath.finished_message` | 已证 | `RefH3Conform.h3_conforms` |
| `HFH3PushChecked.reply`、`HFH3PushChecked.fulfilled`、`HFH3Audit.matched_push` | 不适用 | 服务端不推送，客户端不发 MAX_PUSH_ID，对端因此无权推送 |
| `HFH3Audit.observed`、`HFH3Audit.trace` | 已证 | `RefH3Audit.rows_audited`，包含在 `RefH3Conform.h3_conforms` 中 |
| `HFQpackTransit.history` | 未证 | 动态表容量为零，本侧不发编码器指令，对端发来则以 0x201 关闭，历史只有静态表引用。没有推出这个入口 |
| `HFH3SignalPolicy.immediate`、`HFH3SignalPolicy.reactive`、`HFH3SignalPolicy.resumed` | 环境 | 收到 STOP_SENDING 后的复位由 aioquic 按收到的错误码发出。控制器从此不在该流上写出响应 |
| `HFGoaway.send`、`HFGoaway.history`、`HFH3Session.advance_notice` | 不适用 | 程序不发 GOAWAY。客户端在全部请求得到回答后用 `H3_NO_ERROR` 关闭，见 `RefH3Conform.h3_closes`。收到的 GOAWAY 按 `HFH3Control.transition` 检查，放弃了未答请求时客户端结束连接 |
| `HFH3SessionEarly.early`、`HFH3SessionEarly.permitted`、`HFH3SessionEarly.restart` | 不适用 | 没有早期数据 |
| `HFMultiplexPolicy.client_advice`、`HFMultiplexPolicy.server_advice` | 未证 | 两种协议的服务端都不主动关闭正常连接，客户端完成任务后才关闭。这些建议没有单独的定理 |

对端的单向流按首部的类型识别，与流号无关。未知和保留类型读出后丢弃，不引起错误（`RefH3Door.unknown_tolerated`）。流复位、停止发送和连接终止是三种不同的事件。关键流结束时错误码为 `H3_CLOSED_CRITICAL_STREAM`，其余错误码见 `RefH3Abort` 的 `ground`。程序不支持动态 QPACK、推送和 CONNECT。客户端只接受一个状态为 200 的最终响应，收到其他响应时以 `H3_NO_ERROR` 结束。

### 1.4 缓存

程序不存储响应，本节入口全部不适用：`HFCachePolicyStore.admission`、`HFCacheStorage.storage`、`HFCacheMutation.received`、`HFCacheValidate.select`、`HFCachePolicyUse.permission_to_use`、`HFCacheReceiptServe.served`、`HFCacheAudit.serve`、`HFCacheAdmission.local_hit`、`HFCacheReceiptGenerate.generating`、`HFCacheValidateUpdate.validation`、`HFCacheRangeInvalidation.event`、`HFCacheStatusDelivery.run`、`HFCacheDuties.retention`。

## 2. 客户端

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFClientStream.outgoing`、`HFClientStream.duties` | 已证 | `RefUserSend.client_sends`，写到连接上的内容恰为这条请求的若干份，见 `RefUserText.user_text` |
| `HFClient.ClientReq` | 已证 | `RefSend.build_safe_send` 用它检查定长正文。分块上传按 `HFClientStream.outgoing` 判定 |
| `HFH3Fields.request_control` | 已证 | `RefH3Message.both_exchange` |
| `HFTranslateTarget.projected` | 已证 | HTTP/2 见 `RefH2Conform.client_targets`，HTTP/3 见 `RefH3Conform.h3_conforms` 的 `h3_only`，都对从写出的字节读回的请求成立 |
| `HFTargetUri.Sends`、`HFRequestFields.TargetSaid` | 已证 | `RefOutbound.target_check_ok`。`HFRequestFields.TargetSaid` 对 CONNECT 以外的请求就是 `HFTargetUri.Sends` |
| `HFFieldPolicyRoute.ProperTarget`、`HFTargetUri.form_rule`、`HFH1CoverageWire.HostFrom` | 已证 | CONNECT 的目标与 Host 见 `RefHFExtras.connect_host` |
| `HFAuthority.MaySend` | 已证 | `RefHFConforms.ref_conforms`，前提是 `EnvOK` |
| `HFAuthority.AuthoritativeAnswer` | 不适用 | 程序不宣称响应是权威回答。连接具有权威性由 `RefHFConforms.ref_conforms` 给出 |
| `HFClient.MayRetry`、`HFClient.MayPerform`、`HFH2Push.unprocessed_retry`、`HFH3Shutdown.retry` | 不适用 | 不重试，不自动跟随重定向，每条请求都由用户直接发起 |
| `HFAccess.SentAuth` | 不适用 | 不发送凭据 |
| `HFReceive.Holds206` | 不适用 | 不发 Range，也不拼接部分响应 |
| `HFTrailer.TrailerUse` | 不适用 | 尾部只计数，不并入头部 |
| `HFLengthPolicy.ua_length` | 部分 | HTTP/1.1 已证：`RefEntries.client_length`，不主张任何例外。HTTP/2 和 HTTP/3 没有推出 |
| `HFClient.client`、`HFAuthority.world` | 环境 | 对端是否支持分块由用户用 `--chunk` 声明，地址与证书的事实在 `EnvOK` 中 |

客户端报告的每个响应都归属正确的请求。HTTP/2 见 `RefH2Conform.mux_reports`，HTTP/3 见 `RefH3Conform.h3_reports`。

## 3. 源站

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `Spec.host_ok`、`HFFieldPolicyRoute.ProperTarget`、`HFTargetUri.form_rule` | 已证 | `RefHFExtras.accepted_target` |
| `HFTargetUri.target_of`、`HFFieldPolicyRoute.OriginAdmission` | 部分 | HTTP/1.1 已证：`RefEntries.admission` 说明被接受的请求由 `HFTargetUri.target_of` 还原出目标，明文连接不接受 https 目标，每个最终响应见 `RefEntries.entries_met`。HTTP/2 和 HTTP/3 没有写成这两个入口。HTTP/2 见 `RefH2Proof.service_checked`。HTTP/3 只回答与本机 authority 相同的 https 请求，见 `RefH3Conform.h3_addressed` |
| `HFExchange.Exchange` | 部分 | HTTP/1.1 已证：每个最终响应见 `RefEntries.entries_met`，CONNECT 的成功响应见 `RefEntries.switch_entries`。HTTP/2 和 HTTP/3 的服务固定，只证明响应与服务定义一致，没有推出 `Exchange` |
| `HFCacheAdmission.registered_processing` | 部分 | HTTP/1.1 已证：`RefEntries.entries_met` 对任意方法登记表成立，因为程序不作 `OAlready` 处理。HTTP/2 和 HTTP/3 没有推出 |
| `HFRegisteredDate.processing`、`HFOriginInstant.exchange`、`HFValidator.TagsMarked` | 不适用 | 表示没有修改时间和实体标签 |
| `HFNegotiate.Negotiates` | 不适用 | 每个资源只有一种表示，不做协商 |
| `HFRepr.EncodingSent`、`HFGenerate.OriginDate`、`HFTrailer.TrailerGen` | 已证 | `RefConform.final_duties`。HTTP/2 和 HTTP/3 按没有时钟的源站配置，见 `RefH2Date.h2_no_clock`、`RefMuxPolicy.h3_no_clock` |
| `HFAccess.Challenged`、`HFAccess.AuthExchange`、`HFAccess.guard` | 不适用 | 没有受保护的资源 |
| `HFStatus.Framed` | 已证 | `RefConform.final_duties`、`RefDuty.final_exchange` |
| `HFSwitch.SwitchedOn`、`HFIngressSwitch` | 已证 | `RefSwitch.handoff_boundary`、`RefSwitch.drive_switch` |
| `HFRenegotiate.accepted` | 已证 | `RefEntries.switch_entries` 对每次协议切换给出，客户端的提议见 `RefEntries.upgrade_invited`。HTTP/2 和 HTTP/3 没有 Upgrade |
| `HFDirectTunnel.connected` | 不适用 | CONNECT 只接到内置的回显服务，不向外建立连接 |
| `HFH3SignalPolicy.origin_action` | 已证 | 只拒绝收齐而没有处理的请求，见 `RefH3Abort.drop_signals`，理由见 `RefH3Abort.refused_grounded` |
| `HFMethod.app`、`HFServerConn.scfg` | 已证 | 具体取值为 `RefApp.ordinary_app` 和 `RefLife.origin`，上述定理都针对它们 |

## 4. 代理

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFProxy.FwdReq`、`HFProxy.FwdResp`、`HFRoles.Duty` | 已证 | `RefProxy.proxy_forward`、`RefProxy.proxy_back`，级别为 Should。`HFRoles.Duty` 在代理角色下就是这两个定义 |
| `HFProxy.HopOk`、`HFProxy.LoopOk`、`HFProxy.ViaOk`、`HFProxy.MfOk` | 已证 | 是 `HFProxy.FwdReq` 或 `HFProxy.FwdResp` 的字段 |
| `HFRelayScope.conditions`、`HFRelayScope.preserved`、`HFProcessing.FwdKeeps` | 已证 | `RefHFExtras.conditions_kept` 和 `RefHFExtras.conditions_same` 证明条件字段与 Range 逐行不变，前提是请求没有把它们列入 Connection。不合并字段行，因此不需要较宽的 `HFRelayScope.preserved` |
| `HFField.Combines` | 不适用 | 不合并字段行 |
| `HFFieldPolicyRoute.Removed` | 已证 | 请求见 `RefEntries.request_cleaned`，响应见 `RefEntries.response_cleaned`，头部和尾部两个字段段都在内 |
| `HFTrailerRelay.relay_response` | 已证 | `RefEntries.trailers_dropped`：尾部全部丢弃，向上游发出的请求没有承诺接收尾部。前提是上游的字段行符合字段定义，因为这个入口的 `LinesOk` 也约束原样转发的行 |
| `HFRelayPartial.envelope` | 已证 | `RefEntries.part_described`：转发的 206 符合这个入口，当且仅当上游的 206 符合。会因清理逐跳字段而失去说明的 206 以 502 代替 |
| `HFH1TransferEnd.transforms` | 不适用 | 带有 chunked 以外传输编码的消息一律拒绝 |
| `HFInterleave.run` | 已证 | `RefRelayConform.joint_holds`：代理与任意一个客户端、每条上游连接上的任意一个服务器同时运行，只要它们是 HF 机器的执行，就存在同一个连接状态，使每条上游连接与同一条下游连接构成一次 `HFInterleave.run`。`HFInterleave.run` 只有一条上游连接，经由其他上游得到的响应在其中记为代理本地的回答，来源另由 `RefRelay.proxy_history` 从实际字节给出。`RefH1Ex.one_get` 给出一次具体的联合执行 |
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

## 7. 适用而尚未证明的义务

下列入口适用于参考程序，而 `ProvedConformance` 没有包含它们，或者只包含一部分。缺少的内容写在各表对应的行。脚本检查这里的名字恰为判定“部分”和“未证”的全部名字。名字的数量不表示合规的比例，各入口的分量不同。

按评审给出的次序处理：

- 先做的一组是请求消费、连接复用与代理历史，已在 REF-X 完成，各条改判为已证。
- HTTP/1.1 适用的部分已全部证明。下面的名字缺少的都只是 HTTP/2 或 HTTP/3 的部分。
- 其次，多路复用、来源与转发细节：`HFH2StartCompletion.start`、`HFHpackLimits.accepts`、`HFH3Session.established`、`HFQpackTransit.history`、`HFTargetUri.target_of`、`HFFieldPolicyRoute.OriginAdmission`、`HFExchange.Exchange`。
- 最后，建议级别的义务与固定策略的换写：`HFMultiplexPolicy.client_advice`、`HFMultiplexPolicy.server_advice`、`HFLengthPolicy.ua_length`、`HFCacheAdmission.registered_processing`。
