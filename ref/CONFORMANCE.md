# REF 与 HF 最终入口的逐条对照

本文件说明参考程序的执行满足 HF 的哪些最终入口，以及哪些适用的入口还没有证明。依据是[角色入口清单](../docs/hf-role-entry.md)，清单中的每个名字在下文各有一个判定。`scripts/check-ref.sh` 检查清单没有漏项，检查[第 7 节](#7-适用而尚未证明的义务)与各表的判定一致，并把下文引用的 REF 定理交给 Rocq 核对。证明之外的部分见[可信边界](TRUST.md)。

**结论的强度。** 总定理证明的内容由 `ProvedConformance` 写出，清单中适用于三种协议的入口都在其中，或由单独的定理给出。[第 7 节](#7-适用而尚未证明的义务)现在没有名字。只在条件下成立的入口列在[第 8 节](#8-条件成立的入口)，HTTP/1.1 阶段的最终结论见[第 9 节](#9-http11-阶段的最终结论)，HTTP/2 阶段的结论与剩余义务见[第 10 节](#10-http2-阶段的结论)，其中包括两个 HTTP/2 程序的[封闭系统](#http2-封闭系统)。HTTP/3 阶段的结论与剩余义务见[第 11 节](#11-http3-阶段的结论)，其中包括[封闭系统](#http3-封闭系统)和[动态表](#动态表程序面对任意对端)。一条覆盖全部协议与角色的总定理是 `RefFinal.reference_conforms`，见 [ACCEPTANCE.md](ACCEPTANCE.md)。入口全部有判定，不等于程序没有偏差，也不等于实现完整：清单之外的行为、功能限制和可信边界在各阶段的剩余义务清单中。

## 总定理

[RefHFConforms](../theories/RefHFConforms.v) 对五种执行 `e` 证明四条定理。执行是一个连接控制器从启动开始的任意运行：对端可以发来任意字节，任意切分、延迟和中断，写出也可以只完成一部分。五种执行为 HTTP/1.1 源站、客户端、代理，以及 HTTP/2 和 HTTP/3 的双端。提取的程序运行的就是这些控制器。

```text
ref_conforms   RefExec e -> ~ Aborted e -> EnvOK W ch o h2c e -> ProvedConformance W ch o h2c e
ref_aborts     RefExec e -> Aborted e -> PermittedAbort e
ref_lives      RefExec e -> SupportedInput e -> ~ Aborted e
aborted_order  RefExec e -> Aborted e -> 不再有动作，此前发出的内容仍然有序
```

- `SupportedInput` 在运行之前就能判定，不看运行的结果。HTTP/1.1 接受任何输入。HTTP/2 有两个条件，不能合并理解：`RefH2Support.served_jobs` 是对客户端这批请求的可计算检查；`paired2` 还要求执行属于两个参考程序的封闭系统，也就是对端是本仓库的另一个 HTTP/2 程序，传输可以任意切分、延迟和中断。HTTP/2 的进展保证因此依赖指定的对端和传输模型，不能推广到第三方 HTTP/2 实现。HTTP/3 双端的条件写在字节上，不指定对端是谁：对端的消息通过 `RefH3Support.script_ok` 这个可计算的检查，事件是这些消息的字节以及对端控制流和解码器流的字节，切分与交错任意（`supplied`）。族内和族外的范围见[第 11 节](#支持的输入与进展)。
- `Aborted` 是运行的结果，表示控制器放弃了连接。HTTP/1.1 没有这种情形：它在定义中恒为假，拒绝和关闭都在 `ProvedConformance` 之内。因此 HTTP/1.1 的“没有放弃连接”不是活性或进展的结论，不表示每条请求都会得到回答。
- `PermittedAbort` 给出放弃的那一步和它的依据。HTTP/3 的依据用 HF 的定义写在对端实际发来的字节上（`RefH3Verdict.given_up`、`RefH3Fault.stops_grounded`），原因分类见[第 11 节](#放弃连接的归责)。单条请求被拒绝或停止读取时同样有依据（`RefH3Acts.http3_holds`、`RefH3Acts.codes_right`）。HTTP/2 见下一条。
- HTTP/2 的依据写在放弃前的最后一步上（`RefH2Abort.stops_grounded`、`RefH2Abort.runs_end`）：HF 的审计在对端的哪一帧、哪一项检查上停下，包括前言不符、帧格式、字段块、SETTINGS、不接受的推送、流量控制、流状态和消息本身。同一步只有一个依据（`RefH2Abort.one_ground`）。程序最后写出的是一个 GOAWAY，对端根本不说 HTTP/2 时除外。HTTP/2 的执行即使被放弃，此前的内容也满足 `ProvedConformance`（`RefHFConforms.http2_conforms`）。
- `PermittedAbort` 说的是放弃有依据，不是对端一定违规。HF 的审计可靠，但没有证明它完备，所以 HTTP/2 的依据再分为三类（`RefH2Abort.classed`）。第一类是已证的协议错误，附有不依赖审计的 HF 证据（`RefH2Abort.blame_shown`，规则列在 `RefH2Fault` 的 `breach` 中）。第二类是本地限制或不支持，HF 接受对端的内容，是本程序的界限或缺少的功能拒绝了它（`RefH2Fault.verdict_limited`）。第三类是审计拒绝，没有证明对端违规，也不作这样的声明。后两类的 GOAWAY 只报 INTERNAL_ERROR（`RefH2Abort.no_false_blame`），程序输出的文本也按三类区分。
- 没有内部失败这一类。HTTP/2 和 HTTP/3 程序自己的检查不会不通过，由 `RefH2Safe.never_stuck` 和 `RefH3Safe.never_stuck` 对任意执行证明，所以放弃连接总发生在对端的某段内容上。这不等于对端有错，见上一条的分类。
- `EnvOK` 是程序看不到、只能依赖的事实。明文客户端需要连接确实通向目标源站 `o`（`HFAuthority.Located`）。HTTP/3 需要握手验证过的证书覆盖 `o`（`HFAuthority.Verified`）。用户给出的目标、每个任务的 authority 和 HTTP/3 连接的名称都属于 `o`。HTTP/2 客户端还需要用户事先知道 `o` 以明文支持 HTTP/2，写作 `h2c o`：`h2c` 是由使用者给出的源站集合，程序无法检查它，总定理对任意的 `h2c` 成立，结论中的 `start` 也用同一个 `h2c o`。HTTP/1.1 源站和代理不需要环境假设。
- 客户端的结论用同一个 `o`：从实际写出的字节读回的每条请求，其来源就是位置与证书所证明的那个源站（`RefHFConforms.asked_right`、`RefH2Conform.client_targets`、`RefH3Verdict.asked_origin`）。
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
| `HFTargetUri.target_of`、`HFFieldPolicyRoute.OriginAdmission` | 源站、代理下游 | `RefEntries.admission`、`RefEntries.entries_met` | 已证，HTTP/3 部分见第 11 节 |
| `HFExchange.Exchange` | 源站 | `RefEntries.entries_met`、`RefEntries.switch_entries` | 已证，HTTP/3 部分见第 11 节 |
| `HFCacheAdmission.registered_processing` | 源站 | `RefEntries.entries_met` | 已证，HTTP/3 部分见第 11 节 |
| `HFLengthPolicy.ua_length` | 客户端 | `RefEntries.client_length` | 已证，HTTP/3 部分见第 11 节 |
| `HFRenegotiate.accepted` | 源站 | `RefEntries.switch_entries` | 已证 |
| `HFFieldPolicyRoute.Removed` | 代理 | `RefEntries.request_cleaned`、`RefEntries.response_cleaned` | 已证 |
| `HFTrailerRelay.relay_response` | 代理 | `RefEntries.trailers_dropped`、`RefClosed.closed_trailers` | 条件，见[第 8 节](#8-条件成立的入口) |
| `HFRelayPartial.envelope` | 代理 | `RefEntries.part_described` | 已证 |

其余六个只涉及 HTTP/2 或 HTTP/3，当时没有处理：`start`、`accepts`、`established`、`history`、`client_advice`、`server_advice`，见第 1.2 和 1.3 节。前两个和后两个的 HTTP/2 部分已由 REF-X26 至 X35 证明，表中九个入口的 HTTP/2 部分也在那时补上。其余的 HTTP/3 部分由 REF-X46 至 X55 证明。

**能否纳入同一次执行的定理。** 能，其中 `HFTrailerRelay.relay_response` 只在条件下成立，纳入的是与它等价的条件。九个入口都见于 `RefHFConforms.http1_conforms`，与会话、状态序列、生命期等针对同一次执行。源站的每条回答见 `RefOriginConform` 的 `dutiful` 和 `RefHFConforms` 的 `serves`，切换协议见 `changes`，客户端见 `u1_length`，代理见 `p1_sections`。

这些结论不只对当前一步成立，也对整个执行历史成立。给定代理的一次执行，此前每条实际转发的请求和每个实际转发的响应都有字段段、尾部、206 和目标的结论（`RefRelayConform.all_decided`，`relay_run` 的 `rr_decided`，内容见 `RefEntries.request_done`、`RefEntries.response_done`）。给定源站的一次执行，此前写出的和正在写出的每个最终响应都属于三类之一（`origin_run` 的 `or_concluded`，由 `RefOriginConform.origin_holds` 给出）：满足交换、登记和准入的入口，切换协议并满足相应入口，或者请求本身有误而以 400、501、505 拒绝。对被接受的请求，目标 URI 存在且由本站提供，这一点写在 `RefEntries.admission` 中，两个角色的历史结论都包含它。没有为此新增执行模型。

**有没有不能纳入的，原因是什么。** 没有不能纳入的，但 `HFTrailerRelay.relay_response` 不能无条件成立，条件与归属见[第 8 节](#8-条件成立的入口)。过程中找到程序的一处偏差：

- 程序的偏差：上游的 206 若把 Content-Range 或 Content-Type 列入 Connection，代理按逐跳字段删去它，转发的 206 就无法解释。现在代理以 502 代替（`RefProxy.lost_part`，例子 `RefH1Ex.part_needs_range`）。这项保证的内容是保留上游 206 已有的描述信息，不保证任意上游的 206 本身合法。

### 封闭系统

[RefClosed](../theories/RefClosed.v) 把用户、代理和代理每条上游连接上的一个源站合成一个系统。系统的每一步是其中一个程序执行自己控制器的一条命令。一个程序读到的，只能是另一端已经写出而它还没有读的内容，切分任意；只有另一端已经结束并且内容读完，才会看到正常结束；连接随时可以中断，连接上游也可以失败。没有外来的字节，也没有对调度的假设。

| 定理 | 结论 |
| --- | --- |
| `RefClosed.closed_runs`、`RefHFConforms.closed_conforms` | 每个程序在系统中的历史就是它单独的一次执行，因此三个角色的 `ProvedConformance` 全部成立 |
| `RefClosed.closed_joint` | 系统的每次执行是 HF 机器的一次联合执行：用户与代理下游满足 `HFExpectConn.EJPath`，每条上游连接与下游构成一次 `HFInterleave.run`，每个源站的状态序列与它的实际收发相同。对端满足 HF 机器这一前提由另外两个程序自己兑现 |
| `RefClosed.closed_trailers` | 代理在系统中转发的每个响应都满足 `HFTrailerRelay.relay_response`，不需要字段行的前提。前提由源站自己写出的字段行兑现：没有名称占两行，也没有 Via（`RefClosed.upstream_lone`） |
| `RefClosed.closed_answers` | 用户收到的每个响应都有确定的来源，内容见下文。没有前提，HEAD 请求在途中断开时也成立 |
| `RefClosedEx.two_gets_served` | 一次具体的执行：两个 GET 经代理得到两个 200，三个程序都停止 |
| `RefClosedEx.head_cut_short` | 一次具体的执行：HEAD 在到达源站的途中断开，源站只读到一个字节便以 400 拒绝，用户收到这个 400 |

`closed_answers` 对用户收到的第 `i` 号请求的响应给出下列证据（`RefClosed.answered_by`）：

- 代理在第 `i` 组写出的第 `h` 个响应就是它，`i` 与 `h` 都保留在结论中，并有实际写出的证据 `said_at`。
- 代理的来源记录 `w_org w i h` 为空时，它具有代理本地回答的形式。
- 来源记录为 `(c,n)` 时，它转发自第 `c` 条上游连接上实际读到的第 `n` 个响应。这条连接是为第 `i` 号请求打开的，只发出过由它转发的那一条请求。那个响应由连接另一端的源站写出，同样有 `said_at` 证据，并满足字段段、206 和尾部的转发结论。
- 对最终响应，代理记录的完整请求与用户发出的第 `i` 号请求满足 `req_sim`。中间响应可能在请求收完之前转发，此时只说方法、目标和版本相同。源站完整收到请求时，它与代理转发的请求也满足 `req_sim`。

来源记录 `w_org` 属于定理给出的那次代理执行。定理没有断言记录的方式唯一，没有建立响应实例的身份理论，也没有证明 HCC-X1。

边界如下：

- 这是安全性质。停止状态可以到达，不意味着任意调度下都必然停止。没有任何规则要求程序必须前进，`two_gets_served` 只说明存在这样的调度。
- `closed_answers` 曾经要求没有 HEAD 请求在方法读出之前就被拒绝，登记为 REF-R1。这个前提已经消除，见[第 9 节](#ref-r1-的结论)。
- 系统是一个用户经过一个代理。提取器、OCaml 和套接字仍在[可信边界](TRUST.md)中，系统中的传输是有序、可中断的字节流。

除 `ref_lives`、`RefHFConforms.http3_progress` 和 HTTP/2 封闭系统（见[下文](#http2-封闭系统)）外，结论说的是安全性质，即做过的事都合规。它们不保证任意对端下都能完成交换。各输入族内的进展另有定理，见 [README](README.md)。

## 判定的含义

| 判定 | 含义 |
| --- | --- |
| 已证 | 对任意执行成立，定理的结论使用该入口本身，或者使用经 HF 定理推出它的更强条件 |
| 条件 | 在写明的条件下已证，条件不能从程序的接收行为推出。不计入无条件的完整覆盖，条件见第 8 节 |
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
| `HFH2StartCompletion.start` | 已证 | `RefH2Conform.client_start`：客户端以明文先验知识开始。先验知识是 `EnvOK` 中关于目标源站的条件 `h2c o`，不由程序提供。实际写出的前言另有结论，见表后说明 |
| `HFH2EnvelopeTLS.basic`、`HFH2EnvelopeTLS.origin_reuse` | 不适用 | 不提供 TLS，一条连接只用于一个源站 |
| `HFH2Frames.step`、`HFH2AuditSession.run`、`HFH2AuditSession.session_exchange` | 已证 | `RefH2Conform.mux_conforms`，每条消息的交换见 `RefH2Watch.over_exchange`、`RefH2Watch.over_session` |
| `HFH2Push.send_promise` | 不适用 | 服务端不推送 |
| `HFH2Push.receive_slot`、`HFH2Push.receive`、`HFH2Push.delivery` | 不适用 | 客户端在第一个 SETTINGS 中发送 `ENABLE_PUSH=0`。服务端仍然推送时，客户端以 PROTOCOL_ERROR 结束连接（RFC 9113 §8.4），依据见 `RefH2Abort.stops_grounded` |
| `HFH2DebtHistory.sender_complies` | 已证 | `RefH2Conform.mux_conforms` 的 `h2_flow`，另见 `RefH2Watch.kept_flow`。窗口用尽时等待，收到 WINDOW_UPDATE 后继续，收到的内容即时归还窗口 |
| `HFHpackAudit.run`、`HFH2Compression.transition` | 已证 | `RefH2Watch.kept_table`、`RefH2Watch.kept_settings` |
| `HFHpackLimits.accepts` | 已证 | `RefH2Conform.blocks_accepted`，双方的每个字段块都在程序声明的界限内读出：整数最多 8 个八位组，字符串最多 65536 个八位组 |
| `HFH2Fields.send`、`HFH2Fields.valid` | 已证 | `RefH2Message.section_sent`、`RefH2Message.requested_ok`、`RefH2Message.responded_ok` |
| `HFH2Push.truthful` | 已证 | `RefH2Abort.farewell_truthful`：GOAWAY 所报的流号之上，没有任何对端的流被处理过 |
| `HFH2Early.initiate`、`HFH2Early.via` | 不适用 | 没有早期数据 |

HF 的 `begin_connection` 是一个例子，其中客户端的 SETTINGS 为空。REF 客户端的 SETTINGS 含 `ENABLE_PUSH=0`，两者的字节不同（`RefH2Conform.prefaces_differ`），所以没有把它们等同。`RefH2Conform.client_preface` 直接对客户端实际写出的字节证明：服务器按 HF 的 `read_preface` 读到固定前言和这一个设置，HF 的 `recognize` 接受它，SETTINGS 交换也有相应的一步。源站写出的前言与 HF 的相同（`RefH2Conform.server_preface`）。

双方对对端 SETTINGS、PING 和收到内容的答复顺序见 `RefH2Watch.kept_answers`，程序等待输入时没有欠下的答复（`RefH2Conform.mux_prompt`）。新流只在对端的并发上限之内、且没有收到 GOAWAY 时开启（`RefH2Conform.client_opens`）。流状态错误的错误码符合 HF 的 `HFH2StateErrors.unexpected`，流已关闭的情形除外（`RefH2Abort.state_code`）。

合法的普通 CONNECT（RFC 9113 §8.5）不被支持，但会被正确拒绝。源站读完头部就在该流上回 4xx，通常是 403，不等隧道数据，也不等请求结束（`RefH2Conform.server_prompt`、`RefH2App.connect_refused`）。之后该流上的数据照常读取并归还窗口，流由客户端结束或复位，其他流不受影响，见具体执行 `RefH2Ex.connect_beside_get`。带有 `:scheme` 或 `:path` 的 CONNECT 是格式错误，扩展 CONNECT 没有协商过，两者都以 PROTOCOL_ERROR 结束连接（`RefH2Ex.connect_with_path`、`RefH2Ex.extended_connect`）。

### 1.3 HTTP/3

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFH3Session.request_on` | 已证 | `RefHFConforms.ref_conforms` 的客户端部分，来自 `EnvOK` |
| `HFH3Session.established` | 已证 | `RefH3Conform.sound_facts` 的 `f3_session`：本侧的控制流是唯一的一条，第一帧是自己的 SETTINGS，任何满足 `HFH3Session.sender_start` 的对端与它合成这个入口。对端的一半不是假设：它的 SETTINGS 一旦读出，这一半就由收到的字节推出（`RefH3Conform.peer_started`）。在那之前会话还没有建立 |
| `HFH3Control.transition`、`HFH3Resumption.compliant`、`HFH3BaseResume.base_ok` | 已证 | 对端控制流的每一帧见 `RefH3Door.enter_right`，任意单向流见 `RefH3Door.uni_right`，违规时的依据见 `RefH3Fault.stops_grounded`。本侧的控制流按 HF 的规则读回，见 `RefH3Conform.control_reads`。本侧的 SETTINGS 声明动态表容量 4096 和 16 条阻塞流，不恢复会话，见 `RefH3Verdict.settings_compliant` |
| `HFH3Audit.completed_set`、`HFH3RequestPath.finished_message` | 已证 | `RefH3Conform.all_audited`、`RefH3Conform.ended_right`：任意一组双向都已结束的流同时满足，字段段的历史和流的登记对它们是同一份 |
| `HFH3PushChecked.reply`、`HFH3PushChecked.fulfilled`、`HFH3Audit.matched_push` | 不适用 | 服务端不推送，客户端不发 MAX_PUSH_ID，对端因此无权推送 |
| `HFH3Audit.observed`、`HFH3Audit.trace` | 已证 | `RefH3Conform.all_audited`，控制器的状态就是这份审计的状态，双向各一份 |
| `HFQpackTransit.history` | 已证 | 对象是本侧编码、对端解码的方向：不论对端声明的容量和阻塞上限是多少，也不论各字段段和流取消的次序，本侧的字段段构成这样一段历史（`RefH3Conform.spoken`、`RefH3Conform.dialogue_history`，合入 `RefH3Conform.sound_facts` 的 `f3_sections`）。这里的编码器从不使用动态表，RFC 9204 §2.1 允许这样选择；带动态表的程序见[第 11 节](#动态表程序面对任意对端)。反方向的编码器属于对端，本侧作为解码器支持动态表和阻塞流，由上一行的 `HFH3Audit.trace` 约束；双向合并的历史见 `RefH3Finish.deep3_holds` 的 `d3_tables` |
| `HFH3SignalPolicy.immediate`、`HFH3SignalPolicy.reactive`、`HFH3SignalPolicy.resumed` | 环境 | 收到 STOP_SENDING 后按收到的错误码复位该流，由 QUIC 传输库完成。控制器从此不在该流上写出响应，并停止读取尚未回答的请求 |
| `HFGoaway.send`、`HFGoaway.history`、`HFH3Session.advance_notice` | 已证 | 源站在操作员要求不再接受请求时发出 GOAWAY，此后更大的流号都被拒绝且没有处理过（`RefH3Conform.sound_facts` 的 `f3_server`、`RefH3Verdict.leave_noticed`）。标识符用尽时不发。放弃连接时直接关闭，不先发 GOAWAY。客户端不发 GOAWAY。收到的 GOAWAY 见 `RefH3Conform.cut_noticed` |
| `HFH3SessionEarly.early`、`HFH3SessionEarly.permitted`、`HFH3SessionEarly.restart` | 不适用 | 没有早期数据 |
| `HFMultiplexPolicy.client_advice`、`HFMultiplexPolicy.server_advice` | 已证 | HTTP/2 见 `RefH2Conform.persistence`，HTTP/3 见 `RefH3Conform.sound_facts` 的 `f3_persistence`。客户端只在没有请求等待时结束连接，服务端从不主动结束正常的连接。只用于没有失败的连接 |

对端的单向流按首部的类型识别，与流号无关。未知和保留类型读出后丢弃，不引起错误（`RefH3Door.unknown_tolerated`）。流复位、停止发送和连接终止是三种不同的事件。关键流结束时错误码为 `H3_CLOSED_CRITICAL_STREAM`，每种错误与依据的对应见 `RefH3Fault.ground`。程序不提供推送和 CONNECT 隧道，合法的 CONNECT 在该流上得到 4xx，然后停止读取，其他流不受影响。格式错误的 CONNECT 收完后以 H3_MESSAGE_ERROR 复位该流（`RefH3Acts.connects_lawful`、`RefH3Ex.connects_apart`）。

### 1.4 缓存

程序不存储响应，本节入口全部不适用：`HFCachePolicyStore.admission`、`HFCacheStorage.storage`、`HFCacheMutation.received`、`HFCacheValidate.select`、`HFCachePolicyUse.permission_to_use`、`HFCacheReceiptServe.served`、`HFCacheAudit.serve`、`HFCacheAdmission.local_hit`、`HFCacheReceiptGenerate.generating`、`HFCacheValidateUpdate.validation`、`HFCacheRangeInvalidation.event`、`HFCacheStatusDelivery.run`、`HFCacheDuties.retention`。

## 2. 客户端

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFClientStream.outgoing`、`HFClientStream.duties` | 已证 | `RefUserSend.client_sends`，写到连接上的内容恰为这条请求的若干份，见 `RefUserText.user_text` |
| `HFClient.ClientReq` | 已证 | `RefSend.build_safe_send` 用它检查定长正文。分块上传按 `HFClientStream.outgoing` 判定 |
| `HFH3Fields.request_control` | 已证 | `RefH3Message.both_exchange` |
| `HFTranslateTarget.projected` | 已证 | HTTP/2 见 `RefH2Conform.client_targets`，HTTP/3 见 `RefH3Conform.asks_said` 与 `RefH3Verdict.asked_origin`，都对实际写出的请求成立 |
| `HFTargetUri.Sends`、`HFRequestFields.TargetSaid` | 已证 | `RefOutbound.target_check_ok`。`HFRequestFields.TargetSaid` 对 CONNECT 以外的请求就是 `HFTargetUri.Sends` |
| `HFFieldPolicyRoute.ProperTarget`、`HFTargetUri.form_rule`、`HFH1CoverageWire.HostFrom` | 已证 | CONNECT 的目标与 Host 见 `RefHFExtras.connect_host` |
| `HFAuthority.MaySend` | 已证 | `RefHFConforms.ref_conforms`，前提是 `EnvOK` |
| `HFAuthority.AuthoritativeAnswer` | 不适用 | 程序不宣称响应是权威回答。连接具有权威性由 `RefHFConforms.ref_conforms` 给出 |
| `HFClient.MayRetry`、`HFClient.MayPerform`、`HFH2Push.unprocessed_retry`、`HFH3Shutdown.retry` | 不适用 | 不重试，不自动跟随重定向，每条请求都由用户直接发起 |
| `HFAccess.SentAuth` | 不适用 | 不发送凭据 |
| `HFReceive.Holds206` | 不适用 | 不发 Range，也不拼接部分响应 |
| `HFTrailer.TrailerUse` | 不适用 | 尾部只计数，不并入头部 |
| `HFLengthPolicy.ua_length` | 已证 | HTTP/1.1 已证：`RefEntries.client_length`，不主张任何例外。HTTP/2 已证：`RefH2Conform.client_length`。HTTP/3 已证：`RefH3App.job_length`，对每条写出的请求见 `RefH3Conform.asks_said` |
| `HFClient.client`、`HFAuthority.world` | 环境 | 对端是否支持分块由用户用 `--chunk` 声明，地址与证书的事实在 `EnvOK` 中 |

客户端报告的每个响应都归属正确的请求。HTTP/2 见 `RefH2Conform.mux_reports`，HTTP/3 见 `RefH3Conform.report_right`。

## 3. 源站

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `Spec.host_ok`、`HFFieldPolicyRoute.ProperTarget`、`HFTargetUri.form_rule` | 已证 | `RefHFExtras.accepted_target` |
| `HFTargetUri.target_of`、`HFFieldPolicyRoute.OriginAdmission` | 已证 | HTTP/1.1 已证：`RefEntries.admission` 说明被接受的请求由 `HFTargetUri.target_of` 还原出目标，明文连接不接受 https 目标，每个最终响应见 `RefEntries.entries_met`。HTTP/2 已证：服务端把字段段读成它所表示的请求（`RefH2App.as_request`），由同一个源站回答，每个完整的交换见 `RefH2Conform.server_answers`。HTTP/3 已证：同样的读法和同一个服务，见 `RefH3App.duties3`、`RefH3Conform.answers_right`。它同意提供的每条请求，目标都在本机的 https 源站内。`RefH3Verdict.served_origin` 对每个响应给出同一次通信的全部环节：收到的请求实例及其字节区间，读到结束标志的正文（CONNECT 只凭头部拒绝，正文为空），由它们算出并实际写出的响应，以及这个响应的授权决定、目标 URI 和源站 |
| `HFExchange.Exchange` | 已证 | HTTP/1.1 已证：每个最终响应见 `RefEntries.entries_met`，CONNECT 的成功响应见 `RefEntries.switch_entries`。HTTP/2 已证：`RefH2Conform.server_answers`，对象是字段段所表示的请求（`RefH2App.origin_duties`）。HTTP/3 已证：`RefH3App.duties3`、`RefH3Conform.answers_right` |
| `HFCacheAdmission.registered_processing` | 已证 | HTTP/1.1 已证：`RefEntries.entries_met` 对任意方法登记表成立，因为程序不作 `OAlready` 处理。HTTP/2 和 HTTP/3 已证，与上一行相同 |
| `HFRegisteredDate.processing`、`HFOriginInstant.exchange`、`HFValidator.TagsMarked` | 不适用 | 表示没有修改时间和实体标签 |
| `HFNegotiate.Negotiates` | 不适用 | 每个资源只有一种表示，不做协商 |
| `HFRepr.EncodingSent`、`HFGenerate.OriginDate`、`HFTrailer.TrailerGen` | 已证 | `RefConform.final_duties`。HTTP/2 和 HTTP/3 按没有时钟的源站配置，见 `RefH2App.origin_undated`、`RefH3App.undated3` |
| `HFAccess.Challenged`、`HFAccess.AuthExchange`、`HFAccess.guard` | 不适用 | 没有受保护的资源 |
| `HFStatus.Framed` | 已证 | `RefConform.final_duties`、`RefDuty.final_exchange` |
| `HFSwitch.SwitchedOn`、`HFIngressSwitch` | 已证 | `RefSwitch.handoff_boundary`、`RefSwitch.drive_switch` |
| `HFRenegotiate.accepted` | 已证 | `RefEntries.switch_entries` 对每次协议切换给出，客户端的提议见 `RefEntries.upgrade_invited`。HTTP/2 和 HTTP/3 没有 Upgrade |
| `HFDirectTunnel.connected` | 不适用 | CONNECT 只接到内置的回显服务，不向外建立连接 |
| `HFH3SignalPolicy.origin_action` | 已证 | `RefH3Acts.codes_right`：只放弃没有处理的请求，每个复位和停止读取都有依据和相应的错误码。客户端的停止读取同样由这条定理给出 |
| `HFMethod.app`、`HFServerConn.scfg` | 已证 | 具体取值为 `RefApp.ordinary_app` 和 `RefLife.origin`，上述定理都针对它们 |

## 4. 代理

| HF 入口 | 判定 | 依据与说明 |
| --- | --- | --- |
| `HFProxy.FwdReq`、`HFProxy.FwdResp`、`HFRoles.Duty` | 已证 | `RefProxy.proxy_forward`、`RefProxy.proxy_back`，级别为 Should。`HFRoles.Duty` 在代理角色下就是这两个定义 |
| `HFProxy.HopOk`、`HFProxy.LoopOk`、`HFProxy.ViaOk`、`HFProxy.MfOk` | 已证 | 是 `HFProxy.FwdReq` 或 `HFProxy.FwdResp` 的字段 |
| `HFRelayScope.conditions`、`HFRelayScope.preserved`、`HFProcessing.FwdKeeps` | 已证 | `RefHFExtras.conditions_kept` 和 `RefHFExtras.conditions_same` 证明条件字段与 Range 逐行不变，前提是请求没有把它们列入 Connection。不合并字段行，因此不需要较宽的 `HFRelayScope.preserved` |
| `HFField.Combines` | 不适用 | 不合并字段行 |
| `HFFieldPolicyRoute.Removed` | 已证 | 请求见 `RefEntries.request_cleaned`，响应见 `RefEntries.response_cleaned`，头部和尾部两个字段段都在内 |
| `HFTrailerRelay.relay_response` | 条件 | `RefEntries.trailers_dropped`：尾部全部丢弃，向上游发出的请求没有承诺接收尾部。这个入口当且仅当最终输出的字段行满足 `HFField.LinesOk` 时成立。封闭系统内无条件，见 `RefClosed.closed_trailers`。确切条件、反例和责任归属见第 8 节 |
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

现在没有这样的入口。清单中适用于 HTTP/1.1、HTTP/2 和 HTTP/3 的名字都已判为“已证”，第 8 节的一个带有条件。脚本检查这里的名字恰为判定“部分”和“未证”的全部名字，将来有新的缺口时必须写在这里。

这句话只说入口的覆盖。没有对应入口的行为、程序的功能限制、审计的完备性、进展和封闭系统不在其中，见第 9 至 11 节各自的剩余义务清单和[可信边界](TRUST.md)。

## 8. 条件成立的入口

只有一个：`HFTrailerRelay.relay_response`，角色是代理。

**确切条件。** 设 `d` 是一张字段定义表，`u` 是上游响应，`out` 是代理转发的响应。

- `d` 的适用条件是 `HFTrailerRelay.definitions d`：表中允许出现在尾部、又允许重复成行的字段，必须是列表字段。HF 按 RFC 9110 列出的表 `HFField.std` 满足它（`RefEntries.std_definitions`）。
- 对任意这样的 `d`，入口成立当且仅当 `HFField.LinesOk d` 对 `out` 的头部成立，即其中每个占两行以上的名称在 `d` 中都允许重复（`RefEntries.trailers_dropped`）。条件只约束最终保留的字段，不约束被删去的字段。
- 归到上游：`out` 中占多行的名称，除 Via 外，都是 `u` 中原样的那些行（`RefEntries.repeats_kept`）。所以只要 `d` 允许 Via 重复，并且 `u` 中被保留的字段没有违反 `d` 的重复，条件就成立（`RefEntries.relayed_lines`）。

**不能从接收条件推出。** `RefH1Ex.repeated_etag_forwarded` 是代理的一次实际执行：上游的 200 有两行 ETag，代理接受它并原样转发两行，此时 `LinesOk` 对 HF 的标准表不成立，`relay_response` 也不成立。

**责任归属。** 评审列出三种可能，结论分两层：

- 封闭系统内是第一种，由 REF 保证。源站写出的响应没有重复的名称，也没有 Via，因此代理转发的每个响应都满足这个入口，前提已消除（`RefClosed.closed_trailers`）。
- 面对任意上游时是第三种，HF 的这个入口对转发者要求过强。[RFC 9110 §5.3](https://www.rfc-editor.org/rfc/rfc9110.html#section-5.3) 禁止发送者“生成”名称重复的字段行。[§2.2](https://www.rfc-editor.org/rfc/rfc9110.html#section-2.2) 说明，规范使用“generate”时，要求只针对创建这个协议元素的实现，不针对向下游转发已收到元素的实现。代理没有生成那两行 ETag，违反要求的是上游。程序因此没有改动。HF 的转发定义 `FwdResp`（见第 4 节各表）没有这项要求，代理对它无条件成立。

**登记为 HF 的局部规约修正事项（REF-C1）。** 现有的强谓词 `HFTrailerRelay.relay_response` 保留不变，它对自己生成字段行的发送者仍然合适。将来若重新整理 HF，可以补充一个区分生成与转发的入口：代理自己生成、追加或改写的行必须满足 `LinesOk`，原样转发的行只要求保持内容和次序。这项裁定只针对原样转发，不免除代理对自己写出的字段的义务，也不排除个别字段另有的错误处理要求。HF 本身保持闭合，不为此重新启动。

所以这个入口不计入无条件的完整覆盖。

## 9. HTTP/1.1 阶段的最终结论

HTTP/1.1 阶段到此冻结。此后只有新的反例或规范更正才会改动它。

| 目标 | 状态 | 依据 |
| --- | --- | --- |
| 源站、客户端、代理各自的执行符合性 | 已证 | `RefHFConforms.http1_conforms`，客户端要求连接通向目标 |
| 新增入口与整个执行历史绑定 | 已证 | `RefRelayConform.all_decided`、`RefOriginConform.origin_holds` |
| 三个程序的封闭系统，任意调度下的 HF 联合执行 | 已证 | `RefClosed.closed_joint`、`RefHFConforms.closed_conforms` |
| 封闭系统中响应的来源 | 已证，无前提 | `RefClosed.closed_answers` |
| 封闭系统中的 `relay_response` | 已证，无前提 | `RefClosed.closed_trailers` |
| 任意外部上游时的 `relay_response` | 条件成立 | 第 8 节，HF 修正事项 REF-C1 |
| 任意调度下的进展 | 未证明 | 只证明了安全性质，进展定理只覆盖给定的输入族 |
| 提取器、OCaml、操作系统 | 不在证明之内 | [可信边界](TRUST.md) |

HTTP/1.1 阶段没有遗留的开放命题。

### REF-R1 的结论

问题是：HEAD 请求在方法读出之前就被拒绝时，用户收到的响应是否仍有正确的来源。答案是肯定的，命题 `RefClosed.answers_without_premise` 由 `RefClosed.always_answered` 证明。

- **为什么原先需要前提。** HF 的归属定理 `conn_responses` 要求每次拒绝所记录的方法与客户端发送的方法在是否 HEAD 上一致（`Framings`）。它适用于任意服务器，包括拒绝时附带正文的服务器，那时 HEAD 的响应边界确实可能读错。
- **前提不能推出。** `RefClosedEx.head_cut_short` 中源站只读到 `H` 就失去连接。`RefClosedEx.head_unread` 证明此时记录的方法一定不是 HEAD。
- **为什么不需要它。** 两个 REF 服务端，即源站和代理下游，对无法读出的消息都只写一个响应，它的 Content-Length 为 0，没有 Transfer-Encoding（`RefWalk.brief`、`RefRefusals.walk_plainly`）。这样的响应按任何方法读，八位组与内容都相同（`RefRefusals.brief_wrote_for`）。
- **一般的定理。** `RefRefusals.brief_responses`：任意客户端与任意服务器的持久连接上，只要每次拒绝都是这样的响应，并且服务器没有因空闲而写 408，客户端读到的每个响应就是服务器为同号请求写出的。它不提记录的方法，也不限于 REF 的程序。HF 没有改动。
- **方法已读出的拒绝。** 代理以 403、417 等拒绝已读出头部的请求时，响应按该请求自己的方法分帧，不需要上述性质。

## 10. HTTP/2 阶段的结论

REF-X26 至 X45，含交叉评审 REF-F18 至 F22 的整改。**本阶段已由用户验收并冻结**，此后只有新的反例或规范更正才会改动它。清单中适用于 HTTP/2 双端的入口全部已证。X36 至 X45 给出[封闭系统](#http2-封闭系统)。单个程序的总结论是 `RefHFConforms.http2_conforms`：对端发来任意字节、任意切分和中断，客户端与源站的每次执行在每个时刻都满足 `ProvedConformance`，不论连接是在继续、已经完成还是被放弃，放弃时另有依据。源站没有前提，客户端要求连接通向目标源站，并且用户事先知道该源站支持明文 HTTP/2。各项内容合在 `RefH2Conform.http2_holds` 中。

入口全部已证，不等于程序没有偏差。清单只覆盖列出的入口，某个协议行为没有对应的入口时，总定理就不会提到它：合法的 CONNECT 曾经使整条连接结束，当时的入口也全部已证。因此每个阶段还要分别核对定理的强度和程序的实际行为。

| 阶段 | 内容 | 依据 |
| --- | --- | --- |
| X27 | 连接前言、SETTINGS 及其确认、初始状态、对端的并发上限 | `RefH2Conform.client_start`、`RefH2Conform.client_preface`、`RefH2Conform.mux_conforms`、`RefH2Conform.client_opens` |
| X28 | 帧的解析、生成和错误处理 | `RefH2Conform.mux_conforms` 的 `h2_frames`、`RefH2Wire.frame_read`、`RefH2Abort.stops_grounded` |
| X29 | HPACK 编解码、动态表与界限 | `RefH2Watch.kept_table`、`RefH2Watch.kept_settings`、`RefH2Conform.blocks_accepted` |
| X30 | 流的生命周期与多路复用 | `RefH2Watch.over_session`、`RefH2Conform.mux_prompt` |
| X31 | 流量控制，包括窗口变小、变负和补充 | `RefH2Watch.kept_flow` |
| X32 | 请求、100 与其他中间响应、最终响应、尾部、Content-Length | `RefH2Conform.server_answers`、`RefH2Conform.server_prompt`、`RefH2Conform.client_script`、`RefH2Conform.mux_reports` |
| X33 | RST_STREAM、GOAWAY、结束与放弃 | `RefH2Abort.runs_end`、`RefH2Abort.ended_stays`、`RefH2Abort.farewell_truthful`、`RefH2Abort.ground_classed`、`RefH2Conform.persistence` |
| X34 | 内部失败 | 不可达，`RefH2Safe.never_stuck` |
| X35 | 总定理 | `RefHFConforms.http2_conforms` |

结论不是空的：`RefH2Ex.two_streams_served` 是两个 REF 程序之间一次完整的执行，一条连接上的 GET 和 POST 都得到回答，双方读完对方写出的全部内容。`RefH2Ex.refused_with_goaway` 是对端违反协议时以 GOAWAY 结束的一次执行。放弃连接的三类各有一个可以到达的输入：格式错误的 CONNECT、`ftp` 方案的请求（`RefH2Ex.other_scheme`）和多余的 SETTINGS 确认（`RefH2Ex.second_ack`）。

客户端停止之前恰好报告一次，其中每条请求恰好有四种结果之一。连接正常完成、对端关闭或者中途失败时都是如此（`RefH2Conform.mux_closes`、`RefH2Conform.shown_once`），失败之前已经完成的响应不会丢失，见具体执行 `RefH2Ex.failure_keeps_results`。结果的含义由 `RefH2Conform.mux_reports` 证明：得到完整的响应，流被复位，服务端声明未处理或者根本没有发出，连接中断而结果不明。只有第三种情况可以放心重试，程序自己不重试。

连接管理的建议（`client_advice`、`server_advice`）只用于没有失败的连接，见 `RefH2Conform.persistence` 中的 `managed`。失败的连接没有“保持”的计划，由放弃的依据、分类和 GOAWAY 单独约束（`RefH2Abort.runs_end`、`RefH2Abort.ended_stays`）。

### HTTP/2 封闭系统

REF-X36 至 X45。[RefH2Pair](../theories/RefH2Pair.v) 的 `closed` 把 HTTP/2 客户端和源站两个程序直接连在一起。系统的每一步是其中一个程序执行自己控制器的一条命令：写出任意长度的一段，读入对方已经写出而自己还没有读的任意一段，报告结果，或者看到连接结束。没有外来的字节，也没有对调度的假设。参数 `cuts` 为真时，连接可以在任何时刻中断；为假时，只有客户端已经完成并且内容读完，源站才会看到连接结束。

总定理是 `RefHFConforms.http2_closed`，内容分为两部分。对任意切分、调度和中断：

| 结论 | 定理 |
| --- | --- |
| 每个程序在系统中的历史就是它单独的一次执行，因此双端的 `ProvedConformance` 成立 | `RefH2Pair.closed_runs`、`RefHFConforms.http2_closed` |
| 任何一端都不会放弃连接。对端满足 HF 的审计这一前提由另一个程序兑现 | `RefH2Closed.closed_holds` 的 `cl_never` |
| 双端各有一份 HF 审计历史，与实际收发的字节对应；一端听到的帧是另一端说出的帧的开头一段，逐帧逐字节相同 | `cl_logs` |
| 每条读到的请求和响应都有来源，内容见下文 | `cl_requests`、`cl_replies` |
| 源站写出的每个响应，都是在完整读到同一条流上的请求之后写的，这条请求与客户端发出的相同 | `cl_cause` |
| 客户端对每条请求的结论准确：得到的响应就是源站对这条请求的回答；否则是未处理或中断，前者表示源站没有收到它 | `cl_results`、`cl_shows` |

对不中断的传输，还有进展的结论：

- 不论怎样调度和切分，不可能无限地执行下去（`RefH2Closed.closed_ends`）。
- 执行没有结束时总有一步可走，走不动时双方都已完成，客户端报告了每条请求的正确响应（`RefH2Closed.closed_done`、`RefH2Closed.closed_completes`）。流量控制不会使双方互相等待（`RefH2Rest.at_rest`）。

这里没有公平性假设。上面两条合起来说明，只要还有事可做时系统不停下，它就会以全部请求得到回答而结束。

**来源。** 归属用流号、流内的消息序号和连接上的位置来说，不用内容来说。[RefH2Origin](../theories/RefH2Origin.v) 从双端的审计历史直接算出两份记录：写方的每条消息是一个实例，标识为（流号，流内序号）；读方的每条消息记下位置、它被归到的流，以及这个位置上写出的是哪个实例。记录的类型就是 HCC-X1 定义所用的 `XOne.wrec` 和 `XOne.rrec`，供以后与 SD-II 和 HS 对接，作为从实际执行推出来源证据的参考。`traced` 的结论是：每次读取的来源就是它所归到的那条流上的第 0 条消息，读到的字段段与写出的相同，内容是写出内容的开头，消息结束时两者相等；没有一个实例被读取两次；第 n 个消息帧读到的就是写出的第 n 个。这里只用了 HCC-X1 的记录类型，没有证明 HCC-X1 的判定本身。

内容相同时归属仍然成立，而且结论不是由内容推出的。`RefH2Flows.content_is_no_origin` 是一次具体的执行：两个相同的 GET 得到相同的响应，各自的来源是流 1 和流 3。把两个响应对调之后，每条流上看到的内容没有任何变化，比较内容发现不了，来源记录却指向错误的实例，`traced` 不成立。

**支持的输入。** `RefH2Ex.support_duty` 由 `RefH2Support.support` 证明，REF-F21 完成。`RefH2Support.served_jobs` 只检查请求本身：客户端接受这批请求，并且至少有一条。GET 与任意内容的 POST 在同一连接上属于这一族，内容只要求其长度的十进制写法不超过 126 位（`RefH2Support.get_post_served`），命题原来要求的上限是 1000 个八位组。请求的条数不限于两条。

**复位、GOAWAY、窗口和设置。** 这两个程序之间不会出现 RST_STREAM，也不会在中途出现 GOAWAY，SETTINGS 各发一次且内容固定。所以这些情形针对任意对端证明，再用具体执行说明：

| 情形 | 一般定理 | 具体执行 |
| --- | --- | --- |
| 流被复位 | `RefH2Conform.mux_reports` | `RefH2Flows.reset_beside_answer`：第一条被复位，第二条照常得到回答。`RefH2Flows.reset_at_server`：源站放弃被复位的请求，回答下一条 |
| GOAWAY 与未处理的请求 | `RefH2Conform.mux_reports` | `RefH2Flows.goaway_leaves_out`：号码以内的请求得到回答，其余报告为未处理；还没有发出请求时全部不发 |
| 窗口用尽与恢复 | `RefH2Flows.client_prompt`、`RefH2Flows.server_goes_on` | `RefH2Flows.window_used_up`：70000 个八位组的 POST 用尽窗口，后一条 GET 先得到回答，窗口恢复后 POST 完成。响应的次序与请求相反，来源仍然正确 |
| SETTINGS 改变窗口 | 同上，以及 `RefH2Watch.kept_flow` | `RefH2Flows.settings_change_window`：初始窗口为 0，改为 4，再改回 0 使可用量成为 -4，然后由 WINDOW_UPDATE 和 SETTINGS 恢复 |
| 连接中断 | `RefH2Closed.closed_holds` | `RefH2Flows.lost_though_answered`：源站已经写完两个响应，客户端只读到一个，另一个报告为中断，不说成未处理 |

`client_prompt` 和 `server_goes_on` 说的是：不论对端发来什么，程序等待输入时，还没有发完的内容只可能在等三件事之一，即该流被 GOAWAY 排除，该流有流量控制的欠账，或者没有可用的窗口。

边界如下：

- 系统是客户端直接连接源站，中间没有代理。
- 进展的结论依赖指定的对端和传输模型，只对这两个程序之间的连接成立，不能推广到第三方 HTTP/2 实现。`served_jobs` 只检查请求，`SupportedInput` 还要求执行属于这个系统（`paired2`）。
- 每次读写都有正的进展：系统的一步至少写出或读入一个八位组。没有结果的读写不算一步，由适配层等待，不在模型中。
- 这两个程序直接相连时不出现中途的 GOAWAY、RST_STREAM 和变化的 SETTINGS。这些情形只由单端定理和具体执行覆盖，没有包含它们的双端一般进展定理。
- 中断之后不会重连或重试，未处理的请求只是如实报告。
- 传输是有序、可中断的字节流，提取器、OCaml 和套接字仍在[可信边界](TRUST.md)中。

### 剩余义务清单

没有 HF 入口剩余。以下是总定理没有说的内容、程序的限制和需要记住的内部约定。

| 编号 | 事项 | 影响 |
| --- | --- | --- |
| REF-H2-1 | 已解决（REF-F18）。合法的普通 CONNECT 在该流上得到 4xx，连接继续 | 不提供隧道，这是不支持的功能 |
| REF-H2-2 | 未解决。审计的完备性没有证明，审计不接受一段输入不说明对端违反 RFC。已经证明的协议错误单独成类并附独立证据，其余的拒绝不声明对端违规（REF-F20）。请求的字段段和消息、响应的字段段有完备的判定（`RefH2Message.lawful_complete`、`RefH2Message.answering_complete`），响应的内容长度和尾部等没有 | 第三类中可能混有对端真正的错误，此时错误码为 INTERNAL_ERROR，不够具体 |
| REF-H2-3 | 已解决（REF-F21）。支持输入族与两条流的完成由 `RefH2Support.support` 证明，调度和切分的限制由 `RefHFConforms.http2_closed` 去掉 | 输入族以对端是本仓库的程序为条件 |
| REF-H2-4 | 在封闭系统内已解决，见上文。面对其他对端没有进展定理，已证明的是程序只在无话可说时等待，此时每条完整的请求和每个 CONNECT 都已开始回答，没有发完的内容只在等窗口或被 GOAWAY 排除 | 对其他对端是安全性质，不是活性 |
| REF-H2-5 | 单条流的错误都按连接错误处理。RFC 9113 §5.4.1 允许这样做 | 同一连接上的其他请求一并结束 |
| REF-H2-6 | 发送的字段名和值都不超过 126 个八位组，接收的 HPACK 字符串最多 65536 个八位组 | 实现限制，超出时客户端拒绝启动，接收方结束连接 |
| REF-H2-7 | 每写一帧都从历史重新计算，用时随连接内的帧数平方增长 | 只影响速度，参考程序不宜传送大文件 |
| REF-H2-8 | 适配层的 10 秒读取超时按中断处理，不发 GOAWAY | 见[可信边界](TRUST.md) |
| REF-H2-9 | 内部约定，不是未证的义务。为了沿用 HTTP/1.1 的拒绝规则，`RefH2App.as_request` 把 CONNECT 转成内部请求时加上一行 `Connection: close`。这一行只表示内部的策略，不会写到 HTTP/2 连接上 | 以后证明跨协议转换时，不能把它当作客户端发来的字段 |

不提供 TLS 与 ALPN、推送、早期数据、CONNECT 隧道和扩展 CONNECT，对应的入口标为“不适用”。提取器、OCaml 和操作系统仍在[可信边界](TRUST.md)中。

## 11. HTTP/3 阶段的结论

REF-X46 至 X55，评审有条件通过，REF-F23、REF-F24 整改完成后合入。清单中适用于 HTTP/3 双端的入口全部已证。单个程序的总结论是 `RefHFConforms.http3_conforms`：对端发来任意字节，传输报告任意次序的事件，客户端与源站的每次执行在每个时刻都满足 `ProvedConformance`，不论连接是在继续、已经完成还是被放弃，放弃时另有依据和归责。环境条件是证书覆盖 `o` 并已验证，本机名称属于 `o`，客户端的连接还要通向 `o`。各项内容合在 `RefH3Acts.http3_holds` 中。

控制器为此重写。它的状态就是 HF 审计的状态，请求流的双向各有一份：对端发来的，以及本侧写出、由对端按 HF 读到的。两份用同一组函数读出，所以“自己写出的内容通不过审计”可以排除。

| 阶段 | 内容 | 依据 |
| --- | --- | --- |
| X46 | 适用入口与剩余义务 | 第 1.3、2、3 节的 HTTP/3 部分，下文的剩余义务清单 |
| X47 | QUIC 的执行接口与可信边界 | [可信边界](TRUST.md#quic-与-http3-的分工)，`RefH3Fault.outside` |
| X48 | 单向流、控制流、SETTINGS | `RefH3Door.uni_right`、`RefH3Conform.control_reads`、`RefH3Conform.peer_started`、`RefH3Verdict.settings_compliant` |
| X49 | 帧的解析、生成和错误处理 | `RefH3Wire.frame_back`、`RefH3Conform.all_audited`、`RefH3Fault.stops_grounded` |
| X50 | QPACK，动态表与阻塞流 | `RefH3Conform.spoken`、`RefH3Conform.all_audited`、`RefH3Conform.sound_facts` |
| X51 | 请求、100 与其他中间响应、最终响应、尾部、Content-Length | `RefH3Conform.answers_right`、`RefH3Conform.asks_said`、`RefH3Conform.report_right` |
| X52 | 复位、取消、GOAWAY、结束 | `RefH3Acts.h3_run`、`RefH3Acts.codes_right`、`RefH3Conform.cut_noticed` |
| X53 | 放弃连接的依据，内部失败 | `RefH3Verdict.given_up`、`RefH3Fault.no_audit_only`、`RefH3Safe.never_stuck` |
| X54 | 支持的输入族与进展基础 | `RefH3Support.supported_lives`、`RefHFConforms.http3_progress` |
| X55 | 总定理 | `RefHFConforms.http3_conforms` |

结论不是空的。`RefH3Ex.all_served` 是两个 REF 程序之间一次完整的执行：两个相同的 GET 和一个 POST，响应以相反的次序到达，每个任务都得到自己的响应，两侧读到的正是对方在每条流上写出的字节。`RefH3Ex.table_awaited` 中一条请求引用还没有到达的动态表条目，它等待，另一条流先得到回答，表项到达后先发确认再回答它。

客户端停止之前恰好报告一次，每条请求有六种结果之一：完整的响应，流被复位，GOAWAY 声明未处理，响应格式错误，用户自己取消，连接结束而结果不明。每种结果的含义见 `RefH3Conform.report_right`。

### 放弃连接的归责

沿用 HTTP/2 的分类。`RefH3Fault.blame3` 把每个原因归为下列之一，程序输出的文本也按它区分（`RefH3Ex.three_causes` 各有一个可以到达的输入）：

| 归责 | 含义 |
| --- | --- |
| 对端违规 | 依据写明对端违反的 HF 规则和相应的字节：流与帧的用法、编码器指令、解码器反馈、消息的次序、无法解码的字段段、关闭关键流 |
| 本地限制 | HF 接受对端的内容，是本程序的界限拒绝了它：字段段或编码器指令中的整数超过 10 个八位组或 2^62 - 1。错误码仍属于 QPACK，不说明对端有错 |
| 传输 | 传输层报告了 QUIC 排除的事件，例如协商结果不是 h3，或者客户端收到从未开启的流。这不说明对端有错 |
| 审计拒绝 | HTTP/2 有这一类，HTTP/3 没有（`RefH3Fault.no_audit_only`），因为每次拒绝都附有被拒绝的内容和它违反的规则 |
| 本程序失败 | 不会发生（`RefH3Safe.never_stuck`） |

“没有审计拒绝这一类”不是审计完备的定理。它说的是程序放弃连接的每个原因都另有依据，不说 HF 之外的所有合法实现都会被接受。

### 支持的输入与进展

`RefH3Support.script_ok` 只检查对端的消息，运行之前就能计算。族内包括：任意多条消息，字段段用静态表和原文表示，内容分成任意多个 DATA 帧，任何允许的位置上的未知帧，未知类型的单向流；客户端一侧还包括中间响应和尾部。字节的切分以及不同流之间的交错任意。控制流是本仓库程序自己的 SETTINGS，解码器流没有指令。客户端接受的每个任务，它写出的请求在族内（`RefH3Support.job_supported`）；源站对这样的请求写出的响应也在族内，不论内容是什么、前面有没有 100（`RefH3Support.answer_supported`）。客户端不发 CONNECT。其他客户端发来的 CONNECT 会得到 4xx，这种响应不在上述结论之内。

族内的结论（`RefHFConforms.ref_lives`、`RefHFConforms.http3_progress`）：连接不会被放弃；源站收齐的每条请求都已得到服务定义的回答，并结束该流；客户端收齐全部响应时已经完成，并报告了每个任务的响应。

族外没有进展的承诺，只有单端的安全性质：对端使用动态表，GOAWAY，流复位与停止发送，其他 SETTINGS。字节最终会到达是传输和对端的事，这里不作声明。两个程序直接相连时的进展见下文的封闭系统。

### 为封闭系统保留的来源信息

[RefH3Origin](../theories/RefH3Origin.v) 从字节直接算出消息头的实例，不看内容：每个实例记下流号、流内序号和它在该流上占用的八位组区间。名字的形式与 HCC-X1 的 `XOne.iid` 相同。

| 结论 | 定理 |
| --- | --- |
| 实例只随字节增加，已有的不变 | `RefH3Origin.instances_grow` |
| 实例的区间单独读出就是那个 HEADERS 帧，同一流上流号与序号确定实例 | `RefH3Origin.instance_octets`、`RefH3Origin.named_once` |
| 程序读到或写出的每个字段段都对应一个实例，并对应日志中解码它的那个 QPACK 字段段 | `RefH3Origin.taken_placed`、`RefH3Origin.given_placed` |
| 每个八位组由确定的一次传输事件带来，或由确定的一次动作写出 | `RefH3Origin.octet_brought`、`RefH3Origin.octet_written` |
| 传输按序不变地传送一条请求流时，一端读到的事件是另一端写出的事件的开头，每个读到的实例就是写出的那个，流号、序号和区间都相同 | `RefH3Origin.crossed` |
| 内容相同不说明来源相同 | `RefH3Origin.content_is_no_origin`、`RefH3Ex.equal_answers` |

`crossed` 以传输的行为为前提，下文的封闭系统兑现这个前提。没有证明 HCC-X1 的判定。

### HTTP/3 封闭系统

REF-X56 至 X65，用户已验收，HTTP/3 双端封闭系统阶段闭合。[RefH3Pair](../theories/RefH3Pair.v) 的 `closed3` 把 HTTP/3 客户端和源站两个程序放在同一条 QUIC 连接的两端。系统的每一步是传输向其中一方报告一个事件，这一方的控制器随即作出动作，动作写出的内容交给传输。没有外来的字节。

传输能报告什么由 `RefH3Pair.brings` 规定，这就是对 QUIC 的全部要求：

| 事件 | 条件 |
| --- | --- |
| 连接建立，协商结果为 h3 | 每一方一次，在其他流事件之前 |
| 某条流上到达一段内容 | 接在这条流已到达的内容之后，是对方在这条流上写出而尚未到达的下一段，长度任意 |
| 流结束 | 只有一次，在这条流的最后一个八位组之后，并且对方确实结束了这条流 |
| 流复位、停止发送 | 对方确实这样做过 |
| 连接结束 | 只有一次，在任意一方关闭连接之后的任何时刻；参数 `cuts` 为真时可以在任何时刻。还在途中的内容随之丢失 |

不同流之间没有次序，一条流上的内容可以越过另一条流上更早写出的内容，也没有规定下一个事件是哪一个。丢包、重传、流量控制和流数上限属于 QUIC，在这里表现为内容晚到。

总定理是 `RefHFConforms.http3_closed`。对任意切分、交错和中断：

| 阶段 | 结论 | 定理 |
| --- | --- | --- |
| X56、X57 | 每个程序在系统中的历史就是它单独的一次执行，因此双端的 `ProvedConformance` 成立，其中包括源站每个响应的授权结论 | `RefH3Pair.closed3_runs`、`RefHFConforms.http3_closed` |
| X58 | 每条流上，一方已经读到的是另一方已经写出的开头一段；读到流结束时已读完全部内容。双向的所有流都如此，包括控制流 | `RefH3Closed.closed3_holds` 的 `c3_up`、`c3_down` |
| X59、X60 | 一方写出的内容全部可以事先写明，正好是另一方支持的输入族。双方都不使用动态表，不发送 QPACK 反馈，不发 100 | `RefH3Speak.server_party`、`RefH3Speak.client_party`、`RefH3Pair.stands_step` |
| X61 | 任何一方都不会放弃连接，不会复位或拒绝任何流；只有客户端在完成之后关闭连接，用正常的错误码 | `c3_never`、`c3_mild`、`c3_closes` |
| X62、X63 | 读到的每个请求和响应都对应确定的任务，事件是写出事件的开头；读到的每个字段段就是写出的那个实例，流号、序号和八位组区间相同，双方各自的 QPACK 日志中都有它 | `c3_requests`、`c3_replies` |
| X62、X63 | 源站在一条流上写出响应时，已经完整读到这条流上的请求；这条请求就是客户端写出的，写出的就是源站对它的回答 | `c3_cause` |
| X63 | 执行中的任何时刻，客户端对每个任务的记录要么是正确的响应，要么是 `Lost3`，没有第三种。执行还在进行时，`Lost3` 只说明还没有取得回答，不说明连接已经结束 | `c3_results` |
| X63 | 报告只在客户端停止时给出，内容就是那时的记录。报告中的 `Lost3` 才表示连接结束而结果不明 | `c3_report` |

进展（X64）：

- 任何执行的步数都有事先可知的上限，因此不可能无限地执行下去，中断与否都如此（`RefH3Closed.closed3_bounded`、`RefH3Closed.closed3_ends`）。
- 连接不中断时，只要还没有完成，就总有一个事件可以发生。没有事件可以发生时，客户端已报告每个任务的正确响应并关闭连接，源站也已得知（`RefH3Closed.closed3_done`、`RefH3Closed.closed3_completes`）。
- 需要的公平性是最弱的一种：还有事件可以发生时，传输不永远停在原地（`RefH3Closed.fair_schedule`、`RefH3Closed.fair_finishes`）。不要求每条流都轮到，因为总量有限，其他流的事件终会用完。

结论不是空的。`RefH3Ex.closed_served` 说明两个相同的 GET 和一个 POST 有这样一次完成的执行，而且不论哪条流先到，完成时的报告都是同一份。

边界如下：

- 对端是指定的：结论只说本仓库的两个程序相连，不能推广到任意合法的对端。
- QUIC 是上表所列的模型，不是形式化的 QUIC。“还有事件可以发生时终会发生”是对传输的假设，流量控制或丢包使内容永远不到达的情形不满足它。
- 这个系统中没有要求源站停止接受请求的操作（`H3Leave`），因此没有 GOAWAY，也没有复位、动态表和其他 SETTINGS。它们在下面两个更宽的系统中。
- 控制器对一个事件的全部动作作为一步完成。分段写出由传输把内容切成任意小段到达来表示。

### HTTP/3 的流复位、GOAWAY 与动态表

X66 至 X75 在上面的封闭系统之外另立两个更宽的系统。原有定理的陈述没有改动，原来的系统是第一个系统的特例（`RefH3Wide.closed3_wide`）。

**取消、复位与 GOAWAY（X66 至 X70，`RefHFConforms.http3_wide`）。** 任何时刻，用户可以取消一条请求（`H3Cancel`），源站的操作员可以拒绝一条尚未回答的请求，也可以要求停止接受新的请求（`H3Leave`）。传输由 `RefH3Wide.carries` 规定，比 `RefH3Pair.brings` 多一点：一方要求对方停止发送之后，对方的 QUIC 可能自行复位该流，因此要求停止的一方可以收到复位。

| 结论 | 定理 |
| --- | --- |
| 双方在系统中的历史都是各自单独的一次执行，`ProvedConformance` 在各自的 `EnvOK` 下成立，双方都不放弃连接 | `RefH3Wide.wide3_runs`、`RefHFConforms.http3_wide` |
| 每条请求的结局有对应的原因：取消、拒绝、GOAWAY，或正确的响应。被拒绝或在 GOAWAY 之后的请求，源站在该流上没有写出任何内容 | `RefH3Life.wide3_holds` |
| 传输的步数有事先可知的上限；不中断时，停下来的执行已经完成，每条请求都有结局 | `RefH3Through.wide3_bounded`、`RefH3Through.wide3_done` |
| 用户和操作员可以在运行中不断提出要求，只要传输不永远停住，执行仍会完成 | `RefH3Through.wide_finishes` |
| 没有人放弃的请求得到正确的响应 | `RefH3Through.wide3_served` |
| 一次执行中四条请求分别得到响应、被用户取消、被源站拒绝、被 GOAWAY 排除 | `RefH3Ex.wide_fates` |

**动态表（X71 至 X75，`RefHFConforms.http3_dynamic`）。** `RefH3Dynamic` 在不改动的控制器与连接之间加一层：写出时用动态表重新编码字段段并在编码器流上发送插入指令，读入时按对端的指令维护自己的表，引用未到表项的流等待，其余的流照常进行。双方各自选定表容量与阻塞流上限，在 SETTINGS 中声明，两边可以不同，也可以为 0。

| 结论 | 定理 |
| --- | --- |
| 每次执行都有一次对应的 `wide3` 执行，内部控制器的状态、动作（写出除外）、用户的要求和结束的流都相同，因此前一表的安全性结论照样适用于内部控制器 | `RefH3Deep.deep3_twin`、`RefH3Finish.deep3_holds` 的 `d3_wide`、`d3_acts`、`d3_ended`、`d3_users` |
| 每条请求流上写出的是同一条消息，DATA 不变，每个 HEADERS 换成一个字段段实例；读的一方得到的事件是这条消息的开头 | `d3_streams` |
| 每一方在 SETTINGS 中声明自己的限制，对方遵守。两个方向上，编码器、编码器流和解码器都处在 `HFQpackTransit.history` 的同一个历史中 | `d3_settings`、`d3_tables` |
| 解码过程是 HF 的一条 `trace`，解码器流上写出的正是它的确认、取消和插入计数 | `d3_reading`、`d3_reports` |
| 双方都不放弃连接，因此没有越过容量或阻塞上限，没有引用不存在或已淘汰的条目 | `RefHFConforms.http3_dynamic` 的第一部分 |
| 已结束的流没有读完时，必定还有插入指令在途。所以连接不中断而传输停下时，没有流还在等待 | `RefH3Deep.gate_through`、`RefH3Deep.deep3_done` |
| 传输自身不能无限进行；不中断时，停下来的执行已经完成；从任何状态出发都有一种完成的走法 | `RefH3Finish.deep3_ends`、`deep3_through`、`deep3_completes` |
| 没有人放弃的请求得到正确的响应 | `RefH3Finish.deep3_served` |
| 两个响应引用同一个条目，都先于插入到达，两条流都在等待，插入到达后都得到 200 | `RefH3DeepEx.overtaken` |

边界如下：

- 上表的双端结论针对两个指定的程序。单个程序面对任意对端的结论见[下文](#动态表程序面对任意对端)。
- 动态表的外层没有单独的 `ProvedConformance`。整条连接的合规是对内部控制器所见的执行说的，外层的 QPACK 合规由上表的历史与 `trace` 给出。两者都不包括 `EnvOK` 中的外部条件。
- **动态编码的方向（REF-F25）。** 处理能力是双向的：两端都有动态表的编码器和解码器，定理对两个方向都成立。实际用到动态编码的只有源站的响应。客户端在建立连接时立即发出全部请求，这时对端的 SETTINGS 还没有到达，编码器尚未建立，所以请求按静态表写出，客户端的编码器流上至多有一条设置容量的指令。请求方向的结论在这一点上没有非平凡的封闭执行为证；源站解码动态编码的请求，由单端定理、逐事件测试和独立客户端（ls-qpack）的测试覆盖。
- **不会永久阻塞的含义（REF-F26）。** 结论限于传输自身推动的执行，即 `RefH3Finish.brought3` 这个关系：它是良基的；连接不中断时，没有完成就总有一个传输事件可以发生；从每个可达状态都有一种完成的走法。这排除了传输模型中的死锁。用户和操作员在运行中不断提出要求的情形由 `RefHFConforms.http3_dynamic_fair` 单独证明（REF-X84）。
- 流量控制和 QUIC 协议栈仍然没有形式化。

**互操作发现的缺陷，已修正，保留为永久回归案例（REF-F27）。** 动态表层最初用最多两个八位组的长度转交读到的帧，对端发来超过 16383 个八位组的单个帧时，内部控制器会误判为对端违规（0x106）。本仓库的程序不写这样的帧，因此双端定理不受影响，也看不出它。与独立 HTTP/3 层的测试发现了它。

`RefH3Dynamic.retell_back` 直接覆盖两种帧，长度均小于 2^62，之后的八位组不受影响：

| 帧 | 结论 |
| --- | --- |
| DATA | 内部控制器读到的正文与动态表层读到的相同 |
| HEADERS，包括尾部 | 内部控制器读到的是同一组字段行用静态表重新编码的字段段，不是对端写出的那些八位组 |

其他帧不在它的范围内：请求流上的未知帧由动态表层读过后不再转交，控制流不经过这一转交。动态表层对任意对端的整体忠实性见[下文](#动态表程序面对任意对端)的 `Input3`。

回归案例是 `test_mux.py` 的 `h3_long_frames`：请求与响应、DATA 与 HEADERS（含尾部），长度取 16383、16384、40000、70000，带与不带动态表各一遍。`independent_client` 和 `independent_server` 另以独立实现写出的 40000 个八位组的单个 DATA 帧覆盖两个方向。这个案例说明，两个经过证明的程序能够互相通信，不足以说明它们与其他实现相容。

### 动态表程序面对任意对端

**总定理（X83，`RefHFConforms.http3_dynamic_conforms`）。** 设 `T` 是带动态表的客户端或源站单独的一次执行，对端与传输事件任意，`y` 是执行到任一时刻的状态。那么外部执行 `T` 满足 `RefH3Any.Dynamic3`，并对应一条内部控制器的执行 `t`，`t` 在 `EnvOK` 下满足 `ProvedConformance`。`ProvedConformance` 说的是 `t`，不是 `T`；两者由 `Dynamic3` 联系（REF-F28）。下列结论同时成立。

| 结论 | 定理 |
| --- | --- |
| `t` 是控制器单独的一次执行，在 `EnvOK` 下满足 `ProvedConformance`，放弃连接时有 `PermittedAbort` | 总定理的第二至第四部分 |
| **读入。** 请求流和编码器流的读取是 HF 的一条 `trace`，从本端声明的表容量和阻塞上限开始，表由编码器流的八位组确定。控制器在每条请求流上听到的，正是从对端八位组中读出的事件；流的结束只在全部读完后告知 | `RefH3Any.Input3`、`RefH3Any.dynamic3_holds` |
| **写出。** 请求流上是控制器写出的消息，只有字段段可以换一种编码；编码器流和解码器流、SETTINGS 与控制流各自的内容完全确定 | `RefH3Writes.nested_wrote` |
| **有条件的读回。** 对端的表状态满足下文列出的条件时，它把字段段解码为控制器写出的字段行，或者等待尚在途中的插入 | `RefH3Any.sections_read` |
| 客户端写出的每条请求对应一个任务，目标都是本连接的源站 | `RefH3Any.dynamic3_asks` |
| 放弃连接的原因归为对端、本端的限制或传输，任何输入下都不是本程序的内部失败 | `RefH3Any.dynamic3_sound` |
| 连接在某一个事件上被放弃，依据写在对端到此为止发来的八位组上，此后不再有任何动作 | `RefH3Any.dynamic3_given_up`、`RefH3Blame.told_off` |
| 对端的编码器流引用不存在的表项，源站在这个事件上以 QPACK_ENCODER_STREAM_ERROR 放弃连接 | `RefH3DeepEx.refused_line` |

**公平调度（X84，`RefHFConforms.http3_dynamic_fair`）。** 两个带动态表的程序相连，用户可以不断取消、操作员可以不断拒绝或要求停止接受请求，只要传输在还有内容可送时不永远停住，执行就会到达双方都已结束的状态，每条请求都有结局，没有人放弃的请求得到正确的响应。传输先送哪条流、怎样切分、插入与字段段谁先到都不作要求。证明的要点是：一次操作要么什么也不改变，要么用掉有限的一份余量（`RefH3Fair.act_stirs`）。

边界如下：

- 放弃连接的依据（`RefH3Any.dynamic3_given_up`）有两个例外，都明确写在陈述中，合并登记为 REF-H3-11。第一，对端在流结束之后又送来八位组（`RefH3Blame.past_end`），QUIC 排除这种事件。第二，条件 `RefH3Tried.modest` 要求解码后的每个字段段、字段行和正文块短于 2^62 个八位组。更长的内容无法装进转交给控制器的帧，这时放弃的依据没有证明。两种情形下，“不是内部失败”“控制器这一侧合规”以及读入和写出的结论仍然成立。
- 读入的结论针对连接仍在进行的时刻。它对执行的每个前缀成立，因此覆盖到放弃或结束之前的最后一刻。
- **读回的条件（REF-F29）。** `RefH3Any.sections_read` 不是对任意对端无条件成立的。静态编码的字段段无条件读回；动态编码的字段段 `s` 要求对端的表状态 `u` 与本端编码器的状态 `e` 有下列关系：

  | 条件 | 来源 |
  | --- | --- |
  | 编码器的历史合法，并且遵守对端声明的容量与阻塞上限 | 已证，`RefH3Encodes.coded_right`，由 `ledger` 携带 |
  | `replay`：`u` 是按序应用本端编码器流的一段前缀得到的，其余指令仍在途中 | 对端与传输的条件，没有证明 |
  | `s` 仍未得到确认（Required Insert Count 为零的不需要） | 关于时刻的条件。确认之后引用的表项可以被淘汰 |
  | `expand`：`s` 在编码器的表中展开为原来的字段行 | 对每个未确认的 `s`，已证它展开为以 `s` 写出过的一组字段行（`RefH3Encodes.coded_right`）；定理的前提指明就是 `fs` 这一组 |
  | `known e <= inserted u`：编码器认为对端已有的插入数，不超过对端实际应用的插入数 | 对端如实报告的条件，没有证明 |

  因此单端总定理没有推出：任意两个独立合规的端点对同一字段段的解释一致。那是 HF-X-VI 的一般命题，其中 HFX-O1（同一方向的最大容量一致）和 HFX-O2（由独立合规推出 `CountWindow`）仍然开放，这里的定理不能替代它们。两个 REF 程序相连时不需要这些前提，读回由 `RefH3Finish.deep3_holds` 的 `d3_streams` 和 `d3_tables` 给出。
- 进展只对两个指定的程序成立。对任意对端没有进展的结论，REF-H3-9 保留。
- 客户端仍在 SETTINGS 到达之前发出全部请求，实际用到动态编码的只有源站的响应（REF-F25）。

#### 义务盘点（X76）

目标是关闭 REF-H3-10：`RefH3Dynamic.dyn3_did` 从 `dyn3_open` 出发，在任意事件下的每次执行都合规。内部控制器在任意输入下的定理（`http3_conforms`）照样成立，但它说的是动态表层转交给它的事件。下表列出从外部执行到这些定理还需要的全部环节。

| 环节 | 需要证明的内容 | 状态 |
| --- | --- | --- |
| 内部执行 | 内部控制器的历史是它单独的一次执行，或在动态表层自己放弃时停在这样的一次执行上 | 已证，`RefH3Relay.nested_runs` |
| 读入，QPACK | 字段段与编码器流的读取是 HF 的一条 `trace`，表由编码器流的八位组确定 | 已证，`RefH3Heeds.request_heeds`、`RefH3Heeds.uni_heeds`、`RefH3Lone.lone_reads` |
| 读入，来源 | 每条请求流已读的八位组就是对端写出的开头；动态表层不认识的请求流没有带来内容；控制器认识的流它都在读 | 已证，同上 |
| 转交 | 控制器在每条请求流上听到的，正是动态表层读出的事件，流的结束也恰好在读完时告知；每个 DATA 与 HEADERS 帧能原样读回 | 已证，`RefH3Relay.nested_relayed`、`RefH3Dynamic.retell_back` |
| 控制流 | 对端的 SETTINGS 由动态表层检查，其余内容原样转交；违规的 SETTINGS 仍由控制器裁决；其他事件原样保留 | 已证，`RefH3Relay.nested_relayed` |
| 写出 | 每个动态字段段在对端遵守规约时解码为控制器写出的字段行；编码器在任意反馈下守住容量与阻塞上限 | 已证，`RefH3Encodes.coded_right`、`RefH3Encodes.coded_reads`、`RefH3Writes.nested_wrote` |
| 解码器流 | 写出的正是日志中的确认、取消和插入计数 | 已证，`RefH3Writes.nested_wrote` |
| 放弃，动态表层 | `Halts` 的每个原因都写在对端发来的八位组上 | 已证，`RefH3Blame.halts_grounded` |
| 放弃，控制器 | 控制器放弃的原因能换成外部输入上的原因，不会把转交造成的错误归咎于对端 | 已证，`RefH3Tried.ground_carried`、`RefH3Tried.requests_clean`、`RefH3Tried.nested_grounds` |
| 总定理 | 动态表外部执行满足 `Dynamic3`，并对应一条满足 `ProvedConformance` 的内部控制器执行 | 已证，`RefHFConforms.http3_dynamic_conforms` |

盘点时用两种方式启动同一程序，给出相同的随机事件，对照带与不带动态表的行为。发现并修正了两处违反 RFC 9114 §6.2.1 的行为，都在对端的 SETTINGS 到达之前：第二条控制流没有立即作为错误处理，控制流被复位时没有放弃连接。其余差别是时机不同：动态表层读完一帧才让控制器知道一条流，因此在第一帧读完之前，操作员对这条流的拒绝不起作用，GOAWAY 声明的编号也不把它算在内。两者都符合 RFC 9114。

#### 与独立实现的互操作（X85）

`ref/interop3.py` 让 REF 与两个不共享任何代码的实现双向通信，用法见 [README.md](README.md)。

| 实现 | 方式 | 结果 |
| --- | --- | --- |
| nghttp3 1.12.0（C） | 不经过套接字，由脚本按种子决定各流到达的次序和切分；它把每个字段行都插入动态表。REF 分别作源站和客户端，四种表容量与阻塞上限，另有取消、拒绝和 GOAWAY | 440 次执行全部以正确的结局结束，没有连接被放弃 |
| quic-go 0.67.0（Go） | 使用它自己的 QUIC，经回环网络。24 条与 18 条并发请求，最大 42001 个八位组的正文，尾部字段段 | 两个方向全部正确，不带动态表与两种容量的动态表各一遍 |

发现一处差异，登记为互操作差异。下面把观察、义务和原因判断分开写（REF-F30）。

| 层次 | 内容 | 依据 |
| --- | --- | --- |
| 观察 | 表容量只有 100 或 200 个八位组、nghttp3 作源站时，300 次执行中有 12 次 REF 以 QPACK_DECOMPRESSION_FAILED 放弃连接。让 ls-qpack 按同样的次序读同样的八位组，它拒绝的恰好也是这 12 次。默认容量 4096 下没有出现 | `ref/interop3.py` 可重现。它说明两个互不相关的接收实现裁决一致，不单独说明对端内部做了什么 |
| 义务 | 编码器不得淘汰插入尚未得到确认的表项，也不得淘汰仍被未确认字段段引用的表项（RFC 9204 §2.1.1）；解码器遇到不可能出自合规编码器的 Required Insert Count 时必须报错（§4.5.1.1） | RFC。HF 的 `encoder_invariant` 陈述了前者，REF 自己的编码器满足它（`RefH3Encodes.coded_right`） |
| 原因判断 | nghttp3 在小容量下淘汰了已无引用、但插入未经确认的表项。与观察相符，来自阅读该版本的源码 | 推断。没有对 nghttp3 作形式化，也没有记录它执行时的表状态，不作为本项目的结论 |

### HTTP/3 剩余义务清单

没有 HF 入口剩余。以下是总定理没有说的内容和程序的限制。

REF-X75 的裁决：REF-H3-1、REF-H3-2 关闭，REF-H3-3 收窄，新增 REF-H3-10。REF-H3-4、5、6、8 是程序的限制，不是未证的义务，保留。REF-H3-3、REF-H3-9 和 REF-H3-10 是证明的边界，保留。REF-H3-7 留给独立互操作阶段。

REF-X85 的裁决：REF-H3-10 关闭，REF-H3-7 收窄，新增 REF-H3-11。其余不变。

| 编号 | 事项 | 影响 |
| --- | --- | --- |
| REF-H3-1 | 已解决。双端的封闭系统与进展由 `RefHFConforms.http3_closed` 证明 | 以对端是本仓库的程序和 `RefH3Pair.brings` 的传输模型为条件 |
| REF-H3-2 | 已解决。`RefH3Dynamic` 在两个方向上使用动态表，由 `RefHFConforms.http3_dynamic` 证明 | 以两个指定的程序为条件。不带动态表参数启动时仍只用静态表，RFC 9204 允许 |
| REF-H3-3 | 按字节判定的输入族 `script_ok` 不含动态表、GOAWAY、复位和其他 SETTINGS | 封闭系统已由 `http3_wide`、`http3_dynamic` 和 `http3_dynamic_fair` 覆盖这些情形。对任意对端只有单端的安全性定理和测试 |
| REF-H3-4 | 接收的整数以 10 个八位组和 2^62 - 1 为界，动态表容量 4096，阻塞流 16 条 | 前两项归为本地限制，后两项已在 SETTINGS 中声明 |
| REF-H3-5 | 帧和 QPACK 的错误按连接错误处理，没有总体的内存和流数上限 | 同一连接上的其他请求一并结束，不适合生产环境 |
| REF-H3-6 | 握手完成之前要求停止接受请求时，控制器不作记录，由适配层在握手后再次提出 | 见[可信边界](TRUST.md) |
| REF-H3-7 | 已收窄。互操作覆盖 aioquic 的 HTTP/3 层、nghttp3 和使用自己 QUIC 的 quic-go | 是测试，不是对其他实现的一般结论。浏览器和公网服务器没有测试 |
| REF-H3-8 | 每个事件都从已有的状态重新核对，用时随内容长度增长较快 | 只影响速度 |
| REF-H3-9 | 双端的进展以两个指定的程序和 `RefH3Pair.brings`、`RefH3Wide.carries` 的传输模型为条件 | 没有证明任意合法对端下的进展，也没有证明实际的 QUIC 实现符合这个模型 |
| REF-H3-10 | 已解决。单端总定理是 `RefHFConforms.http3_dynamic_conforms`，公平调度是 `RefHFConforms.http3_dynamic_fair` | 剩余的边界登记为 REF-H3-11 |
| REF-H3-11 | 动态表程序放弃连接的依据有两个例外：流结束后又有八位组到达，以及单个字段段、字段行或正文块达到 2^62 个八位组 | 前者由 QUIC 排除。后者没有证明依据，仍已证明不是内部失败 |

不提供推送、早期数据、会话恢复、CONNECT 隧道、扩展 CONNECT 和 QUIC DATAGRAM。QUIC 协议栈本身没有形式化，它提供的外部保证列在[可信边界](TRUST.md#quic-与-http3-的分工)中。
