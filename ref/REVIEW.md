# REF-M1 独立验收记录

## 本轮可复现实验

2026-12-27 在本机回环运行。构建与命令见 [README](README.md)。实现工作与以下黑盒验收分开，外部软件不进入 Rocq 定义或提取路径。

| 客户端 | 服务端 | 本轮结果 |
| --- | --- | --- |
| REF | REF | 通过二进制正文、双向 chunked 与 trailer、流水线与顺序复用、HEAD、100、提前 413、CONNECT、101 |
| Python 3.14.7 http.client | REF | 通过同一 socket 的 GET、分块 POST 回显及缺失 Host 的 400 |
| curl 8.7.1 | REF | 通过 Expect 上传、复用计数、缺失 Host 的 400 |
| REF | Python 3.14.7 http.server | 通过同连接 GET、二进制 POST、分块响应及 404 |
| REF | Node.js 24.23.0 node:http | 通过同连接 GET、POST、100、分块正文、响应 trailer 及 404 |

原始 TCP 测试另覆盖 103 与最终响应的同一归属、FIN 定界、截断、请求错误、关闭后的尾部不再消费、100 后正文错误。流式测试在 stdout 给出前三字节前暂不发送其余字节。互操作成功不证明 HF 忠实于 RFC。

## 独立审查与修复

两名分离上下文的审查代理在实现之后对照原始 RFC，并分别记录了[接收侧](AUDIT-READ.md)和[发送侧](AUDIT-SEND.md)的初审、分类及复验。实现者据 HF 定义处理反馈，原始审查文档独立保存。这里的独立性是任务与上下文隔离，未取得外部人员签字。先前的失败记录用于追溯，以各报告后续复验为准。

- 原怀疑 100 之后无法回应正文错误。HF 已有 W_early，现由 `after_continue` 给出构造。Bodying 使用最终正文的存在性见证，由 `earlier_head` 与 `push_with` 支持，无需实现预知未来。
- 接收侧 READ-04、05 涉及 HFClientRead.MayKeep、Spec.ReqBody 与 HFServerRead.Passed。独立审查者当时新增 HFEndpointRead 作为保守扩展。SinglePoll 禁止疑似异常响应后继续复用，EndpointServe 约束 CONNECT 风险输入。`connect_boundary` 证明放行时与普通分帧的边界一致。原通用关系仍然较宽，使用这些关系的其他程序不能自动获得此保证。HF 最终验收后，这两项已由 `HFH1DuplexPolicy`、`HFIngressDecision` 覆盖，REF-F01 改用这些定义并删除了 HFEndpointRead。CONNECT 只接受单一规范零值原是该扩展的选择，现已放宽为任何写法的零。
- 发送侧修正了 GET 表示与 101 后履约、405 的 Allow、直连目标、415 的编码判据和提前拒收说明。测试和证明包含独立复验的反例。显式分块请求在预知长度时保留 Must 级别，选择依据和局限见 README。

## 验收口径

首个里程碑仅包括明文 HTTP/1.1 的双端研究实现。判据与证明入口见 [README](README.md)。核查对象为提取核心的有限运行、支持域进展和具体验收场景。独立审查未发现该限定域内剩余的关键阻断项。没有验证多条响应被运行时合并或跳过、系统调用的精化、完整 EPath 时序、未支持编码的解码、代理或其他版本。若扩大协议域、改变提取映射或允许绕过 guarded_poll 和 connection_close，须重新验收。

## 复查索引

| 标准 | 证据 |
| --- | --- |
| S1 | 以 HF 既有定义、可计算函数和证明为实现依据。原始条文的比对记录由独立代理撰写。 |
| S2 | `ref/build.sh` 提取 OCaml 程序，`ref/main.ml` 驱动真实 TCP。 |
| S3 | `reference_sound`、`online_sound`、`server_execution`、`rendered_checked`、`poll_checked`。消息和执行对应关系及可信边界见 README。 |
| S4 | `post_round`、`post_joint`、`chunk_round`、`paced_pipeline`、`safe_expect_transfer`、`safe_early_transfer`、`safe_switch`。 |
| S5 | 双端构造与解析、字段和定界、分块与 trailer、复用和归属、1xx 和提前响应、错误关闭、切换与前缀交付。各项的证明入口见 README，真实字节场景见 `test.py`。 |
| S6 | 上表五组回环实验，外部参与者不在构建依赖中。 |
| S7 | 两份独立审查记录、RefEndpoint、RefIngress 和反例回归。 |

## REF-VI 至 REF-IX 集成复验

2026-12-27，分支 `ref/http11`。统一可执行文件的本机 SHA-256 为 `8d27cac5a051a384081e99b4efc909ebd714adf0614cd96af6a84830019062eb`。该摘要标识本机这次构建，未要求其他工具链逐位相同。Rocq 内核复查 35 个 REF 模块和依赖。43 条关键定理的 `Print Assumptions` 均无额外公理。复查清单见 [Assumptions.v](Assumptions.v)。

| 测试 | 本次结果 |
| --- | --- |
| Python http.client、curl → REF Proxy → REF Server | 通过。定长、分块、二进制、Via、复用、绝对形式目标 |
| REF Client → REF Proxy → REF Server 和本地原始字节对端 | 通过。流水线、1.0 关闭、417、循环拒绝、错误上游、逐跳字段移除、103 与最终响应 |
| REF HTTP/2 双端、Node.js HTTP/2 双向交叉 | 通过。并发 GET、HEAD、POST、不同流正文、明文服务拒绝 https 目标。后一测试会打印一次预期的超域拒绝 |
| REF HTTP/3 双端 | 通过。真实 QUIC/TLS、IP 证书、三条并发流、4097 字节正文、错误 authority 拒绝。未用独立 HTTP/3 软件交叉验证 |
| 单消息转换 | 通过。六个有向版本组合下的请求和响应、正文回读、截断拒绝、空主机名拒绝 |

各阶段范围、依赖及命令见 [MULTIPROTOCOL.md](MULTIPROTOCOL.md)。[独立对照审查](AUDIT-MUX.md) 的静态复核和上述动态检查分开执行。复核后还增加了 `scoped_progress`、证书 IP SAN 校验以及 `proxy_series`。

## REF-X 阶段记录

2026-12-27，HTTP/1.1 完整执行符合性。HF 的定义没有改动。各项与证明的对应如下。

| 项 | 证据 |
| --- | --- |
| X01 `HFIngressTransaction.session` | `RefOriginConform.origin_holds`、`RefRelaySession.story_forwarded`、`RefRelayConform.relay_holds` |
| X02 `HFLimits.RfcRefusalPath` | `RefWalk.walk_refusals`、`RefMethod.refusal_method` |
| X03 `HFExpectConn.EPath` | `RefWalk.walk_expects`、`RefRelayConform.prompt` |
| X04 `HFH1Receive.record_end` | `RefIncomplete.user_records`、`RefIncomplete.relay_cut`、`RefIncomplete.desk_cut`、`RefIncomplete.relay_down_course` |
| X05 `HFInterleave.run` | `RefRelayJoint.joint_runs`、`RefRelayConform.joint_holds` |
| X06、X07 两侧生命期 | `RefUserLife.user_life`、`RefRelayConform.run_life`、`RefWalk.walk_life`、`RefWalk.walk_closed` |
| X08 `HFPipe.MayProcess` | `RefWalk.walk_completed`、`RefWalk.walk_unfinished` |
| X09 同一次执行 | `RefOriginConform.origin_run`、`RefUserLife.Lived`、`RefRelayConform.relay_run` |
| X10 阶段总定理与回归 | `RefHFConforms.http1_conforms`、`RefH1Ex`、`test.py` 中的切换与关闭例子 |

证明过程中发现程序的一处偏差：对带 `Connection: close` 的 CONNECT 和 Upgrade 请求，源站的成功响应没有相应的 close 选项（RFC 9112 §9.6）。Upgrade 请求现在按普通请求回答并关闭。CONNECT 的第一次修正只补上了 close 字段，仍然进入隧道，由下面的 F11 改正。

### 交叉评审后的整改

| 项 | 问题 | 整改与证据 |
| --- | --- | --- |
| REF-F11 | 带 close 的 CONNECT 返回 2xx 后仍进入隧道，既有测试由客户端先结束写端，掩盖了问题 | 以 403 拒绝并关闭（`RefPolicy.accepted_lasting`）。`RefClosing` 对任意方法证明控制器写完响应即停止，已并入 `RefHFConforms.ref_conforms`。例子 `RefH1Ex.connect_closes`、`RefH1Ex.connect_opens`。`test.py` 的 `server_closes` 不由客户端结束写端，检查服务器自行关闭、缓冲的后续数据不回显，并保留普通 CONNECT 与 Upgrade 的切换 |
| REF-F12 | `walk_process` 在末尾补了结束事件，不能说实际执行直接满足 `MayProcess` | 处理完成时见 `RefWalk.walk_completed`，未完成或连接先结束时见 `RefWalk.walk_unfinished`，后者同时证明此时不满足 `MayProcess`。程序行为没有为此改动 |
| REF-F13 | 代理下游的请求中断没有对应到 HF 动作 | 动作映射 `RefIncomplete.down_does`，`RefIncomplete.relay_down_course` 与 `RefIncomplete.relay_down_quits` 给出 `record_end`，已并入 `p1_cut`。例子 `RefH1Ex.proxy_records` |

## REF-X11 起的阶段记录

2026-12-27，HTTP/1.1 剩余适用入口与封闭系统。HF 的定义没有改动，没有扩展 HTTP/2 和 HTTP/3。三个问题的回答见 [CONFORMANCE.md](CONFORMANCE.md#剩余入口的归类ref-x11-起)。

| 项 | 证据 |
| --- | --- |
| 目标与准入、交换、登记限制 | `RefEntries.admission`、`RefEntries.entries_met`、`RefEntries.switch_entries`，并入 `RefHFConforms.http1_conforms` |
| 协议切换、Content-Length 建议 | `RefEntries.switch_entries`、`RefEntries.upgrade_invited`、`RefEntries.client_length` |
| 代理的字段段、尾部与 206 | `RefEntries.request_cleaned`、`RefEntries.response_cleaned`、`RefEntries.trailers_dropped`、`RefEntries.part_described` |
| 三个程序的封闭系统 | `RefClosed.closed_runs`、`RefClosed.closed_joint`、`RefHFConforms.closed_conforms` |
| 响应的来源 | `RefClosed.closed_answers` |
| 具体执行 | `RefClosedEx.two_gets_served` |

证明过程中发现程序的一处偏差：代理转发 206 时，可能把上游列入 Connection 的 Content-Range 或 Content-Type 一并删去，留下无法解释的部分响应。现在以 502 代替，例子为 `RefH1Ex.part_needs_range`，回环测试见 `test_mux.py`。

### REF-X11 起的交叉评审整改

HF 的定义和程序行为都没有为这四项改动。

| 项 | 问题 | 整改与证据 |
| --- | --- | --- |
| REF-F14 | `relay_response` 的前提不够准确，也没有说明能否推出 | 改为当且仅当的条件，只约束最终保留的字段（`RefEntries.trailers_dropped`、`RefEntries.relayed_lines`）。不能从代理的接收条件推出，见执行 `RefH1Ex.repeated_etag_forwarded`。封闭系统内由源站的生成证明消除（`RefClosed.closed_trailers`）。面对任意上游时判定为“条件”，归属是 HF 对转发者要求过强，依据见 [CONFORMANCE.md](CONFORMANCE.md#8-条件成立的入口) |
| REF-F15 | 新增入口的结论只对当前一步陈述 | 代理见 `RefRelayConform.all_decided`，源站见 `RefOriginConform.origin_holds` 的 `or_concluded`，都是同一次执行的整个历史，目标存在的结论也在内，并已并入 `RefHFConforms.http1_conforms` |
| REF-F16 | `closed_answers` 丢失了来源证据 | `RefClosed.answered_by` 保留组编号、组内序号、实际写出的证据、来源记录、上游实际读到的第 `n` 个响应和请求的 `req_sim` |
| REF-F17 | HEAD 前提没有登记 | 登记为 REF-R1，命题为 `RefClosed.answers_without_premise`，当时开放，已由下面的 X21 至 X25 证明。前提不成立的情形可以到达，见 `RefClosedEx.head_cut_short` 和 `RefClosedEx.head_unread` |

## REF-X21 至 X25 的阶段记录

2026-12-27，只解决 REF-R1，HTTP/1.1 阶段随之冻结。HF 的定义和程序行为都没有改动。结论见 [CONFORMANCE.md](CONFORMANCE.md#ref-r1-的结论)。

| 项 | 证据 |
| --- | --- |
| X21 提前拒绝的正文与分帧 | `RefWalk.brief`、`RefRefusals.brief_octets`、`RefRefusals.brief_wrote_for` |
| X22 代理下游与源站上游 | 同一条 `RefRefusals.walk_plainly` 适用于两者，条件写进每一步的 `careful`，由程序的每一步兑现 |
| X23 消除 HEAD 前提 | `RefRefusals.brief_responses`，`RefClosed.closed_answers` 不再有前提，`closed_answers_get` 因此删去 |
| X24 证明命题 | `RefClosed.always_answered` |
| X25 冻结与登记 | [最终结论](CONFORMANCE.md#9-http11-阶段的最终结论)，HF 局部规约修正事项 REF-C1 见[第 8 节](CONFORMANCE.md#8-条件成立的入口) |

与 HS 对照：HS 证明了 HEAD 一致性不能从它的冻结域推出（`HSBoth.dom_should_framings_no`，见证为 `HSClose.idle_head_witness`），并指出归属只需要 `HFMulti.GotInv`。这里走的正是这条路：不证明一致性，直接证明 `GotInv`。两处的见证不同，HS 的是空闲 408，这里是被截断的 HEAD。

## REF-X26 至 X35 的阶段记录

2026-12-27，HTTP/2 双端的完整执行符合性。HF 和 HTTP/1.1 的定理没有改动。控制器重写为直接在 HF 审计状态上运行，旧控制器的内部失败因此可以排除。结论与剩余义务见 [CONFORMANCE.md](CONFORMANCE.md#10-http2-阶段的结论)。

| 项 | 证据 |
| --- | --- |
| X26 入口与缺口 | [CONFORMANCE.md](CONFORMANCE.md) 第 1.2、1.3、2、3 节的 HTTP/2 部分。新增 `start`、`accepts`、`truthful` 为已证，`target_of`、`OriginAdmission`、`Exchange`、`registered_processing`、`ua_length`、`client_advice`、`server_advice` 的 HTTP/2 部分为已证 |
| X27 至 X32 | `RefH2Conform.http2_holds`，逐项对应见第 10 节的表 |
| X33 终止与放弃 | `RefH2Abort.runs_end`、`RefH2Abort.stops_grounded`、`RefH2Abort.farewell_truthful` |
| X34 内部失败 | `RefH2Safe.never_stuck`，不可达。`InternalFailure` 从总定理中删去 |
| X35 总定理与剩余义务 | `RefHFConforms.http2_conforms`，REF-H2-1 至 REF-H2-8 |

程序行为的变化：发送 GOAWAY，回 100，接受中间响应、流复位和任意合法的 SETTINGS，补充窗口，正文总量和流数不再限于 65535 字节和 32 条，不可服务的请求得到与 HTTP/1.1 相同的状态码而不是断开连接。`test_mux.py` 检查这些行为，以及与 Node.js 的双向互操作，包括小窗口、并发上限、103、尾部、100 和客户端取消。

测试中发现并改正一处：客户端原先在收到 SETTINGS 之前就开启全部的流，对端并发上限较低时，超出的流被复位。现在等待对端的 SETTINGS。

### 交叉评审整改

合入之前的评审认可控制器重写和内部失败不可达的证明，提出五项。前四项已改，第五项登记为下一阶段的正式验收义务。

| 项 | 问题 | 整改与证据 |
| --- | --- | --- |
| REF-F18 | 合法的普通 CONNECT 被当成协议错误，结束整条连接，请求不结束时也不回答 | 读完头部即在该流上回 4xx，连接继续。合法、格式错误和扩展 CONNECT 三种情形分开处理：`RefH2Message.declined_ok`、`RefH2App.connect_refused`、`RefH2Conform.server_prompt`、`RefH2Conform.server_answers`。共存的见证为 `RefH2Ex.connect_beside_get`，回环测试包括手写的帧和 Node.js 客户端 |
| REF-F19 | 总定理把先验知识直接写成 `True`，并把抽象的空 SETTINGS 开始当成实际的前言 | 先验知识成为 `EnvOK` 中关于目标源站的条件 `h2c o`。实际前言按写出的字节证明：`RefH2Conform.client_preface`、`RefH2Conform.server_preface`、`RefH2Conform.prefaces_differ` |
| REF-F20 | 只证明了审计拒绝，却说成对端违规 | 分为已证协议错误、本地限制或不支持、审计拒绝三类：`RefH2Fault.verdict_breach`、`RefH2Fault.verdict_limited`、`RefH2Abort.ground_classed`。后两类的 GOAWAY 报 INTERNAL_ERROR，程序文本随之改正 |
| REF-F21 | HTTP/2 没有支持输入族，也没有进展结论 | 登记为 REF-H2-3，命题为 `RefH2Ex.support_duty`。已在 X43 由 `RefH2Support.support` 证明 |
| REF-F22 | 失败时不给出逐条结果，连接管理建议把失败当作保持 | 失败时同样报告每条请求的结果：`RefH2Conform.shown_once`、`RefH2Conform.mux_closes`、`RefH2Ex.failure_keeps_results`。建议只约束没有失败的连接：`RefH2Conform.persistence` |

评审还指出，逐条覆盖入口不足以排除程序偏差。以后的阶段同时核对入口覆盖、定理强度和实际协议行为。

## REF-X36 至 X45 的阶段记录

2026-12-27，HTTP/2 的封闭系统与多流端到端符合性。用户于 2026-12-28 验收，REF-F21 关闭，HTTP/2 阶段冻结。HF、HTTP/1.1 的定理和控制器都没有改动，新增的只有证明、具体执行和回环测试。结论见 [CONFORMANCE.md](CONFORMANCE.md#http2-封闭系统)。

| 项 | 证据 |
| --- | --- |
| X36 封闭系统的执行关系 | `RefH2Pair` 的 `closed`，`RefH2Pair.closed_runs` |
| X37 任意切分、部分写入和中断 | 同上，`RefH2Closed.closed_holds` 对任意 `cuts` 成立 |
| X38 双端审计历史 | `Closed2` 的 `cl_logs` |
| X39 请求和响应的来源 | `RefH2Origin` 的 `traced`，`Closed2` 的 `cl_requests`、`cl_replies`、`cl_cause` |
| X40 交错与同内容的响应 | `RefH2Flows.content_is_no_origin`、`RefH2Flows.window_used_up` |
| X41 复位、GOAWAY 与未处理的请求 | `RefH2Flows.reset_beside_answer`、`RefH2Flows.reset_at_server`、`RefH2Flows.goaway_leaves_out`、`RefH2Flows.lost_though_answered` |
| X42 窗口与 SETTINGS | `RefH2Flows.client_prompt`、`RefH2Flows.server_goes_on`、`RefH2Flows.settings_change_window`、`RefH2Rest.at_rest` |
| X43 `support_duty` | `RefH2Support.support` |
| X44 放宽输入族与调度 | `RefH2Support.served_jobs`、`RefH2Support.get_post_served`、`RefH2Closed.closed_ends`、`RefH2Closed.closed_done`。`test_mux.py` 让两个程序经过一个把每次读取切成指定大小的中继通信，包括逐字节传送、用尽窗口的内容和中途断开 |
| X45 总定理 | `RefHFConforms.http2_closed`，`RefHFConforms.ref_lives` 覆盖 HTTP/2 |

需要评审留意的三点。第一，`SupportedInput` 对 HTTP/2 的条件包含“对端是本仓库的另一个程序”，不是对任意对端字节的条件。第二，RST_STREAM、中途的 GOAWAY 和变化的 SETTINGS 不会在这两个程序之间出现，所以由单个程序面对任意对端的定理和具体执行覆盖。第三，来源使用 HCC-X1 的记录类型，没有证明 HCC-X1 的判定。

用户验收时要求保留三条边界，已写入 [CONFORMANCE.md](CONFORMANCE.md#10-http2-阶段的结论)：支持输入的两个条件分开理解，进展依赖指定的对端和传输模型；双端系统中不出现中途的 GOAWAY、RST_STREAM 和变化的 SETTINGS，没有包含它们的双端一般进展定理；REF-H2-2 继续开放，审计不接受不等于对端违规。

## REF-X46 至 X55 的阶段记录

2026-12-28，HTTP/3 双端的完整执行符合性，评审有条件通过，下文的整改完成后合入。HF、HTTP/1.1 和 HTTP/2 的定理与控制器没有改动。HTTP/3 控制器重写为直接在 HF 审计状态上运行，原来的 `RefH3Audit`、`RefH3Abort` 和旧的 `RefH3Conform` 随之删去。结论与剩余义务见 [CONFORMANCE.md](CONFORMANCE.md#11-http3-阶段的结论)。

| 项 | 证据 |
| --- | --- |
| X46 入口与缺口 | 旧清单中缺少 HTTP/3 部分的入口全部改判为已证：`established`、`history`、`target_of`、`OriginAdmission`、`Exchange`、`registered_processing`、`ua_length`、`client_advice`、`server_advice`。GOAWAY 的三个入口由不适用改为已证，因为源站现在发送它 |
| X47 QUIC 边界 | [TRUST.md](TRUST.md#quic-与-http3-的分工) 分别列出 QUIC 的外部保证和 REF 证明的义务 |
| X48 至 X52 | `RefH3Conform.sound_facts`、`RefH3Acts.http3_holds`，逐项对应见第 11 节的表 |
| X53 归责 | `RefH3Verdict.given_up`、`RefH3Fault.blame3`、`RefH3Safe.never_stuck` |
| X54 输入族 | `RefH3Support.supported_lives`、`RefHFConforms.http3_progress` |
| X55 总定理与剩余义务 | `RefHFConforms.http3_conforms`，REF-H3-1 至 REF-H3-8 |
| 来源信息 | `RefH3Origin` 的 `instances`、`placed`、`crossed` |

程序行为的变化：解码器支持动态表与阻塞流；源站与 HTTP/1.1、HTTP/2 使用同一个服务，不再只有 200 和拒绝两种结果；发送 100 和 GOAWAY；CONNECT 只影响自己的流；客户端接受任意状态码、中间响应和尾部，连接中途结束时仍逐条报告结果；放弃连接的原因按类别输出。

需要评审留意的四点。第一，支持的输入族写在字节上，不指定对端，但它不含动态表、GOAWAY、复位和其他 SETTINGS，这些情形只有单端的安全性质。第二，本侧的编码器不使用动态表，`HFQpackTransit.history` 证明的是这个编码器面对任意上限的对端。第三，`RefH3Origin.crossed` 以传输按序不变地传送为前提，不是封闭系统。第四，“没有审计拒绝这一类”只说程序的每个放弃原因都另有依据，不是审计完备的定理，HTTP/2 的 REF-H2-2 仍然开放。

### 交叉评审整改（PR #849）

2026-12-28 的评审有条件通过，提出两项。评审意见中的编号 REF-F19、REF-F20 在 HTTP/2 阶段已经用过，这里登记为 REF-F23、REF-F24。

| 项 | 评审中的编号 | 问题 | 整改与证据 |
| --- | --- | --- | --- |
| REF-F23 | REF-F19 | `serves_for` 没有把正文、响应和授权决定关联到同一次通信 | `RefH3Verdict` 的 `served_at` 逐个响应关联请求实例与字节区间、读完的正文、实际写出的响应、授权决定、目标 URI 和源站，CONNECT 的提前拒绝单独列出。由 `RefH3Verdict.served_origin` 证明，并入 `RefHFConforms.http3_conforms` |
| REF-F24 | REF-F20 | 支持族闭合性的表述比所引定理更宽 | 新增 `RefH3Support.answer_supported`，对客户端能产生的每个任务消去 `reply_supported` 的前提，文档收窄到这个范围。入口摘要补引 `RefHFConforms.ref_lives` |

## REF-X56 至 X65 的阶段记录

2026-12-28，HTTP/3 双端的封闭系统，用户已验收，阶段闭合。REF-F23、REF-F24 同时关闭。HF 理论、三种协议的控制器和此前各阶段的定理没有改动，提取的程序因此不变。结论与边界见 [CONFORMANCE.md](CONFORMANCE.md#http3-封闭系统)。

| 项 | 证据 |
| --- | --- |
| X56 双端连接状态与执行关系 | `RefH3Pair.closed3`，每一方的历史是它单独的一次执行（`RefH3Pair.closed3_runs`） |
| X57 QUIC 外部保证及调度条件 | `RefH3Pair.brings`，[TRUST.md](TRUST.md#quic-与-http3-的分工) 的“封闭系统中的传输与调度” |
| X58 双向字节来源与流内顺序 | `RefH3Closed.closed3_holds` 的 `c3_up`、`c3_down` |
| X59、X60 双方输出满足对方的输入条件 | `RefH3Speak.client_party`、`RefH3Speak.server_party`、`RefH3Pair.closed3_joined` |
| X61 不会主动放弃连接 | `c3_never`、`c3_mild`、`c3_closes` |
| X62 实例对应 | `c3_requests`、`c3_replies`、`c3_cause` |
| X63 任意切分与交错下的安全性 | `RefHFConforms.http3_closed` 的第一部分，含任意时刻的中断 |
| X64 进展 | `RefH3Closed.closed3_bounded`、`RefH3Closed.closed3_done`、`RefH3Closed.fair_finishes` |
| X65 总定理与裁决 | `RefHFConforms.http3_closed`，REF-H3-1 关闭，新增 REF-H3-9，其余见 CONFORMANCE 第 11 节 |

需要评审留意的四点。第一，进展针对两个指定的程序，没有证明任意合法对端下的进展。第二，传输是模型，字节终会到达是假设。第三，系统中没有要求源站停止接受请求的操作，因此没有 GOAWAY，复位、动态表和其他 SETTINGS 也不会出现，这些情形仍只有单端的定理。第四，公平性条件只要求传输不永远停住，不要求每条流都轮到，因为每次执行的步数有上限。

验收时指出一处说明不准确：`c3_results` 中的 `Lost3` 在执行中间只表示还没有取得回答，不能一概说成连接已经结束。CONFORMANCE.md 和源文件的注释已把中间状态与最终报告分开说明。验收还要求保留一点：双端完整的 `ProvedConformance` 依赖各自的 `EnvOK`，包括证书验证和目标源站的条件。

## REF-X66 至 X75 的阶段记录

2026-12-28，HTTP/3 的流复位、GOAWAY、取消与 QPACK 动态表双端执行，用户评审有条件通过，整改见下。HF 理论、HTTP/1.1、HTTP/2 和 X65 的定理陈述没有改动。结论与边界见 [CONFORMANCE.md](CONFORMANCE.md#http3-的流复位goaway-与动态表)。

| 项 | 证据 |
| --- | --- |
| X66 取消、复位与 STOP_SENDING 的双端系统 | `RefH3Wide.wide3`、`RefH3Wide.carries`，原系统是特例（`RefH3Wide.closed3_wide`） |
| X67、X68 每条请求的结局与原因，GOAWAY | `RefH3Life.wide3_holds` 的 `w3_refused`、`w3_quits`、`w3_goaway`、`w3_results` |
| X69 生命周期与进展 | `RefH3Through.wide3_bounded`、`wide3_done`、`wide_finishes`、`wide3_served` |
| X70 总定理与具体执行 | `RefHFConforms.http3_wide`、`RefH3Ex.wide_fates` |
| X71 动态表编码 | `RefH3Press.press_right`、`RefH3Press.section_back` |
| X72 跨流状态依赖与非顺序解码 | `RefH3Joint` 的 `joined_*`、`RefH3Finish.deep3_holds` 的 `d3_tables`、`d3_reading`、`d3_reports` |
| X73 双端能力协商 | 双方的表容量和阻塞流上限任意且可以不同，`d3_settings` |
| X74 对静态表系统的模拟 | `RefH3Deep.deep3_twin`、`d3_wide`、`d3_acts`、`d3_streams` |
| X75 阻塞流的进展、完成与总定理 | `RefH3Deep.gate_through`、`RefH3Finish.deep3_ends`、`deep3_through`、`deep3_completes`、`RefHFConforms.http3_dynamic`、`RefH3DeepEx.overtaken` |

程序行为的变化：控制器新增取消请求的操作；`ref-http quic-worker` 与 `quic.py` 可以带表容量和阻塞流数启动，不带时行为与此前相同。

需要评审留意的四点。第一，动态表系统的双端 `ProvedConformance` 是对内部控制器所见的执行说的，外层的 QPACK 合规由 HF 的历史与 `trace` 给出，两者合起来仍以各自的 `EnvOK` 为条件。第二，双端结论针对两个指定的程序，动态表层没有面对任意对端的单端总定理（REF-H3-10）。第三，动态表系统没有重新证明带用户要求的公平调度定理。第四，测试发现并修正了一处定理没有覆盖的缺陷：读入超过 16383 个八位组的帧时转交的长度有误，它只在对端不是本仓库程序时出现，说明第二点的边界是实在的。

### 交叉评审整改（PR #863）

2026-12-28 的评审有条件通过，接受 REF-H3-10，提出三项。

| 项 | 问题 | 整改与证据 |
| --- | --- | --- |
| REF-F25 | 动态表的双向处理能力与封闭系统中实际使用动态编码的方向没有充分区分 | CONFORMANCE 第 11 节写明只有源站的响应实际使用动态编码，并给出请求方向的证据来源。`test_mux.py` 的随机调度测试核对客户端的编码器流上至多有一条设置容量的指令 |
| REF-F26 | 排除永久阻塞的结论没有限定范围 | 限定在传输自身推动的关系 `RefH3Finish.brought3`，写明用户操作下的公平性尚未证明，列入 REF-X84 |
| REF-F27 | 大帧缺陷应当成为永久的互操作回归案例，并明确 `retell_back` 直接覆盖的帧 | `test_mux.py` 的 `h3_long_frames`，以及与独立实现双向的大帧。覆盖的帧类型列在 CONFORMANCE 第 11 节 |

## REF-X76 至 X85 的阶段记录

2026-12-28，任意对端的 HTTP/3 动态表符合性，待用户评审。HF 理论、HTTP/1.1、HTTP/2 和 X65 的定理陈述没有改动。结论与边界见 [CONFORMANCE.md](CONFORMANCE.md#动态表程序面对任意对端)。

| 项 | 证据 |
| --- | --- |
| X76 义务盘点 | CONFORMANCE 第 11 节的“义务盘点”，每一行都已证 |
| X77 任意输入下的执行不变量 | `RefH3Lone.lone_reads`、`RefH3Relay.nested_runs` |
| X78 字段段解码与控制器输入的对应 | `RefH3Heeds.request_heeds`、`RefH3Heeds.uni_heeds`、`RefH3Relay.nested_relayed` |
| X79 帧转换、长度与剩余字节 | `RefH3Dynamic.retell_back`、`RefH3Clean.told_clean` |
| X80 阻塞流、插入、确认与取消的一致历史 | `RefH3Encodes.coded_right`、`RefH3Encodes.coded_reads`、`RefH3Writes.nested_wrote` |
| X81 外层的拒绝与归责 | `RefH3Blame.halts_grounded`、`RefH3Blame.told_off` |
| X82 内部失败不可达 | `RefH3Any.dynamic3_sound` 不带条件；依据由 `RefH3Tried.nested_grounds` 给出，例外登记为 REF-H3-11 |
| X83 单端总定理 | `RefHFConforms.http3_dynamic_conforms` |
| X84 公平调度下的进展 | `RefH3Fair.deep3_finishes`、`RefHFConforms.http3_dynamic_fair` |
| X85 独立互操作与总验收 | `ref/interop3.py`，nghttp3 与 quic-go 双向；`test_mux.py` 全部通过 |

证明过程中发现并修正了动态表层的两处缺陷，都在对端的 SETTINGS 到达之前出现，都违反 RFC 9114 §6.2.1：第二条控制流没有立即作为错误处理；控制流被复位时没有放弃连接。两者已有固定的回归测试。程序的其他行为没有改变。

需要评审留意的四点。第一，单端总定理的 `ProvedConformance` 仍是对内部控制器的执行说的，外层由 `Input3` 和 `wrote` 两组关系连到对端实际收发的八位组。第二，放弃连接的依据有两个写明的例外（REF-H3-11）。第三，进展只针对两个指定的程序。第四，nghttp3 在极小的表容量下写出的部分字段段被 REF 拒绝，ls-qpack 在同样的输入上也拒绝，登记为互操作差异。

### 交叉评审整改（PR #875）

2026-12-28 的评审有条件通过，REF-H3-10 关闭，REF-H3-11 保留，提出三项。

| 项 | 问题 | 整改与证据 |
| --- | --- | --- |
| REF-F28 | `ProvedConformance` 作用于内部控制器的执行，表格写成了外部执行 | CONFORMANCE 第 11 节改为：外部执行满足 `Dynamic3`，并对应一条满足 `ProvedConformance` 的内部执行。入口文档同样改写 |
| REF-F29 | 字段段的正确读回依赖对端的表状态，没有与一般的解释一致性分开 | CONFORMANCE 第 11 节逐条列出 `sections_read` 的条件及其来源，写明不能替代 HFX-O1、HFX-O2 |
| REF-F30 | 互操作观察、RFC 义务和对第三方实现的原因判断混在一起 | CONFORMANCE 的互操作一节分三层陈述，原因判断标为推断，不作为结论 |

## REF-X86 至 X90 的阶段记录

2026-12-28，参考实现的阶段总验收。用户评审有条件通过，整改见本节末尾。HF 理论、HTTP/1.1、HTTP/2 和 X65 总定理的陈述没有改动。HTTP/3 控制器有一处修正（REF-T3），见下文。

| 项 | 证据 |
| --- | --- |
| X86 汇总现有定理 | `RefFinal.reference_conforms` 用一条陈述覆盖三种协议、全部角色和四种组合，一览见 [ACCEPTANCE.md](ACCEPTANCE.md#2-现有定理一览) |
| X87 未覆盖的可选功能与环境条件 | [ACCEPTANCE.md](ACCEPTANCE.md#3-没有覆盖的内容) |
| X88 证明没有发现的缺陷 | 登记为 REF-T1、REF-T2、REF-T3，见 [ACCEPTANCE.md](ACCEPTANCE.md#4-证明没有发现的缺陷) |
| X89 动态表外层与内部控制器 | [ACCEPTANCE.md](ACCEPTANCE.md#5-动态表外层与内部控制器) |
| X90 供 HF-X 与 RS 使用的接口 | [ACCEPTANCE.md](ACCEPTANCE.md#6-供其他研究线使用的接口)，新增 `RefFinal.flows_kept` 和 `RefFinal.tables_meet` |

清点可选功能时发现并修正 REF-T3：HTTP/3 源站对格式错误的 CONNECT 回 403 后正常结束该流，没有按流错误处理，现在以 H3_MESSAGE_ERROR 复位该流（RFC 9114 §4.1.2、§4.4）。单独发送 403 不必然违规。依据是 `RefH3Acts.connects_lawful`、`RefH3Acts.connects_refused`、`RefH3Message.tunnel_full` 和 `RefH3Ex.connects_apart`。

需要评审留意的三点。第一，总定理只说安全性质，不含进展和跨协议转换。第二，`RefFinal.tables_meet` 把 QPACK 的联合状态提升到完整的双端执行，但只对两个 REF 程序相连成立，也没有投影到 HF-X 的 `XRun`，不解决 HFX-O2。第三，因 REF-T3，`RefH3Conform.up_to_date` 中“每个 CONNECT 收到头部就已回答”收窄为“每个合法的 CONNECT”，格式错误的 CONNECT 与其他格式错误的请求一样，收完后才复位。`RefHFConforms.http3_closed` 的陈述不变，但它所含的 `Http3` 用到这条定义。

用户评审的结论是有条件通过：X86、X88、X90 通过，X87、X89 有条件通过。完成下列整改后 REF-X 阶段性闭合，冻结结论和对外接口。

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| REF-F31 | `Aborted` 对 HTTP/1.1 恒为假，验收报告没有说明；`EnvOK` 的摘要不全 | [ACCEPTANCE.md](ACCEPTANCE.md#1-一条总定理) 第 1 节说明 `Aborted` 对各协议的含义以及 HTTP/1.1 的异常结束由什么约束；第 3 节按 `EnvOK` 的定义逐项列出协议方案、位置、源站对应、主机名和证书条件 |
| REF-F32 | `dy_reads` 只在 `live` 时成立，报告没有区分时刻；`tables_meet` 是存在性的见证 | ACCEPTANCE 第 5 节按运行中、失败之前的前缀、放弃的一步和放弃之后分别列出成立的内容；第 6 节写明见证与实际事件的对应尚待 HF-X 建立 |
| REF-F33 | 只有“得到回答的 CONNECT 合法”，没有“格式错误的 CONNECT 必定成为流错误”的一般定理 | `RefH3Acts.connects_refused`：任意对端的任意执行中，收完的 CONNECT 如果不是 HF 定义的合法请求头，已有以 H3_MESSAGE_ERROR 复位该流的动作，并且没有回答。前提只谈控制器的状态。为此 `RefH3Acts` 的 `act_ok` 和 `refused3` 有三处加强：结束一条流的写出意味着已回答，“请求不完整”要求没有读到请求头，“协议方案不符”只用于 CONNECT 以外的请求 |
