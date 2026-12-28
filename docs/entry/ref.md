<!-- 可执行 HTTP 参考实现 REF：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1495 -->
- **可执行 HTTP 参考实现 REF。** 连接控制器用 Rocq 写成并提取为 OCaml 程序，提供 HTTP/1.1 源站、客户端、代理和 HTTP/2、HTTP/3 双端。`RefHFConforms.ref_conforms` 证明：任意对端输入、切分和中断下，只要连接没有被放弃并且外部条件成立，每次执行都满足 `ProvedConformance`，即 HF 适用义务中已证的部分。HTTP/1.1 三个角色没有放弃连接的情形，请求消费、拒绝路径、期待、连接生命期、处理次序、响应归属和代理的联合执行都针对同一次执行证明（`RefHFConforms.http1_conforms`、`RefRelayConform.joint_holds`），适用于 HTTP/1.1 的入口已全部并入，其中代理的 `relay_response` 只在上游字段行没有违规重复时成立，其余无条件。客户端、代理和源站三个 REF 程序合成的封闭系统，每次执行都是 HF 机器的一次联合执行（`RefClosed.closed_joint`），在其中 `relay_response` 也无条件成立（`RefClosed.closed_trailers`）。HTTP/2 的客户端和源站在任意对端输入下，每个时刻都满足适用的 HF 入口，程序没有内部失败，放弃连接时发出 GOAWAY 并有依据，依据分为已证协议错误、本地限制和审计拒绝三类，只有第一类归咎于对端（`RefHFConforms.http2_conforms`、`RefH2Safe.never_stuck`、`RefH2Abort.ground_classed`）。两个 HTTP/2 程序直接相连的封闭系统中，任意切分、交错和中断下都没有一端放弃连接，每条请求和响应都按流号、序号和连接位置有确定的来源；连接不中断时，任何执行都会结束，并且每条请求得到正确的响应（`RefHFConforms.http2_closed`）。HTTP/3 的客户端和源站同样在任意对端字节和任意传输事件下，每个时刻都满足适用的 HF 入口，支持 QPACK 动态表与阻塞流，没有内部失败，放弃连接时依据归为对端违规、本地限制或传输三类（`RefHFConforms.http3_conforms`、`RefH3Verdict.given_up`、`RefH3Safe.never_stuck`）。在一个按对端字节判定的输入族上，连接不会被放弃（`RefHFConforms.ref_lives`），收齐的请求都得到回答（`RefHFConforms.http3_progress`）。两个 HTTP/3 程序处在同一条 QUIC 连接两端的封闭系统中，任意切分、跨流交错和中断下都没有一端放弃连接，双方读到的内容和每条请求、响应都有确定的来源；传输不中断也不永远停住时，每条请求得到正确的响应（`RefHFConforms.http3_closed`）。清单中适用于三种协议的入口都已证，其中一个带有条件，逐条判定与各阶段的剩余义务见 [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)，手写部分和工具链见[可信边界](../ref/TRUST.md)。

<!-- entry roadmap-done 2295 -->
| 可执行参考实现 REF（REF-F01–REF-F10） | 迁移到 HF 最终入口，代理双连接执行，按角色的已证合规子集与入口逐条对照，预先判定的支持输入与放弃连接的依据，请求目标与来源证据绑定，HTTP/3 的合法输入与错误码，可信边界，仓库 CI 的 `ref` 检查组。完整 HF 适用义务的实现符合性尚未证明 | [`ref/README.md`](../ref/README.md) |

<!-- entry roadmap-done 2296 -->
| 可执行参考实现 REF-X（REF-X01–REF-X10）：HTTP/1.1 完整执行符合性 | 源站、客户端、代理各有一条针对同一次执行的总陈述，此前列为部分或未证的八个 HTTP/1.1 入口改为已证，代理与任意合规对端、多条上游连接的联合执行落入 `HFInterleave.run` | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md) |
| 可执行参考实现 REF-X（REF-X11 起）：HTTP/1.1 剩余入口与封闭系统 | 剩余 15 个入口中适用于 HTTP/1.1 的九个全部并入同一次执行的总陈述，八个无条件，`relay_response` 在封闭系统之外带有条件，三个 REF 程序合成封闭系统，每次执行都是 HF 的一次联合执行，用户收到的响应有确定的来源，不需要前提（REF-R1 已证明）。HTTP/1.1 阶段冻结 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md) |
| 可执行参考实现 REF-X（REF-X26–REF-X35）：HTTP/2 完整执行符合性 | 控制器改为直接在 HF 审计状态上运行，适用于 HTTP/2 客户端和源站的 HF 入口全部已证，包括流量控制、流复位、GOAWAY、中间响应和尾部。内部失败证明为不可达。合法的 CONNECT 在单条流上被拒绝，失败的连接也逐条报告结果。剩余义务登记为 REF-H2-2 至 REF-H2-8 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md#10-http2-阶段的结论) |
| 可执行参考实现 REF-X（REF-X36–REF-X45）：HTTP/2 封闭系统 | 客户端与源站两个程序直接相连，任意切分、交错和中断下双端合规且不放弃连接，请求与响应的来源按流号、流内序号和连接位置证明，内容相同也不影响。不中断时执行必然结束并回答每条请求。`support_duty` 已证，REF-F21 完成。进展依赖指定的对端和传输模型。用户已验收，HTTP/2 阶段冻结 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md#http2-封闭系统) |
| 可执行参考实现 REF-X（REF-X46–REF-X55）：HTTP/3 完整执行符合性 | 控制器直接在 HF 审计状态上运行，适用于 HTTP/3 客户端和源站的 HF 入口全部已证，包括 QPACK 动态表、阻塞流、流复位、GOAWAY、中间响应和尾部。内部失败不可达，放弃连接有依据和归责。QUIC 的外部保证与 REF 证明的义务分别列出。给出按对端字节判定的输入族和其上的进展，并保留流、消息和八位组区间的来源信息。剩余义务登记为 REF-H3-1 至 REF-H3-8 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md#11-http3-阶段的结论) |
| 可执行参考实现 REF-X（REF-X56–REF-X65）：HTTP/3 封闭系统 | 客户端与源站两个程序处在同一条 QUIC 连接的两端，任意切分、跨流交错和中断下双端合规且不放弃连接，双方的输出满足对方的输入条件，字节来源和字段段实例逐一对应。执行的步数有上限，不中断时以全部请求得到回答而结束，只需要最弱的公平性。进展依赖指定的对端和传输模型。REF-H3-1 关闭，用户已验收，HTTP/3 双端封闭系统阶段闭合 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md#http3-封闭系统) |
| 可执行参考实现 REF-X（REF-X66–REF-X75）：HTTP/3 流复位、GOAWAY、取消与 QPACK 动态表 | 封闭系统扩充到用户取消、源站拒绝、流复位、STOP_SENDING 和 GOAWAY，每条请求都有结局和原因，运行必然结束。在不改动控制器的前提下加上动态表层，双方各自选定表容量和阻塞流上限，任意的跨流越序到达都不造成传输模型中的死锁，每次执行对应一次静态表的执行，双向的编码器与解码器都落入 HF 的历史。实际用到动态编码的是源站的响应。用户评审有条件通过，REF-F25 至 REF-F27 已整改。REF-H3-2 关闭，REF-H3-3 收窄，新增 REF-H3-10 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md#http3-的流复位goaway-与动态表) |
| 可执行参考实现 REF-X（REF-X76–REF-X85）：任意对端的 HTTP/3 动态表符合性 | 带动态表的客户端和源站面对任意对端的单端总定理：外部执行满足 `Dynamic3`，并对应一条满足 `ProvedConformance` 的内部控制器执行。控制器听到的正是从对端八位组中读出的内容；写出的字段段在对端表状态满足列明的条件时按原意读回；除 REF-H3-11 的例外，放弃连接的依据写在对端的八位组上；内部失败不可达。用户和操作员不断提出要求时，双端系统在公平调度下必然完成。与 nghttp3 和 quic-go 双向互通。REF-H3-10 关闭，REF-H3-7 收窄，新增 REF-H3-11 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md#动态表程序面对任意对端) |
| 可执行参考实现 REF-X（REF-X86–REF-X90）：阶段总验收 | 一条总定理覆盖三种协议、全部角色和四种程序组合。逐协议列出未覆盖的可选功能和环境条件，单独登记证明没有发现、由测试发现的缺陷，并修正其中新发现的一处（HTTP/3 对格式错误的 CONNECT 的处理），说明动态表外层与内部控制器的对应，并给出供 HF-X 和 RS 使用的稳定接口。QPACK 两端的联合状态提升到完整的双端执行。用户总验收有条件通过，REF-F31 至 REF-F33 已整改。REF-X 阶段性闭合，冻结结论和对外接口 | [`ref/ACCEPTANCE.md`](../ref/ACCEPTANCE.md) |

<!-- entry roadmap-coverage 2596 -->
| 可执行参考实现 REF-X91 至 REF-X-FINAL | REF-X90 之后阶段性闭合，不主动扩充功能，保留维护和证明支持，出现具体的上游证明需求时再恢复。参考实现与统一通信安全性质的对应由另一条线进行，以 X65 的封闭系统为基线。HTTP/3 的流量控制与完整 QUIC 形式化暂缓。此后为 HTTP/1.1、HTTP/2、HTTP/3 之间的代理与转换符合性，编号另定。REF-X-FINAL：统一的总定理、覆盖审计与最终冻结。最终验收要求：三种协议都有可执行参考实现；每种协议适用的 HF 入口已证，或带有经批准的明确外部条件；每种协议有封闭系统证明；支持的跨协议转换在执行层面符合；一条定理覆盖全部支持的协议和角色；TLS、QUIC、提取器和运行时的可信边界明确；与独立实现完成互操作 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md) 第 7、10、11 节 |

<!-- entry limitations-scope 3795 -->

- **可执行参考实现 REF**：总定理针对 Rocq 中的连接控制器，内容是 `ProvedConformance`。入口清单中适用的名字都已证，其中一个带有条件，见[对照表](../ref/CONFORMANCE.md)。清单之外的行为、功能限制和各阶段的剩余义务不在其中。提取器、OCaml、Zarith、套接字与 QUIC 适配层没有验证，QUIC 协议栈没有形式化，它提供的外部保证列在[可信边界](../ref/TRUST.md)中。它只说明已经做过的事合规，不保证任意对端下都能完成交换。HTTP/1.1 的 `~ Aborted` 由定义成立，不是进展的结论。处理次序 `MayProcess` 只对处理完成的执行成立，连接先结束时最后一条请求没有结束事件。HTTP/1.1 的会话只含内容读完的交换，只凭头部拒绝的请求另行约束。适用于 HTTP/1.1 的入口除 `relay_response` 外都无条件证明，它在代理面对任意上游时要求转发的字段行没有违规重复，这个条件不能从接收行为推出（`RefH1Ex.repeated_etag_forwarded`），在封闭系统内已消除。它对原样转发的行要求过强，登记为 HF 的局部规约修正事项。对 206 的保证是保留已有的描述信息，不保证任意上游的 206 本身合法。三个 REF 程序的封闭系统（`RefClosed`）只给出安全性质：停止状态可以到达，不意味着任意调度下都必然停止。用户收到的每个响应都有确定的来源，不需要前提。来源依据代理执行的记录，不是响应实例的身份理论。预先判定的支持输入覆盖 HTTP/1.1 三个角色、对端是本仓库另一个程序的 HTTP/2 双端，以及 HTTP/3 双端的一个输入族。HTTP/3 的输入族不含对端使用动态表、GOAWAY、复位和其他 SETTINGS 的情形，那时只有单端的安全性质。带动态表的程序面对任意对端也只有安全性质，放弃连接的依据有两个写明的例外（REF-H3-11）。HTTP/3 单个程序的进展以字节已经到达为条件。双端封闭系统的完成只对本仓库两个程序相连成立，并且假设 QUIC 符合 `RefH3Pair.brings`、连接不中断、还有内容可以交付时传输不永远停住，不能推广到任意合法的对端。其中不出现 GOAWAY、复位、动态表和其他 SETTINGS。它的编码器不使用动态表，不支持推送和 CONNECT 隧道，互操作实验覆盖 aioquic 的 HTTP/3 层、nghttp3 和 quic-go，是测试，不是对其他实现的一般结论。HTTP/2 不支持 TLS、推送和 CONNECT 隧道，合法的 CONNECT 在该流上得到 4xx。客户端以明文先验知识连接，目标支持 HTTP/2 是使用者提供的条件。放弃连接的依据中只有一部分证明为对端违规，其余是本地限制或审计拒绝，因为没有证明 HTTP/2 审计完备，审计不接受不说明对端违反 RFC。HTTP/2 进展的结论依赖指定的对端和传输模型，只对本仓库两个程序直接相连、连接不中断并且每次读写都有进展的情形成立，不能推广到第三方实现。这两个程序之间不出现 RST_STREAM 和中途的 GOAWAY，SETTINGS 固定，这些情形由单个程序面对任意对端的定理和具体执行覆盖，没有包含它们的双端一般进展定理。来源的记录使用 HCC-X1 的类型，没有证明 HCC-X1 的判定。其余限制见对照表第 10、11 节。

<!-- entry architecture-relations 7355 -->
| HF 最终角色入口 → 可执行参考实现（REF） | 已证：未放弃连接的执行满足适用义务中已证的部分（`RefHFConforms.ref_conforms`），HTTP/1.1 三个角色、HTTP/2 双端与 HTTP/3 双端的任意执行都满足（`RefHFConforms.http1_conforms`、`RefHFConforms.http2_conforms`、`RefHFConforms.http3_conforms`，客户端需连接通向目标，HTTP/2 客户端还需事先知道目标支持 HTTP/2，HTTP/3 需证书已验证），反方向 HF 不依赖 REF | `theories/RefHFConforms.v`、`theories/Ref*.v`、`ref/` | 提取、适配层与 QUIC 属于可信边界 |

<!-- entry theorems-lines 3895 -->

## 可执行参考实现 REF

见 [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefHFConforms.ref_conforms` | 五种执行各自满足 `ProvedConformance`，即 HF 适用义务中已证的部分 | 没有放弃连接，连接通向目标源站，HTTP/3 证书已验证，请求目标属于同一源站，HTTP/2 目标已知支持明文 HTTP/2 |
| `RefFinal.reference_conforms`、`RefFinal.assembly_conforms` | 一条陈述覆盖三种协议和全部角色：单个程序面对任意对端，带动态表的 HTTP/3 程序，以及几个程序相连的四种组合，后者都不放弃连接 | 各角色的环境条件 `EnvOK`；只含安全性质 |
| `RefFinal.flows_kept`、`RefFinal.tables_meet` | HTTP/3 双端相连时，每条流上读到的是对方写出的开头；带动态表时，两个方向的编码器与解码器在任意时刻都处在同一个联合状态，使用读方声明的容量 | 两个 REF 程序相连，任意调度、切分和中断 |
| `RefHFConforms.ref_aborts` | 放弃连接的那一步有依据，写在对端发来的内容上。HTTP/2 的依据分为三类，不都是对端违规。HTTP/3 的依据归为对端违规、本地限制或传输 | HTTP/2 或 HTTP/3 执行放弃了连接 |
| `RefH2Safe.never_stuck` | HTTP/2 程序没有内部失败，自己写出的每一帧都通过 HF 的审计 | 任意输入 |
| `RefHFConforms.http2_conforms` | HTTP/2 客户端和源站的每次执行在每个时刻都满足 `ProvedConformance`，包括已被放弃的执行 | 客户端的连接通向目标源站，该源站已知支持明文 HTTP/2，对端任意 |
| `RefH2Abort.blame_shown`、`RefH2Abort.no_false_blame` | 归咎于对端时有不依赖审计的 HF 证据，其余情形 GOAWAY 只报 INTERNAL_ERROR | 任意一次放弃 |
| `RefH2Conform.server_prompt`、`RefH2Ex.connect_beside_get` | 源站等待输入时，每条完整的请求和每个已收到头部的 CONNECT 都已开始回答；CONNECT 得到 403 而同一连接上的 GET 照常完成的一次执行 | 任意输入；后者是具体执行 |
| `RefH2Abort.runs_end`、`RefH2Abort.farewell_truthful` | HTTP/2 放弃连接时最后写出的是带错误码的 GOAWAY，它所报的流号之上没有处理过任何流 | 任意输入，对端完全不说 HTTP/2 时不发 GOAWAY |
| `RefH2Conform.mux_reports`、`RefH2Conform.mux_closes` | 客户端停止前恰好报告一次，每条请求为完整的响应、复位、未处理或不明之一，各自符合实际发生的事 | 任意输入，包括连接失败 |
| `RefH2Ex.two_streams_served` | HTTP/2 客户端与源站之间一次具体的完整执行 | 无 |
| `RefHFConforms.http2_closed`、`RefH2Closed.closed_holds` | HTTP/2 客户端与源站两个程序直接相连，双端各自合规，都不放弃连接，听到的帧是对方说出的帧的开头，每条请求和响应的来源由流号、流内序号和连接位置确定，客户端对每条请求的结论准确 | 任意调度、切分和中断，客户端部分需连接通向目标 |
| `RefH2Closed.closed_ends`、`RefH2Closed.closed_done` | 任何执行都会结束，结束时客户端报告了每条请求的正确响应 | 连接不中断，任意调度和切分 |
| `RefH2Support.support` | GET 与带任意内容的 POST 在同一连接上都得到源站的回答 | 请求通过 `RefH2Support.served_jobs` |
| `RefH2Flows.client_prompt`、`RefH2Flows.server_goes_on` | 程序等待输入时，没有发完的内容只在等窗口、有流量控制的欠账，或该流被 GOAWAY 排除 | 任意输入 |
| `RefH2Flows.content_is_no_origin` | 两个内容相同的响应各有来源；对调之后内容看不出区别，来源的结论不成立 | 具体执行 |
| `RefHFConforms.ref_lives` | 不会放弃连接 | 输入满足 `SupportedInput`，HTTP/2 要求对端是本仓库的另一个程序，HTTP/3 按对端的字节判定 |
| `RefHFConforms.http3_conforms` | HTTP/3 客户端和源站的每次执行在每个时刻都满足 `ProvedConformance`，包括已被放弃的执行，放弃时有依据和归责 | 证书已验证，客户端的连接通向目标源站，对端与传输事件任意 |
| `RefH3Verdict.given_up`、`RefH3Safe.never_stuck` | HTTP/3 放弃连接的事件、依据和类别，此后不再有动作；没有内部失败 | 任意输入 |
| `RefH3Verdict.served_origin` | HTTP/3 源站的每个响应都关联到同一次通信的请求实例、正文、写出的字节、授权决定和目标，同意提供的请求都指向本机源站 | 任意输入 |
| `RefHFConforms.http3_progress` | 源站收齐的每条请求都已得到服务定义的回答；客户端收齐全部响应时已完成并报告每个任务的响应 | 对端的消息通过 `RefH3Support.script_ok`，字节切分与交错任意 |
| `RefHFConforms.http3_closed`、`RefH3Closed.closed3_holds` | HTTP/3 客户端与源站两个程序相连，双端各自合规，都不放弃连接，也不复位任何流；每条流上读到的是对方写出的开头，每个请求和响应对应确定的任务与字段段实例，客户端对每条请求的结论准确 | 任意切分、跨流交错和中断，传输符合 `RefH3Pair.brings`，证书已验证，客户端部分需连接通向目标 |
| `RefH3Closed.closed3_bounded`、`RefH3Closed.closed3_done`、`RefH3Closed.fair_finishes` | 任何执行的步数有上限；结束时客户端报告了每条请求的正确响应 | 上限无条件；完成要求连接不中断，并且还有事件可以发生时传输不永远停住 |
| `RefHFConforms.http3_wide`、`RefH3Life.wide3_holds` | 同一封闭系统，另外允许用户取消请求、源站拒绝请求和停止接受请求：双端仍各自合规，不放弃连接；每条请求的结局有对应的原因；被拒绝或 GOAWAY 排除的请求没有得到任何回答的内容；没有人放弃的请求得到正确响应 | 证书已验证，客户端部分需连接通向目标，传输符合 `RefH3Wide.carries`；完成另要求连接不中断且传输不永远停住 |
| `RefHFConforms.http3_dynamic`、`RefH3Finish.deep3_holds` | 两个程序都使用 QPACK 动态表时，每次执行对应一次 `http3_wide` 的执行；双向的编码器、编码器流和解码器落入 HF 的历史；传输不能无限进行，停下时执行已经完成，引用表项的字段段先到时会等待，但传输模型中没有死锁 | 双方的表容量和阻塞流上限任意（小于 16384），连接不中断时才保证完成 |
| `RefHFConforms.http3_dynamic_fair`、`RefH3Fair.deep3_finishes` | 带动态表的两个程序在公平调度下必然完成，每条请求都有结局，没有人放弃的请求得到正确响应 | 用户和操作员可以不断提出要求；连接不中断，传输在还有内容可送时不永远停住 |
| `RefHFConforms.http3_dynamic_conforms`、`RefH3Any.dynamic3_holds` | 带动态表的客户端或源站的每次外部执行，在每个时刻都满足 `Dynamic3`，并对应内部控制器的一次执行，`ProvedConformance` 对后者成立：控制器听到的是从对端八位组中读出的内容，写出的是控制器的消息，放弃连接都不是内部失败 | 对端与传输事件任意；`ProvedConformance` 要求证书已验证，客户端的连接通向目标源站 |
| `RefH3Any.dynamic3_given_up` | 放弃连接发生在一个事件上，依据写在对端到此为止的八位组上，此后不再有动作 | 流结束后没有八位组到达，单个字段段和正文块短于 2^62 个八位组 |
| `RefH3Any.sections_read` | 对端把写出的字段段解码为原来的字段行，或者等待尚在途中的插入 | 动态编码的字段段要求：对端的表由本端编码器流的一段前缀重放得到，本端已知的插入数不超过对端实际应用的，字段段尚未确认并且在编码器的表中可以展开。不是任意两个合规端点解释一致的一般结论 |
| `RefH3DeepEx.overtaken` | 两个响应引用同一个动态表条目，都先于插入指令到达，等待后都得到 200 | 具体执行 |
| `RefH3Dynamic.retell_back` | 动态表层转交给控制器的 DATA 帧和重新编码的 HEADERS 帧都能读回，后续八位组不变，长度不限于本程序会写的范围 | 长度小于 2^62 |
| `RefH3Acts.connects_lawful`、`RefH3Acts.connects_refused`、`RefH3Message.tunnel_full` | HTTP/3 源站只回答 RFC 9114 §4.4 允许的 CONNECT；收完的其他 CONNECT 必定以 H3_MESSAGE_ERROR 复位该流；合法的请求头不会被误拒 | 任意输入 |
| `RefH3Conform.sound_facts` | 会话的建立、QPACK 历史、双向审计、响应的归属、GOAWAY 和连接管理针对同一个状态 | 任意输入 |
| `RefH3Origin.crossed`、`RefH3Origin.content_is_no_origin` | 一端读到的事件是另一端写出的事件的开头，每个消息头的流号、序号和八位组区间相同；内容相同不说明来源相同 | 传输按序不变地传送该流 |
| `RefH3Ex.all_served`、`RefH3Ex.table_awaited` | 两个 HTTP/3 程序之间一次完整的执行；引用动态表的请求等待表项后得到回答 | 具体执行 |
| `RefHFConforms.aborted_order` | 放弃连接之后不再有动作，此前发出的内容有序合规 | 执行放弃了连接 |
| `RefHFConforms.http1_conforms` | HTTP/1.1 源站、客户端和代理的每次执行满足 `ProvedConformance`，不会放弃连接 | 客户端的连接通向目标源站，其余无条件 |
| `RefOriginConform.origin_holds` | 源站的一次执行同时对应一个接收会话和一条服务器状态序列，拒绝路径、期待、生命期和处理次序都是后者的结论 | 任意输入 |
| `RefRelayConform.relay_holds` | 代理的一次执行对应一个两侧连接的状态，含下游会话与状态序列、每条上游连接及其生命期 | 任意输入 |
| `RefRelayConform.joint_holds` | 代理与客户端、多个上游服务器的联合执行，对每条上游连接都是一次 `HFInterleave.run` | 对端是 HF 机器的任意执行 |
| `RefClosed.closed_joint`、`RefHFConforms.closed_conforms` | 客户端、代理和各上游源站三个 REF 程序共同运行，每次执行都是 HF 机器的一次联合执行，三个角色各自合规 | 任意调度、切分和中断，客户端部分需连接通向目标 |
| `RefClosed.closed_answers` | 用户收到的每个响应是代理自己的回答，或者由源站为同一条请求写出，结论保留组编号、组内序号和两处实际写出的证据 | 任意调度、切分和中断 |
| `RefRefusals.brief_responses` | 持久连接上客户端读到的每个响应是服务器为同号请求写出的，不要求拒绝所记录的方法与 HEAD 一致 | HF 服务器机器的任意执行，其拒绝的 Content-Length 为 0 且不写空闲 408 |
| `RefEntries.trailers_dropped`、`RefClosed.closed_trailers` | 代理转发的响应满足 `relay_response` | 当且仅当输出的字段行没有违规重复；封闭系统内无条件 |
| `RefRelayConform.all_decided`、`RefOriginConform.origin_holds` | 整个执行历史中，代理转发的每条请求和每个响应都有目标、字段段、尾部和 206 的结论，源站的每个最终响应都有交换或拒绝的结论 | 任意输入 |
| `RefIncomplete.user_cut`、`RefIncomplete.relay_cut`、`RefIncomplete.desk_cut`、`RefIncomplete.relay_down_course` | 中断的消息记为不完整，不交付、不转发、不处理，并关闭连接 | 头部已收齐，请求不是 CONNECT |
| `RefWalk.walk_completed`、`RefWalk.walk_unfinished` | 每条已开始的请求都有最终响应时，实际事件序列满足 `HFPipe.MayProcess`。否则只有最后一条没有结束，此前的请求构成完整的处理次序 | 源站与代理下游的任意状态序列 |
| `RefClosing.close_decided`、`RefClosing.leaves_only` | 带 `close` 的请求得到响应后，源站不再读取，只写完响应便停止，CONNECT 不进入隧道 | 任意方法，已缓冲的后续内容任意 |
| `RefUserSend.client_exchange` | 客户端与任意服务器之间的等待、提前响应与分段发送 | 单条请求 |
| `RefRelay.relay_runs`、`RefRelay.relayed_origin` | 代理两侧是 HF 的连接执行，每个响应来自对应的上游响应，或者是代理自己的回答 | 任意输入 |
| `RefRelay.proxy_history` | 从执行的实际收发内容得到每条请求、上游连接和响应来源的历史 | 任意输入 |
| `RefH2Conform.mux_conforms`、`RefH3Conform.all_audited` | 帧、流状态、压缩、流量控制和消息检查 | 任意输入 |

<!-- entry guide-paths 8620 -->

### 可执行参考实现

1. [`ref/README.md`](../ref/README.md)：怎样构建、运行和复验。
2. [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)：总定理的前提和结论，HF 入口的逐条判定，适用而未证的义务。定理从 `theories/RefHFConforms.v` 的 `execution`、`SupportedInput`、`Aborted`、`EnvOK`、`ProvedConformance` 读起。
3. HTTP/1.1 的同一次执行：先读 `theories/RefWalk.v` 的 `Walk` 和 `duties`，再读 `RefOriginConform.origin_run`、`RefRelayConform.relay_run`，联合执行读 `RefRelayJoint.Joint` 和例子 `RefH1Ex.one_get`，三个程序的封闭系统读 `RefClosed.moves`、`closed_joint` 和例子 `RefClosedEx.two_gets_served`。
4. HTTP/2：先读 `theories/RefH2Run.v` 的 `next_out`、`hear` 和 `pump`，再读 `RefH2Conform.Http2` 的各字段和例子 `RefH2Ex.two_streams_served`，内部失败的排除读 `RefH2Safe.well`，放弃连接的分类读 `theories/RefH2Fault.v` 的 `breach`。封闭系统读 `RefH2Pair.closed`、`RefH2Origin` 的 `traced` 和 `RefH2Closed` 的 `Closed2`，例子在 `theories/RefH2Flows.v`。
5. HTTP/3：先读 `theories/RefH3Run.v` 的 `running_step` 和 `RefH3Mind` 的 `lane`，再读 `RefH3Safe.sound`、`RefH3Conform.Facts3` 的各字段和 `RefH3Acts.Http3`。放弃连接读 `RefH3Fault.ground`，输入族读 `RefH3Support` 的 `script_ok` 和 `supplied`，来源读 `RefH3Origin`，封闭系统读 `RefH3Pair` 的 `brings`、`closed3` 和 `RefH3Closed` 的 `Closed3`，例子在 `theories/RefH3Ex.v`。取消、复位与 GOAWAY 读 `RefH3Wide` 的 `wide3`、`RefH3Life` 的 `Wide3` 和 `RefH3Through`。动态表读 `RefH3Dynamic` 的 `dyn3_did`、`RefH3Press.press`、`RefH3Joint.joined`，双端模拟读 `RefH3Twin.deep3`、`RefH3Deep.mirrored`，结论读 `RefH3Finish` 的 `Deep3`，任意对端读 `RefH3Any` 的 `Input3`、`Dynamic3` 和 `RefH3Blame.told_off`，公平调度读 `RefH3Fair`，例子在 `theories/RefH3DeepEx.v`。
6. [`ref/TRUST.md`](../ref/TRUST.md)：从定理到进程需要相信的内容，适配层的五条约定，QUIC 与 HTTP/3 的分工。
