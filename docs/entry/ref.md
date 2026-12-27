<!-- 可执行 HTTP 参考实现 REF：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1495 -->
- **可执行 HTTP 参考实现 REF。** 连接控制器用 Rocq 写成并提取为 OCaml 程序，提供 HTTP/1.1 源站、客户端、代理和 HTTP/2、HTTP/3 双端。`RefHFConforms.ref_conforms` 证明：任意对端输入、切分和中断下，只要连接没有被放弃并且外部条件成立，每次执行都满足 HF 适用义务的一个已证子集 `ProvedConformance`。HTTP/1.1 三个角色没有放弃连接的情形，请求消费、拒绝路径、期待、连接生命期、处理次序、响应归属和代理的联合执行都针对同一次执行证明（`RefHFConforms.http1_conforms`、`RefRelayConform.joint_holds`），适用于 HTTP/1.1 的入口已全部并入，其中代理的 `relay_response` 只在上游字段行没有违规重复时成立，其余无条件。客户端、代理和源站三个 REF 程序合成的封闭系统，每次执行都是 HF 机器的一次联合执行（`RefClosed.closed_joint`），在其中 `relay_response` 也无条件成立（`RefClosed.closed_trailers`）。放弃连接的原因逐一分类，HTTP/2 程序的内部失败单独标明，不视为协议允许的放弃（`RefHFConforms.ref_aborts`）。完整的 HF 适用义务尚未证明，逐条判定与尚缺的入口见 [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)，手写部分和工具链见[可信边界](../ref/TRUST.md)。

<!-- entry roadmap-done 2295 -->
| 可执行参考实现 REF（REF-F01–REF-F10） | 迁移到 HF 最终入口，代理双连接执行，按角色的已证合规子集与入口逐条对照，预先判定的支持输入与放弃连接的依据，请求目标与来源证据绑定，HTTP/3 的合法输入与错误码，可信边界，仓库 CI 的 `ref` 检查组。完整 HF 适用义务的实现符合性尚未证明 | [`ref/README.md`](../ref/README.md) |

<!-- entry roadmap-done 2296 -->
| 可执行参考实现 REF-X（REF-X01–REF-X10）：HTTP/1.1 完整执行符合性 | 源站、客户端、代理各有一条针对同一次执行的总陈述，此前列为部分或未证的八个 HTTP/1.1 入口改为已证，代理与任意合规对端、多条上游连接的联合执行落入 `HFInterleave.run` | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md) |
| 可执行参考实现 REF-X（REF-X11 起）：HTTP/1.1 剩余入口与封闭系统 | 剩余 15 个入口中适用于 HTTP/1.1 的九个全部并入同一次执行的总陈述，八个无条件，`relay_response` 在封闭系统之外带有条件，三个 REF 程序合成封闭系统，每次执行都是 HF 的一次联合执行，用户收到的响应有确定的来源，不需要前提（REF-R1 已证明）。HTTP/1.1 阶段冻结。HTTP/2 和 HTTP/3 的入口仍有未证明的部分 | [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md) |

<!-- entry limitations-scope 3795 -->

- **可执行参考实现 REF**：总定理针对 Rocq 中的连接控制器，只证明 HF 适用义务的一个子集。没有推出或只部分推出的入口在[对照表](../ref/CONFORMANCE.md)第 7 节单独列出。提取器、OCaml、Zarith、套接字与 QUIC 适配层没有验证。它只说明已经做过的事合规，不保证任意对端下都能完成交换。HTTP/1.1 的 `~ Aborted` 由定义成立，不是进展的结论。处理次序 `MayProcess` 只对处理完成的执行成立，连接先结束时最后一条请求没有结束事件。HTTP/1.1 的会话只含内容读完的交换，只凭头部拒绝的请求另行约束。适用于 HTTP/1.1 的入口除 `relay_response` 外都无条件证明，它在代理面对任意上游时要求转发的字段行没有违规重复，这个条件不能从接收行为推出（`RefH1Ex.repeated_etag_forwarded`），在封闭系统内已消除。它对原样转发的行要求过强，登记为 HF 的局部规约修正事项。未证的部分只涉及 HTTP/2 和 HTTP/3。对 206 的保证是保留已有的描述信息，不保证任意上游的 206 本身合法。三个 REF 程序的封闭系统（`RefClosed`）只给出安全性质：停止状态可以到达，不意味着任意调度下都必然停止。用户收到的每个响应都有确定的来源，不需要前提。来源依据代理执行的记录，不是响应实例的身份理论。预先判定的支持输入只覆盖 HTTP/1.1 三个角色和 HTTP/3 源站，HTTP/2 和 HTTP/3 客户端没有给出。HTTP/3 不支持动态 QPACK 表、推送和 CONNECT，只与一个独立的 HTTP/3 层做过互操作实验，双方共用 QUIC 传输库，一般互操作尚未完成。HTTP/2 不支持 TLS、推送和流复位，没有证明其内部失败不会发生。

<!-- entry architecture-relations 7355 -->
| HF 最终角色入口 → 可执行参考实现（REF） | 已证：未放弃连接的执行满足适用义务的一个子集（`RefHFConforms.ref_conforms`），HTTP/1.1 三个角色无条件（`RefHFConforms.http1_conforms`，客户端需连接通向目标），反方向 HF 不依赖 REF | `theories/RefHFConforms.v`、`theories/Ref*.v`、`ref/` | 提取与适配层属于可信边界 |

<!-- entry theorems-lines 3895 -->

## 可执行参考实现 REF

见 [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefHFConforms.ref_conforms` | 五种执行各自满足 `ProvedConformance`，即 HF 适用义务的已证子集 | 没有放弃连接，连接通向目标源站，HTTP/3 证书已验证，请求目标属于同一源站 |
| `RefHFConforms.ref_aborts` | 放弃连接的那一步或有依据，或是单独标明的 HTTP/2 内部失败。HTTP/3 的错误码与对端实际发来的内容相符 | HTTP/2 或 HTTP/3 执行放弃了连接 |
| `RefH2Abort.why_exact`、`RefH2Abort.goes_on` | HTTP/2 的一步没有放弃原因，恰好等价于它成功 | 任意状态与输入 |
| `RefHFConforms.ref_lives` | 不会放弃连接，HTTP/3 源站回答每个应当回答的请求 | 输入满足 `SupportedInput` |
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
| `RefH2Conform.mux_conforms`、`RefH3Conform.h3_conforms` | 帧、流状态、压缩、流量控制和消息检查 | HTTP/2 要求没有放弃连接，HTTP/3 无条件 |

<!-- entry guide-paths 8620 -->

### 可执行参考实现

1. [`ref/README.md`](../ref/README.md)：怎样构建、运行和复验。
2. [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)：总定理的前提和结论，HF 入口的逐条判定，适用而未证的义务。定理从 `theories/RefHFConforms.v` 的 `execution`、`SupportedInput`、`Aborted`、`EnvOK`、`ProvedConformance` 读起。
3. HTTP/1.1 的同一次执行：先读 `theories/RefWalk.v` 的 `Walk` 和 `duties`，再读 `RefOriginConform.origin_run`、`RefRelayConform.relay_run`，联合执行读 `RefRelayJoint.Joint` 和例子 `RefH1Ex.one_get`，三个程序的封闭系统读 `RefClosed.moves`、`closed_joint` 和例子 `RefClosedEx.two_gets_served`。
4. [`ref/TRUST.md`](../ref/TRUST.md)：从定理到进程需要相信的内容，以及适配层的五条约定。
