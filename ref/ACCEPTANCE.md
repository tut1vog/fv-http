# REF 阶段总验收

本文件汇总参考实现目前证明了什么、没有覆盖什么、怎样使用它，对应 REF-X86 至 X90。逐条入口的判定见 [CONFORMANCE.md](CONFORMANCE.md)，可信边界见 [TRUST.md](TRUST.md)，各阶段的记录见 [REVIEW.md](REVIEW.md)。

## 1. 一条总定理

[RefFinal](../theories/RefFinal.v) 的 `RefFinal.reference_conforms` 把已经证明的内容合成一条陈述，覆盖三种协议和全部角色。它有三部分：

1. **单个程序，任意对端。** HTTP/1.1 源站、客户端、代理，HTTP/2 双端和 HTTP/3 双端的每次执行，在 `EnvOK` 下满足 `ProvedConformance`；满足 `Aborted` 时有 `PermittedAbort`。`Aborted` 的执行同样满足 `ProvedConformance`，所以这一部分比 `RefHFConforms.ref_conforms` 强。
2. **带动态表的 HTTP/3 程序，任意对端。** 外部执行满足 `Dynamic3`，并对应一条第 1 部分所说的内部控制器执行。放弃连接不是内部失败；除 REF-H3-11 的例外，依据写在对端的八位组上。
3. **几个程序相连。** `RefFinal.Assembled` 列出四种组合：HTTP/1.1 的客户端、代理和各源站，HTTP/2 双端，HTTP/3 双端，带动态表的 HTTP/3 双端。组合中每个程序的执行都是第 1 部分的一次执行，满足 `ProvedConformance`，并且不放弃连接（`RefFinal.assembly_conforms`）。

这条定理只说安全性质。它不含进展、来源对应和提取后的程序。HTTP/1.1、HTTP/2、HTTP/3 之间的转换只有单条消息的定理，没有执行层面的组合，也不在其中。

**`Aborted` 的含义（REF-F31）。** `RefHFConforms.Aborted` 只对 HTTP/2 和 HTTP/3 有内容，指连接控制器停在失败状态。

| 协议 | `Aborted` 的定义 | 异常结束由什么约束 |
| --- | --- | --- |
| HTTP/2、HTTP/3 | 控制器处于失败状态 | `PermittedAbort` 给出停在哪一步、依据和类别。没有环境前提 |
| HTTP/1.1 源站、客户端、代理 | 恒为假 | 各角色自己的执行记录和 `ProvedConformance`。源站的拒绝、关闭与读取失败在 `RefOriginConform.origin_holds` 的状态序列中，代理的在 `RefRelayConform.relay_holds` 中，客户端的结局在它的符合性谓词中 |

因此总定理对 HTTP/1.1 给出的 `~ Aborted` 由定义直接得到，不包含信息。它不表示 HTTP/1.1 的连接不会提前关闭、超时或以错误响应结束，也不表示每条请求都会得到回答。

## 2. 现有定理一览

| 协议 | 单个程序，任意对端 | 程序相连 | 来源对应 | 进展 |
| --- | --- | --- | --- | --- |
| HTTP/1.1 | `RefHFConforms.http1_conforms`，无放弃的情形 | `RefHFConforms.closed_conforms`、`RefClosed.closed_joint` | `RefClosed.closed_answers` | 只对给定的输入族，任意调度下没有证明 |
| HTTP/2 | `RefHFConforms.http2_conforms` | `RefHFConforms.http2_closed` | `RefH2Closed.closed_holds` 的 `cl_requests`、`cl_replies`、`cl_cause` | 相连时，任意调度都会结束并回答每条请求 |
| HTTP/3，静态表 | `RefHFConforms.http3_conforms` | `RefHFConforms.http3_closed`、`RefHFConforms.http3_wide` | `RefH3Life.wide3_holds` 的 `w3_requests`、`w3_replies`、`w3_cause` | 相连时，公平调度下完成；单个程序见 `RefHFConforms.http3_progress` |
| HTTP/3，动态表 | `RefHFConforms.http3_dynamic_conforms` | `RefHFConforms.http3_dynamic` | `RefH3Finish.deep3_holds` 的 `d3_streams` | 相连时，公平调度下完成，`RefHFConforms.http3_dynamic_fair` |

## 3. 没有覆盖的内容

**可选功能。** 下列功能程序不提供，对应的 HF 入口标为“不适用”。对端使用它们时，程序按表中的方式回应。

| 功能 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| 缓存、内容协商、范围请求的生成 | 不提供 | 不提供 | 不提供 |
| 自动重试 | 不提供 | 不提供 | 不提供 |
| TLS | 不提供 | 不提供，只用明文先验知识 | 由 QUIC 传输库提供 |
| 早期数据、会话恢复 | 不涉及 | 不提供 | 不提供 |
| CONNECT 隧道 | 源站只接通内置的回显服务，代理拒绝 | 合法的在该流上回 4xx | 合法的在该流上回 4xx |
| 扩展 CONNECT | 不涉及 | 没有协商，属于格式错误，以 PROTOCOL_ERROR 结束连接 | 没有协商，属于格式错误，以 H3_MESSAGE_ERROR 复位该流 |
| 服务端推送 | 不涉及 | 不推送，也不接受 | 不推送，也不授权对端推送 |
| 在请求方向使用动态表 | 不涉及 | 不涉及 | 能解码；客户端在 SETTINGS 到达前写出请求，因此自己不使用 |
| QUIC DATAGRAM | 不涉及 | 不涉及 | 不提供 |
| 协议之间的实时网关 | 只有单条消息的转换，没有执行层面的符合性 | 同左 | 同左 |

**环境条件（REF-F31）。** 都写在 `RefHFConforms` 的 `EnvOK` 中，程序无法自行检查。`o` 是使用者给出的唯一一个源站，全部条件都围绕它。

| 执行 | `EnvOK` 要求的全部条件 |
| --- | --- |
| HTTP/1.1 客户端 | `o` 的协议方案是 `http`；连接通向 `o` 所在的位置；命令给出的目标如能解析为目标 URI，它的源站就是 `o` |
| HTTP/2 客户端 | `o` 的协议方案是 `http`；连接通向 `o`；使用者从别处得知 `o` 以明文支持 HTTP/2；每个任务的 authority 按 `http` 解释时源站都是 `o` |
| HTTP/3 双端 | `o` 的协议方案是 `https`；`o` 的证书已经在该连接上验证；为连接配置的名称按 `https` 解释时源站是 `o` |
| HTTP/3 客户端，另加 | 连接通向 `o`；连接所用的主机名等于 `o` 的主机名 |
| HTTP/1.1 源站、HTTP/1.1 代理、HTTP/2 源站 | 没有条件 |

协议方案和名称的对应是对使用者配置的要求，位置和证书是对网络与传输库的要求。`PermittedAbort`、`Dynamic3` 以及程序相连时每条流上的字节对应不使用 `EnvOK`。传输按 TCP 或 QUIC 的语义交付字节，提取器、OCaml 和适配层忠实，都是[可信边界](TRUST.md)的内容，不是定理的前提。QUIC 没有形式化。

**证明的边界。**

| 边界 | 编号 |
| --- | --- |
| 代理面对任意上游时，`relay_response` 只在条件下成立 | REF-C1 |
| HTTP/1.1 没有任意调度下的进展 | CONFORMANCE 第 9 节 |
| HTTP/2 审计的完备性没有证明，一部分拒绝不能归咎于对端 | REF-H2-2 |
| 进展只对本仓库的程序相连成立，对其他对端只有安全性质 | REF-H2-4、REF-H3-9 |
| HTTP/3 按字节判定的输入族不含动态表、GOAWAY 和复位 | REF-H3-3 |
| 动态表程序放弃连接的依据有两个例外 | REF-H3-11 |
| 字段段的读回以对端的表状态为条件，不能推出任意两个合规端点的解释一致 | REF-F29，另见 HFX-O1、HFX-O2 |

实现上的限制（长度上限、用时、超时）列在 CONFORMANCE 第 10、11 节的剩余义务清单中。

## 4. 证明没有发现的缺陷

适用的入口全部已证，不能排除程序有定理没有提到的偏差。下面三项都是由测试发现的，已经修正，并保留为回归案例。其中 REF-T2 来自与独立实现的互操作，REF-T3 来自本次验收时对各项可选功能的逐条核对。

| 编号 | 缺陷 | 为什么证明没有发现 | 怎样发现 | 回归案例 |
| --- | --- | --- | --- | --- |
| REF-T1 | HTTP/2 客户端在收到 SETTINGS 之前开启全部的流，对端并发上限较低时，超出的流被复位 | 没有定理约束 SETTINGS 到达之前开启多少条流。协议允许先开流，后果是请求失败，不是违规 | HTTP/2 回环测试，REF-X26 至 X35 阶段 | `test_mux.py` 的 HTTP/2 部分 |
| REF-T2 | 动态表层最多用两个八位组的长度转交帧，对端发来超过 16383 个八位组的帧时误判为对端违规（REF-F27） | 双端定理只涉及本仓库的程序，它们不写这样的帧。当时没有面对任意对端的定理 | 与 aioquic 的 HTTP/3 层互操作 | `h3_long_frames`，以及独立实现写出的 40000 个八位组的 DATA 帧 |
| REF-T3 | HTTP/3 源站对格式错误的 CONNECT（带 `:scheme`、`:path` 或没有协商的 `:protocol`，或者缺少合法的 `:authority`）与合法的 CONNECT 一样处理：回 403，正常结束该流，不报告流错误。RFC 9114 §4.1.2 要求把格式错误的请求按 H3_MESSAGE_ERROR 流错误处理。违规之处是正常结束而没有流错误。单独发送 403 不必然违规，因为服务器可以在关闭或复位该流之前先发送表示错误的响应 | 定理只说被复位的请求有依据，以及 CONNECT 得到 4xx，缺少反方向的义务：得到回答的 CONNECT 都是合法的，格式错误的必定成为流错误 | 本次验收时向程序逐条发送各种 CONNECT | `test_mux.py` 的 HTTP/3 逐事件测试，具体执行 `RefH3Ex.connects_apart` |

REF-T3 现已修正，做法是不发送响应，收完后直接以 H3_MESSAGE_ERROR 复位该流。连接和其他流继续。两个方向现在都有一般定理，对任意对端的每次执行成立：

| 方向 | 定理 |
| --- | --- |
| 得到回答的 CONNECT 都是 RFC 9114 §4.4 允许的那一种 | `RefH3Acts.connects_lawful` |
| 收完的 CONNECT 如果不是 HF 定义的合法请求头，程序必定已对该流给出 H3_MESSAGE_ERROR 的流错误，并且没有回答它（REF-F33） | `RefH3Acts.connects_refused` |
| 判定不会误拒 HF 定义的合法 CONNECT 请求头 | `RefH3Message.tunnel_full` |

`connects_refused` 的前提 `RefH3Acts.bad_tunnel` 只谈控制器的状态：该流已经读到结尾，请求头是 CONNECT，而 HF 不承认它。前提不提错误码，也不提控制器走到哪个分支。“没有被取消”不需要另外假设，因为在收完之前被取消、被复位或因 GOAWAY 被拒的流不再继续读，不会到达“读到结尾”的状态。这样的流以 H3_REQUEST_REJECTED 复位。还没有收完的格式错误的 CONNECT 不在定理之内，程序等它收完。HTTP/2 的同类问题此前已在 REF-F18 中处理。

三项缺陷说明了三种不同的证明边界，可供 HF、HS 与 SD-II 的评审参考。

| 缺陷 | 边界 | 评审时可以问的问题 |
| --- | --- | --- |
| REF-T1 | 行为合规，但影响可用性 | 合规之外，服务质量由什么保证 |
| REF-T2 | 封闭系统不包含独立对端的输入 | 双端定理在面对任意对端时还剩下什么 |
| REF-T3 | 谓词缺少一个方向的义务 | 每条“做了就有依据”是否都有对应的“有依据就必须做” |

REF-T2 所在的缺口已由 `RefHFConforms.http3_dynamic_conforms` 补上：转交的长度不对时，这条定理无法证明。

其余缺陷不是由测试发现的，列在这里作对照。评审发现的有：带 `close` 的 CONNECT 仍进入隧道（REF-F11），HTTP/2 的合法 CONNECT 结束整条连接（REF-F18）。证明过程中发现的有：代理删去 206 的描述字段（REF-X11 起的阶段），动态表层对第二条控制流和控制流复位的处理（REF-X85）。

与 nghttp3 在极小表容量下的互操作差异不是 REF 的缺陷，观察、义务和原因推断的分别见 [CONFORMANCE.md](CONFORMANCE.md#与独立实现的互操作x85)。

## 5. 动态表外层与内部控制器

带动态表的程序由两层组成。引用它的定理时，需要分清说的是哪一层。

| 对象 | 是什么 | 哪些结论说的是它 |
| --- | --- | --- |
| 外部执行 `T` | 与对端实际交换的事件和八位组 | `Dynamic3`、`Deep3`、`RefFinal.flows_kept`、放弃连接的依据 |
| 内部执行 `t` | 不改动的静态表控制器的一次执行，其中的字段段都用静态表编码 | `ProvedConformance`、`PermittedAbort`、`RefH3Life.wide3_holds` |
| `T` 与 `t` 的对应 | 用户的要求、结束的流和写出以外的动作相同；DATA 的内容相同；字段段是同一组字段行的两种编码 | 单个程序见 `RefH3Any.dynamic3_holds`，双端见 `RefH3Finish.deep3_holds` |
| QPACK 的状态 | 编码器、编码器流和解码器，只存在于外部执行 | `RefH3Any.dynamic3_holds` 的 `trace`、`d3_tables`、`RefFinal.tables_meet` |

**读取对应的适用时刻（REF-F32）。** `Dynamic3` 的各项并不都对最终状态成立。

| 时刻 | 成立的内容 | 出处 |
| --- | --- | --- |
| 外部控制器仍在运行（`live (y_base y)`，即等待开始或运行中） | 读取对应 `Input3`：读到的字节、解码器的历史、交给内部控制器的内容 | `dy_reads`，前提是 `live` |
| 失败之前的每个前缀 | 同上。前缀本身也是一次执行，而且当时仍在运行 | 对该前缀使用 `RefH3Any.dynamic3_holds` |
| 放弃连接的那一步 | 失败的依据，写在此前收到的字节和这一个事件上，例外见 REF-H3-11 | `RefH3Any.dynamic3_given_up` |
| 放弃之后或正常结束之后 | 不再有动作；写出的内容仍有 `dy_writes` 的对应。没有关于读取的结论 | `dy_after`、`dy_writes` |

因此不能凭 `dy_reads` 说失败后的最终状态仍有完整的读取对应。放弃连接的那个事件可能只处理了一部分。

所以不能说外部执行直接满足 `ProvedConformance`。`t` 不是实际发生的字节交换，它是定理给出的一次对应的执行。

## 6. 供其他研究线使用的接口

下列定义和定理是稳定接口。此后不改动它们的陈述；需要更强的结论时，另取新名字。`scripts/ref-conformance.py` 核对本文件引用的每个名字都存在，并由 Rocq 逐字核对总定理与 `RefFinal` 中各定理的陈述。

| 用途 | 接口 |
| --- | --- |
| 单个程序的执行 | `RefHFConforms.execution`、`RefHFConforms.RefExec`、`RefHFConforms.Aborted` |
| 几个程序相连的执行 | `RefFinal.assembly`、`RefFinal.Assembled`，其中每个程序的执行由 `RefFinal.parties` 取出 |
| 全部结论 | `RefFinal.reference_conforms` |
| HTTP/1.1 事务的事实：代理读到的请求、转发、上游连接和响应的来源 | `RefClosed.Closed`、`RefClosed.closed_behind`、`RefClosed.closed_answers`、`RefClosed.answered_by`、`RefRelayConform.relay_holds` |
| HTTP/1.1 源站的处理与读取 | `RefOriginConform.origin_holds` |
| HTTP/2 双端的帧记录和请求、响应的对应 | `RefH2Pair.closed`、`RefH2Closed.closed_holds` |
| HTTP/3 双端每条流上的字节 | `RefFinal.flows_kept`，两种 HTTP/3 组合、所有的流、任意时刻 |
| HTTP/3 请求、响应的对应与结局 | `RefH3Life.wide3_holds`、`RefH3Finish.deep3_holds` |
| QPACK 两端的联合状态 | `RefFinal.tables_meet`，带动态表的双端完整执行，两个方向，任意时刻 |

**给 HF-X。** `RefFinal.tables_meet` 说的是完整的双端执行，不只是联合模型的一个状态：在任意时刻，写方的编码器、在途的插入指令、在途的确认、尚未读完的字段段和读方的解码器满足 `RefH3Joint` 的 `joined`，两端用同一个最大容量，就是读方在 SETTINGS 中声明的那个。因此 HFX-O1 和 HFX-O2 的内容对两个 REF 程序相连的情形有了执行层面的依据。使用时要注意，它的结论是存在性的：对执行的每个时刻，存在编码器状态、在途的指令、在途的确认和未读完的字段段，使 `joined` 成立。定理没有说明这些见证怎样随事件变化，也没有把它们与各时刻的收发动作逐一对应。HF-X 需要先建立见证与实际事件的对应，才能把它用于一次 `XRun`。它仍然不是 `XRun` 的 `CountWindow`：REF 的执行还没有逐事件投影到 `XRun`，这一步属于 HF-X。它对任意两个合规端点也没有说明什么。

**给 RS 与 SD-TR。** 上表 HTTP/1.1 各行的结论只用 HF 的机器和实际收发的字节陈述，不引用 HCC-X 的任何判定。`RefClosed.closed_answers` 的来源记录属于定理给出的那次代理执行，没有断言记录方式唯一。

## 7. 复现

`./ref/check.sh` 编译全部 REF 模块，提取程序，检查公理依赖并运行回环测试，准备工作见 [README.md](README.md#完整复验)。`scripts/check-ref.sh` 另外核对入口对照表和各陈述，CI 的 `ref` 检查组运行它。与 nghttp3、quic-go 的互操作需要另外构建，见 [README.md](README.md#与独立-http3-实现的互操作)，不在 CI 中。

## 8. 冻结的结论

REF-X 在本阶段闭合，冻结下面的结论和第 6 节的接口，不再主动扩充功能。其他研究线提出具体的证明需求时，再恢复扩展。

> fv-http 已建立覆盖 HTTP/1.1、HTTP/2 和 HTTP/3 的可执行参考实现，并在明确的功能范围、环境条件和可信边界内，证明其执行满足已登记的适用 HF 规约，同时为多个封闭组合建立了额外的正确性与进展结论。

不宣称下列各项：

- 完整覆盖全部 HTTP RFC 规范义务。
- 提取后的程序及 QUIC 传输库已经端到端验证。
- 任意两个合规实现都具有相同解释。
- 参考实现已经满足最终版本的统一安全定义。
