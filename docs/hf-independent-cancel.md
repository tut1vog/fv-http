# 请求取消、QUIC 停止发送与 GOAWAY 独立复核

**结论为部分通过。** 原定义正确表达了处理后禁用拒绝码、开放发送端收到停止请求必须复位，以及两种 GOAWAY 边界的差别。单靠这三份定义，无法判定任意一次取消是否符合协议，也无法从一帧通知推出队列必然释放。以下按初审时的定义和定理名定位，新增组合层需单独复核。

审查依据为本地 RFC XML 正文及勘误表，另查 RFC Editor 的 QUIC 正文。下列行号对应初审文件。例子是代入定义得到的判别用例，未作为新增 Rocq 定理执行。

## 取消与拒绝的证据

[RFC 9114 §4.1.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1.1) 第 1–6 段（`rfc9114.xml` 800–844 行）区分了谁取消请求、哪个方向仍然开放、应用是否可能已采取行动。对照 `HFH3CancelWire.v` 第 9–40、53–90 行及 `HFH3Lifecycle.server_code/client_code`，得到以下判断。

* **硬性禁止成立。** `HFH3Shutdown.processed` 中 `Passed true` 已足够，不能等到观察到副作用才算处理。`Acted` 也计入处理。仅缓存或 `Passed false` 的前提是接收层确实不可能采取行动。历史须覆盖同一连接同一请求，包含可能导致处理的全部交付，且拒绝后不再处理。`part` 属于外部判断，定义只要求它蕴含处理。代入 `[Passed true]`，即使把 267 包装为 `Other`，服务器也不能通过 `server_signal`。
* **推荐码的方向过宽。** 服务器取消未处理请求时，建议在响应方向复位时使用 267。部分处理后放弃响应时建议使用 268。两条建议均指向响应方向。`server_signal` 只取 `code_of`，因此也要求停止读取请求时满足相同建议。例如未处理、两方向均开放，服务器发送 `ResetSending 267` 和 `StopReading 268`。前者满足响应建议，后者却须给出 `why_r` 才能通过。统一用码可作为实现选择。处理后禁止 267 的规则仍须覆盖两个方向。
* **客户端例外依赖外部事实。** 客户端主动取消建议使用 268。只有服务器以 267 要求关闭该请求流时，客户端才允许使用 267。`echo_requires_peer` 只推出参数 `peer`，没有证明该事实的来源。收到服务器的 STOP 后依 QUIC 建议回送同码，与客户端主动发起取消是两个判断。`client_signal True (ResetSending 267) False` 仍不成立。服务器收到 268 且尚未处理时可以用 267 结束响应。
* **终止与响应使用分开。** 双向取消建议终止仍开放的各方向。`HFH3Shutdown.cancel_actions` 提供一种执行方式，单个 `server_signal` 无法保证另一个方向也已处理。已开始处理且可响应时，建议优先给适当状态码，见 `prefer_response`。`hear` 保留已有完成标志，未据此强制使用响应。完整响应可用，部分响应通常不应使用。取消本身不保证非幂等请求可重试。

[RFC 9114 §§8–8.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-8)（XML 2128–2214 行）与 `HFH3SessionPolicy.message_wire`、`decode_message` 对照如下。

| 线码 | 语义 |
| --- | --- |
| 256 / 0x100 | 正常关闭，无错误 |
| 261 / 0x105 | 当前状态不允许该帧 |
| 267 / 0x10b | 服务器拒绝且未做应用处理 |
| 268 / 0x10c | 请求或响应取消，包括推送响应，未承诺处理状态 |
| 269 / 0x10d | 客户端流结束时请求尚未成形 |
| 270 / 0x10e | HTTP 消息格式错误 |
| 271 / 0x10f | CONNECT 建立的 TCP 连接被复位或异常关闭 |

`encode_decode_message` 证明数值可恢复。`Other` 也包含未列入此子集的已注册值。接收方必须把未知或上下文不符的错误码按无错误处理，同时保留关闭方向的效果。`HFH3Lifecycle.mapped_error` 能表达这一判断，但 `hear` 没有调用它。来自错误角色的 267 也能置位 `rejected`。`trusted_rejection` 要求初值为假且每个事件均满足服务器约束，才可据此推出未处理。原始标志不能独立授权重试。

## STOP_SENDING 交付

依据 [RFC 9000 §3.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.1) 图 2 和 [§3.5](https://www.rfc-editor.org/rfc/rfc9000.html#section-3.5) 第 1–5 段，对照 `HFH3StopDelivery.v` 第 9–69 行。

| 收到 STOP 时的发送状态 | 核对结果 |
| --- | --- |
| Ready、Send | 必须发 RESET_STREAM。`open_reset` 在视图与阶段一致时推出唯一一侧负责生成复位，停止写入，读取状态保持。 |
| Data Sent | 可以立即复位，也可等待在途数据确认或判丢。发生丢失时建议复位以替代重传。`defer_fin` 与 `deferred_loss` 分别表达两步，未强制把它们串联。 |
| Data Recvd、Reset Sent、Reset Recvd | 迟到的 STOP 不再产生新的复位请求。已有复位的可靠重传仍属传输层职责。 |

`Transport` 与 `Adapter` 二选一是接口设计。复制 STOP 的错误码是 SHOULD，允许另选应用错误码。`on_stop` 中的 `why` 只记录偏离理由，未检验合理性。`server_stop` 附加服务器发送约束，但通用 `on_stop` 允许客户端在收到 268 后凭 `why=True` 改发 267，即使没有服务器拒绝证据。`deferred_loss` 连原始 STOP 码也没有参数，无法检验复制建议和 HTTP 角色限制。发送 STOP 的端点还可忽略后来收到的 RESET 码，因而记录全部信号属于一种选择。上述关系未覆盖发送 STOP 后的流控记账、丢包重发或等待最终结束。

## GOAWAY 与队列

* [RFC 9113 §6.8](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.8) 第 12–17 段、[§8.7](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.7)（`rfc9113.xml` 2075–2103、2813–2835 行）规定 H2 只有严格大于最后编号的请求才由通知保证未处理。任何交给应用层的流都必须纳入边界。`HFH2EnvelopeSignals.announce` 经 `HFH2Push.truthful` 同时排除处理和应用交付，符合该要求。
* [RFC 9114 §5.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-5.2) 第 1–7 段和 [§7.2.6](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.2.6)（XML 1260–1321、2035–2047 行）规定 H3 服务器通知中的编号本身即被拒绝。`HFGoaway.send Client` 配合 `in_range` 检查客户端双向流编号。反方向使用推送 ID，超出此队列范围。[勘误 7780](https://www.rfc-editor.org/errata/eid7780) 将非控制流 GOAWAY 的连接错误要求扩展到两端，见 `HFGoaway.receive`。H3 的 `dispatched` 若涵盖不会采取行动的内部转交，则排除所有此类转交比 §4.1.1 更严。
* `HFDrainQueue.beyond/excludes` 按协议和连接隔离。H2 边界 1 保留流 1 的不确定性并排除流 3。H3 边界 4 保留流 0 的不确定性并排除流 4。边界 0 在两者中均排除全部合法请求流。`assigned` 的连续分配只用于下标换算，实际编号还须满足 `HFTranslateQueue.proper`。
* **前序通知未验证。** 两种协议均禁止提高边界。`tightens` 是 `refusal_persists` 的前提。`truthful` 第 21–28 行仅要求存在某个前值，可选 `None`，所以先发 1 再发 3 的两条 H2 通知分别可能满足它。更强的反例是令处理和交付恒假，当前和虚构前值的 `last` 同为 2147483648，即可通过 H2 分支，超出 31 位线格式。应由有效解码或 `Two.history` 提供范围及真实前序。H3 当前值已有独立范围检查。
* **队列结论有条件。** `excluded_release` 第 68–76 行依赖通知真实、完整响应必经处理、`run` 成立且结果已在输出历史中。它推出该结果来自本地失败分支并满足定界。这里的失败是本地终态，RFC 9113 §8.7 允许未处理请求重试。定理未要求立即释放、自动重试或指定状态码。`run.bind` 本身也未检查收到通知后禁止新请求。H3 建议发送方持续显式取消越界请求，比较编号不会自动清理传输状态。

## 复核条件

1. 将服务器响应方向的建议与全方向禁止分开，验证上述异码双向取消，检查客户端主动取消及受请求复位的不同前提。
2. 对立即和延迟复位都保留同一请求、角色、原始 STOP 码和可信拒绝证据。验证错误上下文中的 267 仍然关闭相应方向且不能提供重试依据。区分 QUIC 复制建议的例外与 HTTP 禁令。
3. 凡声称验证完整通知序列或关停执行，须把真实前序、线格式范围、禁止新建请求和队列运行连接起来，覆盖升高边界、越界编号和跨连接同号流。若只声称条件式安全性，保留上述前提即可。

## 增量复核

本轮只复查 `HFH3SignalPolicy.v` 与 `HFDrainHistory.v` 对上述问题的处理。以下判断基于新增定义的逻辑条件，前文保留初审时的反例。

**已解决的方向和历史问题。** `origin_action` 仅对服务器响应 RESET 使用两条推荐码规则，`reject_only_before_work` 仍覆盖两个方向。`different_codes` 正好接纳初审的异码例子。`sequence` 要求同一协议的完整历史，最新项在前。H2 由空历史的上界开始逐步收紧，`bounded` 与 `out_of_range` 排除了虚构前值放行 2147483648 的例子。H3 每步检查 62 位范围、编号类型和实际前值。`ordered` 排除按时间先 1 后 3 的 H2 通知以及先 4 后 8 的 H3 通知，相等仍可通过。这里检查的是解码后的编号序列。

**复位输出有条件通过。** `allowed_output` 同时检查两个生产者的输出。被动回应使用 `reactive stop` 时，即使允许偏离复制建议，也不能因收到 268 而回送 267。主动取消仍可单独检查 `client_signal` 的推荐码。`resumed` 把延迟与判丢关联到同一个 `pending_stop`，`reset_once` 在无丢失处理例外时要求恰好一次逻辑复位。服务器选用 `origin_action` 时，`lost_server_rejection` 约束判丢时的拒绝码。需要调用方保留正确的连接、请求、角色和截至输出时的处理历史。记录只有生产者和原码，通用参数 `permit` 也可被实例化为恒真，故不能把这些特化结论推广到所有调用。

**禁止新请求依赖事件顺序。** `audited` 将通知历史、队列轨迹和首次收到通知时的绑定数量组合起来。`count` 必须是整个队列当时已绑定的前缀长度，且绑定时点须与发起请求一致。若事后任选最终总数，`skipn` 产生空后缀，`no_new` 便无法识别违规。给定真实前缀，同协议同连接的新绑定被排除，其他连接仍可继续。`release_checked` 保留了已输出和完整响应意味着处理的前提。

**接收视图的组合问题已修正。** 增量初版中，服务器收到客户端回显的 267 时，底层 `on_stop` 会把原先为假的拒绝标志置真。复查修订版时，`delivered` 已将原始结果限制在存在量词内，对外只返回 `received` 的结果。`immediate` 和 `deferred_stop` 都经此路径，`resumed` 继承后者。代入客户端回显，`delivery_no_client_evidence` 保证拒绝标志不变。代入未识别的 267，`unknown_closes` 保证对应方向关闭且不增加证据。传输层仍保留原码用于复制判断。调用方须如实提供来源和上下文，特别是仅对同一请求上已识别的服务器 STOP 使用客户端回显策略。

**复核结论为有条件通过。** 在上述输入真实、角色策略正确选用的范围内，初审反例均得到处理。仍需在接入层核实上下文、处理历史与首次通知时点，不能据此宣称任意传输轨迹均符合规范。
