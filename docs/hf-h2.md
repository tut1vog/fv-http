# HF-M1-H2 消息与连接约束

[来源映射](../evidence/hf/h2-links.tsv)与[公共表](../evidence/hf/links.tsv)合看。两表给出了 [RFC 9113 第 8 节](https://www.rfc-editor.org/rfc/rfc9113.html#section-8)全部带关键词位置的复核入口。不同声明的适用前提必须分别检查，映射本身不构成语义验收。

## 从连接到消息

1. [HFH2Frames](../theories/HFH2Frames.v) 对单向连接的所有流先执行 step。输入假定已读出帧包络，HEADERS 和 PUSH_PROMISE 已剥离填充、优先级和承诺编号。DATA 仍含填充。unpad 返回数据，charged 按原载荷长度计入流量控制。发送时填充必须为零，接收时可选择核验。超过可用空间的填充导致连接级 PROTOCOL_ERROR。见 [§6.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.1)。
2. END_HEADERS 前只允许紧邻的同流 CONTINUATION。中间插入其他流的帧也构成连接级 PROTOCOL_ERROR。带 END_STREAM 的首帧仍须等到字段块结束。block 将全部片段交给同一方向的有状态 HPACK 解码器。即使稍后丢弃消息也必须更新表，未解码或解码失败对应连接级 COMPRESSION_ERROR。run 只描述成功前缀，错误由 step 给出。project 在解码后提取对应流的 HEADERS 和 DATA。见 [§4.3](https://www.rfc-editor.org/rfc/rfc9113.html#section-4.3) 和 [§6.10](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.10)。
3. [HFH2Fields](../theories/HFH2Fields.v) 对有序名称和值检查最小字节条件、推荐的完整通用语法、逐跳字段禁令、TE、伪字段位置、唯一性及控制数据。策略的 excuse 仅能用于推荐项，不能豁免最小检查。generic 不含特定字段的专用语义。扩展名须另有协商，不能在尾字段中使用。base 不启用扩展，非 HTTP 方案可通过 other_scheme 提供额外验证。普通 HTTP(S) 路径与 authority 复用 [HFWebTarget](../theories/HFWebTarget.v) 的语法。发送和接收的 authority 比较、Host 重建必须另行套用该模块的条件。对 OPTIONS 缺省路径且含查询，保留 [EID 9175](https://www.rfc-editor.org/errata/eid9175) 的待更新状态，未按已核实勘误处理。见 [§8.2](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.2) 和 [§8.3](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.3)。
4. [HFH2Message](../theories/HFH2Message.v) 的 exchange 要求新流及同流响应。request 和 response 只用于已经正常结束的普通消息，响应还需关联请求方法。临时响应可有任意多个，不得带 END_STREAM，101 不适用。主头之后只能有 DATA 和至多一组终止尾字段。最后一个 DATA 可以为空，见 [EID 7013](https://www.rfc-editor.org/errata/eid7013)。不可把仍待更多输入的前缀、中断的消息或成功 CONNECT 直接交给完整消息的反面谓词判错。
5. [§8.1.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.1.1) 的数字长度核对采用 HFGiven.Announces，按实际内容字节计，不计填充。相同十进制数的列表即使可恢复仍可拒绝。HEAD、304 和 204 的接收判断要求内容为空，长度字段非零本身不能推出内容定界错误。发送约束另见 send_length，按 [RFC 9110 §8.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6) 对 204、1xx 和成功 CONNECT 禁发长度，对 HEAD 和 304 核对假设性表示长度。字段值无法解析、声明冲突、发送时格式化和转发修正仍须结合字段专用规则。
6. 检出畸形消息后，reaction 要求流级 PROTOCOL_ERROR，禁止处理 HTTP 的中间节点继续转发，客户端不能接受该响应。服务器可先回复，再结束该流。违反最小字节检查时，在可发送且无更合适状态码等前提下推荐 400。之前已经发生的前缀处理与转发不受回溯禁令。early 要求最终状态决策独立于未收到的后缀。完成响应后的 NO_ERROR 复位本身不能导致丢弃响应，其他独立原因仍可成立。

## 角色选择和例子

- Cookie 的 cookie_groups 允许保持顺序分组，cookie_rejoin 证明传给非 HTTP/2 上下文时合回同一个以分号和空格分隔的值。Cookie 对的专用语法由外部 Cookie 规范提供。from_h1 还要求删除 Connection 指名的逐跳字段。该判断不替代端到端字段保留及 Via 等代理义务。
- [HFH2Push](../theories/HFH2Push.v) 检查 [§8.4](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.4) 的角色、承诺编号、关联流状态和禁推确认。接收时以客户端已知的安全方法为准。错误区分连接与承诺流。delivery 使用承诺流投影，配置的代理及权威性需由外部请求上下文确认。truthful 在 [§8.7](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.7) 下约束 REFUSED_STREAM 和 GOAWAY，应用已接收的流不能声称未处理。retry_post 展示非幂等请求在有未处理保证时可重试也可放弃。
- [HFH2Tunnel](../theories/HFH2Tunnel.v) 对 [§8.5](https://www.rfc-editor.org/rfc/rfc9113.html#section-8.5) 的经典 CONNECT 分开约束目标、建立、连接后的帧种类、TCP 双向数据和错误传播。完成传输允许重新分段，FIN 和 END_STREAM 都仅出现在相应方向最后部分。prefix 只要求已转发字节有来源。实现还要检查 TCP 建立、双方半关闭的实际事件顺序和超时。
- [HFH2Examples](../theories/HFH2Examples.v) 给出 GET、103 后接 200、两字节内容和尾字段的正例，另证明错误长度、重复伪字段和顺序错误不能满足相应约束。

## 验收边界

上述六个模块共 112 条证明与示例，已使用 Rocq 9.3.0 分模块编译。仍需把二进制帧包络、HPACK 表、连接与流的生命周期、流量窗口、错误优先级和双工时序合成一次可检查的完整运行。缺少的输入假设包括实际协商记录、安全方法与缓存资格、Cookie 语法、权威性、应用在给定前缀后的决策及服务器实际处理记录。当前没有对所有合法行为的完备性证明，也没有 HTTP/2 独立实现验证。

## 连接前言与 SETTINGS

[HFH2Control](../theories/HFH2Control.v) 对照 [RFC 9113 §3](https://www.rfc-editor.org/rfc/rfc9113.html#section-3)。TLS 必须通过 ALPN 协商 h2，客户端不提供 h2c。明文连接的已知支持事实由配置等带外渠道提供。双方都要发送前言。客户端以 magic 的 24 字节开始，随后发送 SETTINGS。服务器首帧就是 SETTINGS。首帧可以没有参数。对方的首批参数要在发出本端前言后确认，不能以 ACK 充当首次通告。

- read_preface_at 接受当前有效的最大帧载荷。read_preface 取默认值 16384。接收时先匹配角色前缀，再读九字节帧头。流号的保留位及无关标志位忽略。无效前言按连接级 PROTOCOL_ERROR 处理，可省略 GOAWAY。帧有专门的长度错误规则时按 FRAME_SIZE_ERROR 处理。尚未结束的短输入等待读取，明确 EOF 时不完整的 SETTINGS 按 PROTOCOL_ERROR 处理。
- [§6.5](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.5) 的每项设置是网络字节序的 16 位编号和 32 位值。长度不是 6 的倍数、非空 ACK 或超过上限均触发连接级 FRAME_SIZE_ERROR。流号非零触发连接级 PROTOCOL_ERROR。多个独立错误同时出现时，函数给出一种检查顺序，未证明这是唯一合法顺序。
- [HFH2ControlSettings](../theories/HFH2ControlSettings.v) 使用 Z 表示线上整数及活动流的有符号发送窗口。编号 1 至 6 对应压缩表容量、允许推送、并发上限、初始流窗口、帧载荷上限、字段列表建议上限。初始值依次为 4096、1、无限、65535、16384、无限。服务器显式通告推送参数只能为零。并发上限零仍采用普通计数判断。字段大小按未压缩的名称和值长度之和再加每行 32 字节。可发送超过建议值的字段块，也可按更低的实际限制处理。
- apply_all 按出现顺序逐项替换，未知或不支持的扩展编号忽略。中间值产生的错误不能由最后一次赋值抵消。初始窗口变化会同时调整所有活动流窗口的差值，不调整连接窗口。任何窗口超过 2147483647 均导致连接级 FLOW_CONTROL_ERROR。负债保留为负数，不得按零截断。无可用窗口时仍保留 [§6.9.1](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9.1) 的零长度终止 DATA 例外。
- [HFH2ControlSync](../theories/HFH2ControlSync.v) 以接收完整帧和应用参数为一个原子步骤。effective 立即改变，若已发送本地前言则同时发出 ACK。尚未发出前言时，确认暂存至首次通告之后。advertised 为本端最近通告，confirmed 是已知对端已应用的快照。确认依先进先出次序移除最老未确认通告，ACK 不再引发 ACK。合理等待时间取决于实际处理延迟，逾期后可以继续等或报 SETTINGS_TIMEOUT。wire_effect 和 disable_from_wire 展示对线上帧的应用。after_shrink 检查压缩层提供的下一块首个表大小更新。
- [HFH2ControlUse](../theories/HFH2ControlUse.v) 按 [§10](https://www.rfc-editor.org/rfc/rfc9113.html#section-10) 记录转发前验证、必须移除或替换字段的来源、租户推送权限、资源限制、超大字段的解码状态、压缩隔离和填充选择。丢弃超大字段块时仍需解码，除非关闭连接。资源预算、内容来源和权限判断由部署环境给出。

以上四个模块共 68 条证明与示例。progress 处理完整事件，调用者须在帧到达后尽快调度，不得以任意延迟满足原子步骤。并发上限、压缩容量、活动流窗口和确认生效时点还需连接到实际流事件与 HPACK 解码过程。这里没有对无对应未确认通告的 ACK 赋予未经标准指定的错误类型。TLS 配置条件由后续第 9 节审查提供。
