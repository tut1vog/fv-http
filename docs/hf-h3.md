# HF 的 HTTP/3 消息层

本阶段覆盖从已解压的有序字段、已识别的帧和 QUIC 流结束事件，到消息分界、处理义务和错误作用域。五个模块给出 97 条定理、引理和例子。它们只依赖 RFC 层，不使用实现模型或安全结论。对应的索引位置见 [HF 来源核对](hf-trace.md)。位置映射仅作审查入口，HF-M1-H3 仍需整合传输、压缩和完整执行。

## 1. 适用输入

| 模块 | 输入 | 可核对的结论 |
| --- | --- | --- |
| [HFH3Fields](../theories/HFH3Fields.v) | QPACK 解压后保持大小写、重数和顺序的字段列表 | 伪字段上下文与次序、字段语法、目标、状态、Cookie 和大小 |
| [HFH3Message](../theories/HFH3Message.v) | 请求方法、响应状态、初始字段、DATA 负载列表、可选尾部 | 长度与发送限制、无内容响应、同值长度列表的接收选择 |
| [HFH3Frames](../theories/HFH3Frames.v) | 一个方向上依次解出的帧事件 | 按帧推进、插入未知帧或承诺帧、结束时的消息分类 |
| [HFH3Lifecycle](../theories/HFH3Lifecycle.v) | 流号、终止事件、应用是否处理、传输层事实 | 双向关联、错误、取消、重试、提前响应和 CONNECT |
| [HFH3Examples](../theories/HFH3Examples.v) | 具体字节和帧序列 | 正常请求响应、推送、错误作用域和长度例外 |

按照 [RFC 9114 §4.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1) 和 [QUIC 流标识符定义](https://www.rfc-editor.org/rfc/rfc9000.html#section-2.1)，普通请求与其响应共用客户端发起的双向流，流号模 4 为 0。推送响应使用服务端发起的单向流，流号模 4 为 3。流号分类不能单独证明某个单向流是推送流。传输及流类型层还须校验取值范围、流类型、推送编号和对应承诺。exchange 把完整请求的实际方法用于响应检查，exchange_method 证明不能替换方法来改变响应的解释。pushed 的方法由相应的推送承诺提供。

## 2. 字段与消息

[§4.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.2)、[§4.3](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.3) 和 [§10.3](https://www.rfc-editor.org/rfc/rfc9114.html#section-10.3) 对生成、接收和转换分别施加约束。

1. 发送前 encode_names 将名字转换成小写。接收时先保留实际名字，layout 要求控制字段构成前缀，普通字段使用 field-name 和 field-value 语法。接收者不能先把大写转成小写再验证。pseudo_before_regular 证明任意已知位置的伪字段都排在普通字段之前。Trailer 上下文排除所有伪字段。unextended 不接受未定义名字，扩展须由协商契约提供额外名字的适用上下文及值约束。
2. 逐跳字段在所有上下文受到限制。固定集合包含 Connection、Proxy-Connection、Keep-Alive、Transfer-Encoding 和 Upgrade，额外集合由字段注册及协议扩展提供。TE 例外只适用于请求头，按列表解析后每个值只能表示 trailers。kept_from_h1 检查从 HTTP/1.x 保留的字段，还要去掉 Connection 指名项。保留项列表必须由转换过程提供完整来源，新生成的字段仍须通过 layout。
3. 普通请求的 :method、:scheme、:path 各有一个值。HTTP(S) 使用 [HFWebTarget](../theories/HFWebTarget.v) 与 [EID 7014](https://www.rfc-editor.org/errata/eid7014) 的路径规则，验证 authority、Host 的存在、非空和同值约束。非 HTTP 方案由 extra 提供路径、方案专属授权信息及缺省规则。经典 CONNECT 单独要求主机和端口，省略方案与路径。响应要求唯一 :status，取值为三位且在 100 至 599 范围内，[§4.5](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.5) 排除 101。HTTP/3 隐含版本为 3.0，没有 HTTP/1.1 的版本字节及原因短语。
4. 按 [§4.2.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.2.1)，cookie_split 的每组含至少一对，保持原序。cookie_export 在传给 HTTP/2 和 HTTP/3 以外的上下文时，要求将多个 Cookie 值以分号和一个空格连接成一个字节串。调用者提供 Cookie 对的合法性，压缩端的再分组由 cookie_split 单独核对。
5. 按 [§4.2.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.2.2)，section_size 将每个解压后字段的名称字节数、值字节数和 32 相加，包括伪字段。可以不设置上限。超出本地处理能力时，服务端可选 431，客户端可丢弃响应。peer_advice 将对端通告的上限处理为建议约束。低于上限不保证消息一定被接受。

[§4.1.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1.2) 与 [RFC 9110 §8.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-8.6) 在定界上有不同角色。普通消息结束时才核对已声明长度与 DATA 总负载。length_exact 将总长度联系到拼接后的字节数，reframe 允许任意保持内容的重新分帧。already_too_long 证明超过声明长度后无法靠后续帧恢复。无 Content-Length 时依靠传输结束。重复但同值的十进制列表可被拒绝或先修复为单值。length_ok 描述允许的成功解释，length_action 和 outgoing_length 则检查具体决定。转发前还须对照实际消息长度，不能仅凭字段本身就发出。

HEAD 与 304 的非零长度可能是表示元数据。等价 GET 或 200 的长度由应用提供，收端不能用它推算当前消息需读的数据。发送端不能给 1xx、204 或成功 CONNECT 添加 Content-Length。205 仍按普通定界核对长度，发送端另受 [RFC 9110 §15.3.6](https://www.rfc-editor.org/rfc/rfc9110.html#section-15.3.6) 的内容限制。成功 CONNECT 的 DATA 是隧道流量。sender_length、generate_response 和 generated_final 是发送侧约束，不能从接收侧 final_message 自动推出。

## 3. 一条流的判定顺序

- 完整帧通过语法、流类型和解压检查后才成为 event。ready 要求消费消息之前已处理它引用的动态表项。blocked 说明有一项尚未处理就不能消费。当前接口接收外部提供的引用集合及处理事实。它尚未实现 [QPACK](https://www.rfc-editor.org/rfc/rfc9204.html) 的指令和阻塞队列。
- 初始 Await 等待 HEADERS。响应方向允许连续临时响应，只有最终消息可以有后续内容及尾部。Content 收集 DATA，下一次 HEADERS 进入 Ended。resume 证明将输入拆成两次推进不改变结果。Unknown 对当前状态没有影响，普通响应允许在任意位置穿插已经通过独立检查的 Promise。推送流出现 Promise 属于连接错误。
- 在第一个消息头前收到 DATA，或在尾部之后再收到 DATA、HEADERS，都会令 scan 返回 None。此时 detected 给出连接级 H3_FRAME_UNEXPECTED。连续两次 HEADERS 仍可能是消息头和尾部。若第二段带有 :method 或 :status，则 second_request 和 second_response 在这条完整轨迹中识别出非法的第二条消息，属于消息错误。
- 在正常 FIN 时使用 accepted 核对完整消息。仅收到临时响应或还没有初始消息头的 Await 无法形成完整消息。未结束、解压阻塞、帧被截断、传输重置须由调用者区分。遇到多个问题时，先前已经检测出的错误不能因继续扫描后续输入而被事后替换。当前 scan 只处理交给它的事件前缀，不负责选择检测时机。
- 完整帧形状合法而消息不合法时，检测后的基础错误是流级 H3_MESSAGE_ERROR。代理不得转发畸形消息，客户端不得接受畸形响应，服务器可在关闭或重置流前发出错误响应。dispatch 同时约束错误报告和使用决定。[§8](https://www.rfc-editor.org/rfc/rfc9114.html#section-8) 允许在适用条件下将流错误升级为连接错误，反向降级不成立。未知或上下文错误的代码按 H3_NO_ERROR 解释，流关闭本身的效果仍保留。

## 4. 生命周期

正常完成时，finished 要求双方关闭发送方向。普通客户端不能将关闭依赖于已收到响应。接收方有条件推进时建议增量处理，若客户端方向终止且请求不足以形成完整响应，则建议服务端以 H3_REQUEST_INCOMPLETE 中止响应。提前完整响应必须只依赖已收到的前缀。服务端不需要剩余请求时可停止读取，通常使用 H3_NO_ERROR。keep_sending 和 discard 分别约束未被要求停止时的客户端发送、请求中断后的完整响应处置。

[§4.1.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.1.1) 的取消决定发生在流已打开之后。发送方向尚开时通常重置，接收方向尚开时通常中止读取。server_code 禁止把已经交给可能采取行动的应用层的数据当作未处理，部分处理后放弃响应通常使用 H3_REQUEST_CANCELLED。未处理时可用 H3_REQUEST_REJECTED。客户端仅在服务端以此代码请求关闭时可回用该代码。完整响应可独立保留，部分响应通常不应使用。automatic_retry 区分方法幂等、具体操作已知幂等和已知原请求未执行这三类依据。

[§4.4](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.4) 的 CONNECT 建立后由 tunnel_data 处理剩余事件。已知类型仅允许 DATA 或明确许可的扩展。independent_segmentation 允许 TCP 分段与 HTTP/3 分帧不同。teardown 核对两向 FIN、TCP 错误、QUIC 错误及取消。单向 FIN 不自动判错。发生 TCP 错误时基础错误为 H3_CONNECT_ERROR，流或连接失败则必须关闭 TCP 连接。restrict_connect 表达限制端口或目标的建议。

## 5. 验收边界

这些定义可以分别用于核对字段、帧前缀、完整消息和传输观察。它们没有证明所有组合都来自同一条真实执行。尤其仍需完成以下工作。

- 将事件接到实际帧长度、变长整数、QUIC 流状态、QPACK 指令和 SETTINGS。还须核对 PUSH_PROMISE 内容、推送编号和请求关联。
- 把增量检测、先行转发、完整消息拒绝、端点取消、终止事件和流复用置于统一执行中。传输、时钟、应用处理、建议偏离理由、是否依赖未来输入等事实必须来自执行或受审查的外部契约，不能用任意取真规避规范义务。
- 连接 CONNECT 的建立、成功状态、切换位置和隧道两向流量，验证建连失败、建立中提前到达的数据及双向中断。
- 补齐其他方案、扩展协商、重复字段的逐字段规则和转换前后语义。自然数表示排除算术溢出，尚未给出具体实现的资源策略。
- 覆核非关键词段落及其余勘误，并执行独立的 HTTP/3 实现实验。现有 [HTTP/1.1 预实验](../experiments/hf-viii/README.md) 不覆盖本层。

## 6. 控制流、连接与推送

以下四个模块补充前述消息层，共 80 条定理和例证。[控制流例证](../theories/HFH3ControlEx.v)覆盖非最短变长整数、截断、分段 SETTINGS、参数重复的三种接收结果、MAX_PUSH_ID 和恢复前后设置变化。审查入口见[按来源定位的索引](../evidence/hf/h3-links.tsv)。

### 流的登记和终止

[HFH3Control](../theories/HFH3Control.v) 依据 [RFC 9114 §6](https://www.rfc-editor.org/rfc/rfc9114.html#section-6) 和 [RFC 9204 §4.2](https://www.rfc-editor.org/rfc/rfc9204.html#section-4.2) 为每个对端分别维护流登记表。QUIC 提供已验证的发起端、方向和流号。未协商相应扩展时，客户端收到服务端发起的双向流触发 H3_STREAM_CREATION_ERROR。单向流按第一个变长整数区分控制流、推送流和 QPACK 的编码、解码流。只有服务端可以发起推送流。

- 收到类型前的结束可被容忍。未知类型只能停止读取或丢弃后续数据，不能据此报连接错误。保留类型无语义。会改变已有组件行为的扩展须先知道对端支持。
- 每一侧启动一条控制流。QPACK 编码和解码流各至多一条，在不用编码流或解码器的动态表最大容量为零等相应条件下可以省略。两端仍须至少允许对方发起三条单向流。控制流和两类 QPACK 流都属于关键流。unique_critical 证明每一类已登记的关键流号唯一。重复建立触发 H3_STREAM_CREATION_ERROR，关闭已识别的关键流触发 H3_CLOSED_CRITICAL_STREAM。
- sender_start、critical_duty 和 timely_settings 核对发送端启动、关闭和时机。session 将控制流号、每步的连接上下文及控制流帧历史关联。上下文固定对端角色、设置注册表和恢复兼容性，允许本端通告的推送上限及已发承诺随运行变化。它们需要从本端实际发送历史取得。

### 从字节到控制状态

[HFH3ControlWire](../theories/HFH3ControlWire.v) 根据 [QUIC §16](https://www.rfc-editor.org/rfc/rfc9000.html#section-16) 的首字节高两位选取 1、2、4、8 字节宽度。envelope_exact 证明帧负载长度和未消费后缀，exact_pairs 证明 SETTINGS 解码恰好消费全部标识符和值。GOAWAY、CANCEL_PUSH 和 MAX_PUSH_ID 都要求负载恰为一个整数。PUSH_PROMISE 的整数之后是待解压字段块。DATA 的全部负载是数据，HEADERS 的全部负载是待解压字段块。不能把任意字节都视作 QPACK 成功。

[§7.1](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.1) 的增量入口 read_one 每步最多交付一帧。ingest 对控制流保留未完成的输入和旧状态，下一次合并新字节。成功读取后在剩余字节上继续并保留结束标志。正常 FIN 截断帧触发 H3_FRAME_ERROR，而重置没有这种帧级含义。关键流本身的关闭仍然出错。wire_progress 证明交付后未消费字节数严格下降。这里使用自然数规约，直接在 Rocq 展开极大的数值会有资源代价。

[§7.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.2) 的控制流从 NeedSettings 开始。首帧若非 SETTINGS，触发 H3_MISSING_SETTINGS。成功安装后进入 Active，后续 SETTINGS 触发 H3_FRAME_UNEXPECTED。exactly_one 证明成功的非空控制历史恰有一帧 SETTINGS 且必为第一帧。未知帧只能在满足首帧约束后忽略。HTTP/2 专属保留帧触发 H3_FRAME_UNEXPECTED。GOAWAY 使用 HFGoaway 的方向和上界检查。MAX_PUSH_ID 只能从客户端发出，且不能降低。存在多个同时可检测错误时，代码按当前解码层先后核对，尚未刻画所有可能的检测次序。

### SETTINGS 与恢复

[HFH3ControlSettings](../theories/HFH3ControlSettings.v) 区分发送方不得重复标识符与接收方可以拒绝重复。[§7.2.4](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.2.4) 未指定接收端继续时应保留哪一个值。interpreted 允许在已出现的值中选择，这是一组可行解释，未证明涵盖全部容错政策。未知设置保留缺省语义。标识符 1 和 7 的默认值为零，6 默认不限。grease_ignored 排除保留试探标识符的协议作用。默认 DefinedInH2 按 [HTTP/2 已定义项](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.5.2)禁用 2 到 5，忽略单独出现的 0。[注册表 3](https://www.rfc-editor.org/rfc/rfc9114.html#section-11.2.2) 另将 0 列为保留值。send_under 和 receive_under 的 RegistryRow 分支保留连 0 也禁用的解释。关于未知和保留标识符的适用顺序及 0 的归类，仍须跟踪 [EID 8999](https://www.rfc-editor.org/errata/eid8999)，本次快照为 Reported，不能视作已生效勘误。

[§7.2.4.2](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.2.4.2) 中 1-RTT 使用默认值。0-RTT 先用已存值，未保存则用默认值，收到新设置后切换。compatible 对所有旧设置允许的动作量化。只检查实际到达的少量早期数据不足以证明兼容。服务端无法确定兼容时不得接受早期数据。接受后违反兼容性或遗漏客户端理解的旧非默认设置触发 H3_SETTINGS_ERROR。调用者要将 resumption_check 绑定到 early_compatible，将实际动作约束绑定到 valid，并以 includes_nondefault 核对服务端当前非默认值。通用关系没有实现具体票据或加密操作。

### 推送

[§4.6](https://www.rfc-editor.org/rfc/rfc9114.html#section-4.6) 与 [§7.2.5](https://www.rfc-editor.org/rfc/rfc9114.html#section-7.2.5) 区分推送流头中的编号和请求流上的承诺。推送流编号须受通告上限约束且不得重复。多个承诺可重复同一编号，但解压后字段、次序、重数及字节必须相同，发现不同触发 H3_GENERAL_PROTOCOL_ERROR。服务端收到针对从未承诺编号的 CANCEL_PUSH 与客户端因乱序提前收到取消的结果不同。未见承诺的推送流可以缓冲，超出合理等待时间后通常中止并丢弃。

pushable、verify_origin 和 reject_promise 核对请求可缓存性、安全方法、请求内容、尾部及来源授权。cache_push 独立核对实际响应是否可存储。当前推送编号集合、先前承诺列表、身份验证及超时仍为显式输入。还须把这些输入与双端历史、实际缓存和请求关联做逐步一致性证明。

## 传输层编号

[HFH3Transport](../theories/HFH3Transport.v) 将外部依赖 [QUIC §2.1](https://www.rfc-editor.org/rfc/rfc9000.html#section-2.1) 的 62 位流号分解为发起端、方向和同类序号。classified 与 recover 给出正反计算。opens_lower 和 not_reused 使用同类流的已分配数量，包含隐式打开的流。first_uni、recorded 和 request_pair 将编号约束接到 H3 入口。握手、流量控制和真实流分配仍由 QUIC 提供。

[HFH3Resumption](../theories/HFH3Resumption.v) 适用于服务端已接受早期数据并成功解析设置的情况。把同一份设置列表、安装结果和记忆参数交给 compliant。已记住非零 QPACK 最大容量时须显式发送相同值。省略该项时，both_codes 同时导出 HTTP/3 的 265 和 QPACK 的 514。shutdown 选择其中一项关闭连接，stop 保证不留下活动流。这里没有推导出两条规则间的规范优先级。
