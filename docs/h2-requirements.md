# HTTP/2 条款基线（H2-S0）

本表逐条列出 RFC 9113 与 RFC 7541 中带 BCP 14 关键词的句子，并标注当前状态。「100%」的分母是除「范围外」与「实现上限」之外的全部条目，与 `docs/rfc-requirements.md` 对 HTTP/1.1 的算法一致。

条目由 `scripts/rfc-reqs/extract3.py` 从 httpwg/http2-spec 仓库的 XML 源文件抽取（`draft-ietf-httpbis-http2bis.xml` 即 RFC 9113，`draft-ietf-httpbis-header-compression.xml` 即 RFC 7541；2026-12-13 读取），状态由 `scripts/rfc-reqs/classify-h2.py` 给出。

两条约定决定了分母：

- **同时约束接收方与发送方的句子，要两边都形式化才算完成。** RFC 9113 里这类句子很多（「接收时 MUST 忽略，发送时 MUST 置零」），当前开发只建了接收方模型，所以即使接收那一半已经证明，这类条目仍记在发送方阶段 H2-S7。

- **「有意近似（永久）」是这个模型陈述不了的条款**：它说的是 QUIC 的动作、部署事实、RFC 没有给出的时间窗口或信号，任何关于模型的定理都表达不了。它们留在分母里，所以百分比到不了 100%，理由逐条写在状态列。

- **「范围外」只给那些既不能移动报文边界、也不改变接收方接受集的条款**：TLS 配置、连接复用策略、调度、日志、多租户。它们不进分母，与 HTTP/1.1 表同一处理。

- **单独读会互相冲突、要借第三条才能对上的条款，按合读后的意思形式化，并计为已形式化。** 合读的依据与冲突本身的定理写在对应的理论文件里，下面「需要合读的条款」一节逐条列出。

## 汇总

| RFC | 已形式化 | 有意近似 | 待做 | 实现上限 | 范围外 | 合计 |
| --- | --- | --- | --- | --- | --- | --- |
| RFC 9113 | 205 | 0 | 0 | 3 | 71 | 279 |
| RFC 7541 | 20 | 0 | 0 | 0 | 1 | 21 |
| 合计 | 225 | 0 | 0 | 3 | 72 | 300 |

范围内（不含范围外与实现上限）共 225 条，已形式化 225 条，约 100%。

## 按阶段的待做条目

| 阶段 | 内容 | 条目数 |
| --- | --- | --- |
| H2-S1 | 帧层全集：连接前导、全部帧类型的布局与长度校验、错误码（已完成） | 0 |
| H2-S2 | 流状态机、RST_STREAM、GOAWAY 与错误处理（已完成） | 0 |
| H2-S3 | 流控：窗口、WINDOW_UPDATE、初始窗口变更（已完成） | 0 |
| H2-S4 | SETTINGS 与 PING：取值校验、确认、生效顺序（已完成） | 0 |
| H2-S5 | 报文语义补全：响应方向、中间响应、CONNECT、cookie 拼接（已完成） | 0 |
| H2-S6 | 服务器推送：PUSH_PROMISE 与 §8.4（已完成） | 0 |
| H2-S7 | 发送方模型与 HPACK 编码器（已完成） | 0 |

## 需要合读的条款

单独读时互相冲突、没有任何实现能同时满足，要借另一条才能对上的条款。表中按合读后的意思计入已形式化；冲突与合读后的唯一答案都有定理证明（不是模型的取舍）。

| RFC | 条目 | 节 | 合读 |
| --- | --- | --- | --- |
| RFC 9113 | 71 | 6.1 | §6.1 单独读与 §5.1 在 idle 与两个 reserved 状态上冲突；按 §5.4（流错误可升级为连接错误、可用通用错误码代替具体错误码）合读，唯一答案是连接错误 PROTOCOL_ERROR，即 §5.1 的答案。RFC 7540 的 §5.4 没有通用错误码一句，冲突在那里成立。见 theories/H2Errata.v |

## 阶段计划

顺序由依赖决定，不由条目数决定：帧层是其余一切的输入，流状态机要用到帧层的
分类，流控要用到流状态，SETTINGS 要同时改帧层上限和流控窗口。

- **H2-S1 帧层全集。已完成**，见 `theories/H2Frame.v`。现有
  `theories/H2Wire.v` 只认 DATA、HEADERS、CONTINUATION 三种帧，且不区分
  错误类型。S1 保留它的帧解码（边界由长度前缀定下，这一点不变），补上
  §7 的错误码、十种帧各自的流号与长度校验、§4.2 的错误分级（携带字段块的
  帧、SETTINGS、流号为 0 的帧判连接错误，其余判流错误）、§4.3 的字段块
  连续性（对扩展帧同样适用，§5.5）、§3.4 的连接前导。核心命题
  `accepted_known` 与 `scan_mono`：上层只会见到本文档定义的帧类型，且帧长
  上限只能让接收方失败，不能让两个合规接收方对帧序列有分歧。
  `ex_noise_is_transparent` 把它算在一条夹着 SETTINGS、PING、PRIORITY、
  WINDOW_UPDATE 和一个未注册类型帧的连接上。
- **H2-S2 流状态机。已完成**，见 `theories/H2State.v`。§5.1 的七个状态、
  收与发两个方向的转移（§5.1 的 MUST NOT 都是对发送方说的）、§5.1.1 的流号
  奇偶与单调、§5.1.2 的并发上限、§6.4 的 RST_STREAM、§6.8 的 GOAWAY。
  §5.1 「closed」的 MAY 和 §5.4.1「把流错误当连接错误」的 MAY 都写成 profile
  字段，并证明它们只能拒绝（`closed_strict_only_rejects`）。
  这一阶段还撞到一处 **单独读会冲突的条款**：idle 既不是 open 也不是
  half-closed (local)，所以 idle 状态收到 DATA 同时落在 §5.1（判连接错误
  PROTOCOL_ERROR）和 §6.1（判流错误 STREAM_CLOSED）两条 MUST 下（两个
  reserved 状态同理）。两句单独读不可兼得；RFC 9113 §5.4 允许把流错误升级为
  连接错误、并用通用错误码代替具体错误码，合读后唯一答案是 §5.1 的连接错误
  PROTOCOL_ERROR。RFC 7540 的 §5.4 没有通用错误码一句，冲突在那里成立。
  见 `theories/H2Errata.v` 与下面「需要合读的条款」一节。
  最后两条是「拒收之后还欠连接什么」：§8.1.1 的畸形报文判流错误
  PROTOCOL_ERROR（`malformed_is_stream_error`，并证明畸形报文自身永远不会
  判连接错误），§10.5.1 的字段块即便因尺寸被拒也必须先解码
  （`size_limit_keeps_state`：尺寸上限只改判决，不改 HPACK 动态表与已用
  尺寸；`size_limit_only_rejects`：上限放宽只能让判决从拒绝变成接受）。
- **H2-S3 流控。已完成**，见 `theories/H2Flow.v`。窗口用 Z 而不是 nat：
  §6.9.2 要求「MUST track the negative flow-control window」、§6.9.3 要求
  接收方「MUST be prepared to receive data that exceeds this window
  size」，nat 窗口只能在零处截断，恰好丢掉 RFC 花两节讲的那个情形；顺带
  2^31-1 也成了 vm_compute 算得动的字面量（一元 nat 下算不动）。
  §5.2.1 的初始窗口、§6.9 的「无法接受时可判 FLOW_CONTROL_ERROR」、
  §6.9.3 的「继续处理」与「发 RST_STREAM」都写成 profile 字段。
  核心命题 `flow_delivers_everything` 与 `flow_profile_free`：流控只能
  拒绝，交给上层的帧序列与任何窗口状态无关，所以它不能移动报文边界——
  这正是设计稿 §13 那些走私结论在语义补全过程中继续成立的理由。
  另外 §6.9 的「WINDOW_UPDATE 落在 half-closed (remote) 或 closed 上
  MUST NOT 判错」给 S2 里 §5.1 closed 的那个 MAY 划了界，见
  `window_update_after_close_ok`。
  独立用例对照之后的修订（X3、X4）：接收和发送两个方向各有一组窗口
  （`fl_recv`、`fl_send`），DATA 只扣接收方向，WINDOW_UPDATE 与对端的
  SETTINGS_INITIAL_WINDOW_SIZE 只动发送方向；每组记着当前初始窗口，新流
  从它开始（`set_initial_moves_every_stream`、
  `data_moves_only_receive`、`window_update_moves_only_send`）。
- **H2-S4 SETTINGS 与 PING。已完成**，见 `theories/H2Settings.v`。§6.5 的
  取值校验（ENABLE_PUSH 只能是 0 或 1、MAX_FRAME_SIZE 必须落在 16384 与
  2^24-1 之间、INITIAL_WINDOW_SIZE 不得超过 2^31-1）、§6.5.3 的按序生效与
  ACK、§6.7 的 PING 应答（`ping_does_not_loop`：应答本身永不被应答）、
  §4.3.1 的「缩表确认后首个字段块必须以 Dynamic Table Size Update 开头」，
  以及 §5.1 closed 与 §6.8 GOAWAY 之后的「最小处理后丢弃」——后者到这一阶段
  才说得出来，因为它要同时动 HPACK 动态表（S0 已有）和连接流控窗口（S3）。
  取值用 Z，理由同 S3：一元 nat 下 16,777,215 不是算得动的字面量。
  `settings_never_stream_error` 是不依赖读法的那一条：SETTINGS 无论怎么失败
  都是连接错误。这里顺带记一处 RFC 内部重叠：payload 长度不是 6 的倍数时，
  §6.5 的帧布局规则说判 FRAME_SIZE_ERROR，同节的通则说「badly formed or
  incomplete」判 PROTOCOL_ERROR，两条都是 MUST 且错误码不同。模型取专门规则，
  并证明两种读法的接受集相同、只差错误码——这与 S2 撞到的 §5.1/§6.1 冲突不同，
  后者会改变死的是一条流还是整个连接。
- **H2-S5 报文语义补全。已完成**，见 `theories/H2Resp.v`
  （`theories/H2Msg.v` 未改动：它是请求方向，翻译层依赖它，所以新材料叠在
  它上面而不是改它）。§8.3.2 的响应方向（`:status` 是唯一的响应伪头，三位
  数字，缺失或重复即畸形）、§8.3 的「请求伪头不得出现在响应里」、§8.1 的
  中间响应（`interim_responses_unbounded`：阶段不计数，所以 1xx 没有上限；
  带 END_STREAM 的 1xx 畸形，`interim_end_stream_is_malformed`；§8.6 不支持
  101，`switching_protocols_rejected`）
  与「终响应之后不带 END_STREAM 的 HEADERS 即畸形」、§8.1.1 的
  「无内容的响应可以带非零 content-length」（RFC 9110 §6.4.1 的集合：1xx、
  204、304、HEAD 的响应、CONNECT 的 2xx；`accept_resp` 因此带请求方法参数，
  `head_response_cl_exempt`、`method_matters_for_content_length`）、§8.5 的
  CONNECT（必须省略 `:scheme` 与 `:path`，连接流上只许 DATA 与三种流管理帧）、
  §8.3.1 的 OPTIONS `*` 例外、§8.2.3 的 cookie 拼接
  （`join_delim_app`：分隔符只出现在字段之间，顺序就是字段顺序）。
  §8.1 的「客户端不得因为 RST_STREAM 丢弃已收到的响应」要求模型记住已交付
  的内容，所以这一层带一个小的事件折叠，`rst_no_error_keeps_response` 与
  `rst_keeps_complete` 是那条 MUST NOT（只保护以 END_STREAM 结束的完整响应），
  `rst_before_response_loses_it`、`rst_before_end_stream_loses_it` 是它的边界：
  终响应之前、以及终响应头已到但流未结束时的复位都丢消息（2026-12 按外部评审
  F04 修订：此前把「收到终响应头」当成「收到完整响应」）。
- **H2-S6 服务器推送。已完成**，见 `theories/H2Push.v`。§6.6 的 PUSH_PROMISE
  接收规则、§6.5.2 与之配套的 SETTINGS_ENABLE_PUSH（`enable_push_verdict`
  依赖角色，所以放在这里而不是 S4：S4 是 §6.5 与角色无关的内核，这是客户端
  额外的限制）、§8.4 与 §8.4.1 对被承诺请求的要求。
  这一阶段结清了 §6.6 两处看起来像矛盾、实际上不是的读法：
  （一）发送方一侧写 half-closed (remote)、接收方一侧写 half-closed
  (local)，这是同一条流的两端，模型只留接收方那一个条件；
  （二）「关联流既不是 open 也不是 half-closed (local) 就判连接错误」与
  「已发出 RST_STREAM 的一方 MUST 处理此前就已生成的 PUSH_PROMISE」并存，
  §5.1 把后者写得更具体（「即便 PUSH_PROMISE 收在一条 closed 流上，被承诺
  的流也要进入 reserved (remote)」），所以专门规则优先，closed 是那一对状态
  之外唯一不判错的状态——与 S3 里 §6.9 WINDOW_UPDATE 对 §5.1 closed 的 MAY
  划界是同一个形状。
  错误分级也有一条结论：帧的位置是连接层面的事（`push_verdict` 全是连接
  错误），被承诺请求的内容是流层面的事
  （`promised_request_never_connection_error`），所以一个被推送的 POST 只
  花掉一条流，不会掀掉连接。
- **H2-S7 发送方模型与 HPACK 编码器。已完成**，分两个文件，与 HTTP/1.1 的
  `theories/H1Ser.v`、`theories/SenderRules.v` 对应。
  前半 `theories/H2Send.v` 是帧层：§4.1 的未用标志位与长度上限、
  §6.1/§6.2/§6.6 的填充必须为零、§5.2.1 与 §6.9.1 的流控（含空 DATA 的
  例外）、§5.1.2 的并发上限、§6.4 与 §5.4.2 的 RST_STREAM 规则、§6.6 与
  §8.4.1 的推送发送条件、§6.5.2 的「服务器不得把 ENABLE_PUSH 设成 1」、
  §6.8 的「GOAWAY 里的最后流号不得增大」、§3.2/§3.3/§3.4 的连接前导。
  核心命题 `send_check_accepted` 与 `send_check_run_clean`：允许发出的帧，
  接收方一定接受；允许发出的帧序列，接收方整串接受。
  后半 `theories/H2Enc.v` 是报文层与 HPACK 编码器：§8.2 的字段名小写
  （`name_ok_is_lower`：接收方接受的名字本来就等于它自己的小写，所以两边
  在同一点相遇）、§8.2.2 的连接专用字段、§8.3 的伪头生成、§8.3.1 的
  `:authority` 与 Host、§8.4.1 的被承诺请求、§8.7 的 REFUSED_STREAM
  前提，核心命题 `emitted_request_accepted`：合规发送方的请求被本开发
  建模的**最严** profile 接受，因此被所有 profile 接受，两个选择不同的
  接收方不可能把它读成两样。
  HPACK 编码器用最简单的合规写法（§6.2.2 的「不索引、新名字」，带标记的
  字段用 §6.2.3 的「永不索引」），`hencode_roundtrip` 证明
  `hdecode p_std (hencode nev fs) = Some fs`——这正是 §2.1 的顺序要求；
  `never_indexed_not_observable` 说明永不索引这一位解码方看不见，所以
  §7.1.3 的转发义务只能由中间方自己的记账承担。§4.2 的动态表尺寸更新由
  `emit_block` 给出，`emit_block_update_first` 接上 S4 的 `dts_first`：
  编码器发在块首的那一字节，正是 §4.3.1 的接收方要找的那一字节。



## RFC 9113

| # | § | 关键词 | 状态 | 原文 |
| --- | --- | --- | --- | --- |
| 0 | 2.2 | MUST | 范围外：注册表与编辑性条款 | The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 when, and only when, they appear in all capitals, as shown here. |
| 1 | 3.2 | MUST NOT | 范围外：ALPN 与 TLS 协商 | The "h2c" protocol identifier MUST NOT be sent by a client or selected by a server; the "h2c" protocol identifier describes a protocol that does not use TLS. |
| 2 | 3.2 | MUST | 已形式化 | Once TLS negotiation is complete, both the client and the server MUST send a connection preface. |
| 3 | 3.3 | MUST | 范围外：ALPN 与 TLS 协商 | HTTP/2 connections over TLS MUST use protocol negotiation in TLS. |
| 4 | 3.3 | MUST | 已形式化 | Likewise, the server MUST send a connection preface. |
| 5 | 3.4 | MUST | 已形式化 | This sequence MUST be followed by a SETTINGS frame (), which MAY be empty. |
| 6 | 3.4 | MUST | 已形式化 | The server connection preface consists of a potentially empty SETTINGS frame () that MUST be the first frame the server sends in the HTTP/2 connection. |
| 7 | 3.4 | MUST | 已形式化 | The SETTINGS frames received from a peer as part of the connection preface MUST be acknowledged (see ) after sending the connection preface. |
| 8 | 3.4 | MUST | 已形式化 | Clients and servers MUST treat an invalid connection preface as a connection error of type PROTOCOL_ERROR. |
| 9 | 3.4 | MAY | 范围外：连接关闭与错误上报策略 | A GOAWAY frame () MAY be omitted in this case, since an invalid preface indicates that the peer is not using HTTP/2. |
| 10 | 4.1 | MUST NOT | 已形式化 | Values greater than 214 (16,384) MUST NOT be sent unless the receiver has set a larger value for SETTINGS_MAX_FRAME_SIZE. |
| 11 | 4.1 | MUST | 已形式化 | Implementations MUST ignore and discard frames of unknown types. |
| 12 | 4.1 | MUST | 已形式化 | Unused flags MUST be ignored on receipt and MUST be left unset (0x00) when sending. |
| 13 | 4.1 | MUST | 已形式化 | The semantics of this bit are undefined, and the bit MUST remain unset (0x00) when sending and MUST be ignored when receiving. |
| 14 | 4.2 | MUST | 实现上限（profile 上限字段） | All implementations MUST be capable of receiving and minimally processing frames up to 214 octets in length, plus the 9-octet frame header. |
| 15 | 4.2 | MUST | 已形式化 | An endpoint MUST send an error code of FRAME_SIZE_ERROR if a frame exceeds the size defined in SETTINGS_MAX_FRAME_SIZE, exceeds any limit defined for the frame type, or is too small to contain mandatory frame data. |
| 16 | 4.2 | MUST | 已形式化 | A frame size error in a frame that could alter the state of the entire connection MUST be treated as a connection error; this includes any frame carrying a field block (that is, HEADERS, PUSH_PROMISE, and CONTINUATION), a SETTINGS frame, and any frame with a stream identifier of 0. |
| 17 | 4.3 | MUST | 已形式化 | Field blocks MUST be transmitted as a contiguous sequence of frames, with no interleaved frames of any other type or from any other stream. |
| 18 | 4.3 | MUST | 已形式化 | A receiver MUST terminate the connection with a connection error of type COMPRESSION_ERROR if it does not decompress a field block. |
| 19 | 4.3 | MUST | 已形式化 | A decoding error in a field block MUST be treated as a connection error of type COMPRESSION_ERROR. |
| 20 | 4.3.1 | MUST | 已形式化 | Once an endpoint acknowledges a change to SETTINGS_HEADER_TABLE_SIZE that reduces the maximum below the current size of the dynamic table, its HPACK encoder MUST start the next field block with a Dynamic Table Size Update instruction that sets the dynamic table to a size that is less than or equal to the reduced maximum; see . |
| 21 | 4.3.1 | MUST | 已形式化 | An endpoint MUST treat a field block that follows an acknowledgment of the reduction to the maximum dynamic table size as a connection error of type COMPRESSION_ERROR if it does not start with a conformant Dynamic Table Size Update instruction. |
| 22 | 5.1 | MUST | 已形式化 | Receiving any frame other than HEADERS or PRIORITY on a stream in this state MUST be treated as a connection error of type PROTOCOL_ERROR. |
| 23 | 5.1 | MUST | 已形式化 | If this stream is initiated by the server, as described in , then receiving a HEADERS frame MUST also be treated as a connection error of type PROTOCOL_ERROR. |
| 24 | 5.1 | MUST NOT | 已形式化 | An endpoint MUST NOT send any type of frame other than HEADERS, RST_STREAM, or PRIORITY in this state. |
| 25 | 5.1 | MAY | 已形式化 | A PRIORITY or WINDOW_UPDATE frame MAY be received in this state. |
| 26 | 5.1 | MUST | 已形式化 | Receiving any type of frame other than RST_STREAM, PRIORITY, or WINDOW_UPDATE on a stream in this state MUST be treated as a connection error of type PROTOCOL_ERROR. |
| 27 | 5.1 | MUST NOT | 已形式化 | An endpoint MUST NOT send any type of frame other than RST_STREAM, WINDOW_UPDATE, or PRIORITY in this state. |
| 28 | 5.1 | MUST | 已形式化 | Receiving any type of frame other than HEADERS, RST_STREAM, or PRIORITY on a stream in this state MUST be treated as a connection error of type PROTOCOL_ERROR. |
| 29 | 5.1 | MUST | 已形式化 | If an endpoint receives additional frames, other than WINDOW_UPDATE, PRIORITY, or RST_STREAM, for a stream that is in this state, it MUST respond with a stream error of type STREAM_CLOSED. |
| 30 | 5.1 | MUST NOT | 已形式化 | An endpoint MUST NOT send frames other than PRIORITY on a closed stream. |
| 31 | 5.1 | MAY | 已形式化 | An endpoint MAY treat receipt of any other type of frame on a closed stream as a connection error of type STREAM_CLOSED, except as noted below. |
| 32 | 5.1 | MUST | 已形式化 | An endpoint MUST minimally process and then discard any frames it receives in this state. |
| 33 | 5.1 | MAY | 已形式化 | Endpoints MAY use other signals to detect that a peer has received the frames that caused the stream to enter the "closed" state and treat receipt of any frame other than PRIORITY as a connection error of type PROTOCOL_ERROR. |
| 34 | 5.1 | SHOULD NOT | 范围外：实现机制建议：不以定时器判断对端已收到关闭信号 | Endpoints SHOULD NOT use timers for this purpose. |
| 35 | 5.1 | SHOULD | 已形式化 | In the absence of more specific rules, implementations SHOULD treat the receipt of a frame that is not expressly permitted in the description of a state as a connection error of type PROTOCOL_ERROR. |
| 36 | 5.1.1 | MUST | 已形式化 | Streams initiated by a client MUST use odd-numbered stream identifiers; those initiated by the server MUST use even-numbered stream identifiers. |
| 37 | 5.1.1 | MUST | 已形式化 | The identifier of a newly established stream MUST be numerically greater than all streams that the initiating endpoint has opened or reserved. |
| 38 | 5.1.1 | MUST | 已形式化 | An endpoint that receives an unexpected stream identifier MUST respond with a connection error of type PROTOCOL_ERROR. |
| 39 | 5.1.2 | MUST NOT | 已形式化 | Endpoints MUST NOT exceed the limit set by their peer. |
| 40 | 5.1.2 | MUST | 已形式化 | An endpoint that receives a HEADERS frame that causes its advertised concurrent stream limit to be exceeded MUST treat this as a stream error of type PROTOCOL_ERROR or REFUSED_STREAM. |
| 41 | 5.2.1 | MAY | 已形式化 | A receiver MAY choose to set any window size that it desires for each stream and for the entire connection. |
| 42 | 5.2.1 | MUST | 已形式化 | A sender MUST respect flow-control limits imposed by a receiver. |
| 43 | 5.2.2 | MUST | 范围外：连接管理策略（读取时机），不改变报文边界 | Endpoints MUST read and process HTTP/2 frames from the TCP receive buffer as soon as data is available. |
| 44 | 5.3.2 | SHOULD | 范围外：优先级调度不改变报文边界 | Servers SHOULD use other contextual information in determining priority of requests in the absence of any priority signals. |
| 45 | 5.3.2 | MAY | 范围外：优先级调度不改变报文边界 | Servers MAY interpret the complete absence of signals as an indication that the client has not implemented the feature. |
| 46 | 5.4 | MAY | 已形式化 | Implementations MAY discover multiple errors during processing, but they SHOULD report at most one stream and one connection error as a result. |
| 47 | 5.4 | SHOULD | 范围外：连接关闭与错误上报策略 | In comparison, the protocol permits multiple GOAWAY frames, though an endpoint SHOULD report just one type of connection error unless an error is encountered during graceful shutdown. |
| 48 | 5.4 | MAY | 范围外：连接关闭与错误上报策略 | If this occurs, an endpoint MAY send an additional GOAWAY frame with the new error code, in addition to any prior GOAWAY that contained NO_ERROR. |
| 49 | 5.4 | MAY | 范围外：同时出现多个错误时报哪一个，不改变接受集与报文边界 | If an endpoint detects multiple different errors, it MAY choose to report any one of those errors. |
| 50 | 5.4 | MUST | 已形式化 | If a frame causes a connection error, that error MUST be reported. |
| 51 | 5.4 | MAY | 范围外：错误码的泛化选择不改变接受集与报文边界 | Additionally, an endpoint MAY use any applicable error code when it detects an error condition; a generic error code (such as PROTOCOL_ERROR or INTERNAL_ERROR) can always be used in place of more specific error codes. |
| 52 | 5.4.1 | SHOULD | 范围外：连接关闭与错误上报策略 | An endpoint that encounters a connection error SHOULD first send a GOAWAY frame () with the stream identifier of the last stream that it successfully received from its peer. |
| 53 | 5.4.1 | MUST | 范围外：连接关闭与错误上报策略 | After sending the GOAWAY frame for an error condition, the endpoint MUST close the TCP connection. |
| 54 | 5.4.1 | MAY | 已形式化 | In particular, an endpoint MAY choose to treat a stream error as a connection error. |
| 55 | 5.4.1 | SHOULD | 范围外：连接关闭与错误上报策略 | Endpoints SHOULD send a GOAWAY frame when ending a connection, providing that circumstances permit it. |
| 56 | 5.4.2 | MUST | 已形式化 | The peer that sends the RST_STREAM frame MUST be prepared to receive any frames that were sent or enqueued for sending by the remote peer. |
| 57 | 5.4.2 | SHOULD NOT | 范围外：连接关闭与错误上报策略 | Normally, an endpoint SHOULD NOT send more than one RST_STREAM frame for any stream. |
| 58 | 5.4.2 | MAY | 范围外：连接关闭与错误上报策略 | However, an endpoint MAY send additional RST_STREAM frames if it receives frames on a closed stream after more than a round-trip time. |
| 59 | 5.4.2 | MUST NOT | 已形式化 | To avoid looping, an endpoint MUST NOT send a RST_STREAM in response to a RST_STREAM frame. |
| 60 | 5.5 | MUST | 已形式化 | Implementations MUST ignore unknown or unsupported values in all extensible protocol elements. |
| 61 | 5.5 | MUST | 已形式化 | Implementations MUST discard frames that have unknown or unsupported types. |
| 62 | 5.5 | MUST | 已形式化 | However, extension frames that appear in the middle of a field block are not permitted; these MUST be treated as a connection error of type PROTOCOL_ERROR. |
| 63 | 5.5 | SHOULD | 范围外：扩展协商属于部署与扩展文档 | Extensions SHOULD avoid changing protocol elements defined in this document or elements for which no extension mechanism is defined. |
| 64 | 5.5 | MUST | 范围外：扩展协商属于部署与扩展文档 | An extension that changes existing protocol elements or state MUST be negotiated before being used. |
| 65 | 5.5 | MUST | 范围外：扩展协商属于部署与扩展文档 | If a setting is used for extension negotiation, the initial value MUST be defined in such a fashion that the extension is initially disabled. |
| 66 | 6.1 | MAY | 已形式化 | DATA frames MAY also contain padding. |
| 67 | 6.1 | MUST | 已形式化 | Padding octets MUST be set to zero when sending. |
| 68 | 6.1 | MAY | 已形式化 | A receiver is not obligated to verify padding but MAY treat non-zero padding as a connection error of type PROTOCOL_ERROR. |
| 69 | 6.1 | MUST | 已形式化 | DATA frames MUST be associated with a stream. |
| 70 | 6.1 | MUST | 已形式化 | If a DATA frame is received whose Stream Identifier field is 0x00, the recipient MUST respond with a connection error of type PROTOCOL_ERROR. |
| 71 | 6.1 | MUST | 已形式化（条款合读：§6.1 单独读与 §5.1 在 idle 与两个 reserved 状态上冲突；按 §5.4（流错误可升级为连接错误、可用通用错误码代替具体错误码）合读，唯一答案是连接错误 PROTOCOL_ERROR，即 §5.1 的答案。RFC 7540 的 §5.4 没有通用错误码一句，冲突在那里成立。见 theories/H2Errata.v） | If a DATA frame is received whose stream is not in the "open" or "half-closed (local)" state, the recipient MUST respond with a stream error of type STREAM_CLOSED. |
| 72 | 6.1 | MUST | 已形式化 | If the length of the padding is the length of the frame payload or greater, the recipient MUST treat this as a connection error of type PROTOCOL_ERROR. |
| 73 | 6.2 | MUST | 已形式化 | Padding octets MUST be set to zero when sending. |
| 74 | 6.2 | MAY | 已形式化 | A receiver is not obligated to verify padding but MAY treat non-zero padding as a connection error of type PROTOCOL_ERROR. |
| 75 | 6.2 | MUST | 已形式化 | A HEADERS frame without the END_HEADERS flag set MUST be followed by a CONTINUATION frame for the same stream. |
| 76 | 6.2 | MUST | 已形式化 | A receiver MUST treat the receipt of any other type of frame or a frame on a different stream as a connection error of type PROTOCOL_ERROR. |
| 77 | 6.2 | MUST | 已形式化 | HEADERS frames MUST be associated with a stream. |
| 78 | 6.2 | MUST | 已形式化 | If a HEADERS frame is received whose Stream Identifier field is 0x00, the recipient MUST respond with a connection error of type PROTOCOL_ERROR. |
| 79 | 6.2 | MUST | 已形式化 | If the length of the padding is the length of the frame payload or greater, the recipient MUST treat this as a connection error of type PROTOCOL_ERROR. |
| 80 | 6.3 | MUST | 已形式化 | If a PRIORITY frame is received with a stream identifier of 0x00, the recipient MUST respond with a connection error of type PROTOCOL_ERROR. |
| 81 | 6.3 | MUST | 已形式化 | A PRIORITY frame with a length other than 5 octets MUST be treated as a stream error of type FRAME_SIZE_ERROR. |
| 82 | 6.4 | MUST NOT | 已形式化 | After receiving a RST_STREAM on a stream, the receiver MUST NOT send additional frames for that stream, except for PRIORITY. |
| 83 | 6.4 | MUST | 已形式化 | However, after sending the RST_STREAM, the sending endpoint MUST be prepared to receive and process additional frames sent on the stream that might have been sent by the peer prior to the arrival of the RST_STREAM. |
| 84 | 6.4 | MUST | 已形式化 | RST_STREAM frames MUST be associated with a stream. |
| 85 | 6.4 | MUST | 已形式化 | If a RST_STREAM frame is received with a stream identifier of 0x00, the recipient MUST treat this as a connection error of type PROTOCOL_ERROR. |
| 86 | 6.4 | MUST NOT | 已形式化 | RST_STREAM frames MUST NOT be sent for a stream in the "idle" state. |
| 87 | 6.4 | MUST | 已形式化 | If a RST_STREAM frame identifying an idle stream is received, the recipient MUST treat this as a connection error of type PROTOCOL_ERROR. |
| 88 | 6.4 | MUST | 已形式化 | A RST_STREAM frame with a length other than 4 octets MUST be treated as a connection error of type FRAME_SIZE_ERROR. |
| 89 | 6.5 | MUST | 已形式化 | A SETTINGS frame MUST be sent by both endpoints at the start of a connection and MAY be sent at any other time by either endpoint over the lifetime of the connection. |
| 90 | 6.5 | MUST | 已形式化 | Implementations MUST support all of the settings defined by this specification. |
| 91 | 6.5 | MUST | 已形式化 | When this bit is set, the frame payload of the SETTINGS frame MUST be empty. |
| 92 | 6.5 | MUST | 已形式化 | Receipt of a SETTINGS frame with the ACK flag set and a length field value other than 0 MUST be treated as a connection error of type FRAME_SIZE_ERROR. |
| 93 | 6.5 | MUST | 已形式化 | The stream identifier for a SETTINGS frame MUST be zero (0x00). |
| 94 | 6.5 | MUST | 已形式化 | If an endpoint receives a SETTINGS frame whose Stream Identifier field is anything other than 0x00, the endpoint MUST respond with a connection error of type PROTOCOL_ERROR. |
| 95 | 6.5 | MUST | 已形式化 | A badly formed or incomplete SETTINGS frame MUST be treated as a connection error of type PROTOCOL_ERROR. |
| 96 | 6.5 | MUST | 已形式化 | A SETTINGS frame with a length other than a multiple of 6 octets MUST be treated as a connection error of type FRAME_SIZE_ERROR. |
| 97 | 6.5.2 | MUST NOT | 已形式化 | A server MUST NOT send a PUSH_PROMISE frame if it receives this parameter set to a value of 0; see . |
| 98 | 6.5.2 | MUST | 已形式化 | A client that has both set this parameter to 0 and had it acknowledged MUST treat the receipt of a PUSH_PROMISE frame as a connection error of type PROTOCOL_ERROR. |
| 99 | 6.5.2 | MUST | 已形式化 | Any value other than 0 or 1 MUST be treated as a connection error of type PROTOCOL_ERROR. |
| 100 | 6.5.2 | MUST NOT | 已形式化 | A server MUST NOT explicitly set this value to 1. |
| 101 | 6.5.2 | MAY | 已形式化 | A server MAY choose to omit this setting when it sends a SETTINGS frame, but if a server does include a value, it MUST be 0. |
| 102 | 6.5.2 | MUST | 已形式化 | A client MUST treat receipt of a SETTINGS frame with SETTINGS_ENABLE_PUSH set to 1 as a connection error of type PROTOCOL_ERROR. |
| 103 | 6.5.2 | SHOULD NOT | 已形式化 | A value of 0 for SETTINGS_MAX_CONCURRENT_STREAMS SHOULD NOT be treated as special by endpoints. |
| 104 | 6.5.2 | SHOULD | 范围外：部署策略：并发上限取零的时长 | Servers SHOULD only set a zero value for short durations; if a server does not wish to accept requests, closing the connection is more appropriate. |
| 105 | 6.5.2 | MUST | 已形式化 | Values above the maximum flow-control window size of 231-1 MUST be treated as a connection error of type FLOW_CONTROL_ERROR. |
| 106 | 6.5.2 | MUST | 已形式化 | The value advertised by an endpoint MUST be between this initial value and the maximum allowed frame size (224-1 or 16,777,215 octets), inclusive. |
| 107 | 6.5.2 | MUST | 已形式化 | Values outside this range MUST be treated as a connection error of type PROTOCOL_ERROR. |
| 108 | 6.5.2 | MAY | 实现上限（profile 上限字段） | For any given request, a lower limit than what is advertised MAY be enforced. |
| 109 | 6.5.2 | MUST | 已形式化 | An endpoint that receives a SETTINGS frame with any unknown or unsupported identifier MUST ignore that setting. |
| 110 | 6.5.3 | MUST | 已形式化 | In order to provide such synchronization timepoints, the recipient of a SETTINGS frame in which the ACK flag is not set MUST apply the updated settings as soon as possible upon receipt. |
| 111 | 6.5.3 | MUST | 已形式化 | The values in the SETTINGS frame MUST be processed in the order they appear, with no other frame processing between values. |
| 112 | 6.5.3 | MUST | 已形式化 | Unsupported settings MUST be ignored. |
| 113 | 6.5.3 | MUST | 已形式化 | Once all values have been processed, the recipient MUST immediately emit a SETTINGS frame with the ACK flag set. |
| 114 | 6.5.3 | MAY | 范围外：超时策略 | If the sender of a SETTINGS frame does not receive an acknowledgment within a reasonable amount of time, it MAY issue a connection error of type SETTINGS_TIMEOUT. |
| 115 | 6.6 | MUST | 已形式化 | The promised stream identifier MUST be a valid choice for the next stream sent by the sender (see "new stream identifier" in ). |
| 116 | 6.6 | MUST | 已形式化 | Padding octets MUST be set to zero when sending. |
| 117 | 6.6 | MAY | 已形式化 | A receiver is not obligated to verify padding but MAY treat non-zero padding as a connection error of type PROTOCOL_ERROR. |
| 118 | 6.6 | MUST | 已形式化 | A PUSH_PROMISE frame without the END_HEADERS flag set MUST be followed by a CONTINUATION frame for the same stream. |
| 119 | 6.6 | MUST | 已形式化 | A receiver MUST treat the receipt of any other type of frame or a frame on a different stream as a connection error of type PROTOCOL_ERROR. |
| 120 | 6.6 | MUST | 已形式化 | PUSH_PROMISE frames MUST only be sent on a peer-initiated stream that is in either the "open" or "half-closed (remote)" state. |
| 121 | 6.6 | MUST | 已形式化 | If the Stream Identifier field specifies the value 0x00, a recipient MUST respond with a connection error of type PROTOCOL_ERROR. |
| 122 | 6.6 | MUST NOT | 已形式化 | PUSH_PROMISE MUST NOT be sent if the SETTINGS_ENABLE_PUSH setting of the peer endpoint is set to 0. |
| 123 | 6.6 | MUST | 已形式化 | An endpoint that has set this setting and has received acknowledgment MUST treat the receipt of a PUSH_PROMISE frame as a connection error of type PROTOCOL_ERROR. |
| 124 | 6.6 | MUST NOT | 已形式化 | A sender MUST NOT send a PUSH_PROMISE on a stream unless that stream is either "open" or "half-closed (remote)"; the sender MUST ensure that the promised stream is a valid choice for a new stream identifier (that is, the promised stream MUST be in the "idle" state). |
| 125 | 6.6 | MUST | 已形式化 | A receiver MUST treat the receipt of a PUSH_PROMISE on a stream that is neither "open" nor "half-closed (local)" as a connection error of type PROTOCOL_ERROR. |
| 126 | 6.6 | MUST | 已形式化 | However, an endpoint that has sent RST_STREAM on the associated stream MUST handle PUSH_PROMISE frames that might have been created before the RST_STREAM frame is received and processed. |
| 127 | 6.6 | MUST | 已形式化 | A receiver MUST treat the receipt of a PUSH_PROMISE that promises an illegal stream identifier as a connection error of type PROTOCOL_ERROR. |
| 128 | 6.6 | MUST | 已形式化 | If the length of the padding is the length of the frame payload or greater, the recipient MUST treat this as a connection error of type PROTOCOL_ERROR. |
| 129 | 6.7 | MUST | 已形式化 | In addition to the frame header, PING frames MUST contain 8 octets of opaque data in the frame payload. |
| 130 | 6.7 | MUST | 已形式化 | Receivers of a PING frame that does not include an ACK flag MUST send a PING frame with the ACK flag set in response, with an identical frame payload. |
| 131 | 6.7 | SHOULD | 范围外：调度：PING 响应的优先级 | PING responses SHOULD be given higher priority than any other frame. |
| 132 | 6.7 | MUST | 已形式化 | An endpoint MUST set this flag in PING responses. |
| 133 | 6.7 | MUST NOT | 已形式化 | An endpoint MUST NOT respond to PING frames containing this flag. |
| 134 | 6.7 | MUST | 已形式化 | If a PING frame is received with a Stream Identifier field value other than 0x00, the recipient MUST respond with a connection error of type PROTOCOL_ERROR. |
| 135 | 6.7 | MUST | 已形式化 | Receipt of a PING frame with a length field value other than 8 MUST be treated as a connection error of type FRAME_SIZE_ERROR. |
| 136 | 6.8 | MUST NOT | 已形式化 | Receivers of a GOAWAY frame MUST NOT open additional streams on the connection, although a new connection can be established for new streams. |
| 137 | 6.8 | SHOULD | 范围外：连接关闭与错误上报策略 | Endpoints SHOULD always send a GOAWAY frame before closing a connection so that the remote peer can know whether a stream has been partially processed or not. |
| 138 | 6.8 | SHOULD | 范围外：连接关闭与错误上报策略 | A GOAWAY frame might not immediately precede closing of the connection; a receiver of a GOAWAY that has no more use for the connection SHOULD still send a GOAWAY frame before terminating the connection. |
| 139 | 6.8 | MUST | 已形式化 | An endpoint MUST treat a GOAWAY frame with a stream identifier other than 0x00 as a connection error of type PROTOCOL_ERROR. |
| 140 | 6.8 | MAY | 已形式化 | An endpoint MAY send multiple GOAWAY frames if circumstances change. |
| 141 | 6.8 | MUST NOT | 已形式化 | Endpoints MUST NOT increase the value they send in the last stream identifier, since the peers might already have retried unprocessed requests on another connection. |
| 142 | 6.8 | SHOULD | 范围外：连接关闭与错误上报策略 | A server that is attempting to gracefully shut down a connection SHOULD send an initial GOAWAY frame with the last stream identifier set to 231-1 and a NO_ERROR code. |
| 143 | 6.8 | MAY | 范围外：连接关闭与错误上报策略 | After allowing time for any in-flight stream creation (at least one round-trip time), the server MAY send another GOAWAY frame with an updated last stream identifier. |
| 144 | 6.8 | MUST | 已形式化 | For instance, HEADERS, PUSH_PROMISE, and CONTINUATION frames MUST be minimally processed to ensure that the state maintained for field section compression is consistent (see ); similarly, DATA frames MUST be counted toward the connection flow-control window. |
| 145 | 6.8 | MAY | 已形式化 | Endpoints MAY append opaque data to the frame payload of any GOAWAY frame. |
| 146 | 6.8 | MUST | 范围外：运维与日志：调试数据的存储安全 | Logged or otherwise persistently stored debug data MUST have adequate safeguards to prevent unauthorized access. |
| 147 | 6.9 | MUST | 已形式化 | Frames that are exempt from flow control MUST be accepted and processed, unless the receiver is unable to assign resources to handling the frame. |
| 148 | 6.9 | MAY | 已形式化 | A receiver MAY respond with a stream error or connection error of type FLOW_CONTROL_ERROR if it is unable to accept a frame. |
| 149 | 6.9 | MUST | 已形式化 | A receiver MUST treat the receipt of a WINDOW_UPDATE frame with a flow-control window increment of 0 as a stream error of type PROTOCOL_ERROR; errors on the connection flow-control window MUST be treated as a connection error. |
| 150 | 6.9 | MUST NOT | 已形式化 | A receiver MUST NOT treat this as an error (see ). |
| 151 | 6.9 | MUST | 已形式化 | A receiver that receives a flow-controlled frame MUST always account for its contribution against the connection flow-control window, unless the receiver treats this as a connection error. |
| 152 | 6.9 | MUST | 已形式化 | A WINDOW_UPDATE frame with a length other than 4 octets MUST be treated as a connection error of type FRAME_SIZE_ERROR. |
| 153 | 6.9.1 | MUST NOT | 已形式化 | The sender MUST NOT send a flow-controlled frame with a length that exceeds the space available in either of the flow-control windows advertised by the receiver. |
| 154 | 6.9.1 | MAY | 已形式化 | Frames with zero length with the END_STREAM flag set (that is, an empty DATA frame) MAY be sent if there is no available space in either flow-control window. |
| 155 | 6.9.1 | MUST NOT | 已形式化 | A sender MUST NOT allow a flow-control window to exceed 231-1 octets. |
| 156 | 6.9.1 | MUST | 已形式化 | If a sender receives a WINDOW_UPDATE that causes a flow-control window to exceed this maximum, it MUST terminate either the stream or the connection, as appropriate. |
| 157 | 6.9.2 | MUST | 已形式化 | When the value of SETTINGS_INITIAL_WINDOW_SIZE changes, a receiver MUST adjust the size of all stream flow-control windows that it maintains by the difference between the new value and the old value. |
| 158 | 6.9.2 | MUST | 已形式化 | A sender MUST track the negative flow-control window and MUST NOT send new flow-controlled frames until it receives WINDOW_UPDATE frames that cause the flow-control window to become positive. |
| 159 | 6.9.2 | MUST | 已形式化 | An endpoint MUST treat a change to SETTINGS_INITIAL_WINDOW_SIZE that causes any flow-control window to exceed the maximum size as a connection error of type FLOW_CONTROL_ERROR. |
| 160 | 6.9.3 | MUST | 已形式化 | However, the receiver MUST be prepared to receive data that exceeds this window size, since the sender might send data that exceeds the lower limit prior to processing the SETTINGS frame. |
| 161 | 6.9.3 | MAY | 已形式化 | After sending a SETTINGS frame that reduces the initial flow-control window size, a receiver MAY continue to process streams that exceed flow-control limits. |
| 162 | 6.9.3 | MAY | 已形式化 | The receiver MAY instead send a RST_STREAM with an error code of FLOW_CONTROL_ERROR for the affected streams. |
| 163 | 6.10 | MUST | 已形式化 | If the END_HEADERS flag is not set, this frame MUST be followed by another CONTINUATION frame. |
| 164 | 6.10 | MUST | 已形式化 | A receiver MUST treat the receipt of any other type of frame or a frame on a different stream as a connection error of type PROTOCOL_ERROR. |
| 165 | 6.10 | MUST | 已形式化 | CONTINUATION frames MUST be associated with a stream. |
| 166 | 6.10 | MUST | 已形式化 | If a CONTINUATION frame is received with a Stream Identifier field of 0x00, the recipient MUST respond with a connection error of type PROTOCOL_ERROR. |
| 167 | 6.10 | MUST | 已形式化 | A CONTINUATION frame MUST be preceded by a HEADERS, PUSH_PROMISE or CONTINUATION frame without the END_HEADERS flag set. |
| 168 | 6.10 | MUST | 已形式化 | A recipient that observes violation of this rule MUST respond with a connection error of type PROTOCOL_ERROR. |
| 169 | 7 | MUST NOT | 已形式化 | Unknown or unsupported error codes MUST NOT trigger any special behavior. |
| 170 | 7 | MAY | 已形式化 | These MAY be treated by an implementation as being equivalent to INTERNAL_ERROR. |
| 171 | 8.1 | MAY | 已形式化 | For a response only, a server MAY send any number of interim responses before the HEADERS frame containing a final response. |
| 172 | 8.1 | MUST NOT | 已形式化 | Other frames (from any stream) MUST NOT occur between the HEADERS frame and any CONTINUATION frames that might follow. |
| 173 | 8.1 | MUST NOT | 已形式化 | Trailers MUST NOT include pseudo-header fields. |
| 174 | 8.1 | MUST | 已形式化 | An endpoint that receives pseudo-header fields in trailers MUST treat the request or response as malformed. |
| 175 | 8.1 | MUST | 已形式化 | An endpoint that receives a HEADERS frame without the END_STREAM flag set after receiving the HEADERS frame that opens a request or after receiving a final (non-informational) status code MUST treat the corresponding request or response as malformed. |
| 176 | 8.1 | MAY | 已形式化 | When this is true, a server MAY request that the client abort transmission of a request without error by sending a RST_STREAM with an error code of NO_ERROR after sending a complete response (i.e., a frame with the END_STREAM flag set). |
| 177 | 8.1 | MUST NOT | 已形式化 | Clients MUST NOT discard responses as a result of receiving such a RST_STREAM, though clients can always discard responses at their discretion for other reasons. |
| 178 | 8.1.1 | MAY | 已形式化 | A response that is defined to have no content, as described in , MAY have a non-zero content-length header field, even though no content is included in DATA frames. |
| 179 | 8.1.1 | MUST NOT | 已形式化 | Intermediaries that process HTTP requests or responses (i.e., any intermediary not acting as a tunnel) MUST NOT forward a malformed request or response. |
| 180 | 8.1.1 | MUST | 已形式化 | Malformed requests or responses that are detected MUST be treated as a stream error of type PROTOCOL_ERROR. |
| 181 | 8.1.1 | MAY | 已形式化 | For malformed requests, a server MAY send an HTTP response prior to closing or resetting the stream. |
| 182 | 8.1.1 | MUST NOT | 已形式化 | Clients MUST NOT accept a malformed response. |
| 183 | 8.1.1 | MAY | 已形式化 | A server MAY generate a final response before receiving an entire request when the response does not depend on the remainder of the request being correct. |
| 184 | 8.2 | MUST | 已形式化 | Field names MUST be converted to lowercase when constructing an HTTP/2 message. |
| 185 | 8.2.1 | SHOULD | 已形式化 | HTTP/2 implementations SHOULD validate field names and values according to their definitions in Sections and of , respectively, and treat messages that contain prohibited characters as malformed. |
| 186 | 8.2.1 | MUST | 已形式化 | Implementations MUST perform the following minimal validation of field names and values: |
| 187 | 8.2.1 | MUST NOT | 已形式化 | A field name MUST NOT contain characters in the ranges 0x00-0x20, 0x41-0x5a, or 0x7f-0xff (all ranges inclusive). |
| 188 | 8.2.1 | MUST NOT | 已形式化 | With the exception of pseudo-header fields, which have a name that starts with a single colon, field names MUST NOT include a colon (ASCII COLON, 0x3a). |
| 189 | 8.2.1 | MUST NOT | 已形式化 | A field value MUST NOT contain the zero value (ASCII NUL, 0x00), line feed (ASCII LF, 0x0a), or carriage return (ASCII CR, 0x0d) at any position. |
| 190 | 8.2.1 | MUST NOT | 已形式化 | A field value MUST NOT start or end with an ASCII whitespace character (ASCII SP or HTAB, 0x20 or 0x09). |
| 191 | 8.2.1 | MUST | 已形式化 | A request or response that contains a field that violates any of these conditions MUST be treated as malformed. |
| 192 | 8.2.1 | MUST NOT | 已形式化 | In particular, an intermediary that does not process fields when forwarding messages MUST NOT forward fields that contain any of the values that are listed as prohibited above. |
| 193 | 8.2.1 | SHOULD | 范围外：连接关闭与错误上报策略 | When a request message violates one of these requirements, an implementation SHOULD generate a 400 (Bad Request) status code (see ), unless a more suitable status code is defined or the status code cannot be sent (e.g., because the error occurs in a trailer field). |
| 194 | 8.2.2 | MUST NOT | 已形式化 | An endpoint MUST NOT generate an HTTP/2 message containing connection-specific header fields. |
| 195 | 8.2.2 | MUST | 已形式化 | Any message containing connection-specific header fields MUST be treated as malformed. |
| 196 | 8.2.2 | MAY | 已形式化 | The only exception to this is the TE header field, which MAY be present in an HTTP/2 request; when it is, it MUST NOT contain any value other than "trailers". |
| 197 | 8.2.2 | MUST | 已形式化 | An intermediary transforming an HTTP/1.x message to HTTP/2 MUST remove connection-specific header fields as discussed in , or their messages will be treated by other HTTP/2 endpoints as malformed. |
| 198 | 8.2.3 | MAY | 已形式化 | To allow for better compression efficiency, the Cookie header field MAY be split into separate header fields, each with one or more cookie-pairs. |
| 199 | 8.2.3 | MUST | 已形式化 | If there are multiple Cookie header fields after decompression, these MUST be concatenated into a single octet string using the two-octet delimiter of 0x3b, 0x20 (the ASCII string "; ") before being passed into a non-HTTP/2 context, such as an HTTP/1.1 connection, or a generic HTTP server application. |
| 200 | 8.3 | MUST NOT | 已形式化 | Endpoints MUST NOT generate pseudo-header fields other than those defined in this document. |
| 201 | 8.3 | MUST NOT | 已形式化 | Pseudo-header fields defined for requests MUST NOT appear in responses; pseudo-header fields defined for responses MUST NOT appear in requests. |
| 202 | 8.3 | MUST | 已形式化 | Endpoints MUST treat a request or response that contains undefined or invalid pseudo-header fields as malformed. |
| 203 | 8.3 | MUST | 已形式化 | All pseudo-header fields MUST appear in a field block before all regular field lines. |
| 204 | 8.3 | MUST | 已形式化 | Any request or response that contains a pseudo-header field that appears in a field block after a regular field line MUST be treated as malformed. |
| 205 | 8.3 | MUST NOT | 已形式化 | The same pseudo-header field name MUST NOT appear more than once in a field block. |
| 206 | 8.3 | MUST | 已形式化 | A field block for an HTTP request or response that contains a repeated pseudo-header field name MUST be treated as malformed. |
| 207 | 8.3.1 | MUST NOT | 已形式化 | The recipient of an HTTP/2 request MUST NOT use the Host header field to determine the target URI if ":authority" is present. |
| 208 | 8.3.1 | MUST | 已形式化 | Clients that generate HTTP/2 requests directly MUST use the ":authority" pseudo-header field to convey authority information, unless there is no authority information to convey (in which case it MUST NOT generate ":authority"). |
| 209 | 8.3.1 | MUST NOT | 已形式化 | Clients MUST NOT generate a request with a Host header field that differs from the ":authority" pseudo-header field. |
| 210 | 8.3.1 | SHOULD | 已形式化 | A server SHOULD treat a request as malformed if it contains a Host header field that identifies an entity that differs from the entity in the ":authority" pseudo-header field. |
| 211 | 8.3.1 | MUST | 已形式化 | An origin server can apply any normalization method, whereas other servers MUST perform scheme-based normalization (see ) of the two fields. |
| 212 | 8.3.1 | MUST | 已形式化 | An intermediary that forwards a request over HTTP/2 MUST construct an ":authority" pseudo-header field using the authority information from the control data of the original request, unless the original request's target URI does not contain authority information (in which case it MUST NOT generate ":authority"). |
| 213 | 8.3.1 | MUST | 已形式化 | An intermediary that needs to generate a Host header field (which might be necessary to construct an HTTP/1.1 request) MUST use the value from the ":authority" pseudo-header field as the value of the Host field, unless the intermediary also changes the request target. |
| 214 | 8.3.1 | MAY | 已形式化 | An intermediary that forwards a request over HTTP/2 MAY retain any Host header field. |
| 215 | 8.3.1 | MUST NOT | 已形式化 | Note that request targets for CONNECT or asterisk-form OPTIONS requests never include authority information; see Sections and of . ":authority" MUST NOT include the deprecated userinfo subcomponent for "http" or "https" schemed URIs. |
| 216 | 8.3.1 | MUST NOT | 已形式化 | This pseudo-header field MUST NOT be empty for "http" or "https" URIs; "http" or "https" URIs that do not contain a path component MUST include a value of '/'. |
| 217 | 8.3.1 | MUST | 已形式化 | The exceptions to this rule are: an OPTIONS request for an "http" or "https" URI that does not include a path component; these MUST include a ":path" pseudo-header field with a value of '*' (see ). |
| 218 | 8.3.1 | MUST | 已形式化 | All HTTP/2 requests MUST include exactly one valid value for the ":method", ":scheme", and ":path" pseudo-header fields, unless they are CONNECT requests. |
| 219 | 8.3.2 | MUST | 已形式化 | This pseudo-header field MUST be included in all responses, including interim responses; otherwise, the response is malformed. |
| 220 | 8.4 | MUST | 已形式化 | Promised requests MUST be safe (see ) and cacheable (see ). |
| 221 | 8.4 | MUST | 已形式化 | Clients that receive a promised request that is not cacheable, that is not known to be safe, or that indicates the presence of request content MUST reset the promised stream with a stream error of type PROTOCOL_ERROR. |
| 222 | 8.4 | MUST NOT | 已形式化 | Pushed responses that are not cacheable MUST NOT be stored by any HTTP cache. |
| 223 | 8.4 | MAY | 范围外：应用层接口 | They MAY be made available to the application separately. |
| 224 | 8.4 | MUST | 范围外：权威性判定属于部署与 TLS 身份 | The server MUST include a value in the ":authority" pseudo-header field for which the server is authoritative (see ). |
| 225 | 8.4 | MUST | 范围外：权威性判定属于部署与 TLS 身份 | A client MUST treat a PUSH_PROMISE for which the server is not authoritative as a stream error of type PROTOCOL_ERROR. |
| 226 | 8.4 | MUST | 已形式化 | Thus, servers MUST treat the receipt of a PUSH_PROMISE frame as a connection error of type PROTOCOL_ERROR. |
| 227 | 8.4.1 | MUST | 已形式化 | The header fields in PUSH_PROMISE and any subsequent CONTINUATION frames MUST be a valid and complete set of request header fields. |
| 228 | 8.4.1 | MUST | 已形式化 | The server MUST include a method in the ":method" pseudo-header field that is safe and cacheable. |
| 229 | 8.4.1 | MUST | 已形式化 | If a client receives a PUSH_PROMISE that does not include a complete and valid set of header fields or the ":method" pseudo-header field identifies a method that is not safe, it MUST respond on the promised stream with a stream error of type PROTOCOL_ERROR. |
| 230 | 8.4.1 | SHOULD | 范围外：推送顺序策略 | The server SHOULD send PUSH_PROMISE () frames prior to sending any frames that reference the promised responses. |
| 231 | 8.4.1 | MUST NOT | 已形式化 | PUSH_PROMISE frames MUST NOT be sent by the client. |
| 232 | 8.4.1 | MUST | 已形式化 | PUSH_PROMISE frames can be sent by the server on any client-initiated stream, but the stream MUST be in either the "open" or "half-closed (remote)" state with respect to the server. |
| 233 | 8.4.2 | SHOULD NOT | 范围外：客户端调度策略 | Once a client receives a PUSH_PROMISE frame and chooses to accept the pushed response, the client SHOULD NOT issue any requests for the promised response until after the promised stream has closed. |
| 234 | 8.4.2 | MUST | 范围外：权威性判定属于部署与 TLS 身份 | Clients receiving a pushed response MUST validate that either the server is authoritative (see ) or the proxy that provided the pushed response is configured for the corresponding request. |
| 235 | 8.5 | MUST | 已形式化 | The ":scheme" and ":path" pseudo-header fields MUST be omitted. |
| 236 | 8.5 | MUST NOT | 已形式化 | Frame types other than DATA or stream management frames (RST_STREAM, WINDOW_UPDATE, and PRIORITY) MUST NOT be sent on a connected stream and MUST be treated as a stream error if received. |
| 237 | 8.5 | MUST | 范围外：传输层行为：TCP RST | Correspondingly, a proxy MUST send a TCP segment with the RST bit set if it detects an error with the stream or the HTTP/2 connection. |
| 238 | 8.7 | MAY | 范围外：客户端重试策略 | Requests that have not been processed have not failed; clients MAY automatically retry them, even those with non-idempotent methods. |
| 239 | 8.7 | MUST NOT | 已形式化 | A server MUST NOT indicate that a stream has not been processed unless it can guarantee that fact. |
| 240 | 8.7 | MUST NOT | 已形式化 | If frames that are on a stream are passed to the application layer for any stream, then REFUSED_STREAM MUST NOT be used for that stream, and a GOAWAY frame MUST include a stream identifier that is greater than or equal to the given stream identifier. |
| 241 | 9.1 | SHOULD NOT | 范围外：TLS 配置与连接复用 | Clients SHOULD NOT open more than one HTTP/2 connection to a given host and port pair, where the host is derived from a URI, a selected alternative service, or a configured proxy. |
| 242 | 9.1 | MAY | 范围外：TLS 配置与连接复用 | A client MAY open multiple connections to the same IP address and TCP port using different Server Name Indication values or to provide different TLS client certificates but SHOULD avoid creating multiple connections with the same configuration. |
| 243 | 9.1 | SHOULD | 范围外：TLS 配置与连接复用 | When either endpoint chooses to close the transport-layer TCP connection, the terminating endpoint SHOULD first send a GOAWAY () frame so that both endpoints can reliably determine whether previously sent frames have been processed and gracefully complete or terminate any necessary remaining tasks. |
| 244 | 9.1.1 | MAY | 范围外：TLS 配置与连接复用 | Connections that are made to an origin server, either directly or through a tunnel created using the CONNECT method, MAY be reused for requests with multiple different URI authority components. |
| 245 | 9.1.1 | MUST | 范围外：TLS 配置与连接复用 | The certificate presented by the server MUST satisfy any checks that the client would perform when forming a new TLS connection for the host in the URI. |
| 246 | 9.2 | MUST | 范围外：TLS 配置与连接复用 | Implementations of HTTP/2 MUST use TLS version 1.2 or higher for HTTP/2 over TLS. |
| 247 | 9.2 | SHOULD | 范围外：TLS 配置与连接复用 | The general TLS usage guidance in SHOULD be followed, with some additional restrictions that are specific to HTTP/2. |
| 248 | 9.2 | MUST | 范围外：TLS 配置与连接复用 | The TLS implementation MUST support the Server Name Indication (SNI) extension to TLS. |
| 249 | 9.2 | MUST | 范围外：TLS 配置与连接复用 | If the server is identified by a domain name, clients MUST send the server_name TLS extension unless an alternative mechanism to indicate the target host is used. |
| 250 | 9.2.1 | MAY | 范围外：TLS 配置与连接复用 | An endpoint MAY immediately terminate an HTTP/2 connection that does not meet these TLS requirements with a connection error of type INADEQUATE_SECURITY. |
| 251 | 9.2.1 | MUST | 范围外：TLS 配置与连接复用 | A deployment of HTTP/2 over TLS 1.2 MUST disable compression. |
| 252 | 9.2.1 | MUST | 范围外：TLS 配置与连接复用 | A deployment of HTTP/2 over TLS 1.2 MUST disable renegotiation. |
| 253 | 9.2.1 | MUST | 范围外：TLS 配置与连接复用 | An endpoint MUST treat a TLS renegotiation as a connection error of type PROTOCOL_ERROR. |
| 254 | 9.2.1 | MAY | 范围外：TLS 配置与连接复用 | An endpoint MAY use renegotiation to provide confidentiality protection for client credentials offered in the handshake, but any renegotiation MUST occur prior to sending the connection preface. |
| 255 | 9.2.1 | SHOULD | 范围外：TLS 配置与连接复用 | A server SHOULD request a client certificate if it sees a renegotiation request immediately after establishing a connection. |
| 256 | 9.2.1 | MUST | 范围外：TLS 配置与连接复用 | Implementations MUST support ephemeral key exchange sizes of at least 2048 bits for cipher suites that use ephemeral finite field Diffie-Hellman (DHE) () and 224 bits for cipher suites that use ephemeral elliptic curve Diffie-Hellman (ECDHE) . |
| 257 | 9.2.1 | MUST | 范围外：TLS 配置与连接复用 | Clients MUST accept DHE sizes of up to 4096 bits. |
| 258 | 9.2.1 | MAY | 范围外：TLS 配置与连接复用 | Endpoints MAY treat negotiation of key sizes smaller than the lower limits as a connection error of type INADEQUATE_SECURITY. |
| 259 | 9.2.2 | SHOULD NOT | 范围外：TLS 配置与连接复用 | A deployment of HTTP/2 over TLS 1.2 SHOULD NOT use any of the prohibited cipher suites listed in . |
| 260 | 9.2.2 | MAY | 范围外：TLS 配置与连接复用 | Endpoints MAY choose to generate a connection error of type INADEQUATE_SECURITY if one of the prohibited cipher suites is negotiated. |
| 261 | 9.2.2 | MUST NOT | 范围外：TLS 配置与连接复用 | Implementations MUST NOT generate this error in reaction to the negotiation of a cipher suite that is not prohibited. |
| 262 | 9.2.2 | MUST | 范围外：TLS 配置与连接复用 | To avoid this problem, which causes TLS handshake failures, deployments of HTTP/2 that use TLS 1.2 MUST support TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256 with the P-256 elliptic curve . |
| 263 | 9.2.3 | MUST NOT | 范围外：TLS 配置与连接复用 | HTTP/2 servers MUST NOT send post-handshake TLS 1.3 CertificateRequest messages. |
| 264 | 9.2.3 | MUST | 范围外：TLS 配置与连接复用 | HTTP/2 clients MUST treat a TLS post-handshake CertificateRequest message as a connection error of type PROTOCOL_ERROR. |
| 265 | 9.2.3 | MAY | 范围外：TLS 配置与连接复用 | TLS early data MAY be used to send requests, provided that the guidance in is observed. |
| 266 | 10.3 | MUST | 已形式化 | An intermediary that translates an HTTP/2 request or response MUST validate fields according to the rules in before translating a message to another HTTP version. |
| 267 | 10.3 | MUST | 已形式化 | An intermediary that receives any fields that require removal before forwarding (see ) MUST remove or replace those header fields when forwarding messages. |
| 268 | 10.4 | MUST | 范围外：多租户与权威性 | Where multiple tenants share space on the same server, that server MUST ensure that tenants are not able to push representations of resources that they do not have authority over. |
| 269 | 10.4 | MUST NOT | 范围外：多租户与权威性 | Pushed responses for which an origin server is not authoritative (see ) MUST NOT be used or cached. |
| 270 | 10.5 | SHOULD | 范围外：资源限制与运维策略 | A client that accepts server push SHOULD limit the number of streams it allows to be in the "reserved (remote)" state. |
| 271 | 10.5 | SHOULD | 范围外：资源限制与运维策略 | Implementations SHOULD track the use of these features and set limits on their use. |
| 272 | 10.5 | MAY | 范围外：资源限制与运维策略 | An endpoint MAY treat activity that is suspicious as a connection error of type ENHANCE_YOUR_CALM. |
| 273 | 10.5.1 | MAY | 实现上限（profile 上限字段） | This setting is only advisory, so endpoints MAY choose to send field blocks that exceed this limit and risk the request or response being treated as malformed. |
| 274 | 10.5.1 | MUST | 已形式化 | The field block MUST be processed to ensure a consistent connection state, unless the connection is closed. |
| 275 | 10.6 | MUST NOT | 范围外：压缩与机密性（TLS 层） | Implementations communicating on a secure channel MUST NOT compress content that includes both confidential and attacker-controlled data unless separate compression dictionaries are used for each source of data. |
| 276 | 10.6 | MUST NOT | 范围外：压缩与机密性（TLS 层） | Compression MUST NOT be used if the source of data cannot be reliably determined. |
| 277 | 10.6 | MUST NOT | 范围外：压缩与机密性（TLS 层） | Generic stream compression, such as that provided by TLS, MUST NOT be used with HTTP/2 (see ). |
| 278 | 10.7 | SHOULD | 范围外：H2 到 H2 转发的填充策略 | Intermediaries SHOULD retain padding for DATA frames but MAY drop padding for HEADERS and PUSH_PROMISE frames. |

## RFC 7541

| # | § | 关键词 | 状态 | 原文 |
| --- | --- | --- | --- | --- |
| 0 | 1.2 | MUST | 范围外：注册表与编辑性条款 | The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in RFC 2119. |
| 1 | 2.1 | MUST | 已形式化 | An encoder MUST order header field representations in the header block according to their ordering in the original header list. |
| 2 | 2.1 | MUST | 已形式化 | A decoder MUST order header fields in the decoded header list according to their ordering in the header block. |
| 3 | 2.3.2 | MUST NOT | 已形式化 | Therefore, duplicate entries MUST NOT be treated as an error by a decoder. |
| 4 | 2.3.3 | MUST | 已形式化 | Indices strictly greater than the sum of the lengths of both tables MUST be treated as a decoding error. |
| 5 | 3.2 | MUST | 已形式化 | To ensure that the decoding will successfully produce a header list, a decoder MUST obey the following rules. |
| 6 | 4.2 | MUST | 已形式化 | An encoder can choose to use less capacity than this maximum size (see ), but the chosen size MUST stay lower than or equal to the maximum set by the protocol. |
| 7 | 4.2 | MUST | 已形式化 | This dynamic table size update MUST occur at the beginning of the first header block following the change to the dynamic table size. |
| 8 | 4.2 | MUST | 已形式化 | In the case that this size is changed more than once in this interval, the smallest maximum table size that occurs in that interval MUST be signaled in a dynamic table size update. |
| 9 | 5.1 | MUST | 已形式化 | Integer encodings that exceed implementation limits -- in value or octet length -- MUST be treated as decoding errors. |
| 10 | 5.2 | MUST | 已形式化 | A padding strictly longer than 7 bits MUST be treated as a decoding error. |
| 11 | 5.2 | MUST | 已形式化 | A padding not corresponding to the most significant bits of the code for the EOS symbol MUST be treated as a decoding error. |
| 12 | 5.2 | MUST | 已形式化 | A Huffman-encoded string literal containing the EOS symbol MUST be treated as a decoding error. |
| 13 | 6.1 | MUST | 已形式化 | It MUST be treated as a decoding error if found in an indexed header field representation. |
| 14 | 6.2.3 | MUST | 已形式化 | Intermediaries MUST use the same representation for encoding this header field. |
| 15 | 6.2.3 | MUST | 已形式化 | When a header field is represented as a literal header field never indexed, it MUST always be encoded with this specific literal representation. |
| 16 | 6.2.3 | MUST | 已形式化 | In particular, when a peer sends a header field that it received represented as a literal header field never indexed, it MUST use the same representation to forward this header field. |
| 17 | 6.3 | MUST | 已形式化 | The new maximum size MUST be lower than or equal to the limit determined by the protocol using HPACK. |
| 18 | 6.3 | MUST | 已形式化 | A value that exceeds this limit MUST be treated as a decoding error. |
| 19 | 7.1.3 | MUST NOT | 已形式化 | An intermediary MUST NOT re-encode a value that uses the never-indexed literal representation with another representation that would index it. |
| 20 | 7.1.3 | MUST | 已形式化 | If HPACK is used for re-encoding, the never-indexed literal representation MUST be used. |
