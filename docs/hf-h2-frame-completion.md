# HTTP/2 帧的发送与接收

[HFH2FrameCompletion.v](../theories/HFH2FrameCompletion.v) 核对 RFC 9113 §§6–7。逐条结论见 [9113-frames.tsv](../evidence/hf/review/9113-frames.tsv)。下列证明在相应协议层使用已有的帧、流、设置和 HPACK 关系。

## 字段块与流状态

`sent` 要求单向发送序列从没有待续字段块开始，严格检查填充，在没有待续块时结束。它只描述完整成功的序列。任意网络前缀可能仍在等待读取数据。

- `sender_nonzero` 证明 DATA、HEADERS、PUSH_PROMISE 和 CONTINUATION 的流号非零。`sender_follows` 从成功运行推出每个未结束帧的直接后继是同流续帧，`no_orphan` 反推每个续帧的直接前驱。
- `arbitrary_fragments` 对任意多个中间片段归纳，构造按顺序拼接且仅解码一次的运行。`same_run` 和 `receive_fragments` 排除另一个成功输出或残留待续状态。
- `empty_end` 将零窗口下仍可发送空结束帧与流状态转移组合。`final_data` 排除同方向后续 DATA 或尾部 HEADERS。`bad_padding` 分开验证非零填充检查开关，填充长度先须合法。

§6.1 的一般 STREAM_CLOSED 与 §5.1 的状态特例同时适用时，`data_fault` 核对现有错误升级关系。空闲与保留状态采用连接 PROTOCOL_ERROR，远端半闭采用流 STREAM_CLOSED。已闭流由 `closed_data` 和重置竞态另判。该模型仍依赖外部竞态证据，保留部分覆盖。

## 设置的两个方向

`emitted` 在发送侧要求头部合法、实际载荷与声明长度一致，并能完整读回一个 SETTINGS。`sent_settings` 和 `ack_zero_length` 据此排除非零流号、非六字节倍数和非空 ACK。接收端的 `stream_error` 先判断流号，`width_error` 在流号合法时判断长度。头部或载荷不足时，`incomplete_header` 和 `truncated` 区分继续读取与 EOF。设置值自身的专门错误另由 `set_one` 处理。

`both_start` 的输入是两端已开始发送的建立轨迹，不声称失败网络也有进展。`first_write` 验证首次发送及之前积累的 ACK，`deferred_ack` 验证先收后发时 ACK 紧跟首个 SETTINGS。`atomic` 将一帧中任意前缀和其余设置连接为单次会话转移。`effective_six` 在一次成功应用六项设置时核对容量、推送、并发、全部活动窗口、帧长度及字段大小建议。`after_ack` 在反向 ACK 到达时，按队首确认的值约束更新后的 HPACK 编码。`timed` 选择给对端正处理余量的计时策略。

## 推送、信号与窗口

`announced_id` 检查服务端的流号上界、单调性、偶数和空闲条件。`choose_reserved` 证明使用某个保留流不会改变另一个保留流的状态，并发额度另行检查。`push_commits` 把完整字段块的 HPACK 解码和同一承诺流的保留组合成一次观察。复位竞态路径还要求父流已记录本地重置。

`ping_first` 对可调度队列检查应答在先。发送方仍须完成当前字段块。`goaway_encoded` 验证 GOAWAY 的固定字段和可选调试数据能在帧上限内读回，调用者负责固定字段字节的合法取值。`no_unauthorized_debug` 仅检查记录到的访问主体，未核实持久介质保护。`unsupported_choices` 给出已登记但本地不支持时的双向等价。

`processed` 在有资源时要求产生对应处理器的结果，结果可以是独立协议错误。`closed_window` 对已关闭流的正常更新排除仅因流关闭而报错。`returned_stream` 和 `returned_connection` 允许独立批量归还，每次均保持已归还量与未归还余额之和等于旧余额加已消费量。缩窗时按旧连接和流窗口的较小非负额度预留，`reserve_sufficient` 证明这足以处理缩窗前已获许可的载荷。实际内存、处理器、计时与消费观察均由环境提供。
