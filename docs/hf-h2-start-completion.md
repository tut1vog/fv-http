# RFC 9113 §§2–5 组合核对

`HFH2StartCompletion.v` 在原有前言、SETTINGS、帧、HPACK、流状态与窗口关系上增加策略与组合证明。审计表中的 checked 限于注明的模型层。动作序列记录协议输出，未断言 TCP 一定交付。

## 建连和帧

`scheme_policy` 从 URI 得到源站，区分明文先验知识和 TLS 中的 h2。`begin_connection` 是采用空 SETTINGS 的一种启动策略。TLS 成功分支发送双方前言，明文接收端用 `recognize` 先验证客户端前言。前言层对所有解析失败统一报连接 PROTOCOL_ERROR，底层 SETTINGS 检查仍能给出更具体的错误。等待输入与解析失败分开处理。

`roundtrip` 把头长、实际载荷、流号与剩余字节连起来。`pump_total` 用每次至少消费九字节证明任意输入都可处理到首错或不完整后缀。`tick` 将读取和切分置于同一离散时刻。这里的及时性只到帧边界，未给出操作系统调度与处理各帧业务的时间上界。`size_report` 对流号正确的头给出长度错误和对应输出的双向结论，含依赖填充内容的二次检查仍交给 `to_block`。

## 字段块和设置

`sender_fragments` 允许任意数量的中间 CONTINUATION，证明编码字节在最后一片产生一次字段事件。`group_wire` 关联伪字段布局和控制数据，`section_group` 分开临时响应、推送承诺、最终响应和普通请求。推送的父流、承诺流和回复投影见 `reserve_both`、`promise_pair`。

`after_setting` 使用接收设置后生效的快照，记录 ACK 帧和下一块的压缩字节。对端发送及确认同一快照时，`ack_both` 检查最前面的整数更新并证明字段和压缩状态一致。`bad_shrink` 给出解码失败后的连接错误。两个方向的压缩上下文分别实例化，ACK 到达之前的表上限仍由原有确认状态决定。

## 流和流控

`log_order` 给接收关系增加含控制帧的逐帧日志，证明两个方向的关系等价。`after_concurrency` 只把对端公布的上限用于本方发起的流。`reduced_cap` 和 `finish_over_limit` 允许超限时复位、继续传输或自然结束，同时阻止新激活。

`startup` 和 `grant` 以跳号及方向区分窗口。`live_data` 和 `accept_half` 同时验证状态和两级流控。窗口调优只提供带宽时延积、预算和更新时间的条件，预算和截止时刻由环境给定。

`race` 对开放或本地半闭的流从复位起保守假定可能在途。`absorb` 对完成的字段块实际更新压缩表，承诺还更新流表，DATA 按含填充的载荷扣连接信用。`barrier` 选择发送时没有旧 ACK 排队的 SETTINGS 来消除确认归属歧义。流与控制状态记录分开，未证明任意跨流历史中双方事件的因果关系。

## 错误和扩展

`actual_connection` 选取实际检测到的连接错误。`exit_sequence` 用成功处理的对端流号最大值作为 GOAWAY 边界，证明更高流号未处理，随后关闭 TCP。`single_error` 限制正常阶段之前的错误码，`graceful_end` 允许 NO_ERROR 后追加新错误。重复复位的例外依赖给定 RTT 和严格大于关系，不能用于证明对端已看到关闭。

`prior_agreement` 要求变更已有语义前在本连接取得肯定信号，`no_cross_connection` 排除跨连接复用。分别建模新增类型与改变布局、消息组合、伪字段和协议状态。`ignore_other` 对未登记及已登记但未启用的值采用同一忽略策略。未知帧插入字段块中仍由原有分片检查拒绝。
