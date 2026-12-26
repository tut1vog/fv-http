# HF 的 HPACK 字段块

每个连接的两个方向分别从 `HFHpack.initial` 开始，不能按流各建一张表。把相同方向的完整字段块依次传给 `receive`，成功后用 `next` 更新上下文。帧分片由 [HTTP/2](hf-h2.md) 的 `HFH2Frames.block` 处理。只有 END_HEADERS 到达后才解码。即使应用层不接收该消息，也需要维护压缩状态。解码失败通过 `connection_fault` 产生连接级 COMPRESSION_ERROR。

## 实现顺序

1. [前缀整数与字符串](../theories/HFHpackWire.v) 按低位在先的七位续字节累加，前缀饱和时至少要有一个续字节。按用途设置整数值和编码字节数上限。字符串的长度只计编码后的数据字节。Huffman 从最高位读起，遇到 EOS、尾部超过七位或尾部含零就失败。码树由静态表构造，`all_codes` 校验每个符号。
2. [索引与容量](../theories/HFHpackTable.v) 按 1 到 61 查静态表，再按新到旧查动态表，零不能代表完整字段。插入时计未压缩的名称和值各自的字节数再加 32，允许同一字段多次出现。超大项清空表且自身不入表。`oldest_first` 证明逐出后留下的是能放下的最长前缀。
3. [字段指令](../theories/HFHpack.v) 按首字节从高位区分。1 为整项索引，01 为增量索引，001 为容量更新，0001 为永不索引，0000 为本次不索引。后三种字段字面量形式中的名称索引为零时读取新名称。先取名称再插入，保证逐出不影响本条解析。每条指令消耗输入，`enough` 排除递归次数引入新的接收上限。
4. [容量同步](https://www.rfc-editor.org/rfc/rfc9113.html#section-4.3.1) 在确认设置时调用 `acknowledge`。若确认过低于当前容量的上限，下一块须先缩到历次上限的最低值以内。每次更新还受最后确认的上限约束。发送端在两块之间记录选择的容量及选择时有效的上限，`scheduled` 要求在块首报告最小值和最终值。接收端不假设能观察发送者未公开的选择。
5. [编码与中继](https://www.rfc-editor.org/rfc/rfc7541.html#section-6.2.3) 用 `encode` 约束给定字节串，保留字段次序和编码选择。代理应保留 `fields` 中每个出现位置的标记，在转发变换给出的对应关系上检查 `reencode`。不能仅凭 `plain` 投影恢复标记。其他压缩格式不得索引受保护的值，另见 [QPACK](hf-qpack.md)。哪些字段被复制由转发层决定，空对应关系无法证明转发覆盖。

[附录 C 测试](../theories/HFHpackEx.v) 包括四个单字段块、两组连续请求、两组容量 256 的连续响应、有无 Huffman 的对照和错误用例。附录的响应从已经同步的容量开始。拒绝错误、解码成功及字段语义合法是三个独立判断。

[来源对照](../evidence/hf/hpack-links.tsv) 包含两项待更新编辑勘误。[4574](https://www.rfc-editor.org/errata/eid4574) 提醒静态表未按名称排序，按索引保留原顺序。[5094](https://www.rfc-editor.org/errata/eid5094) 提醒容量也用前缀整数，单独设 `size_bound`。两项均不更改线格式。当前尚未证明任意场景下代理映射完整，也未完成跨角色独立实现验收。

## 实现上限

[HFHpackLimits](../theories/HFHpackLimits.v) 对应 [RFC 7541 §7.4](https://www.rfc-editor.org/rfc/rfc7541.html#section-7.4)。部署接收器的 accepts 要求四种整数均给出有限的值上限与编码长度上限，名称和值分别限制字符串长度。arbitrary 只用于数学判断及测试。accepted_literal 核对实际消耗的字符串字节数，state_bound 给出表项个数上界。实现应在累加和分配前检查限制，规约中的任意精度 N 运算不保证实现的内存消耗。

may_use 和 conceal 是可选的发送策略。前者按动态表条目的来源限制跨域引用，后者为选中的敏感字段使用 Never。使用者需要将来源列表随插入和逐出同步维护。协议接收方无须假设发送方选择了这样的策略。[跨协议保留](hf-translation.md#不可索引标记)另有强制条件。

## 连接上的压缩状态

[HFH2Compression](../theories/HFH2Compression.v) 把 SETTINGS 确认队列与接收方向的 HPACK 上下文放在同一状态。invariant 检查解码上限与已确认设置一致。first_after_ack 证明收缩后若表容量超限，下一次成功解码必须以足够小的更新开始。received_unlimited 只对有限资源策略已成功接收的结果作比较。transmit 约束对应收发双方的上下文。

## 两次字段块之间的逐出

[HFHpackReplay](../theories/HFHpackReplay.v) 的 choices 记录确认设置和本地容量选择。每次选择必须处在当时的上限内。该发送策略只在实际容量变化时记一条记录。即使下次发送前上限恢复，逐出的条目也不会恢复。same_eviction 证明对任意容量序列，逐次调整和只应用 scheduled 给出的信号留下完全相同的表。peer_state 证明接收端在有限限额下成功解码后，最终表等于按发送者的全部容量变化和字段插入次序得到的表。synchronized 将这个结论应用于实际选择历史。

send 是可用的发送策略，不能把它当作接收器验证发送者未公开历史的条件。对冗余的前导更新仍用 receive 的约束。[独立双端实验](../experiments/hf-viii/hpack/README.md)复验了连续设置和表项保留。
