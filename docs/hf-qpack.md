# HF 的 QPACK 状态和字段解码

本阶段以 [RFC 9204](https://www.rfc-editor.org/rfc/rfc9204.html) 为依据，建立一个压缩方向的状态、字节解析和收发义务。两个方向的动态表、计数和反馈彼此独立。七个 HFQpack 模块共 96 条结果，见[逐位置映射](../evidence/hf/qpack-links.tsv)。单向关键流的数量和关闭义务在[HTTP/3 控制层](hf-h3.md#6-控制流连接与推送)核对。

## 1. 表、索引和前缀

[HFQpackTable](../theories/HFQpackTable.v) 采用 [§3](https://www.rfc-editor.org/rfc/rfc9204.html#section-3) 的索引。静态表来自 [QpackStatic](../theories/QpackStatic.v)，已将 XML 附录 A 的 99 个序号、名称和值与 Rocq 字节逐条比对，相符。外部应用如何解释字段值不改变线上静态索引。[EID 7277](https://www.rfc-editor.org/errata/eid7277) 在当前勘误快照中处于 Held for Document Update，不能擅自改动表项。

动态表按从旧到新存放。dropped 是首个驻留项的绝对索引，inserted 是下一次插入的绝对索引。每项占用字段名和值的解压字节数之和再加 32。缩容或插入时，minimal_discard 证明移除满足容量条件所需的最短前缀。shrink_count、new_index 和 retained 分别说明缩容不增加插入计数、新项占用下一个序号、保留下来的旧项不重编号。重复内容允许有不同索引。Insert With Name Reference 和 Duplicate 在本次驱逐前的旧表取值。

- 静态表索引从 0 至 98。越界在字段块触发 QPACK_DECOMPRESSION_FAILED，在编码器指令触发 QPACK_ENCODER_STREAM_ERROR。动态表已驱逐的条目在两种上下文有同样的作用域区分。
- 编码器流的相对索引以当前插入计数为基准。字段块携带自己的 Base。普通动态引用的绝对索引为 Base 减去相对索引再减一，Post-Base 引用则为 Base 加相对索引。不能依赖自然数的截断减法来接受负索引。
- 最大动态容量来自对端的设置，当前容量初始为零。容量设置不能超出最大值，单个条目不得大于当前容量。最大值为零时，不允许发送任何编码器指令。使用早期数据时，[§3.2.3](https://www.rfc-editor.org/rfc/rfc9204.html#section-3.2.3) 对恢复前后的最大容量有专门限制。旧值为零可增长，原有非零值则要明确且原样出现，否则触发 QPACK_DECODER_STREAM_ERROR。它必须与 HTTP/3 的一般恢复兼容性一起核对。

[HFQpackSection](../theories/HFQpackSection.v) 的 required 对动态引用取绝对索引后继的最大值，无动态引用时为零。dynamic_name_count 和 dynamic_field_count 都按 [EID 8410](https://www.rfc-editor.org/errata/eid8410) 使用后继，包括仅引用动态名称的字面字段。minimum_spec 证明每个引用都严格低于最小所需插入计数。

按 [§4.5.1](https://www.rfc-editor.org/rfc/rfc9204.html#section-4.5.1)，正计数按两倍最大条目数取余再加一，零单独编码。reconstruct 依据解码时已经收到的插入数确定回绕区间，无效编码不能解为零。符号置位时须先检查减法不会得到负 Base。wrapped 覆盖最大容量 100、已插入 10、编码值 4、还原值 9 的例子。当前没有对所有可达同步窗口完成编码解码互逆证明。

## 2. 编码器和解码器

[HFQpackState](../theories/HFQpackState.v) 核对 [§2.1](https://www.rfc-editor.org/rfc/rfc9204.html#section-2.1) 的动作。只有已确认插入且不再被未确认字段块引用的条目可驱逐。更新操作除满足容量约束外，还要通过 legal_evictions。编码器流指令中的即时引用不进入 outstanding。字段发送按输入顺序匹配每个表示，可以插入与当前字段无关的项。选取何种表示、是否复制和何时停止引用靠近驱逐边界的条目由编码器选择。

| 操作 | 已知接收计数 | 尚未确认的引用 |
| --- | --- | --- |
| 发送字段块 | 不变 | 所需计数非零时追加到日志 |
| 确认一个字段块 | 与该块所需计数取较大值 | 只移除该流最早未确认的一块 |
| 取消一条流 | 不变 | 移除该流的全部引用 |
| 增加插入计数 | 增量为正且结果不超过已发送插入总数 | 不变 |

不能确认不存在的字段块，不能用取消推断插入已送达。无效确认和无效增量触发 QPACK_DECODER_STREAM_ERROR。encoder_invariant 证明从初态出发，表满足容量限制，已知接收数不超出实际插入数，所有未确认块的引用仍在表内，潜在阻塞流数不超过上限。

[HFQpackDecode](../theories/HFQpackDecode.v) 核对 [§2.2](https://www.rfc-editor.org/rfc/rfc9204.html#section-2.2)。pending 保存已开始读取的块。每个流可以独立推进，同一流交付保持先后顺序。字段块需要的插入尚未收到时等待，可处理后再检查实际引用。声明小于引用所需的最小计数必须解压失败，声明较大时保留失败与继续的选择。已交付且声明计数非零的块产生确认。读端放弃或提前重置时通常发送取消，最大容量为零允许省略。插入反馈可以延迟合并，不能超过实际收到的总数。

blocked_ids 将超过相应计数的块按流号去重。编码器看 known，解码器看实际插入数。stream_ready 证明一个流不再阻塞等价于该流全部待处理块的声明计数已经满足。超过已承诺的实际阻塞流上限会触发 QPACK_DECOMPRESSION_FAILED。decoder_invariant 证明达到的正常状态不会越过预算，也不会报告超过实际插入数的计数。

## 3. 线上字节与 HTTP/3 接口

[HFQpackWire](../theories/HFQpackWire.v) 复用 [HFHpackWire](../theories/HFHpackWire.v) 的整数、Huffman 和字符串读取，按 [§4](https://www.rfc-editor.org/rfc/rfc9204.html#section-4) 区分两条指令流与字段块。下面各数字均为前缀位宽。每个表示或指令的第一个字节包含区分类型的高位。

| 上下文 | 高位模式 | 后续解释 |
| --- | --- | --- |
| 编码器 | 1T、01H、001、000 | 分别以 6 位读名称索引、5 位读名称长度、5 位读容量、5 位读复制索引。前两类还要读值 |
| 解码器 | 1、01、00 | 7 位确认流号、6 位取消流号、6 位插入增量 |
| 字段块前缀 | 无类型位、S | 8 位读取所需插入计数的编码，再以 7 位读取 Delta Base |
| 索引字段 | 1T、0001 | 分别以 6 位读静态或普通动态索引、4 位读 Post-Base 索引 |
| 字面字段 | 01NT、0000N、001NH | 分别以 4 位读名称索引、3 位读 Post-Base 名称索引、3 位读字面名称长度，随后读值 |

T 置位选择静态表。H 置位使用 Huffman。值字符串总是以 H 加 7 位长度前缀开始。S 决定 Base 相对所需插入计数的方向。N 标记随字面表示保留，不能仅将解压结果存为键值映射后丢弃。protect 限制后续跳的重新编码。QPACK 必须继续使用带 N 的字面表示，HPACK 使用从不索引的字面表示。

[HFQpackBridge](../theories/HFQpackBridge.v) 读取设置 1 和 7，分别给出最大容量和阻塞流预算。receive_block 按接收当时的计数解释前缀后入队，不能在恢复时按更新后的计数重新选择回绕范围。deliver_fields 提供 HTTP/3 HEADERS 事件。references_processed 证明交付时所有引用均已处理，dynamic_ack 证明动态引用导致确认。same_instruction 核对初始表相同且双方解析同一条成功指令时，更新后表仍相同。

[HFQpackEx](../theories/HFQpackEx.v) 从[附录 B.2](https://www.rfc-editor.org/rfc/rfc9204.html#appendix-B.2) 的容量、两个插入、Post-Base 字段和确认构造解码示例，另覆盖同一流多个阻塞块、超过预算、取消、过早缩容和确认后缩容。

## 4. 分片、状态同步与剩余边界

[HFQpackInput](../theories/HFQpackInput.v) 区分三种读取结果。Advance 仅提交一条指令并保留后缀，More 保留全部未消费字节，Invalid 表示在相同状态和限额下不存在成功补全。语法读函数和带表状态的读函数都可以使用这个判定。成功结果在追加任意字节后保持，无法补全的前缀也不会因追加字节恢复。该关系没有指定枚举算法或要求实现立即检测。关键流关闭单独按 critical_end 处理。marked_delivery 保留逐项 N 位，普通 Headers 是其投影。

[HFQpackTransit](../theories/HFQpackTransit.v) 用一个字节序列表示从解码器尚未消费的位置到编码器已经发送的位置。允许任意切分、合并和两端其他操作穿插。in_transit 证明重放这些字节可从接收表得到发送表，synchronized 证明全部消费后两表相等。fragment_safe 排除未消费序列非空时合法前缀被判无解。前提包括同一接收限额可读、指令流保序无损。这只证明动态表同步。其他事件独立量化，未证明反馈和字段流的因果配对、QUIC 流控或进展。

[双端复验](../experiments/hf-viii/qpack/README.md)覆盖有限的编解码和标记保留。字段块仍按完整输入处理，部分前缀到达时的阻塞和窗口还需核对。[§7.4](https://www.rfc-editor.org/rfc/rfc9204.html#section-7.4) 要求有限数值、编码长度和字符串限额。encoded_bound 给出长度前缀带来的隐式上限，未验证具体内存分配或所有错误作用域。数学自然数规约不适合直接执行极大索引的解码。
