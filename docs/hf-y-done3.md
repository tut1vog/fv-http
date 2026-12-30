# HTTP/3 客户端何时能声明完整

基线 a7e180907a1039f09eb8198729e8e82bb03a570f，承接 #1031 的 5232632d3425abcfffabc88777d114807764a51a。见[累计表](hf-y.md)。复查至 main c26a2ebc61c0d1c66a6c20c562bf8fd4592adac7，#1014 的 HSH3Why.mix_answers_zero、mix_answers_four 讨论读取归属，#1016 的 DeltaPendWit.unknown_reached 讨论上游未知长度，均未作为本分支代码依赖。

## 静态表，流 0，POST

HYBasis3 从 CX 的实际读入重新解析帧，按序匹配 Deliver 与解压结果。checked 再调用 HFH3Frames.accepted 核对 1xx、最终响应、适用长度和尾字段。限定静态表、逐段交替读取和解码，无推送或未知扩展。RFC 9114 §4.1 的此处解释另需收到读尽通知。宽执行不检查 CDone。immutable 对任意声明后的追加保留当时的终点与依据。supported 将有依据的声明接回原 Drained。

HYReceive3 的 Notice 是新增的最终大小通知，要求发送侧已结束。CEnd 仍是原来的读尽通知。Check 成功后才有本地核验位。gated 只查该位，local_rule 由步骤归纳恢复审计，back_projection 经 HFXBackH3Done.prompted_shown 给出旧执行前缀。old_counterexample 排除了原来的 too_soon。Part 表示已读内容的非空前缀，Whole 另需声明及核验。这一层未证明多次回调合并或恰好一次交付。

|同一流上的历史|最早证据|结论|
|---|---|---|
|正常|读到 11 后 CEnd，随后 Check、CDone|normal_policy、actual 允许完整交付 ab|
|提前声明，终点相同|第 11 字节后 CDone，随后 CEnd|contrasts 证明格式已通过，声明当时没有结束依据|
|提前声明，终点不同|第 8 字节后 CDone，随后读至 11|contrasts 排除当时依据。另有 partial 在该位置获知最终大小并交付 a|
|已读尽但阻塞|5 字节 HEADERS 后 CEnd，随后 Insert、Deliver|HYBlocked3.log_paths 在 Insert 后仍缺交付，Deliver 后 completed，finished 核验 503|
|阻塞后取消|同一前缀后 Abandon，带 Cancel 0|待处理队列虽空，completed 对任何消息均不成立|

动态表分支按 RFC 9204 §2.2 采用容量 64、允许一条阻塞流的外部配置。只处理一个初始字段段。histories 给出实际 CRun，decoder_fork 检查解码器，log_of 投影该次初始块及本地解码操作。Instruction 是解码器输入，未证明编码器流传输、协商及反馈写出。动态分支尚未接入静态 Check 门，不能据此声称通用接收合规或 SD 结论。

## 复现

Rocq 9.3.0，运行 `dune build theories/HYReceive3.vo theories/HYBlocked3.vo`。三个 HY 模块的 21 个证明逐项 Print Assumptions，均闭合。协议 HF 文件自 #1030 未改，沿用该次 7376 项检查。
