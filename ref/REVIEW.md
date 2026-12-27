# REF-M1 独立验收记录

## 本轮可复现实验

2026-12-27 在本机回环运行。构建与命令见 [README](README.md)。实现工作与以下黑盒验收分开，外部软件不进入 Rocq 定义或提取路径。

| 客户端 | 服务端 | 本轮结果 |
| --- | --- | --- |
| REF | REF | 通过二进制正文、双向 chunked 与 trailer、流水线与顺序复用、HEAD、100、提前 413、CONNECT、101 |
| Python 3.14.7 http.client | REF | 通过同一 socket 的 GET、分块 POST 回显及缺失 Host 的 400 |
| curl 8.7.1 | REF | 通过 Expect 上传、复用计数、缺失 Host 的 400 |
| REF | Python 3.14.7 http.server | 通过同连接 GET、二进制 POST、分块响应及 404 |
| REF | Node.js 24.23.0 node:http | 通过同连接 GET、POST、100、分块正文、响应 trailer 及 404 |

原始 TCP 测试另覆盖 103 与最终响应的同一归属、FIN 定界、截断、请求错误、关闭后的尾部不再消费、100 后正文错误。流式测试在 stdout 给出前三字节前暂不发送其余字节。互操作成功不证明 HF 忠实于 RFC。

## 交给独立审查者

原始 RFC 对照尚未执行。独立审查者可查原文，需记录具体条款、适用角色、规范强度、HF 定义、最小字节见证、分类理由和整改后的回归结果。候选分类为 Missing Semantics、Underspecification、Overspecification、Inconsistency、Non-constructiveness、Implementation Freedom、Reference Defect。先确认原文是否有意允许选择，再判定自由度。原作者的测试和推断不能替代独立签核。

| 编号 | 事实与复现 | 待裁决 |
| --- | --- | --- |
| REF-HF-01 | [HFSeq.Reads1](../theories/HFSeq.v) 的 R1_refuse 从 Reading 出发。W_early 发出 100 后处于 Bodying，R1_rest 需要完整 Req，R1_drop 允许停止。见 test.py 中 bad-size! 场景。 | 对照原文检查在 100 后遇到错误分块时可否仅关闭、是否还应允许或要求错误响应。当前中止连接。潜在 Missing Semantics 或 Overspecification，尚未定性。 |
| REF-HF-02 | R1_head 与 R1_rest 共享同一个含正文的 request。见 RefLife.earlier_head、tracks、push_sound。 | 可用存在性见证完成有限运行模拟。检查是否需要面向在线实现的只含头部状态。此现象不足以认定 Non-constructiveness。 |

需逐项复核 HFServerRead、HFClientRead、HFOctets、HFIncr、HFGiven、HFSeq、HFClientConn、HFServerConn、HFDuplex 的规则，以及示例应用的 Host 和目标校验、方法与状态选择、日期、编码、trailer 许可、Expect、切换条件、错误和连接关闭策略。尤其核查实际实现是否在更高层的 HF 发送义务下成立。未完成独立复核、缺陷回灌及重新验证之前，保留开放状态。后续代理和多协议阶段尚未启动。
