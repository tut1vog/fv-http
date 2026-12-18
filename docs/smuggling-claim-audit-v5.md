# SD45：第五版陈述的逐条核对（Claim Audit v5）

本文核对基线 v5（[`smuggling-definition-v5.md`](smuggling-definition-v5.md)）与冻结说明（[`smuggling-freeze-v4.md`](smuggling-freeze-v4.md)）中与评审意见 SD-R16 到 SD-R19 有关的陈述。格式同前：**成立**、**过度**（原文已标注「SD45 修订」）、**已补证**。原文共 7 处标注：v5 6 处，冻结说明 1 处。

| # | 原陈述（位置） | 实际依据 | 判定 | 处理 |
| --- | --- | --- | --- | --- |
| F1 | v5 §3「K3 与 K4 覆盖 12 个……」；§7 结论 3 | 16 个类别经人工编码归约到 6 个标准配置（其中 4 个正对照承担 12 个「覆盖」）；只有配置到判定是机器证明 | **过度**（SD-R16） | 改称**回顾性概念覆盖**。**已补证**：证据等级表（v6 §2）；CL.0 与 0.CL 两类的配置改由字节级读取器算出（`SDBridge.bridge_cl0`、`bridge_0cl`），与手写对照判定一致（`bridge_matches_controls`） |
| F2 | v5 §5「头部结束只在它影响后续分帧时属于结构，例如……（`p_head`）」 | `p_head` 的消息起止与上游一致 | **过度**，且与同节提出的原则矛盾（SD-R17） | **已补证**：`SDCausal.refviolation_split`：在良构配置上 K4 = K3 ∪ `HeadOnly`；`k3_depends_on_starts`：K3 只依赖上游结束、消息起点与消息结束。所以按该原则，`HeadOnly` 是语法一致性，不是走私 |
| F3 | v5 §2 K4「冻结为二元语法层的走私候选」 | 同 F2 | **过度**（SD-R17） | K4 改定位为语法一致性性质（v6 §3） |
| F4 | v5 §5「把它写成关于 `Determined` 的陈述留作 O20」；O20 | `Determined` 是信息充分性 | **过度**：混同信息与因果（SD-R18） | **已补证**：`SDCausal` 用干预下的不变性（`k3_depends_on_starts`、`k3_head_invariant`）与敏感性（`k4_head_sensitive`）陈述；信息层另有 `k3_msg_determined`、`k4_not_msg_determined`。见 [`smuggling-observation-causality.md`](smuggling-observation-causality.md) |
| F5 | v5 §7 结论 2「CI 会拒绝任何改变它们数学含义的修改」；冻结说明「改动任何候选的数学内容」 | 比对的是打印文本，范围止于 SD 文件 | **过度**（SD-R19） | 改为「对指定候选及其 SD 内部定义依赖进行机器检查的版本冻结」。冻结与评估都在提交 `d8c36a4` 中，快照本身不能证明冻结早于评估。本轮新增 `HeadOnly` 后，原 90 个定义的哈希全部不变 |
| F6 | v5 §5「评估支持……复合类别」 | 回顾性证据 | 措辞过强 | 加注：这是研究判断，不是定理 |
| F7 | v5 §3「没有一个文献称为走私的类别被判为非违反」 | 依赖人工编码 | 成立（在本编码下） | 加注，同 F1 |
| F8 | v5 §4 R96 `exec_no_swallow` | 签名审计：前提为忠实、`accept_stable`、`MsgFaithful`、写入非空 | 成立 | 无 |

## 评审意见与本阶段的对应

| 意见 | 对应 |
| --- | --- |
| SD-R16：16 个类别不是 16 份独立证据 | F1、F7；SD46 证据等级；SD47 复核协议；`SDBridge` |
| SD-R17：O17 原则与 K4 | F2、F3；`SDCausal.refviolation_split`；SD51 |
| SD-R18：`Determined` 与因果 | F4；SD50 |
| SD-R19：冻结的技术边界 | F5 |
