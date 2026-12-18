# SD37：第四版陈述的逐条核对（Claim Audit v4）

本文核对基线 v4（[`smuggling-definition-v4.md`](smuggling-definition-v4.md)）与可信基文档（[`smuggling-trusted-base.md`](smuggling-trusted-base.md)）中与评审意见 SD-R13 到 SD-R15 有关的陈述。格式与 SD09、SD17、SD27 相同：

- **成立**：陈述与所引定理一致；
- **过度**：已在原文标注「SD37 修订」并收窄；
- **已补证**：本阶段新增了定理或检查。

原文共 6 处标注：v4 4 处，可信基 2 处。

| # | 原陈述（位置） | 所引定理的实际内容 | 判定 | 处理 |
| --- | --- | --- | --- | --- |
| D1 | 可信基 T3「读取器稳定（只需在写入字母表上）」 | `record_unique_on` 用 `StableOn G`；`trace_safe`、`exec_refexact`、`h1_exec_msg_provfree_nms` 用 `accept_stable` | **过度**（SD-R13） | 收窄为「只对记录唯一性」。**已补证**：签名审计的稳定性一表由 Rocq 检查过的类型生成，逐条列出关于执行的结果用哪种稳定性。42 条中只有 `record_unique_on` 用 `StableOn` |
| D2 | v4 §3 表「稳定性」行的充分性栏 | 同上 | **过度**（SD-R13）：该行的使用栏同时列了 `trace_safe` | 收窄，同 D1 |
| D3 | 可信基 §2「矩阵反映的是证明实际依赖的前提……与主线的证明项依赖审计是同一做法」 | `sd-premises.sh` 在类型里匹配名字 | **过度**（SD-R14） | 改名为「定理签名审计」。**已补证**：`scripts/sd-signature.py` 区分前提、结论、否定和经由定义的依赖，并检查证明项是否用到每个契约前提（[`smuggling-signature-audit.md`](smuggling-signature-audit.md)）。它找到两个没被用到的显式前提：`idx_bound`、`locate` 的 `Incr cs` |
| D4 | v4 §4「只看提交了的消息：`refok_allows_swallow`……」 | 抽象配置上的见证 | 成立，但需补充可达性（SD-R15） | **已补证**：`SDControls.exec_no_swallow` 证明，在忠实、`accept_stable`、`MsgFaithful` 的执行上，最后一条消息结束之前开始的请求都有一条消息从它的开头开始。所以 R85 的配置在契约执行上不可达；关闭读取丢弃的只能是最后一条消息之后的请求（对照 `n_tailclose`） |
| D5 | v4 §4「在忠实读取器的执行上不出现截短」 | `exec_refexact` 有五个契约前提 | **过度**（简写） | 补全前提 |
| D6 | v4 O13「单跳 H1 上已解决」 | 在 `HeadFaithful`、`WHead` 下成立 | **过度**：评审判为条件性解决 | 改为「条件性解决」 |
| D7 | v4 §3「`MsgStable` 多余」 | `h1_exec_msg_provfree_nms`、`exec_refexact` 的类型里没有 `MsgStable` | 成立 | 签名审计证实：`MsgStable` 只作为前提出现在 `SDMsg` 的五条原有定理与 `SDObs.real_trace_msg` 中，另在见证 `SDMsg.me5_stable` 的结论中出现 |
| D8 | v4 §5「每一层的不可定义性都有定理」 | `no_cons_definition`、`no_msg_definition`、`no_syn_definition_fine` | 成立 | 无 |
| D9 | v4 §8 结论 3「`RefOK`……不是请求走私的通用类别定义」 | R84–R87 | 成立 | SD41 的对照把它量化：`RefViolation` 与消息来源违反在三个正对照上都触发，在五个负对照或待定对照上都不触发；`p_head` 上只有 `RefViolation` 触发 |

## 评审意见与本阶段的对应

| 评审意见 | 对应 |
| --- | --- |
| SD-R13：稳定性弱化的范围 | D1、D2；签名审计的稳定性一表 |
| SD-R14：签名审计与证明项审计 | D3；`scripts/sd-signature.py`，接入 `scripts/check-sd.sh` |
| SD-R15：`RefOK` 与请求走私的距离 | D4、D9；`SDControls.exec_no_swallow`；外部评估（SD39–SD44） |
