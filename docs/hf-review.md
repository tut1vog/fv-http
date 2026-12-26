# 按角色核对协议义务

[来源索引](hf-trace.md)只回答某个原文位置关联了哪些声明。[语义审计表](../evidence/hf/review/)进一步记录角色、触发条件、要求或许可、核对状态、关键声明和核对依据。一处原文可以有多行。同一角色在不同时间或适用例外不同的情况分别登记。章节本身也要检查没有大写关键词的约束。

| 状态 | 解释 |
| --- | --- |
| checked | 在该行写明的条件下，已用原文和定义或证明核对该项行为。不能据此推断全部实现路径都使用了该声明。 |
| partial | 已有相关定义，尚缺部分适用情况、约束或组合证明。 |
| gap | 当前链接中找不到对应行为。说明应区分规约本身缺失与链接遗漏。 |
| context | 章节背景，不单独施加协议义务。关键词和勘误不能用此状态。 |

运行 `python3 scripts/hf-review.py --require 9112` 核对 RFC 9112 的全部来源位置都有记录，每行引用对应键下的单个声明。运行 `python3 scripts/hf-review.py --open` 查看仍标为 partial 或 gap 的规则。运行 `python3 scripts/hf-review.py --strict` 要求七份原文全部位置均有审查且无上述两类未结行。还可运行 `python3 scripts/test_hf_review.py` 验证负例。这些模式都不检测自然语言含义、遗漏拆分或实际实现符合性。不能把任何一个模式的通过当作 HF 终验。

## HTTP/1.1

首轮核对覆盖 213 个位置，拆出 262 行。发现旧代理对没有 authority 的绝对形式会沿用旧 Host、早期最终响应的 close 信号不受部分路径检查、分块扩展未累加长度、传输半关闭未与 HTTP 定界分离。修订入口如下。

- [起始行和代理](hf-h1-syntax-review.md)包含绝对形式的生成和转发证明。
- [传输编码](hf-h1-transfer-review.md)包含注册和扩展限额。大小行完整时可在数据到达前检查限额。
- [持久连接](hf-h1-persistence-review.md)说明早期响应、1.0 中间响应和读完或关闭的范围。
- [传输事件与网关](hf-h1-transport-review.md)区分外部传输保证和 HTTP 自身的义务。

这些工作仍需结合[事务与日志](hf-ingress-transaction.md)和其他原文的角色条件。审核资料供维护者和评价方使用，不提供给 HF-VIII 盲测实现者。

[终止、编码和重试](hf-h1-recovery.md)补充了按方向执行的终止规则、尾部交付和失败后各下游独立的关闭时序。

## 缓存和字段压缩

- [缓存](hf-cache-audit.md)核对范围覆盖、合并请求、成功验证、控制指令和私有缓存访问。
- [HPACK](hf-hpack-audit.md)核对双向表、设置确认、转发标记和有界整数读取。
- [QPACK](hf-qpack-audit.md)核对反馈指令往返、早期数据、阻塞上限以及不同流上的错误归属。

`scripts/check-hf.sh` 逐份要求已纳入检查的原文位置齐全。每行状态的实时统计以 `python3 scripts/hf-review.py` 为准。新增链接不能自动把对应行改为 checked。

## 跨版本与公共语义

[多路复用复核](hf-multiplex-review.md)说明流级错误、窗口记账、推送缓存和交付先后。公共语义按[核心与表示](hf-core-audit.md)、[方法和条件](hf-methods-audit.md)、[范围、状态与注册](hf-end-audit.md)分别核对。

七份原文合计 2083 个已关联位置，拆出 2495 条已核对的规则和 113 条背景记录。常规检查已启用 `--strict`，缺失、partial 和 gap 均会失败。发现新问题时仍须如实登记并补齐。独立实验的限制和争议另见[实验记录](../experiments/hf-viii/README.md)，此统计不包含尚未归类的实验观察。

[角色处理路径](hf-role-composition.md)汇总各版本的处理顺序、策略参数和外部依赖。

[信息响应](hf-interim-series.md)验证三个版本都能组合任意数量的可解码信息响应与最终响应。[附录语法](hf-abnf.md)核对 142 条正文产生式和附录展开。

独立抽查覆盖[条件请求和缓存](hf-independent-common.md)、[HTTP/2 和 HPACK](hf-independent-h2.md)、[HTTP/3 和 QPACK](hf-independent-h3.md)。记录保留修正前反例、采用新接口的条件及尚未复核的边界。表中 checked 只计已逐项核对的规则，不能据此推出任意组合都符合要求。

[条件转发和失效复核](hf-independent-relay-status.md)核对逐跳清理、条件合并、206 元数据和取消后的缓存状态。[取消和关停复核](hf-independent-cancel.md)区分 STOP 与 RESET、传输输出和 HTTP 证据，核对 GOAWAY 真实前序。两份报告均保留初版反例和修订后的判断。组合时以 HFRelayScope.conditions、HFH3SignalPolicy.delivered 和 HFDrainHistory.audited 为相应入口。较窄的旧谓词只适用于报告列出的策略或局部证明。
