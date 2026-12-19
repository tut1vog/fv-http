# 路线图

本文列出可以继续推进的方向，按「提高已有结论的证据强度」和「扩大理论覆盖」两类组织。每一项对应 [`limitations.md`](limitations.md) 中的一条局限。这里只列方向，不承诺顺序；各研究线可以并行。

## 1. 已完成的阶段

| 研究线 | 状态 | 总结文档 |
| --- | --- | --- |
| HTTP/1.1 主规范、H2/H3、配对与降级 | 主体完成，按 `modeling-gaps.md` 继续补缺口 | [`theorems.md`](theorems.md) 附录 A |
| 闭源 Profile 研究（AA–BX） | 阶段性终点，Profile v1、v2 冻结 | [`profile-research-summary.md`](profile-research-summary.md) |
| 请求走私定义 SD（SD01–SD176） | v1.0 冻结，转入维护 | [`smuggling-theory-summary.md`](smuggling-theory-summary.md) |
| 实现闭包与调用方组合（IC、CC、CPJ、CH） | nginx HTTP/1.1 路径主体完成 | [`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md) |
| nginx 代码层证明移植 | 完成，fv-http 不再依赖 fv-nginx | [`nginx-port.md`](nginx-port.md) |
| 定义充分性 DA（DA01–DA60） | 六个阶段完成 | [`da-h3obs-v1.md`](da-h3obs-v1.md) 第 9 节 |
| 证明与证伪 PF（PF01–PF20） | PF-I（对偶、判定器、三值结果）与 PF-II（证明义务与诊断信息）完成 | [`pf-v1.md`](pf-v1.md)、[`pf-v2.md`](pf-v2.md) |
| 执行语义 ES（ES01–ES80） | ES-I 到 ES-IV-D 完成：异步、中止关闭、重试，观察能力与最大可靠重试策略的可执行精确刻画 | [`execution-semantics-v8.md`](execution-semantics-v8.md) |

## 2. 提高证据强度

| 方向 | 内容 | 消去的局限 |
| --- | --- | --- |
| 被调方合同的蕴含 | 对同一工具链下可达的被调合同，机械化地证明 `funspec_sub`；先做已有移植证明的 8 条 | 67 条被调方合同假设中的一部分 |
| 工具链统一 | VST 支持 Rocq 9.3 后，纯模型只编译一次，VST 结论与桥接定理在同一次内核检查中连接 | 两个工具链 |
| nginx 剩余调用方 | `ngx_http_alloc_large_header_buffer` 的缓冲区搬移、`process_connection`、unique header 检查接到纯模型 | T3、T5、T7 的人工核对项 |
| HAProxy、curl 的桥接 | 把已有 VST 结论桥接到 `theories/` 中的函数模型；HAProxy 主解析器补上入口与收尾 | 代码层证明的未接部分 |
| `base_aligned8` | 从分配器合同推出对齐，或把它写成单元的显式前提 | VST 参数假设 |

## 3. 扩大理论覆盖

| 方向 | 内容 | 对应义务 |
| --- | --- | --- |
| 定义的现实充分性 | 说明 SD v1.0 的数学性质为什么能代表现实中的请求走私（DA 的下一步） | O2 |
| 执行语义 ES-R | 反向可达性 O-a′：每个 `H1Rep` 历史都能由执行产生（已排期，下一阶段） | O-a′ |
| 执行语义（之后） | 加入后端响应；同一连接上的重试；连接池；不可信或延迟的观察信息 | O4、O10 |
| H2 实际来源 | 定义 H2 读方内部的数据来源，与 `Assigned` 比较 | O-e |
| 协议面缺口 | 按 [`modeling-gaps.md`](modeling-gaps.md)「建议的推进顺序」：带偏差的发送器、`BodyDev`、连接级 profile 与时间、Expect、降级的正面定理 | 模型范围 |
| 证明与证伪 PF-III | 模型安全迁移到真实系统的条件：过近似与欠近似分别保持 Safe 与 Violation；候选模型集合上的三值结论；把 SD、Profile 的已有结论与见证套进 PF 的框架，区分 Violation 意义的证伪与只有 ¬Safe 的结论 | O9、闭源 Profile 的结论强度 |
| Profile 开放问题 | 可变 profile 下最小参考的存在条件、比 `Compatible` 弱的组合条件、受限部署域上的 `AcceptBound` | [`profile-research-summary.md`](profile-research-summary.md) 第 10 节 |

## 4. 非目标

- 对任意真实闭源产品的无条件保证。
- 在真实软件或真实环境中复现走私或其他漏洞，以及为此搭建实验环境。
- 改动已冻结的定义（Profile v1、v2，SD v1.0）。新结论只新增。
