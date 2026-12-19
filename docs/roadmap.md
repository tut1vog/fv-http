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
| 定义充分性 DA（DA01–DA80） | 已闭合，进入维护状态，不开启 DA81；剩余义务：O2.3（按来源开放）、O2.4（部分成立，关联 O11）、O2-r（外部审阅）、O-a′（转入 ES）、O-d 与 O-e（延后）。只有新的定义争议、外部审阅反馈或其他分支发现基本假设不成立时才重新开启 | [`da-external-v2.md`](da-external-v2.md) 第 10 节 |
| 执行语义 ES（ES01–ES60） | ES-I 到 ES-IV-B 完成 | [`execution-semantics-v6.md`](execution-semantics-v6.md) |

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
| 定义的现实充分性 | DA61–DA80 已给出文献读法、条件对应与审阅规范；剩下的是按 [`da-external-v2.md`](da-external-v2.md) 第 8 节做专家审阅 | O2-r |
| 执行语义 ES-IV-C | 加入后端响应；研究 `SafeRetry` 的可观察性与可实现性；同一连接上的重试；连接池 | O4、O10 |
| H2 实际来源 | 定义 H2 读方内部的数据来源，与 `Assigned` 比较 | O-e |
| 协议面缺口 | 按 [`modeling-gaps.md`](modeling-gaps.md)「建议的推进顺序」：带偏差的发送器、`BodyDev`、连接级 profile 与时间、Expect、降级的正面定理 | 模型范围 |
| Profile 开放问题 | 可变 profile 下最小参考的存在条件、比 `Compatible` 弱的组合条件、受限部署域上的 `AcceptBound` | [`profile-research-summary.md`](profile-research-summary.md) 第 10 节 |

## 4. 非目标

- 对任意真实闭源产品的无条件保证。
- 在真实软件或真实环境中复现走私或其他漏洞，以及为此搭建实验环境。
- 改动已冻结的定义（Profile v1、v2，SD v1.0）。新结论只新增。
