# 路线图

本文列出可以继续推进的方向，按「提高已有结论的证据强度」和「扩大理论覆盖」两类组织。每一项对应 [`limitations.md`](limitations.md) 中的一条局限。这里只列方向，不承诺顺序；各研究线可以并行。

## 1. 已完成的阶段

| 研究线 | 状态 | 总结文档 |
| --- | --- | --- |
| HTTP/1.1 主规范、H2/H3、配对与降级 | 主体完成，按 `modeling-gaps.md` 继续补缺口 | [`theorems.md`](theorems.md) 附录 A |
| 闭源 Profile 研究（AA–BX） | 阶段性终点，Profile v1、v2 冻结 | [`profile-research-summary.md`](profile-research-summary.md) |
| 请求走私定义 SD（SD01–SD176） | v1.0 冻结，转入维护 | [`smuggling-theory-summary.md`](smuggling-theory-summary.md) |
| 实现闭包与调用方组合（IC、CC、CPJ、CH），合同链接（CL），统一布局（UL） | nginx HTTP/1.1 路径主体完成；8 条移植内调用边中 4 条已链接（UL 试点完成 CL03） | [`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md) |
| nginx 代码层证明移植 | 完成，fv-http 不再依赖 fv-nginx | [`nginx-port.md`](nginx-port.md) |
| 定义充分性 DA（DA01–DA80） | 已闭合，进入维护状态，不开启 DA81；剩余义务：O2.3（按来源开放）、O2.4（部分成立，关联 O11）、O2-r（外部审阅）、O-a′（主问题已在 ES v9 分层解决，余项留在 ES）、O-d 与 O-e（延后）。只有新的定义争议、外部审阅反馈或其他分支发现基本假设不成立时才重新开启 | [`da-external-v2.md`](da-external-v2.md) 第 10 节 |
| 证明与证伪 PF（PF01–PF60） | PF-I（对偶、判定器、三值结果）、PF-II（证明义务与诊断信息）、PF-III（一致性与非空性）、PF-IV（模型到系统的迁移）、PF-V（Profile 证据与安全保证）、PF-VI / PA-I（证明保证的统一表示）完成 | [`pf-v1.md`](pf-v1.md) 到 [`pf-v6.md`](pf-v6.md) |
| 执行语义 ES（ES01–ES110） | ES-I 到 ES-IV-D、ES-R-I、ES-V-A、ES-V-B 完成：异步、中止关闭、重试，观察能力与最大可靠重试策略的可执行精确刻画；HTTP/1.1 历史的反向可达性（O-a′）按层级解决；有限连接池的组合定理；有限槽位资源模型到逻辑连接池的精化与安全性质迁移 | [`execution-semantics-v8.md`](execution-semantics-v8.md)、[`execution-semantics-v9.md`](execution-semantics-v9.md)、[`execution-semantics-v10.md`](execution-semantics-v10.md)、[`execution-semantics-v11.md`](execution-semantics-v11.md) |
| 证明与证伪 PF（PF01–PF40） | PF-I（对偶、判定器、三值结果）、PF-II（证明义务与诊断信息）、PF-III（一致性与非空性）、PF-IV（模型到系统的迁移）完成 | [`pf-v1.md`](pf-v1.md) 到 [`pf-v4.md`](pf-v4.md) |
| 意图保持 IP（IP01–IP10） | IP-I（抽象基础：解释、观察者、三种保持、组合、精化、与 SD 的关系）完成 | [`ip-v1.md`](ip-v1.md) |
| 执行语义 ES（ES01–ES100） | ES-I 到 ES-IV-D、ES-R-I、ES-V-A 完成：异步、中止关闭、重试，观察能力与最大可靠重试策略的可执行精确刻画；HTTP/1.1 历史的反向可达性（O-a′）按层级解决；有限连接池的组合定理 | [`execution-semantics-v8.md`](execution-semantics-v8.md)、[`execution-semantics-v9.md`](execution-semantics-v9.md)、[`execution-semantics-v10.md`](execution-semantics-v10.md) |

## 2. 提高证据强度

| 方向 | 内容 | 消去的局限 |
| --- | --- | --- |
| 被调方合同的蕴含 | CL 已连接 3 条，UL 试点在统一的请求行 shim 上完成 CL03（L2，`impl-closure.md` CL、UL 节）。下一步：把共享 shim 扩到 `read_request_header`、`alloc_large_header_buffer` 所用字段的并集，迁移 CL07a/b、CL08a/b（UL06、UL07），再把 CL04、CL05 提到 L2（UL08）；随后做程序级链接（L3，`semax_prog`/VSU） | 67 条被调方合同假设中的一部分；CH 的单元间字段对应 |
| 工具链统一 | VST 支持 Rocq 9.3 后，纯模型只编译一次，VST 结论与桥接定理在同一次内核检查中连接 | 两个工具链 |
| nginx 剩余调用方 | `ngx_http_alloc_large_header_buffer` 的缓冲区搬移、`process_connection`、unique header 检查接到纯模型 | T3、T5、T7 的人工核对项 |
| HAProxy、curl 的桥接 | 把已有 VST 结论桥接到 `theories/` 中的函数模型；HAProxy 主解析器补上入口与收尾 | 代码层证明的未接部分 |
| `base_aligned8` | 从分配器合同推出对齐，或把它写成单元的显式前提 | VST 参数假设 |

## 3. 扩大理论覆盖

| 方向 | 内容 | 对应义务 |
| --- | --- | --- |
| 定义的现实充分性 | DA61–DA80 已给出文献读法、条件对应与审阅规范；剩下的是按 [`da-external-v2.md`](da-external-v2.md) 第 8 节做专家审阅 | O2-r |
| 执行语义 ES-R 的余项 | RFC 参考模型可达历史的精确刻画；正方向前提（不写空请求）与 O2 完备性前提 `AccAll` 的最弱形式 | O-a′ 余项（[`execution-semantics-v9.md`](execution-semantics-v9.md) 第 9 节） |
| 执行语义 ES-V-C 到 ES-VII | 持久连接复用与跨客户端连接共享（下一阶段）；资源模型的反向模拟与有界缓冲；中止与重试进入连接池；并发与多路复用；实现调度精化 | O10 |
| 执行语义（之后） | 加入后端响应；同一连接上的重试；连接池；不可信或延迟的观察信息 | O4、O10 |
| H2 实际来源 | 定义 H2 读方内部的数据来源，与 `Assigned` 比较 | O-e |
| 协议面缺口 | 按 [`modeling-gaps.md`](modeling-gaps.md)「建议的推进顺序」：带偏差的发送器、`BodyDev`、连接级 profile 与时间、Expect、降级的正面定理 | 模型范围 |
| 证明与证伪 PF-VII / PA-II、PF-VIII | PF-VII：对具体 HTTP 定理做保证审计，逐条给出 `PFAssure.Report` 格式的报告（主张、范围、逻辑假设、精化、外部假设、非空、迁移、剩余义务、最终保证），把 SD、Profile、ES 的已有结论与见证套进 PF 框架，区分 Violation 意义的证伪与只有 ¬Safe 的结论；PF-VIII：统一与闭合，包括迁移条件在 ES 历史表示上的实例化与解析层性质经 Profile v2 扩展契约的迁移 | O9、闭源 Profile 的结论强度 |
| 证明与证伪 PF-VI | 统一理论与阶段闭合；把迁移条件实例化到 ES 的历史表示（过近似与精确表示）；把 SD、Profile 的已有结论与见证套进 PF 的框架，区分 Violation 意义的证伪与只有 ¬Safe 的结论；解析层性质经 Profile v2 扩展契约的迁移 | O9、闭源 Profile 的结论强度 |
| 证明与证伪 PF-V、PF-VI | 把 PF-IV 的迁移条件实例化到 ES 的历史表示（过近似与精确表示）和 Profile 的候选集合；候选模型集合上的三值结论；把 SD、Profile 的已有结论与见证套进 PF 的框架，区分 Violation 意义的证伪与只有 ¬Safe 的结论；与 Profile 证据体系衔接（PF-V）；PF-VI 统一理论与阶段闭合 | O9、闭源 Profile 的结论强度 |
| 意图保持 IP-II | 在 H2→H1、H3→H1 翻译模型上定义解释并证明或否定 IP；多消息转换与边界部分的关系；允许授权改写的偏序观察者；中间消息解释分歧与走私的形式关系 | [`ip-v1.md`](ip-v1.md) 第 13 节 |
| Profile 开放问题 | 可变 profile 下最小参考的存在条件、比 `Compatible` 弱的组合条件、受限部署域上的 `AcceptBound` | [`profile-research-summary.md`](profile-research-summary.md) 第 10 节 |

## 4. 非目标

- 对任意真实闭源产品的无条件保证。
- 在真实软件或真实环境中复现走私或其他漏洞，以及为此搭建实验环境。
- 改动已冻结的定义（Profile v1、v2，SD v1.0）。新结论只新增。
