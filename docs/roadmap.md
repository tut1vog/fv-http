# 路线图

本文列出可以继续推进的方向，按「提高已有结论的证据强度」和「扩大理论覆盖」两类组织。每一项对应 [`limitations.md`](limitations.md) 中的一条局限。这里只列方向，不承诺顺序；各研究线可以并行。

## 1. 已完成的阶段

| 研究线 | 状态 | 总结文档 |
| --- | --- | --- |
| HTTP/1.1 主规范、H2/H3、配对与降级 | 主体完成，按 `modeling-gaps.md` 继续补缺口 | [`theorems.md`](theorems.md) 附录 A |
| 闭源 Profile 研究（AA–BX） | 阶段性终点，Profile v1、v2 冻结 | [`profile-research-summary.md`](profile-research-summary.md) |
| 请求走私定义 SD（SD01–SD176） | v1.0 冻结，转入维护 | [`smuggling-theory-summary.md`](smuggling-theory-summary.md) |
| 实现闭包与调用方组合（IC、CC、CPJ、CH），合同链接（CL），统一布局（UL） | nginx HTTP/1.1 路径主体完成；8 条移植内调用边中 5 条已链接（UL 完成 CL03、CL07a） | [`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md) |
| nginx 代码层证明移植 | 完成，fv-http 不再依赖 fv-nginx | [`nginx-port.md`](nginx-port.md) |
| 定义充分性 DA（DA01–DA80） | 已闭合，进入维护状态，不开启 DA81；剩余义务：O2.3（按来源开放）、O2.4（部分成立，关联 O11）、O2-r（外部审阅）、O-a′（主问题已在 ES v9 分层解决，余项留在 ES）、O-d 与 O-e（延后）。只有新的定义争议、外部审阅反馈或其他分支发现基本假设不成立时才重新开启 | [`da-external-v2.md`](da-external-v2.md) 第 10 节 |
| 证明与证伪 PF（PF01–PF80） | PF-I（对偶、判定器、三值结果）、PF-II（证明义务与诊断信息）、PF-III（一致性与非空性）、PF-IV（模型到系统的迁移）、PF-V（Profile 证据与安全保证）、PF-VI / PA-I（证明保证的统一表示）、PF-VII / PA-II（具体定理的保证审计）、PF-VIII（统一与闭合）完成，分支闭合 | [`pf-v1.md`](pf-v1.md) 到 [`pf-v8.md`](pf-v8.md) |
| 执行语义 ES（ES01–ES130） | ES-I 到 ES-IV-D、ES-R-I、ES-V-A 到 ES-V-D 完成：异步、中止关闭、重试，观察能力与最大可靠重试策略的可执行精确刻画；HTTP/1.1 历史的反向可达性（O-a′）按层级解决；有限连接池的组合定理；有限槽位资源模型到逻辑连接池的精化与安全性质迁移；多客户端共享持久连接的逐客户端来源与顺序；共享客户端与有限资源池的统一模型，两条精化路径观察一致，安全性质由已有模型联合迁移 | [`execution-semantics-v8.md`](execution-semantics-v8.md) 到 [`execution-semantics-v13.md`](execution-semantics-v13.md) |
| 统一不变量框架 INV（INV01–INV20） | INV-I、INV-II 完成：归纳、组合、辅助与相对归纳、历史与事件、带停顿与多步的模拟迁移；不变量分类、依赖与同步归纳；模拟复合；多投影联合迁移与观察相容；`PStep`、`QStep`、共享连接模型、统一模型已接入 | [`inv-v1.md`](inv-v1.md)、[`inv-v2.md`](inv-v2.md) |
<<<<<<< HEAD
| 互操作语言 IL（IL01–IL50） | IL-I 完成：接收者族、Weak/Strong/Persistent 三层、包含与严格性、最大性与唯一性、族反单调性与 Galois 连接、接入 `Refine.compose`。IL-II 完成：字节语言、前缀码与唯一可解码（两条证明）、层分离、Persistent 可实现性 ⇔ 非空观察一致前缀码（函数关系、有限语言的可计算构造；无限语言给出充分条件）。IL-III-A 完成：在线解码器模型、分块不变性与输出单调性、零前瞻的在线可实现性；有限语言在线 ⇔ 离线 ⇔ 非空观察一致前缀码。IL-III-B 完成：精确码表的必要性与任意语言的在线刻画；有限构造的缓存不变式、缓存与状态上界、显式有限载体、即时拒绝；识别、帧、观察、存储的分离见证。IL-III-C 完成：带观察的剩余等价、同状态 ⇒ 剩余等价、任意正确解码器的状态下界、剩余表构造与最小性、状态压缩实例 | [`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md)、[`il-v5.md`](il-v5.md) |
| 意图保持 IP（IP01–IP30） | IP-I ✅（抽象基础：解释、观察者、三种保持、组合、精化、与 SD 的关系）、IP-II-A ✅（二元观察者组合与语义关联：联合观察、矩形闭包、单侧条件、提升的充要条件）、IP-II-B ✅（有限观察者族的完整刻画：族提升 ⇔ 两两细，整体独立的必要性与边界） | [`ip-v1.md`](ip-v1.md)、[`ip-v2.md`](ip-v2.md)、[`ip-v3.md`](ip-v3.md) |
=======
| 互操作语言 IL（IL01–IL40） | IL-I 完成：接收者族、Weak/Strong/Persistent 三层、包含与严格性、最大性与唯一性、族反单调性与 Galois 连接、接入 `Refine.compose`。IL-II 完成：字节语言、前缀码与唯一可解码（两条证明）、层分离、Persistent 可实现性 ⇔ 非空观察一致前缀码（函数关系、有限语言的可计算构造；无限语言给出充分条件）。IL-III-A 完成：在线解码器模型、分块不变性与输出单调性、零前瞻的在线可实现性；有限语言在线 ⇔ 离线 ⇔ 非空观察一致前缀码。IL-III-B 完成：精确码表的必要性与任意语言的在线刻画；有限构造的缓存不变式、缓存与状态上界、显式有限载体、即时拒绝；识别、帧、观察、存储的分离见证 | [`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md) |
| 意图保持 IP（IP01–IP40） | IP-I ✅（抽象基础：解释、观察者、三种保持、组合、精化、与 SD 的关系）、IP-II-A ✅（二元观察者组合与语义关联：联合观察、矩形闭包、单侧条件、提升的充要条件）、IP-II-B ✅（有限观察者族的完整刻画：族提升 ⇔ 两两细，整体独立的必要性与边界）、IP-III-A ✅（非对称提升与相对矩形闭包：可靠性提升 ⇔ 相对矩形，无需独立性；独立时 ⇔ 族矩形；完备性对偶在目标侧） | [`ip-v1.md`](ip-v1.md)、[`ip-v2.md`](ip-v2.md)、[`ip-v3.md`](ip-v3.md)、[`ip-v4.md`](ip-v4.md) |
>>>>>>> origin/main

## 2. 提高证据强度

| 方向 | 内容 | 消去的局限 |
| --- | --- | --- |
| 被调方合同的蕴含 | CL 已连接 3 条；UL 定下最终布局 `ngx_http_shim.h`，完成 CL03 与 CL07a（L2，CL07a 含两个单元事件类型的对应与共享复合环境 `ShimEnv`，`impl-closure.md` CL、UL 节）；头部处理与 `parse_header_line` 迁移到最终布局，CL04 提到 L2。下一步：重述头部处理单元的 read 合同完成 CL07b，alloc 合同改为逐字段后完成 CL08a/b（UL06、UL07），再把 CL05 提到 L2（UL08）；随后做程序级链接（L3，`semax_prog`/VSU，义务见 `impl-closure.md` L3 义务清单） | 67 条被调方合同假设中的一部分；CH 的单元间字段对应 |
| 工具链统一 | VST 支持 Rocq 9.3 后，纯模型只编译一次，VST 结论与桥接定理在同一次内核检查中连接 | 两个工具链 |
| nginx 剩余调用方 | `ngx_http_alloc_large_header_buffer` 的缓冲区搬移、`process_connection`、unique header 检查接到纯模型 | T3、T5、T7 的人工核对项 |
| HAProxy、curl 的桥接 | 把已有 VST 结论桥接到 `theories/` 中的函数模型；HAProxy 主解析器补上入口与收尾 | 代码层证明的未接部分 |
| `base_aligned8` | 从分配器合同推出对齐，或把它写成单元的显式前提 | VST 参数假设 |

## 3. 扩大理论覆盖

| 方向 | 内容 | 对应义务 |
| --- | --- | --- |
| 定义的现实充分性 | DA61–DA80 已给出文献读法、条件对应与审阅规范；剩下的是按 [`da-external-v2.md`](da-external-v2.md) 第 8 节做专家审阅 | O2-r |
| 执行语义 ES-R 的余项 | RFC 参考模型可达历史的精确刻画；正方向前提（不写空请求）与 O2 完备性前提 `AccAll` 的最弱形式 | O-a′ 余项（[`execution-semantics-v9.md`](execution-semantics-v9.md) 第 9 节） |
| 执行语义 ES-VI 到 ES-VII | 响应方向的归属与请求响应对应；同一槽位跨代次的顺序；资源模型的反向模拟与有界缓冲；中止与重试进入连接池；并发与多路复用；实现调度精化 | O10 |
| 统一不变量框架 INV-III | 跨模型不变量体系；其余 ES 模型接入；反向模拟与双模拟 | — |
| 执行语义（之后） | 加入后端响应；同一连接上的重试；连接池；不可信或延迟的观察信息 | O4、O10 |
| H2 实际来源 | 定义 H2 读方内部的数据来源，与 `Assigned` 比较 | O-e |
| 协议面缺口 | 按 [`modeling-gaps.md`](modeling-gaps.md)「建议的推进顺序」：带偏差的发送器、`BodyDev`、连接级 profile 与时间、Expect、降级的正面定理 | 模型范围 |
| 证明与证伪 PF（闭合后） | 不再开启新轮次；只有其他分支或外部审阅发现实质性理论缺口时重新开启。留下的外部义务：SD 定义充分性的专家审阅（O2-r）、SD 主张的非空见证、llhttp 与 HAProxy 逐点精化的证据、有限测试之外的合同证据；五维可信基可作为其他分支的审计标准 | O2-r、O9 |
<<<<<<< HEAD
| 互操作语言 IL-III-D 到 IL-V | IL-III-D：离线可计算性与在线能力的差异；剩余类有界与可计算剩余表之间的缺口、一般语言的即时拒绝、观察值的表示大小。IL-IV：具体 RFC profile 族的独立语言刻画。IL-V：与 `ESObsDec.AccAll`、SD 接收者合同的连接；扩大观察范围（Host、其他字段） | IL-II 留下的开放问题 |
| 意图保持 IP-III | 授权改写与非对称意图保持：偏序观察者、授权改写字段时的关联保持 | [`ip-v2.md`](ip-v2.md) 第 14 节、[`ip-v3.md`](ip-v3.md) 第 15 节 |
| 意图保持 IP-IV | 多消息意图保持与 SD 边界理论：一对多、多对一转换，与 `CommitSemIntegrity` 边界部分的关系 | [`ip-v1.md`](ip-v1.md) 第 13 节 |
| 意图保持 IP-V | H2/H3→H1 协议转换的形式化实例：伪首部、字段与正文的解释，区分可靠与精确保持 | [`ip-v1.md`](ip-v1.md) 第 13 节 |
| 意图保持 IP-VI | 与主线完整性定理的统一及理论闭合 | — |
=======
| 互操作语言 IL-III-C 到 IL-V | IL-III-C：最小状态数、哪些无限语言有有限状态实现、一般语言的即时拒绝、观察值的表示大小。IL-IV：具体 RFC profile 族的独立语言刻画。IL-V：与 `ESObsDec.AccAll`、SD 接收者合同的连接；扩大观察范围（Host、其他字段） | IL-II 留下的开放问题 |
| 意图保持 IP-III-B | 授权改写与语义关联：允许改写的字段集合、改写字段与其余字段之间的关联保持、偏序观察者 | [`ip-v4.md`](ip-v4.md) 第 14 节 |
| 意图保持 IP-IV | 多消息意图保持与边界理论：一对多、多对一转换，与 `CommitSemIntegrity` 边界部分的关系 | [`ip-v1.md`](ip-v1.md) 第 13 节 |
| 意图保持 IP-V | HTTP 协议转换实例化（H2/H3→H1）：伪首部、字段与正文的解释，区分可靠与精确保持 | [`ip-v1.md`](ip-v1.md) 第 13 节 |
| 意图保持 IP-VI | 与主线完整性定理的统一及理论闭合（统一与闭合） | — |
>>>>>>> origin/main
| Profile 开放问题 | 可变 profile 下最小参考的存在条件、比 `Compatible` 弱的组合条件、受限部署域上的 `AcceptBound` | [`profile-research-summary.md`](profile-research-summary.md) 第 10 节 |

## 4. 非目标

- 对任意真实闭源产品的无条件保证。
- 在真实软件或真实环境中复现走私或其他漏洞，以及为此搭建实验环境。
- 改动已冻结的定义（Profile v1、v2，SD v1.0）。新结论只新增。
