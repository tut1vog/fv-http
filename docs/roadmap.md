# 路线图

本文列出可以继续推进的方向，按「提高已有结论的证据强度」和「扩大理论覆盖」两类组织。每一项对应 [`limitations.md`](limitations.md) 中的一条局限。这里只列方向，不承诺顺序；各研究线可以并行。

## 1. 已完成的阶段

| 研究线 | 状态 | 总结文档 |
| --- | --- | --- |
| HTTP/1.1 主规范、H2/H3、配对与降级 | 主体完成，按 `modeling-gaps.md` 继续补缺口 | [`theorems.md`](theorems.md) 附录 A |
| 闭源 Profile 研究（AA–BX） | 阶段性终点，Profile v1、v2 冻结 | [`profile-research-summary.md`](profile-research-summary.md) |
| 请求走私定义 SD（SD01–SD176） | v1.0 冻结，转入维护 | [`smuggling-theory-summary.md`](smuggling-theory-summary.md) |
| 实现闭包与调用方组合（IC、CC、CPJ、CH），合同链接（CL），统一布局（UL） | nginx HTTP/1.1 路径主体完成；8 条移植内调用边中 6 条已链接（UL 完成 CL03、CL07a，CL2 完成 CL07b） | [`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md) |
| nginx 代码层证明移植 | 完成，fv-http 不再依赖 fv-nginx | [`nginx-port.md`](nginx-port.md) |
| 定义充分性 DA（DA01–DA80） | 已闭合，进入维护状态，不开启 DA81；剩余义务：O2.3（按来源开放）、O2.4（部分成立，关联 O11）、O2-r（外部审阅）、O-a′（主问题已在 ES v9 分层解决，余项留在 ES）、O-d 与 O-e（延后）。只有新的定义争议、外部审阅反馈或其他分支发现基本假设不成立时才重新开启 | [`da-external-v2.md`](da-external-v2.md) 第 10 节 |
| 证明与证伪 PF（PF01–PF80） | PF-I（对偶、判定器、三值结果）、PF-II（证明义务与诊断信息）、PF-III（一致性与非空性）、PF-IV（模型到系统的迁移）、PF-V（Profile 证据与安全保证）、PF-VI / PA-I（证明保证的统一表示）、PF-VII / PA-II（具体定理的保证审计）、PF-VIII（统一与闭合）完成，分支闭合 | [`pf-v1.md`](pf-v1.md) 到 [`pf-v8.md`](pf-v8.md) |
| 执行语义 ES（ES01–ES260） | ES-I 到 ES-IV-D、ES-R-I、ES-V-A 到 ES-V-I、ES-VI-A 到 ES-VI-E1-B 完成：异步、中止关闭、重试，观察能力与最大可靠重试策略的可执行精确刻画；HTTP/1.1 历史的反向可达性（O-a′）按层级解决；有限连接池的组合定理；有限槽位资源模型到逻辑连接池的精化与安全性质迁移；多客户端共享持久连接的逐客户端来源与顺序；共享客户端与有限资源池的统一模型，两条精化路径观察一致，安全性质由已有模型联合迁移；统一模型上的请求响应对应：交付目标与请求来源一致、最终响应唯一、同一（槽位，代次）上按请求顺序交付，ImplRR 是其特例；独立于前端队列的后端生成来源，交付的响应恰有一个由交付目标发出的生成来源请求；响应字节流：RFC 写方与参考读方的在线分帧，读取恰好消耗一个写入，端到端归属在字节层成立；终止与未完成的交换：请求级生命周期，终止不蕴含完成，读方停止与下一状态、独立的 EOF 合同，完整 HTTP 双向实例；双向联合闭合：同一条执行上的身份映射、六状态投影、关闭、异常终止与跨代隔离，总定理 ES180；HTTP/1.1 部分暂时闭合；多路复用抽象流模型：连接代次 + Stream ID 的身份、流生命周期与 RFC 9113 状态对应、共享轨迹与单流投影、带显式前提的交换性、乱序完成的实例，总定理 ES190；终止语义：本地与远端重置、GOAWAY 与排空、在途帧不交付，执行状态与处理证据分开，证据可靠性依赖显式合同，总定理 ES200；流量控制：双层窗口、在途记账、负窗口，三种交换性与资源充足条件，总定理 ES210；帧与消息重组：三种长度、两端分开的帧级生命周期、连接级字段块独占、片段与消息体顺序、只交付完整消息，总定理 ES220；响应消息语义：`H2State` 的 CONTINUATION 修正、独立的响应合法性、经过验证的交付、分帧不变性与可实现性，总定理 ES230；请求方向帧语义与双向执行：两方向独立的解码器、字段块与窗口，共享身份与生命周期，请求方法由已验证的请求首部计算并唯一（外部 `meth` 消除），提前响应，总定理 ES240；HTTP/2 到 HTTP/1.1 跨协议联合执行（完整缓冲）：身份链由执行推出且逐环单射，方法与消息体保持，后端提交与 IP 观察量一致，无跨后端连接的全局 FIFO，总定理 ES250；与 IP 的语义桥接（单向）：读方投影与相同边界、共同域上解码一致及分离、字节级执行精化到 ES 请求接收语义、足迹等于路由、在 `ipu_h2` 同一组见证上来源与请求一致，总定理 ES260 | [`execution-semantics-v8.md`](execution-semantics-v8.md) 到 [`execution-semantics-v26.md`](execution-semantics-v26.md) |
| 统一不变量框架 INV（INV01–INV150） | INV-I 到 INV-XV 完成：归纳、组合、辅助与相对归纳、历史与事件、带停顿与多步的模拟迁移；不变量分类、依赖与同步归纳；模拟复合；多投影联合迁移与观察相容；事件对应与有限前缀上的部分匹配，保持观察的模拟与迹性质迁移；多段事件对应的复合、有限链、终止唯一与观察投影；位置与区间来源、任意链与多层终态上的至多一次、因果组合、观察模拟复合；`PStep`、`QStep`、`RStep`、`ZStep`、共享连接模型、统一模型、响应模型、生成来源模型、字节流模型已接入；义务的五个状态、终态稳定、终止传播、有限前缀上的安全与活性划分，中止关闭与字节层生命周期已接入；两阶段义务与字节层联合执行上的联合不变量，接入 ES180；HTTP/1.1 部分暂时闭合；多流联合不变量，接入 ES190；含终止原因与 GOAWAY 记录的联合不变量，接入 ES200；流量控制资源不变量，接入 ES210；帧层不变量，接入 ES220；消息语义不变量，接入 ES230；双向执行联合不变量，接入 ES240；跨协议联合身份不变量，接入 ES250；跨模型对应不变量，接入 ES260 | [`inv-v1.md`](inv-v1.md) 到 [`inv-v15.md`](inv-v15.md) |
| 互操作语言 IL（IL01–IL180，IL-F01–IL-F05） | IL-I 完成：接收者族、Weak/Strong/Persistent 三层、包含与严格性、最大性与唯一性、族反单调性与 Galois 连接、接入 `Refine.compose`。IL-II 完成：字节语言、前缀码与唯一可解码（两条证明）、层分离、Persistent 可实现性 ⇔ 非空观察一致前缀码（函数关系、有限语言的可计算构造；无限语言给出充分条件）。IL-III-A 完成：在线解码器模型、分块不变性与输出单调性、零前瞻的在线可实现性；有限语言在线 ⇔ 离线 ⇔ 非空观察一致前缀码。IL-III-B 完成：精确码表的必要性与任意语言的在线刻画；有限构造的缓存不变式、缓存与状态上界、显式有限载体、即时拒绝；识别、帧、观察、存储的分离见证。IL-III-C 完成：带观察的剩余等价、同状态 ⇒ 剩余等价、任意正确解码器的状态下界、剩余表构造与最小性、状态压缩实例。IL-III-D 完成：有限字母表上有限状态 ⇔ 剩余表、离线下闭与离线/在线分离、即时拒绝的刻画与分离、可实现性层次汇总；IL-III 结束。IL-IV-A 完成：profile 序上的接受单调性、Persistent/Strong 归约到 `strict`、Weak 归约到 `lenient`、后缀稳定性与量化消除、可执行成员判定。IL-IV-B 完成：语言投影、观测等价与 IL 不变性、发送方饱和、对象层与字节层严格性的分离、局部写出条件、投影桥、规范 Content-Length 与 chunked 片段的精确刻画。IL-IV-C1 完成：`ILp fam_spec` 的声明式充要条件（声明式层，非独立语法）、接收语言与可表示语言的区分、独立发送方字节语法及其可靠性与构造性完备性、块长一致性、声明式层的包含证明。IL-IV-C2 完成：独立接收语法（语法树、合法性、可靠性与完备性 `RecvBO = ObsReq`、无歧义）、规范性子句与 `SendBO = RecvBO ∩ Canonical`、缺口的逻辑刻画与七类穷尽独立分类、逐类见证；IL-IV-C 闭合。IL-IV-D1 完成：树检查器精确、语法树恢复及其可靠性与完备性、接收与发送语言（含 `qw_ok`）的精确码表、码性质、在线可实现性。IL-IV-D2 完成：边界与完整观察两种资源模型、任意长度规范写出族、分帧状态下界与无界不可有限状态、完整观察的指数状态下界与比特下界、五个语言中的迁移。IL-IV-D3 完成：`qwrite` 的有限表示及其可靠性、完备性与上界、`Repr` 的判定、`ILp fam_spec` 的精确码表与在线实现、`x_inc` 的可表示性与可表示语言中的可达性分类；IL-IV-D 闭合。IL-IV-E1 完成：`weak_at` 审计（关闭分支冗余）、前缀闭包、可延伸/不可延伸/注定失败三个概念及其关系、拒绝闭包、`ONeedMore` 语义、Weak 的语言论刻画、判定性归约到不可延伸性、四个解码器性质的抽象分离。IL-IV-E2-A 完成：`More`/`OutOfFuel` 审计与 fuel 充分性、以 `Req` 定义的接受语言与前缀闭包、等待的完备性、可靠性反例（未完成 Connection 值）与 `LiveP lenient` 的否定、写出上的双向判定归约、`ilw_b` 判定桥。IL-IV-E2-B 完成：构造逻辑审计、写出的头部总会结束、等待分类与 Content-Length 等待的可延伸性、`dom_len` 上的精确判定、正负证书与组合、覆盖域上的 Weak 判定定理；IL-IV-E 阶段闭合，剩余问题登记为 IL-Open-01。IL-V-A 完成：IL 与 ES 的接口审计、两个读取器投影、写出与观察桥、Strong ⇒ `AccAll`、ES 合同 ⇔ Persistent 兼容 + 稳定性、忠实 ⇔ Weak + 关闭诚实、`CompTrace` 不变式与 O2 重试结论的保持、关闭语义、假设审计。IL-V-B 完成：三种边界的审计、由接受结果构造消息结束位置、Persistent + 稳定性推出 `MsgFaithful`/`MsgStable`、执行级 `ProvFree` 与无 `BoundaryViolation`、三层比较、RFC 实例与从接收语法出发的端到端定理、完整性边界。**IL v1.0 — Frozen**，已闭合（IL-F ✅：统一入口 `theories/ILConsolidate.v`、可信基与完整性审计、总结、核心定义与主定理陈述冻结 `docs/il-v1-freeze.txt`，结论统计基线 896 条） | [`il-v1.md`](il-v1.md)、[`il-v2.md`](il-v2.md)、[`il-v3.md`](il-v3.md)、[`il-v4.md`](il-v4.md)、[`il-v5.md`](il-v5.md)、[`il-v6.md`](il-v6.md)、[`il-v7.md`](il-v7.md)、[`il-v8.md`](il-v8.md)、[`il-v9.md`](il-v9.md)、[`il-v10.md`](il-v10.md)、[`il-v11.md`](il-v11.md)、[`il-v12.md`](il-v12.md)、[`il-v13.md`](il-v13.md)、[`il-v14.md`](il-v14.md)、[`il-v15.md`](il-v15.md)、[`il-v16.md`](il-v16.md)、[`il-v17.md`](il-v17.md)、[`il-v18.md`](il-v18.md)、[`il-v19.md`](il-v19.md)、[`interoperability-language-summary.md`](interoperability-language-summary.md) |
| 意图保持 IP（IP01–IP120） | **IP v1.0 — Frozen**，已闭合，不再开启新轮次（IP-VI-B ✅：理论总结、信息损失表、假设审计、开放问题登记与主线交接、按文件哈希冻结 `docs/ip-v1-freeze.txt`，证明统计基线 1139 条）。IP-I ✅（抽象基础：解释、观察者、三种保持、组合、精化、与 SD 的关系）、IP-II-A ✅（二元观察者组合与语义关联：联合观察、矩形闭包、单侧条件、提升的充要条件）、IP-II-B ✅（有限观察者族的完整刻画：族提升 ⇔ 两两细，整体独立的必要性与边界）、IP-III-A ✅（非对称提升与相对矩形闭包：可靠性提升 ⇔ 相对矩形，无需独立性；独立时 ⇔ 族矩形；完备性对偶在目标侧）、IP-III-B ✅（授权改写与语义关联：受保护族与可改写族、授权可靠/完备/精确、恒等授权退化、受保护维度保持、逐字段授权提升 ⇔ 族矩形、关系复合与传递性、与 SD 的 `HopSpec`/`Conforms`/`seq`/`EConf` 的对应）、IP-IV-A ✅（多消息意图与消息身份：出现位置、序列解释、归属关系；来源存在/唯一/排他/覆盖互相独立；构造性计数定理；双射与保序 ⇒ 恒等；内容授权与数量互不蕴含；关系层与序列层的桥接）、IP-IV-B ✅（SD 边界定义与多消息 IP 的形式对应：三元归属与二元投影的信息损失；`E2EOrigin` 是共享见证形式；`E2EExclusive` ⇔ `OExcl`；`CommitSemIntegrity` ⇔ `SeqCSI⁺`；`RequestIntegrity` ⇔ `Exclusive` ∧ `SeqRI`，`WellAnchored` 下 ⇔ `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn`；带身份意图上的授权可靠性统一内容、存在与有效性）、IP-IV-C ✅（多跳归属与精确组合：二元归属复合的结合律与有界恒等律，逐性质封闭条件；`SDTransMulti.Path` 恰是 IP 多跳路径，`OwnerFaithful` 下等于 `srcN`；n 跳的路径投影损失；实际中间消息 ⊊ 关系复合 ⊊ `seq`；逐段 `SeqRI` 与逐跳 `RequestIntegrity` 的组合及一致性条件；端到端不给出逐跳）、IP-IV-D ✅（资源敏感的意图保持与统一表达：单射见证的授权可靠性 `LinearSound`；陷阱与唯一性/目标有效下的精确等价；`WellAnchored` 下 `RequestIntegrity` ⇔ `LinearSound`，前提极小；不要 `WellAnchored` 时 ⇔ 锚点匹配 ∧ 双重唯一 ∧ `LinearSound`；完备、精确与 `Bij`/`IdPres`；顺序组合；多重集包含 = 忘掉归属的线性可靠，不表达身份）、IP-V-A ✅（H2/H3→H1 联合执行实例化：主线链级完整性 ⇒ 实际复合归属上的 `LinearSound (EConf Dec (chain_spec …))`，`ChainIntegrity3` ⇔ 边界 ∧ `LinearSound` ∧ 迹性质；计数、来源不复用、单一见证；非空实例；范围限于归属与授权内容两层）、IP-V-B ✅（HTTP 字段语义与授权策略审计：`Preserve k` = 方法、目标、正文、保留名字规范化值的投影观察者之交，名字族不可有限化；`req_sim` 是有序投影的核；`ngx_spec`/`mid_spec`/`sim_spec` 的 `AFixes` 判定；具体 nginx 组合策略下的最终字段保证与共享见证；语义覆盖表；组合策略的成帧缺口）、IP-VI-A ✅（精确组合与联合执行统一：`chain_conforms` 的依赖审计、逐跳精确组合 `XEConf` 对 `chain_spec` 的保守性与严格性、成帧不变量、主线联合执行在相同前提下满足精确策略、最终提交成帧一致、与 `ChainIntegrity3` 的统一定理） | [`intent-preservation-summary.md`](intent-preservation-summary.md)；[`ip-v1.md`](ip-v1.md)、[`ip-v2.md`](ip-v2.md)、[`ip-v3.md`](ip-v3.md)、[`ip-v4.md`](ip-v4.md)、[`ip-v5.md`](ip-v5.md)、[`ip-v6.md`](ip-v6.md)、[`ip-v7.md`](ip-v7.md)、[`ip-v8.md`](ip-v8.md)、[`ip-v9.md`](ip-v9.md)、[`ip-v10.md`](ip-v10.md)、[`ip-v11.md`](ip-v11.md)、[`ip-v12.md`](ip-v12.md) |
| 独立评价 EV（EV01–EV10） | EV-I 完成：冻结的研究协议、独立事实基准（5 个公开历史案例，24 条事实）、RFC 正常行为对照与 DA78 既有样本、19 条主张的两维评价（事实符合程度与知识创新程度）、修复声明与形式化保证的对照、五维可信基登记、`make check-ev`。结论：SUPPORTED 5、REFUTED 2（均为厂商修复声明，由厂商更正反驳）、UNKNOWN 10、OUT_OF_SCOPE 2；没有 THEORETICAL 或 EMPIRICAL | [`ev-v1.md`](ev-v1.md) |
| 修复保证 EV-II（EV11–EV20，EV-F01、EV-F02） | 完成：修复声明分四类（厂商声明中没有系统保证类）；六个修复规约对到 SD/ES/IP 性质；被引用定理逐条登记范围；R1–R4 四层评价（R2 `CONDITIONAL` 3、`UNKNOWN` 3；R3 无 `CONDITIONAL`；R4 全 `NONE`）；三项非空性审计；组合与实现证据；增量价值（`FORMALIZED` 2、`EXPLANATORY` 4）。EV-F01：来源与主张逐条冻结、轮次主张快照、改写须出新版本；EV-F02：四维独立性分级。30 个变异测试 | [`ev-v2.md`](ev-v2.md) |

## 2. 提高证据强度

| 方向 | 内容 | 消去的局限 |
| --- | --- | --- |
| 被调方合同的蕴含 | CL 已连接 3 条；UL 定下最终布局 `ngx_http_shim.h`，完成 CL03 与 CL07a（L2，CL07a 含两个单元事件类型的对应与共享复合环境 `ShimEnv`，`impl-closure.md` CL、UL 节）；头部处理与 `parse_header_line` 迁移到最终布局，CL04 提到 L2；修正 CL07a：被调方字符串字面量与调用方同名，使实例化前置条件不可满足，已改为具名数组。CL07b 原先保留 A（调用方合同表达不了被调方的前置条件），CL2-06/07 扩充头部处理单元的合同（`conn_rep` 固定连接字段并持有 recv 句柄 `RF`，帧中的 `RX`，记录以 `|==>` 更新）后连接到 L2（`LinkReadHeaderB`）。alloc 单元迁到最终布局、合同逐字段（UL07），CL08a/b 需扩充调用方的请求表示，义务已登记。`parse_chunked` 与请求体 chunked 过滤器单元迁到最终布局，CL05 提到 L2（UL08）；已连接的边都是 L2。CL2（合同闭合与非空真性）：8 条边的两个单元程序都由 CompCert 的 `link` 机器检查（CL2-02，同名全局、私有符号、结构体一致；能发现 UL06 修正前的冲突），由此找出并修正头部处理单元引用 `parse_header_line` 私有符号的问题。CL2-01 把每条 L2 边调用点处的资源分成全局量、外部全局量、经指针交给的对象、抽象谓词四类；CL2-03 对全局量给出机器见证（链接后程序的初始全局量推出它们，逐字节一致），可满足性矩阵由 CI 检查。下一步：按义务扩充请求行单元的 `REQ` 连接 CL08a（CL2-04、CL2-05），CL08b（CL2-08）需要先给 `request_length` 建跨缓冲区的预算（随 `hc->nbusy` 递减），暂保留 A；程序级链接（L3，`semax_prog`/VSU）放在 CL2 之后 | 67 条被调方合同假设中的一部分；CH 的单元间字段对应 |
| 工具链统一 | VST 支持 Rocq 9.3 后，纯模型只编译一次，VST 结论与桥接定理在同一次内核检查中连接 | 两个工具链 |
| nginx 剩余调用方 | `ngx_http_alloc_large_header_buffer` 的缓冲区搬移、`process_connection`、unique header 检查接到纯模型 | T3、T5、T7 的人工核对项 |
| HAProxy、curl 的桥接 | 把已有 VST 结论桥接到 `theories/` 中的函数模型；HAProxy 主解析器补上入口与收尾 | 代码层证明的未接部分 |
| `base_aligned8` | 从分配器合同推出对齐，或把它写成单元的显式前提 | VST 参数假设 |

## 3. 扩大理论覆盖

| 方向 | 内容 | 对应义务 |
| --- | --- | --- |
| 定义的现实充分性 | DA61–DA80 已给出文献读法、条件对应与审阅规范；剩下的是按 [`da-external-v2.md`](da-external-v2.md) 第 8 节做专家审阅 | O2-r |
| 安全原则关系 EV-III（EV21–EV30，EV-F03、EV-F04） | 完成：外部知识基准（8 条原则、7 条已知关系，5 条数学陈述）；14 项代表性定理的对应审计、等价/蕴含/独立性评价与文献优先性检索；N0 1、N1 3、N2 7、N3 1（`req_unique` 跨 RFC 选项的边界一致）、内部 2、N4 0。EV-F03：定理范围、修复条目、贡献逐条冻结；EV-F04：R2、R3、R4 分别评价，系统保证由 min 组合。48 个变异测试与 1 个验收测试 | [`ev-v3.md`](ev-v3.md) |
| 实现保证 EV-IV（EV31–EV40，EV-F05、EV-F06） | 完成：冻结 nginx 1.31.10、T9 配置、源码范围与可信基；七层矩阵与十条依赖边；组合定理依赖纯函数模型（经七条桥接定理），与 VST 只经共享源文件相连；VST 前置条件与主定理前提未在同一实例上联合满足；R3a CONDITIONAL、R3b UNKNOWN、R3c CONDITIONAL、R3d UNKNOWN，R3 = UNKNOWN；部署 NONE。EV-F05：lean-http1 源码审阅，CT-12.2 收窄；EV-F06：R3 四维拆分。60 个变异测试与 1 个验收测试 | [`ev-v4.md`](ev-v4.md) |
| 增量研究价值 EV-V（EV41–EV50，EV-F07、EV-F08） | 完成：回顾性对照（B0 文献、B1 工程、B2 形式化）八个问题，B2 相对 B1：候选理论 1、解释 3、条件保证 2、否定 1、无增量 1；否定登记 6 条、成本 11 项（2 项 UNKNOWN）。EV-F07：R3 证据带类型，一项证据只服务一个维度，维度不高于底层证据；EV-F08：impl_no_smuggle 等三个根定理与七条桥接的证明项依赖由 CI 核对。91 个变异测试与 1 个验收测试 | [`ev-v5.md`](ev-v5.md) |
| 最终评价 EV-VI（EV51–EV60，EV-F09、EV-F10、EV-F11） | 完成，EV v1.0 闭合。完成内容：
- 冻结范围；
- 82 个对象逐条核对，8 处陈述错误、10 处不精确，以 rev 或 supersedes 更正；
- 创新等级只降不升（CT-13 由 N2 降为 N1）；
- 分维重评分，Q08 增量为 UNKNOWN；
- 56 条否定结果分三类；
- 七条效度威胁；
- 可复现材料与审阅包；
- 13 条对外主张（4 PUBLIC、4 CONDITIONAL、5 NOT_YET）；
- 五个最终问题的回答。

130 个变异测试与 2 个验收测试。 | [`ev-v6.md`](ev-v6.md) |
| EV-FINAL（EV-F12、EV-F13、EV-F14，协议 v7） | 完成，EV v1.0 保持 CLOSED，不开启 EV-VII。更正 `impl_no_smuggle` 的写出归属（后端第 i 个请求与客户端第 i 次写出满足 R_chain）、DupRead 的措辞（两次不同的读出提交具有相同起点）、PC-05 的全部前提与无活性保证；以 statements-7、comparison-3、final-7 取代旧文件，旧文件保持冻结。142 个变异测试与 2 个验收测试。 | [`ev-v6.md`](ev-v6.md) 第 9 节 |
| EV v1.0 之后（重新开启的条件见 `final-7.json` 的 `closure`：独立专家审阅、影响创新性判定的新文献、主线新的源码级证明连接、新的独立实现或部署证据、已有评价的实质性错误；其他分支新增定理不构成重开条件） | 第三方审阅（独立复核 EV52、独立评分 comparison-3）；网关输出的观察语义（Q08）。EV-V 留下：独立标注者与评价者、更多工程材料（其他实现的测试与设计文档）、增量价值排序的外部专家判断。EV-IV 留下：VST 与主定理的内核级连接、两组前提的联合满足、41 个无证明的被调合同与 L3 调用链接、T3/T5/T7 的机器证明、手写副本的机器检查、CompCert 配置与部署 ABI 的对应、部署证据。EV-III 留下：CT-12.2 的外部专家审阅与学术数据库检索、CT-06/07/09 统一解释的专家评价、人工复核文献引文。EV-II 留下：修复版本的模型或桥接证据（R3）、RES-31、RES-22、第三方时间戳的协议登记。EV-I 留下：登记第三方原始报告、人工复核经抓取工具读取的来源 | O2-r、O9 |
| 执行语义 ES-R 的余项 | RFC 参考模型可达历史的精确刻画；正方向前提（不写空请求）与 O2 完备性前提 `AccAll` 的最弱形式 | O-a′ 余项（[`execution-semantics-v9.md`](execution-semantics-v9.md) 第 9 节） |
| 执行语义 ES-VI-E2 到 ES-F（下一阶段） | ES-VI-B（流重置、GOAWAY、处理证据）、ES-VI-C（流量控制、共享资源与事件独立性）、ES-VI-D1（帧与消息重组）、ES-VI-D2（响应消息语义与重组正确性）、ES-VI-D3（请求方向帧语义与双向执行，外部 `meth` 已消除）、ES-VI-E1（HTTP/2 → HTTP/1.1 完整缓冲的联合执行、身份与语义保持）与 ES-VI-E1-B（与 IP 的语义桥接，B1 部分、B2 范围内、B3 与 B4 带分离）已完成；ES-VI-E2：流式转发、部分写入、提前响应；ES-VI-E3：HTTP/1.1 响应 → HTTP/2 流的反向映射；ES-VI-F：双向跨协议端到端（含基于处理证据的重试）；ES-F：总结、假设审计、冻结。已登记的开放问题：后端响应内容由环境给出；完整双向模型没有一般的可实现性证明；B1 到完整 `ESBi.bstep` 的模拟与反方向精化（[`execution-semantics-v26.md`](execution-semantics-v26.md) 第 6 节） | O10 |
| 执行语义 HTTP/1.1 暂缓项（开放问题，见 [`execution-semantics-v18.md`](execution-semantics-v18.md) 第 11 节） | 分块编码与以关闭定界响应的写方；响应写到一半时断开；中止关闭与字节层联合模型的组合；联合模型中的重试；无限执行上的活性与公平性 | O10 |
| 执行语义 ES-VII | 响应的活性（每个请求最终得到最终响应）与从实现推出后端生成合同；资源模型的反向模拟与有界缓冲；中止与重试进入连接池；并发与多路复用；实现调度精化 | O10 |
| 统一不变量框架 INV（暂缓） | 观察决定模型接入；反向模拟与双模拟；无限执行上的活性与公平性；HTTP/2 部分随 ES-VI | — |
| 执行语义（之后） | 加入后端响应；同一连接上的重试；连接池；不可信或延迟的观察信息 | O4、O10 |
| H2 实际来源 | 定义 H2 读方内部的数据来源，与 `Assigned` 比较 | O-e |
| 协议面缺口 | 按 [`modeling-gaps.md`](modeling-gaps.md)「建议的推进顺序」：带偏差的发送器、`BodyDev`、连接级 profile 与时间、Expect、降级的正面定理 | 模型范围 |
| 证明与证伪 PF（闭合后） | 不再开启新轮次；只有其他分支或外部审阅发现实质性理论缺口时重新开启。留下的外部义务：SD 定义充分性的专家审阅（O2-r）、SD 主张的非空见证、llhttp 与 HAProxy 逐点精化的证据、有限测试之外的合同证据；五维可信基可作为其他分支的审计标准 | O2-r、O9 |
| 互操作语言 IL（已冻结，开放问题交接） | IL-IV-D2 剩余：分帧的对数空间上界（得到严格分离所需）、逐步输出正文的资源模型。IL-IV-D3 剩余：`Repr` 的高效判定。IL-Open-01（暂不推进）：chunked 正文中等待的写出是否总可延伸（块数据、块长行、尾部字段三种位置），任意写出上的完整 Weak 判定算法，一般等待输入上死亡等待的完整分类。遗留：其他 profile 族的接收语法。即时拒绝所需的可延伸性判定待研究。IL-V-A 剩余：H2/H3 链、中止与连接池上的逐一实例化，实现模型上的 `CloseOK`，活性。IL v1.0 冻结后不在 IL 分支开启新编号；开放问题按归属推进：IL-Open-01（Weak 全域判定，暂不推进）、IL-Open-02（在线解码器的效率与资源上界）、IL-Open-03（扩大观察范围，优先复用 IP）、IL-Open-04（真实实现对 IL 合同的精化证据，交主线或 EV）；H2/H3 链中 H1 跳的逐一实例化。扩大观察范围（Host、其他字段） | IL-II 留下的开放问题 |
| 意图保持 IP（已冻结，开放问题交接） | IP v1.0 冻结后不在 IP 分支推进；登记的开放问题按归属交接：主线 SD（`XEConf` 中间请求绑定到实际中间位置、以精确策略陈述链级定理、原始字段值保持、更多实现的实例化、前端拒绝、端到端到逐跳的恢复条件）、ES（带流标识的身份、时间与调度）、协议解码器研究（RFC 9113/9114 解码器正确性）；IP 后续（只在重新开启时）：逐段 `LinearSound` 重新组合、无 `WellAnchored` 的单一资源性质、Hall 定理、`FCompleteEq` 的结构刻画、非独立观察者族 | [`intent-preservation-summary.md`](intent-preservation-summary.md) 第 10 节 |
| Profile 开放问题 | 可变 profile 下最小参考的存在条件、比 `Compatible` 弱的组合条件、受限部署域上的 `AcceptBound` | [`profile-research-summary.md`](profile-research-summary.md) 第 10 节 |

## 4. 非目标

- 对任意真实闭源产品的无条件保证。
- 直接产出请求走私漏洞或 PoC；在真实软件或真实环境中复现走私或其他漏洞，以及为此搭建实验环境。项目构建的形式化基础和发现，应当能为安全专家寻找潜在漏洞提供线索。
- 改动已冻结的定义（Profile v1、v2，SD v1.0）。新结论只新增。
