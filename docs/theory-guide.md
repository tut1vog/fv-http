# 理论导读

本文给出 fv-http 的核心概念和阅读路径。读完这一页，应当能找到任何一条结论所在的文件和它依赖的前提。总图见 [`architecture.md`](architecture.md)，定理索引见 [`theorems.md`](theorems.md)，局限见 [`limitations.md`](limitations.md)。

**应用价值。** 这些理论成果面向四类用途：协议设计者可以看到 RFC 中哪些选择会导致边界歧义、哪些不会；实现验证者可以复用参考语义、profile 与精化框架，把某个实现的行为对到同一套定义；安全评估者可以按证据等级与假设清单判断一条安全结论在多大程度上适用于某个部署；独立的安全研究者可以把模型内见证与证不出的前提当作线索。结论的适用边界见 [`limitations.md`](limitations.md) 第 1 节。

## 1. 要回答的问题

**当前目标**是三个命题：遵守标准的执行是否安全（A），具体实现与标准语义的差异是否都已写明（B），给定的实现组合是否安全（C）。陈述见 [`research-goals.md`](research-goals.md#核心目标)，为什么不再以公共 Profile 为前提见 [`semantic-delta.md`](semantic-delta.md)。下面按主题列出各研究线已经回答的问题，其中第 3、7 条以公共 Profile 为对象，属于前两个阶段的路线。

HTTP 请求走私发生在两个组件对同一串字节切出不同的请求边界时：前端认为它转发了一条请求，后端读出了两条，或者读出的请求不是前端发出的那一条。本项目用 Rocq 回答三个问题：

1. **什么是走私？** 给出一个与协议无关、可以机器检查的定义（SD v1.0），并检验这个定义是否充分（DA）。
2. **在什么条件下不会走私？** 从 RFC 的形式化出发，经过实现模型与代码层证明，证明具体的组件组合在给定前提下不走私；在更现实的执行语义（ES）下这些结论还成立多少。
3. **对读不到源码的实现能说什么？** 闭源 Profile 研究给出有前提的结论，并证明无前提的结论不可得。
4. **转换之后意图还在吗？** 意图保持（IP）研究请求经过解析、转换、规范化和重新序列化之后，哪些语义被保持，以及请求完整性中哪一部分是意图保持。
5. **凭什么相信验证的结论？** 证明与证伪（PF）研究证不出安全与不安全之间的距离、Unknown 的含义，以及未完成的证明已经建立了什么。
6. **外部的协议安全主张在数学上成立吗？** 协议安全基础（PS）把公开的安全主张分成数学命题、经验判断、概率判断与工程建议，在模型中证明能证明的部分，并写明其余部分依赖什么（[`ps-v1.md`](ps-v1.md)）；再区分哪些结论能归属于规范（[`ps-v2.md`](ps-v2.md)），以及形式义务是否如实表达 RFC 原文（[`ps-v3.md`](ps-v3.md)）；最后研究各组件的局部保证在什么条件下组合成系统保证（[`ps-v5.md`](ps-v5.md)）。
7. **这些研究合起来要回答什么？** 元理论（MT）把 README 的终极命题写成 Rocq 定义：先固定研究域与独立安全标准，再问是否存在可表达的 Profile 空间、可靠且完备的走私定义与统一的判定过程；同时给出排除空真的约束、一个满足全部性质的合成实例，以及 Profile v3、SD v1.0 的证明义务（[`mt-v1.md`](mt-v1.md)）。复审后发现语义版本恰好等价于逐点排中律，没有计算内容；有计算内容的是有效版本 `MTEffective.EffectiveCQ`，可表达性则刻画为区分等价类的上下文精确关系（[`mt-v2.md`](mt-v2.md)）。第一个 HTTP 实例把 HAProxy 分阶段连接模型、Profile v3 后端 profile 与 MT 框架连成一条机器证明：在单独与 nginx 参考前端两种上下文中都是过近似（[`mt-v3.md`](mt-v3.md)）。随后证明端口轨迹在并行组合下是组合的：在这个 HTTP 研究域中，组件与 profile 的端口轨迹相等恰好等于一切上下文中的精确表达，缓冲式后端连接是第一个独立的精确实例；完整研究域则既不可表达，也没有有效原始表示，需要分出有效子研究域（[`mt-v4.md`](mt-v4.md)）。MT-III 开始研究安全定义与独立标准的关系：先问观察是否保留了标准所需的信息，再问 SD 载体与 SD 谓词；第一个独立于 SD 的 HTTP 基准（后端提交完整性）在缓冲式后端的端口观察上是充分的（[`mt-v5.md`](mt-v5.md)）。接着把缓冲式后端的执行接到 SD v1.0 自己的载体上：执行级载体就是 SD 的 hop，观察只携带写方，读方边界目前只在读取器合同下由观察取得；SD 安全推出提交计数完整性，但与请求内容的对应互不蕴含（[`mt-v6.md`](mt-v6.md)）。由此 MT 的问题从「抽象是否表达了全部行为」改为「抽象是否表达了指定的安全性质」：观察对性质充分恰好是观察等价包含于性质等价，而只有当性质族能区分完整行为时，才必须表达完整行为（[`mt-v7.md`](mt-v7.md)）。在此基础上再问 SD 1.0 忠实于哪些独立标准：它与 DA 的来源真实标准一致，与 HTTP 提交基准只在计数上单向一致；一个固定定义不能同时忠实于语义不同的标准，研究域未被样本覆盖时，样本一致也推不出普遍忠实（[`mt-v8.md`](mt-v8.md)）。最后把单条执行的结论提升到系统：单向行为包含只支持抽象安全到具体安全的迁移，对全部性质的系统等价就是轨迹相等，跨模型的系统级保证要求像相同的系统判决相同（[`mt-v9.md`](mt-v9.md)）。MT-IV 转向可判定性，先区分函数存在与算法：逻辑判定、构造性数据与带表示的布尔过程是三件事（[`mt-v10.md`](mt-v10.md)）。接着区分各种「有限」：有限状态、有限执行、有限观察、有界长度各自需要什么附加数据才给出判定过程（[`mt-v11.md`](mt-v11.md)）。再把逻辑可判定、Rocq 判定数据与计算模型中的可计算性分开（[`mt-v12.md`](mt-v12.md)）。最后问语义充分的抽象何时能支持有效判定（[`mt-v13.md`](mt-v13.md)）。综合见 [`mt-v14.md`](mt-v14.md)。最后回到四项研究目标能否同时成立（[`mt-v15.md`](mt-v15.md)）；再问冻结的 Profile v3 与 SD v1.0 能否忠实地放进同一个候选框架，字段对应、准入层次与未建立的义务见 [`mt-v16.md`](mt-v16.md)；对固定候选的评价则要先分清证据、语义与评价三层，目标与候选字段的依赖和已有定理能否并用见 [`mt-v17.md`](mt-v17.md)。各分支结论的综合与联合命题的逐项状态见 [`mt-v18.md`](mt-v18.md)：对 Profile v3 与 SD v1.0，联合命题目前既没有证明也没有否定。MT 的最终报告是 [`mt-final.md`](mt-final.md)，可以单独阅读：它对照两个版本的终极命题，汇总核心定理，并把未完成的义务按类别移交后续研究线。

## 2. 核心概念

<!-- BEGIN entry guide-concepts -->
| 概念 | 定义位置 | 含义 |
| --- | --- | --- |
| RFC 关系 | `Spec.Allowed` | 对输入 `x`，RFC 允许的所有结果（接受时切出的请求和剩余字节，或拒绝的状态码） |
| profile | `Spec.Profile`、`Spec.Req` | RFC 留给实现的决策点的一组选择；`Req p` 是 profile `p` 下的请求关系 |
| 参考解析器 | `Exec.spec` | 按 profile 执行的可执行解析器，已证留在 `Allowed` 内 |
| 函数模型 | `theories/Ngx*.v`、`Hap*.v` 等 | 读源码写出的实现解析函数；对 profile 有全称精化 |
| Profile v2 | `ExtContract.ext_model` | v1 profile 加上有限残差域与残差读取器 |
| 写出类与精化 | `Refine.NoSmuggle`、`Refine.compose` | 前端可能写出的字节类；后端在这个类上忠实时，组合不走私 |
| 一跳走私 | `SDAudit.BoundaryViolation` | 某个读方报文不归属任何写方报文，或两个读方报文共用一个锚点 |
| 链级走私 | `SDCore.ChainSmuggling` | 有限链上存在一跳 `BoundaryViolation` |
| 请求完整性 | `SDAudit.RequestIntegrity` | 边界、端到端来源排他与内容保持；走私是它被违反的一种情形 |
| 完整链性质 | `SDCore.ChainIntegrityFull` | 三跳链上的完整性加生命周期 |
| 独立原则 | `DALogic.NoBV`、`DAEvent.EvSafe`、`DAMuxEvent.MSafe` | DA 中不用 SD 定义写出的安全原则，用来检验 SD |
| 文献读法 | `DAExternal.Hidden`、`DAExternal.Overread`、`DAExternal.DupRead` | 外部文献中走私概念的三种读法：多出的请求、吞进他人字节的请求、两次不同的读出提交具有相同起点（不要求起点对应写出） |
| 异步执行 | `ESTrace.ARunH` | 前一跳提交与后一跳写出之间有 FIFO 队列的执行 |
| 重试授权 | `ESRetry.RetryPolicy`、`ESRetry.SafeRetry` | 显式的重试策略；`SafeRetry` 只在先前每次尝试都已死亡时重试 |
| 观察策略 | `ESObs.OPol`、`ESObs.KS`、`ESObsDec.Executable` | 只读前端观察历史的重试策略；`KS` 是给定观察层级下最大的可靠策略；可执行指有 `bool` 程序反映它 |
| 连接池 | `ESPool.PStep`、`ESPool.GlobalProvenance`、`ESPool.GlobalAMO` | 多条连接交错、一条连接按 FIFO 承载多个请求；全局来源指每个后端提交都对应唯一的全局请求 |
| 客户端共享 | `ESShare.XStep`、`ESShare.Origin`、`ESShare.cidx` | 多个客户端的请求按各自顺序派发到共享的持久连接；提交经派发位置、提交下标追溯到（客户端，客户端内序号） |
| 不变量框架 | `INVCore.Invariant`、`INVCore.IndInv`、`INVCore.FwdSimStar` | 可达状态上成立、任意状态上保持与归纳不同；历史与事件性质化为历史扩展系统的状态不变量；抽象不变量经模拟迁移 |
| 区间来源 | `INVInterval.Tiling`、`INVInterval.tiling_owned`、`INVInterval.tiling_si` | 首尾相接的区间中每个位置恰好属于一个区间；读方区间是写方区间时就是 SD 的结构完整性 |
| 多段事件对应 | `INVChain.Comp`、`INVChain.owned_comp`、`INVChain.amo_comp`、`INVChain.amo_comp_fails` | 唯一归属沿对应复合；两段都至多一次时组合至多一次，中间层一对多时不保持 |
| 模拟复合与多投影 | `INVCompose.RComp`、`INVCompose.joint_bridge`、`INVCompose.Compatible` | 两段前向模拟接成一段；一个系统的两个抽象的不变量联合使用；两个抽象对同一状态给出同一观察需要单独证明 |
| 统一模型 | `ESUnify.UStep`、`ESUnify.RS`、`ESUnify.aR` | 客户端共享与有限槽位同时存在；分别被共享模型与资源模型模拟，性质由两边迁移 |
| 资源池与代次 | `ESRes.QStep`、`ESRes.Sim`、`ESRes.RProv` | 只保存 `N` 个槽位，槽位按代次复用；逻辑连接池作为 ghost 历史，只在证明中出现；运行态性质用（槽位，代次，序号）和连接记下的归属请求陈述 |
| 可达历史层级 | `ESReach.ObserveExec`、`ESReach.ExactRep`、`ESReach.HContract` | 执行产生的 DA 历史；`ExactRep` 是第 j 条消息恰为第 j 次写入的历史，恰好是满足合同的执行能产生的历史 |
| 互操作语言 | `ILCore.family`、`ILCore.ILw`、`ILCore.ILs`、`ILCore.ILp` | 给定接收者族，族中每个成员都以相同方式读出的写出；三层分别允许拒绝与关闭、要求接受、要求接受且保留后续字节 |
| 观察一致的前缀码 | `ILCode.PrefixFree`、`ILCode.Coherent`、`ILCode.Realizes` | 没有码字是另一个的真前缀、编码相同则观察相同；恰好是能被某个接收者以 Persistent 语义实现的语言 |
| 在线可实现、有限状态 | `ILOnline.OnlineRealizes`、`ILFinite.online_char`、`ILFinite.FiniteState` | 逐符号读入、码字末尾即提交；恰好是有精确码表的观察一致前缀码；有限状态是另一个更强的要求，观察无界时可能达不到 |
| 剩余等价 | `ILResidual.Res`、`ILResidual.REq` | 两个前缀对所有后缀有相同的码字完成条件与观察；任何正确在线解码器都必须区分不等价的前缀，所以剩余类数是状态数下界 |
| 即时拒绝 | `ILCompute.PromptRealizes`、`ILCompute.Extendable` | 输入一旦不能再接成码字序列就拒绝；比在线可实现多要求判定前缀能否延伸 |
| 接收方语法树与规范性 | `ILRecv.rtree`、`ILRecv.RValid`、`ILRecv.Canonical`、`ILRecv.gclass` | 接收方接受的字节写成语法树的产出，树保留原始字节，合法性只用 ABNF 与字段语义；规范的树恰好是发送方会写出的，不规范的按违反的子句分为七类 |
| 发送方字节语法 | `ILSyntax.SendBO`、`ILSyntax.SizeConsistent` | 规范写出器产生的字节+观察，按报文结构、字段语法、分帧与显式块列表描述；同一写出中相同长度的块必须用同一个长度行 |
| 观测饱和 | `ILSender.oeq`、`ILSender.Sat` | 字节与观察都相同的写出对任何接收者不可区分；`Sat L` 把 `L` 补成对此封闭的最小语言，用来把对象层的表示差异与字节层的真实差异分开 |
| 安全与违反 | `PFTrace.Safe`、`PFTrace.Violation` | 抽象系统上「所有允许轨迹满足 P」与「存在不满足 P 的允许轨迹」；二者的对偶各需要什么逻辑原则见 PF04 |
| 三值验证结果 | `PFVerdict.Verdict` | Safe、Violated、Unknown；Unknown 不蕴含不安全 |
| 证明路线与部分证明 | `PFOblig.Route`、`PFOblig.Entails` | 一组充分义务；部分证明状态已经给出的保证 |
| 非空保证 | `PFCons.SatE`、`PFCons.NVEntails` | 存在与事实相容的世界时，保证才不是空真的 |
| 覆盖与欠近似 | `PFTransfer.Covers`、`PFTransfer.Reflects` | 模型包含系统的全部观察（迁移安全）；模型的每条轨迹都由系统实现（迁移违反） |
| 候选保证的三个条件 | `ProfileAssure.C1`、`ProfileAssure.C2`、`ProfileAssure.C3` | 候选集合非空、某个候选覆盖实现、所有候选安全；三种保证责任：排除空真、连接模型与实现、给出模型层安全。C2 ⇒ C1，迁移只需 C2 ∧ C3 |
| 保证主张与报告 | `PFAssure.Claim`、`PFAssure.Report` | 主张 = 对象、范围（输入、配置、语义）、目标、假设；报告列出逻辑、精化、外部假设、剩余义务和最终保证（`Full`、`ConditionalOn`、`Open`） |
| 保证证书与事实来源 | `PFCert.Cert`、`PFCert.Source`、`PFCert.Adequate` | 证书带可检查的派生历史；外部证据分为 Rocq、外部工具、人工与环境三种来源；规范充分性是单独的证书 |
| 五维可信基 | `PFUnify.Dim` | 逻辑、规约充分性、模型与实现的关系、外部证据的范围与可靠性、部署；互不蕴含，可作为各分支的审计标准 |
| 证据状态与精化强度 | `PFEvidence.EStatus`、`PFEvidence.Strength` | Established / Assumed / Supported / Open；完整等价、观察等价、单向、限定范围 |
| 可信基四层 | `PFAssure.LogicClosed`、`PFAssure.PremiseClosed`、`PFAssure.RefineClosed`、`PFAssure.EnvClosed` | 逻辑闭合、显式前提、精化、部署；互不蕴含，`Print Assumptions` 只检查第一层 |
| 证据等级 | [`assurance.md`](assurance.md) | L1 只读源码、L2 profile 加有限实测、L3 函数模型全称精化、L4 代码层机器证明；是工程分类，多维证据只成偏序（`PFAssure.no_faithful_level`） |
| 意图等价 | `IPIntent.IEq`、`IPIntent.Observer` | 两条消息（可在不同协议中）在某个观察者下的意义集合相同；观察者是意图上的等价关系 |
| 意图保持 | `IPPreserve.IPExact`、`IPPreserve.IPSound`、`IPPreserve.IPAccept` | 转换的输出与输入意义相同、不发明意图；`IPAccept` 另要求输入有意义且被接受，排除空真 |
| 联合观察与矩形性 | `IPJoint.JSeen`、`IPRect.JRect`、`IPRect.JThin` | 两个字段一起看到的意义；矩形：字段独立变化；细：歧义只在一个字段上，是逐字段保持能提升为联合保持的输入侧充要条件 |
| 相对矩形闭包 | `IPRelRect.FRelRect`、`IPAsym.FSoundLifts` | 每个分量都在消息中被看到的意图也被联合看到；是逐字段可靠（不发明意图）提升为联合可靠的充要条件，不需要字段独立 |
| 授权改写 | `IPAuth.ASound`、`IPAuth.AExact`、`IPAuth.APres`、`IPAuth.AFixes` | 输出的每个意图都由输入的某个意图经授权关系 A 得到（可靠），反之亦然（精确）；`APres` 另要求受保护字段意图等价，即 SD 的 `Conforms`；A 不必对称或传递 |
| 三元归属与带身份意图 | `IPOrigin3.Attr3`、`IPOrigin3.O3Unique`、`IPSeqCSI.SeqCSIPlus`、`IPSeqIntent.IdASound` | 归属保留中间标识（SD 的写方标识）：源位置、写方标识、最终位置；SD 的双重唯一 = 投影唯一 ∧ 写方唯一；`SeqCSIPlus` 是 `CommitSemIntegrity` 的抽象对应；`IdASound` 是意图携带位置、授权身份部分由归属给出时的授权可靠性 |
| 消息归属与身份 | `IPSeq.Attr`、`IPSeq.OExists`、`IPSeq.OExcl`、`IPSeqOrder.IdPres` | 一次执行中输出位置由哪个输入位置产生；来源存在、唯一、排他、覆盖分别研究；身份保持 = 保序双射，此时归属就是位置上的恒等；内容相同的出现对任何解释不可区分，所以这些性质只能在位置上陈述 |
| 协议歧义的四种 | `PSDefs.AcceptDiff`、`PSDefs.BoundaryAmb`、`PSDefs.SemDiff`、`PSDefs.StreamIncomparable` | 两个读方在同一输入上：一方接受一方不接受；都接受但剩余不同；剩余相同但消息不同；同一连接上的消息序列不可比 |
| 共同接受唯一与覆盖 | `PSDefs.CoAcceptUnique`、`PSDefs.Below`、`PSH1.Covered` | 都接受时边界相同、消息相关；一个读方接受的另一个也以相同剩余接受；读法被某个 RFC profile 覆盖（PS10 的模型覆盖前提） |
| 三类保证 | `PSConform.Intrinsic`、`PSConform.Conditional`、`PSConform.ImplSafe`、`PSConform.SysConf` | 规范允许的全部行为都安全；加上显式额外合同后安全；某个实现的行为都安全。规范允许按 MUST 或 MUST+SHOULD 级、按角色定义 |
| 可实现性与可表达性 | `PSRealize.ConstW`、`PSRealize.BoxW`、`PSRealize.DiaW`、`PSRealize.Finer`、`PFExpress.Expressible` | 只在可实现的完整行为 `W` 上量化：性质可表达当且仅当在每个可实现观察类上恒定；没有可实现行为的观察使 `BoxW` 空真；观察变细或 `W` 变小时可表达性保持 |
| 局部保证与系统保证的组合 | `PSCompose.Integ`、`PSCompose.Keeps`、`PSCompose.KeepsOn`、`PSCompose.PolicyPres`、`PSCompose.Outputs` | 局部保证要变成系统保证，需要写出类闭合与读方忠实（不是同一输入上的解析一致）；策略要在观察关系下保持（`Keeps`）；多跳需要中间写出类闭合 |
| HTTP 中继链 | `PSH1Chain.relay`、`PSH1Chain.RwOk`、`PSH1Chain.RwPres`、`PSH1Chain.http_chain_integrity` | 中间组件先读后写；读方忠实、写方保持视图且写出留在 `qw_ok` 内时，整条链保持请求视图 |
| 字段保持合同 | `PSH1Field.fkind`、`PSH1Field.fk_rel`、`PSH1Field.VKeeps`、`PSH1Field.FContract`、`PSH1Field.field_policy` | 每一跳对一个字段名声明原样、规范化、配置重写或不保证；前端策略在复合合同下能带到的后端策略，就是后端可以信赖的部分 |
| 保证来源 | `PSH1Defense.Preserve`、`PSH1Defense.Establish`、`PSH1Defense.Inherits`、`PSH1Defense.Established` | 后端策略要么从前端校验继承（去掉前端策略后关系允许违反），要么由某一步自己建立（不需要前端策略）；两者都在显式输入域上陈述，并要求非空 |
| 最弱自由前置条件 | `PSWlp.WLP`、`PSWlp.Enabled`、`PSWlp.dwlp`、`PSWlp.preserve_iff_wlp`、`PSWlp.wlp_greatest` | 每个后继都满足后端策略的输入集合；前端策略充分当且仅当它（在输入域上）包含于此；无后继时空真，所以要和 `Enabled` 分开读 |
| 流级前置条件与逐消息可分解 | `PSStream.StreamPre`、`PSStream.spre`、`PSStream.Decomp`、`PSStream.decomp_iff` | 跳在输入流上交付的每条消息都满足后端策略；能逐条请求检查的流条件恰是对空流成立并与拼接相容的那些；只有前缀交付时一般做不到 |
| 跨协议共同观察与读方族 | `PSCross.CoAgree`、`PSCross.CrossAgree`、`PSCross.Sub`、`PSCross.cobs_h1`、`PSCross.cobs_h2` | 把三种协议的读方写成「profile、输入、接受的消息」，在同一观察（方法、目标、内容）上比较；接受集合更小时已证的全称性质沿包含关系迁移，给定输入的接受反向迁移，所以不构成统一的安全序（PS-F26） |
| 只拒绝的读方族 | `PSFrame.OnlyRejects`、`PSFrame.only_rejects_coagree`、`PSFrame.const_coagree` | 读方族的每个成员只接受同一个固定函数的结果时，共同接受必然一致；固定函数与自身一致是平凡的，一致性陈述的内容在于变化的参数只改变拒绝集合 |
| 翻译关系与不可表达 | `PSAdequacy.nreq`、`PSAdequacy.TRel`、`PSAdequacy.Unrep`、`PSAdequacy.SysConfJ` | RFC 要求拆成触发、例外与履行；形式谓词相对原文是等价、强化、弱化或不可比；载体丢掉了原文依赖的信息时是 UNREPRESENTABLE，不能默认取真或取假；SHOULD 的合理理由是未知参数，`LFull` 与 `LMust` 只是它的两个极端 |
| 身份安全与交付侧性质 | `PSIdent.AtLeastOnce`、`PSIdent.CompleteRecv`、`PSIdent.ExactlyOnce`、`DAMuxEvent.MSafe` | `MSafe` 是只声称已发出的标识、归属正确、标识不被两次声称三者之和；完整提交、至少一次与身份级恰好一次提交（`ExactlyOnce`，不含 `Honest`、`CompleteRecv`、`Issued`、最终响应交付与活性，区别于 ES-FINAL 的生命周期交付）是另外的性质，不能由 `MSafe` 推出 |
| 翻译保证 | `PSTrans.TGuar`、`PSTrans.TReal`、`PSTrans.tguar_conj` | 把翻译写成「源消息 → 翻译器写出的字节 → 目标读方的解析」，保证是「在翻译器输入域内，目标读方接受翻译结果加任意后续字节时，停在后续字节处并且与源消息满足关系 `R`」；`TReal` 排除读方总是拒绝时的空真；关系的合取可逐项证明，所以边界、内容、语义、身份分开评价 |
| 主张评价状态 | `PROVED`、`CONDITIONAL`、`REFUTED_IN_MODEL`、`UNKNOWN`、`OUT_OF_SCOPE`、`EMPIRICAL` | 公开主张先拆成带量词、范围与比较对象的子主张，再逐项归类；`REFUTED_IN_MODEL` 只否定写出的形式化命题；确定性定理不推出概率结论，接受集合包含不推出安全全序，长度唯一不推出全部端到端性质 |
| Profile 契约与写出语言相容 | `PESH1.PContract`、`PESH1.CompatB`、`PESH1.ReadSound`、`PESH1.impl_mr` | 实现的接受都按 `b` 之下某个 profile 的读法读（可靠方向）；`b` 之下的 profile 接受写出时读到的就是写出本身；`impl_mr` 把实现的解析结果投影为 ES 读取器 |

| 有状态读取方合同 | `PESState.SContract`、`PESState.LocalC`、`PESState.SExec`、`PESState.SDSafeSt` | 存在归纳不变量 `J`：初始成立、沿继续读取的步保持、蕴含该状态的读取器满足 `prof s` 的 `PContract` 且 `prof s ≤ b`；有状态执行在读取时做一次 P3 转移；SD 结论在消费记录上陈述 |

| 有状态执行与增量路径的对应 | `PESInc.Corr`、`PESInc.dch`、`PESInc.BInv`、`PESInc.LSuffix` | `dch` 是执行中后端打开期间交付的字节块；`Corr` 要求 P3 状态等于读取器状态、P3 缓冲区等于 `avail`、块拼起来等于已交付前缀、接受的请求序列等于提交序列、P3 不处于输入结束 |

| 有状态写出方与双端执行 | `PESJoint.WSContract`、`PESJoint.WOut`、`PESJoint.JExec`、`PESJoint.Hist`、`PESJoint.WHist`、`PESJoint.Attr` | 写出方是输入由环境提供的 P3 对象；契约要求可达状态的每个输出在 `oeq` 下属于 `Lw`；双端执行的写出与中止各是写出方的一次迁移，记录输入与输出；`Hist` 说已发送写出就是这些输出（或去掉被中止的最后一个），`WHist` 说写出方状态是在记录输入上实际运行到的状态 |

| 外部观察与系统契约 | `PESObs.xo`、`PESObs.ohist`、`PESObs.SysC`、`PESObs.Guar`、`PESObs.Causal` | 外部观察是写出方取得的输入、提交、两端关闭；`ohist` 由执行前后状态逐步计算；`SysC` 是写出方契约、读取方合同与相容条件；`Guar` 与 `Causal` 只引用观察中的输入与提交 |

| 编解码 Profile 与 ES 参数 | `PESCodec.ProjEnc`、`PESCodec.ProjDec`、`PESCodec.EncInit`、`PESCodec.DecInit`、`PESMigrate.CodecContracts`、`PESCross.XIntent`、`PESCross.HvRefines` | `ProjEnc`、`ProjDec` 把 Profile 的每一步映到 ES 函数的一步（只给出可靠性）；`EncInit`、`DecInit` 是两端各自从参考初始表开始；`CodecContracts` 是 P3-III-C1 的编码器、解码器组件合同加两个初始事实；`XIntent` 是派发方与读取方之间的跨组件意图合同；`HvRefines` 是前端验证器对首部解析的精化 |
| 有状态 Profile（P3） | `P3Core.SP`、`P3Core.Obs`、`P3Core.Stateless`、`P3Embed.iota2` | 状态、初始状态集合、迁移关系；观察是输入到输出序列，不含状态；观察上无状态当且仅当观察是首输出的自由迭代；v2 对象嵌入为单状态对象 |
| P3 行为精化 | `P3Refine.ObsLe`、`P3Refine.PObsLe`、`P3Refine.VisSim`、`P3RefineH.ObsLeBy` | 完整观察包含；前缀观察包含（约束不终止的执行）；保持事件的模拟，推出前缀包含；按迹关系（如 `TLe`）放宽的包含，v2 的精化保持在这一层 |
| P3 增量输入 | `P3Inc.IStep`、`P3Inc.IObs`、`P3Inc.IStable`、`P3LifeBridge.inc_to_life` | 分段到达、读取、拒绝、等待中结束；观察取视图（不含剩余字节）；增量契约：接受与拒绝在追加后保持，此时增量观察与完整输入观察相等；与 `ImplLifecycle.lstep` 的对应 |
| P3 稳定性与有状态契约 | `P3Stable.OStable`、`P3Stable.SStable`、`P3Stable.FStable`、`P3Contract.SImplContract` | 追加字节后：输出保持；同一后继的迁移存在；后继的未来观察包含原后继的；完整输入上 `ObsLeBy TLe` 加实现活状态的 `FStable`，推出增量精化 |
| P3 组件组合 | `P3Compose.seq`、`P3Compose.seq_sobs`、`P3Compose.Resp`、`P3PContract.SImplPContract` | 两个对象步调一致地串联，状态取乘积、内部消息隐藏；组合观察是组件观察的关系复合；按关系放宽的精化在下游尊重该关系时才组合；前缀层面的实现契约 |
| P3 系统 Profile | `P3System.Refines`、`P3System.SDecomp`、`P3System.IContract`、`P3System.Scoped` | 按精化种类参数化的组件契约；系统状态投影到两个组件、每步经同一接口消息分解（行为分解，不是状态所有权）；按精化种类给出的接口条件；在一组配置上成立的精化声明 |
| P3 协议转换组件 | `P3Codec.EncP`、`P3Codec.DecP`、`P3Codec.SyncOn`、`P3Codec.TransP`、`P3Own.StrictOwn` | 编码器与解码器写成 P3 对象，同步合同是两端状态之间的关系；完整缓冲翻译器逐消息写出 HTTP/1.1 渲染或本地拒绝；严格状态所有权 = 状态独立 + 联合单射，比行为分解强 |
| P3 联合不变量 | `P3Joint.JointInv`、`P3Joint.JConf`、`P3Joint.AbsEnc`、`P3Joint.AbsDec` | 两个参考组件状态之间的关系，初始成立、同步迁移下保持；在它成立时参考组合按步对应系统参考；编解码器的参考两端是共同表语义的两个视角，联合不变量是两张表相等 |
| P3 异步联合不变量 | `P3Async.aseq`、`P3Async.AJointInv`、`P3Async.AConf`、`P3Async.AId`、`P3Async.Replay` | 带先进先出缓冲区的组合中，两个参考组件状态与在途消息之间的关系，初始成立、左右两种迁移下保持；编解码器的联合不变量是解码器的表按顺序读完在途字节后到达编码器的表 |
| Profile 符合性 | `PCCore.FinTrace`、`PCCore.Conforms`、`PCCore.ConformsOn`、`PCCore.Keeps`、`PCChain.obs` | 实现的每条有限观察迹都是 Profile 的有限观察迹；观察映射可以把内部步投为空，但必须保留目标性质依赖的事件；带域的版本只看满足前提的运行 |
| 组件与端口 | `PCComp.PSync`、`PCComp.NStep`、`PCComp.BStep`、`PCComp.subst_both_on` | 组件之间只在端口上同步（发送与同一消息的接收）；一个组件的实现模拟它自己的 Profile，就能在任何组合里替换它 |
| 实现证据 | `PCEvid.Evidence`、`PCEvid.InitCorr`、`PCEvid.InternalPres`、`PCEvid.ObsStepSim`、`PCEvid.EnvBack` | 投影、事件标签、不变式与环境四样东西加四条局部义务，推出实现符合连接模型；最终的符合性是定理，不是义务 |
| P3 流式组件 | `P3Stream.tin`、`P3Stream.vd`、`P3Stream.TrRef`、`P3Stream.VRef`、`P3Stream.TSound`、`P3Stream.TProg`、`P3Stream.ConfKeep`、`P3Stream.FinReal` | 流式翻译器每步输出新增字节；可靠性说已产生的行为由函数描述，存在性说函数描述的行为都有执行；增量验证器的裁决分继续、接受、拒绝、最终确认 |
| P3 响应组件 | `P3Resp.rin`、`P3Resp.rout`、`P3Resp.RdP`、`P3Resp.WrP`、`P3Resp.RdRef`、`P3Resp.FrameOK`、`P3Resp.RdReal`、`P3Resp.ERef` | 响应读取器显式保存请求上下文，每次读出报告消费的字节数；参考读取器只在读出与某个完整写出一致时读出；存在性说 `rd` 的成功都由读取器实现 |
| P3 异步分解 | `P3ADec.ADecomp`、`P3ADec.HStep`、`P3ADec.hide`、`P3ADec.VObs`、`P3ADec.ASched` | 系统状态投影到两个组件状态与缓冲区；系统一步是带缓冲组合的一段有限执行，至多一个可见输入、一个可见输出；可见观察去掉 `None` 事件；编号自 P3-101 起，P400 即 P3-100 |
| P3 顺序观察 | `P3Ord.ev1`、`P3Ord.OObs`、`P3Ord.OObsLe`、`P3Ord.OHStep`、`P3Ord.ohide`、`P3Ord.OrdDec`、`P3Ord.SafeO` | 顺序观察是可见事件的联合序列（`inl` 输入、`inr` 输出，同一步内输入在前）；顺序合同要求一个系统步代表的参考执行按此顺序出现可见事件 |
| P3 与 PC 的适配 | `P3PC.evio`、`P3PC.lsp`、`P3PC.OObsOn`、`P3PC.OObsLeOn`、`P3PCNgx.nio` | PC 的迁移系统加上观察到输入或输出的分类就是 P3 对象；环境域上的顺序包含只比较终态在环境内的执行；PC 的 `ConformsOn` 在单射分类下就是它 |
| P3 链级观察 | `P3Chain.jio`、`P3Chain.jclass`、`P3Chain.JProf`、`P3Chain.front`、`P3Chain.chain_entry` | 主线联合 profile 的事件按客户输入与其余输出分类，类别表把转发、后端提交与关闭分开；`front` 隐去后端得到 nginx 组件视图；`chain_entry` 让 PES 用逐事件投影接入 |
| 研究域（MT） | `MTUniverse.Universe`、`MTUniverse.LegalI`、`MTUniverse.CritNonTrivial` | 实现、环境、组合上下文、执行轨迹、共同观察与独立标准，先于候选对象固定；标准非平凡是研究域层面的要求，不要求单个系统同时安全与不安全 |
| 上下文安全等价（MT） | `MTContext.CompOver`、`MTContext.CompExact`、`MTContext.SecRel`、`MTContext.MonoEq` | 统一关系相关的组件放进同一合法上下文，比较实现组合与 Profile 组合的观察集合；Over 层支持模型安全向实现迁移，Exact 层双向迁移；单体等价更弱 |
| 终极命题（MT） | `MTCentral.CentralQuestion`、`MTCentral.Admissible`、`MTExpressiveness.Expressive`、`MTAdequacy.Adequate`、`MTDecision.Decidable` | 存在 Profile 空间、安全定义、表示与判定过程，使表示可靠完备且有效性可判定，并且三个性质成立 |

| 有效终极命题（MT） | `MTEffective.RawRep`、`MTEffective.EffectiveCQ`、`MTSemanticStrength.SemanticCQ` | 原始输入的一阶表示随研究域固定；Profile 代码、转换与判定过程都是 `list nat` 上的函数；语义版本只要求逐点排中律 |
| 上下文等价类（MT） | `MTEquivalence.ICE`、`MTEquivalence.PCE`、`MTEquivalence.saturate` | 任何合法组合中替换一个槽位，观察集合不变；可表达性只依赖两侧的商 |

| HTTP 研究域（MT） | `MTHttp.H1`、`MTHttp.HComp`、`MTHttp.P3B`、`MTHttp.SimTo` | HTTP/1.1 后端角色组件（自身的迁移系统与部署环境），单独或位于 nginx 参考前端之后；候选是以读取器为参数的 Profile v3 后端 profile；模拟给出各上下文中的观察包含 |
| 端口轨迹（MT） | `MTPortTrace.VRun`、`MTPortTrace.par_fintrace`、`MTHttpCompose.TraceEqP`、`MTHttpCompose.H1X` | 组件自身的可见端口事件序列（静默步可改变状态）；在 `Par` 中组合运行由两侧轨迹交织而成，所以端口轨迹相等就是一切上下文中的精确表达 |
| 有效子研究域（MT） | `MTHttpEff.H1E`、`MTHttpEff.h1_no_rawrep` | 完整 H1 的上下文与等价类都太多，没有 `list nat` 编码；代码索引的组件族与前端族组成有效子研究域，经恒等嵌入保持观察 |
| 观察充分性（MT） | `MTSufficiency.ObsSufficient`、`MTSufficiency.SDCorrect`、`MTHttpCrit.CommitOK` | 独立标准写在执行上；它能在观察上陈述，当且仅当可达执行中同观察者同判决；SD 正确性再分为观察到 SD 载体的信息保留与 SD 谓词本身两步 |
| SD 载体映射（MT） | `MTSDCarrier.alphaX`、`MTSDCarrier.alphaO`、`MTBaseline.SemanticIntegrity` | 执行级载体由收到的写与读取器的消费记录组成，就是 SD 的 `h1hop`；观察只决定写方，读方边界目前只在读取器合同下由观察取得；固定的 HTTP 基准分计数、视图对应、语义三层，SD 只推出计数 |
| 性质相对表达能力（MT） | `MTPropExpr.EqQ`、`MTPropExpr.FamilySufficient`、`MTPropExpr.UniformSufficient`、`MTPropExpr.Separates` | 观察对性质充分就是观察等价包含于性质等价；性质族充分等价于逐个充分与统一映射；只有性质族区分完整行为时，才必须表达完整行为 |
| 语义忠实性（MT） | `MTSemAdequacy.Sound`、`MTSemAdequacy.Complete`、`MTSemAdequacy.Faithful`、`MTSemAdequacy.Exhaustive`、`MTSemAdequacy.SampleAgree` | 安全谓词经载体映射与独立标准逐点一致；内部分类穷尽、相对标准完备、与有限样本一致是三件不同的事；同一谓词不能忠实于两个语义不同的标准 |
| 系统级保证（MT） | `MTSystem.SafeS`、`MTSystem.SysEq`、`MTSystem.SysSuff`、`MTSystem.UniformSys`、`MTSystem.ctx` | 系统是轨迹集合；单向包含支持抽象安全到具体安全的迁移；轨迹相等是对全部性质的系统等价；性质族等价一般不对上下文封闭 |
| 有效表示与判定（MT） | `MTEffPres.EPres`、`MTEffPres.BoolDec`、`MTEffPres.CodeDec`、`MTEffPres.Translation` | 合法性与解码是函数，覆盖只在 `Prop`；布尔过程是数据；`Prop` 中的析取不是算法 |
| 有限性（MT） | `MTFinite.Listed`、`MTFinite.BoundedLength`、`MTFinite.ExactListing`、`MTFinite.reach_dec` | 数学有限、列表数据、精确列表、统一上界是不同的东西；状态不变量可判定需要后继函数与状态列表 |
| 可判定（三层） | `MTComput.LogicalDecidable`、`MTComput.ConstructivelyDecidable`、`MTComput.Computable` | 逻辑二选一、Rocq 判定数据、指定计算模型中的程序 |
| 与已有理论的对应（LR） | `LRCorr.Cl`、`LRCorr.Stable`、`LRCorr.Nerode`、`LRCorr.Code`、`LRCorr.Serves`、`LRCorr.Certain` | 观察诱导的闭包；对操作稳定的关系与右同余；报文语言的唯一可译；对每条流给出正确的首条报文；对全部相容解释都成立的结论 |
| 服务与解码延迟（LR） | `LRServe.Full`、`LRServe.GoesOn`、`LRServe.Persist`、`LRServe.BDelay`、`LRServe.WDelay` | 每条流都读完；还有报文时不关闭；成功返回不依赖输入在哪里结束；再看 n 个字节或 d 条报文就能确定当前报文 |
| 抽象解释的应用（LR） | `LRAbs.obs`、`LRAbs.Cont`、`LRAbs.LocalAt`、`LRAbs.apost`、`LRAbs.Runs` | 可续算的最粗观察；任何可用的续接之后答案都相同；一步在给定状态集合上不损失精度；最佳抽象转移；有限控制的系统在积压上界内的执行 |
| 异构理论族（LR） | `LRHet.OS`、`LRHet.pres`、`LRHet.ask`、`LRHet.CoveredAnswer`、`LRHet.EncodesPattern`、`LRHet.Keeps`、`LRHet.Rect`、`LRHet.Realizable` | 带标签的不交并；对象在各适用理论中的表示；依次询问；某个适用的理论给出回答；适用标签的集合决定答案；公共表示保留一个答案；两侧出现过的值总会同时出现；接口值相同的描述来自同一个对象 |
| 语义差分 | [`semantic-delta.md`](semantic-delta.md) | 把具体实现写成与标准语义的差异，分选择 R、偏离 D、扩展 E 三类；是建模思路，不是定义。偏离标准不等于不安全 |
| 独立角色模型 | [`delta-i.md`](delta-i.md) | 固定版本与配置的一个程序在一个角色上的状态、初态、步骤与端口；不提对端，读到什么由组合规定。通信事实只说这个角色做了什么 |
| 消息对应 | [`delta-ii-a.md`](delta-ii-a.md) | 写方与读方各由自己的执行说出消息在哪里开始、在哪里结束、属于谁；两者相同是定理的结论，不是组合的条件 |
| 事务结算 | [`delta-ii-b.md`](delta-ii-b.md) | 请求已全部写出，对应的响应已生成、写出、到达并读完。逻辑请求与上游尝试分开计数；连接能否复用由实现的规则决定，结算是推出的结论 |
| 限制的四种来源 | [`delta-iii-a.md`](delta-iii-a.md) | 源码限制、模型限制、证明限制、外部环境。只有第一种与第四种可以保留；模型里没有某种行为，不说明程序没有 |
| 通信事实与时刻 | [`delta-ii-c.md`](delta-ii-c.md) | 事实说一个角色在某一时刻做了或持有什么，不说双方是否一致。首次时刻由历史唯一确定；定界决定与读完是两个时刻 |
| 拒绝 | [`delta-iii-b.md`](delta-iii-b.md) | 请求的一种正常结果。被拒绝的请求有实例，没有终点；解析器看过的字节不等于取用的字节。模型允许的拒绝与程序会做出的拒绝要分开说 |
| 各自数出的归属 | [`iv-xv.md`](iv-xv.md) | 客户端只用自己的计数决定响应属于哪个请求，代理用自己的记录。两者相同是定理，不能由一方继承另一方的结果 |
| 内容位置 | [`delta-iii-c.md`](delta-iii-c.md) | 正文的每个内容字节在连接上的位置。承载正文的字节含块大小与行尾，不是正文；转发可以改变编码，保持的是内容。守恒按内容位置计数，没有到达的内容不计入任何一类 |
<!-- END entry guide-concepts -->

## 3. 阅读路径

<!-- BEGIN entry guide-paths -->
### 五分钟

1. 仓库根目录的 `README.md`（项目摘要与核心贡献），以及 [`results.md`](results.md)（完整研究成果、已证与有条件的部分）。
2. [`architecture.md`](architecture.md) 第 1 节的总图。
3. [`limitations.md`](limitations.md) 第 1、2 节。

### 走私理论

1. [`smuggling-theory-summary.md`](smuggling-theory-summary.md)：SD 的定义与六条主要结论，不需要读历次报告。
2. [`smuggling-core-v1.md`](smuggling-core-v1.md)：冻结接口、38 条核心定理、证明义务。
3. DA 八个阶段，按顺序：[`da-independence-v1.md`](da-independence-v1.md) → [`da-carrier-v1.md`](da-carrier-v1.md) → [`da-h1-v1.md`](da-h1-v1.md) → [`da-mux-v1.md`](da-mux-v1.md) → [`da-h2obs-v1.md`](da-h2obs-v1.md) → [`da-h3obs-v1.md`](da-h3obs-v1.md) → [`da-external-v1.md`](da-external-v1.md) → [`da-external-v2.md`](da-external-v2.md)。每篇最后一节是结论表；只想知道 SD 与外部文献的关系，直接读 `da-external-v2.md` 第 10 节。
4. ES 三十五个阶段：[`execution-semantics-v1.md`](execution-semantics-v1.md) 到 [`execution-semantics-v35.md`](execution-semantics-v35.md)。每篇第 0 节是结论摘要；v7、v8 是可观察性与最大可靠重试策略；v9 是 DA 历史的反向可达性；v10 是连接池；v11 是有限资源池的精化；v12 是客户端共享的持久连接；v13 是共享客户端与有限资源池的统一；v14 是请求与响应的对应；v15 是响应的后端生成来源与端到端对应；v16 是响应字节流与 Exchange 精化；v17 是终止与未完成的交换（请求生命周期、EOF 合同、读方停止），第 11 节修正 v16；v18 是双向执行的联合闭合（ES180），第 10 节汇总外部合同并收紧“永久等待”的说法，第 11 节是开放问题登记；v19 是 HTTP/2 多路复用的抽象流模型（ES-VI-A），第 2 节是交换性的前提，第 6 节是给安全专家的线索。v20 是流重置、GOAWAY 与处理证据（执行状态与证据分开，证据可靠性依赖显式合同）；v21 是流量控制、共享资源与三种交换性；v22 是帧、字段块重组与消息组装（三种长度、三种完成、HPACK 合同），第 7 节处理负窗口措辞与发送端终态；v23 是响应消息语义与重组正确性（`H2State` 修正、独立合法性判据、四个层次、分帧不变性、可实现性）；v24 是请求方向帧语义与双向执行（第 1 节说明外部 `meth` 如何消除，第 4 节是五个阶段与提前响应）；v25 是 HTTP/2 到 HTTP/1.1 的跨协议联合执行（第 3 节是由执行推出的身份链，第 6 节是与 IP 链定理之间的桥接义务）；v26 是 ES 与 IP 的桥接（字节级执行到 ES 请求接收语义的单向精化、结构来源与字节位置来源、解码一致与降级、完整读方到视图读方的投影，第 6 节是 B1–B4 的状态表）；v27 是完整执行桥接（第 1 节是 `BridgeScope` 的审计，第 5 节是边界实例，第 6 节是剩余义务）；v28 是流式转发与前缀语义（第 1 节是五个执行事实，第 2 节是前缀合同的适用条件，第 3 节是可隐藏的步骤与必须保持的观察，第 5 节是写入超前于最终验证的边界）；v29 是部分写入、中止与连接生命周期（第 1 节是三条性质及其蕴含与反例，第 2 节是后端提交的独立语义及其前提，第 3 节是保守策略，第 4 节是与 `ESAbort` 的对应）；v30 是流式请求与后端响应的联合生命周期（第 1 节是五个事件的次序表，第 2 节是三层观察等价及其条件，第 3 节是流式与完整缓冲的边界，第 4 节是 `IVFin`）；v31 是 HTTP/1.1 响应到 HTTP/2 原始流的身份与路由（第 1 节是归属、可投递性与投递的对照表，第 2 节是正常响应与提前响应的对照表，第 5 节是给安全专家的线索）；v32 是跨协议响应转换、分帧与实际交付（第 1 节是五层对照，第 2 节是保留、丢弃与规范化的对照表，第 3 节是两条路径的接口对照，第 6 节是给安全专家的线索）；v33 是字段块编解码同步与交付语义保持（第 1 节是同步关系，第 3 节是给安全专家的线索，第 4 节是剩余义务）；v34 是流式执行接入 HTTP/2 帧执行（第 1 节是联合步骤的守卫表，第 3 节是给安全专家的线索，第 4 节是剩余义务）；v35 是双向跨协议端到端定理（第 1 节是七项性质在两条路径上的含义，第 2 节是模型约束与推出性质的审计，第 4 节是联合合同可满足的五个场景，第 5 节是适用范围，第 6 节是给安全专家的线索，第 7 节是开放问题）。最终总结 [`es-final.md`](es-final.md) 开头回答研究问题并区分四个层次，第 1 节是统一入口与核心依赖图，第 3 节是 ES01–ES350 的阶段总表，第 4、5 节是合同与守卫审计，第 6 节是三类执行的保证差异，第 7 节是开放问题，第 8 节是冻结方式。
5. 统一不变量框架：[`inv-v1.md`](inv-v1.md) 到 [`inv-v24.md`](inv-v24.md)。v1 第 1 节是现有不变量清单，第 7 节是各模型接入框架的成本；v2 是分类、依赖、模拟复合与多投影，第 6 节是依赖矩阵；v3 是事件对应与观察迹迁移，第 1 节是分类修正；v4 是多段事件对应的复合与终止唯一；v5 是位置、区间来源与模拟复合；v6 是义务的终止与有限前缀上的安全与活性，第 7 节区分 `tiling_si` 的三种包含关系；v7 是两阶段义务与联合执行上的联合不变量；v8 是多路复用模型上的多流联合不变量；v9 是含终止原因与 GOAWAY 记录的联合不变量；v10 是流量控制的资源不变量；v11 是帧层不变量；v12 是消息语义不变量；v13 是双向执行联合不变量；v14 是跨协议联合执行的身份不变量；v15 是 ES 与 IP 之间的桥接不变量；v16 是到 ES240 完整状态的模拟不变量；v17 是流式联合不变量；v18 是中止、后端提交与连接生命周期的联合不变量；v19 是请求与响应生命周期的联合不变量；v20 是跨协议响应路由的联合不变量；v21 是响应转换与实际交付的联合不变量；v22 是字段块编解码同步的联合不变量；v23 是流式执行与 HTTP/2 帧执行的联合不变量；v24 是端到端统一不变式与依赖审计（第 2 节是依赖表）。最终总结 [`inv-final.md`](inv-final.md) 第 1 节是分类与依赖，第 2 节区分独立归纳、相对归纳、可达推论与模型守卫，第 3 节是与七项保证的对应矩阵，第 4 节是审计。

### 证明与证伪

1. [`pf-v1.md`](pf-v1.md)：证不出安全是否意味着不安全；对偶、判定器、三值结果。第 3、5 节的表是结论。
2. [`pf-v2.md`](pf-v2.md)：证明没完成时已经知道什么；第 8 节是诊断边界。
3. [`pf-v3.md`](pf-v3.md)：保证何时非空、证据何时能合并；第 7 节是各接口「违反」的强度，第 8 节是可信保证的条件。
4. [`pf-v4.md`](pf-v4.md)：模型里的结论何时适用于系统；第 3 节的表是两个迁移方向各自的条件，第 8 节是迁移边界。
5. [`pf-v5.md`](pf-v5.md)：已有的 Profile 证据能支持哪些保证；第 7 节是保证矩阵。
6. [`pf-v6.md`](pf-v6.md)：一条定理通过之后，真实系统得到了什么保证；第 8 节是报告格式与 assurance 矩阵的映射。
7. [`pf-v7.md`](pf-v7.md)：仓库自己的定理有多可信；第 5 节是六类语义层的审计表，第 7 节是综合摘要。
8. [`pf-v8.md`](pf-v8.md)：统一与闭合；第 5 节是统一安全保证定理，第 9 节逐条回答研究问题，第 10 节是五维可信基。只读一篇时读这一篇。

### 互操作语言

1. [`il-v1.md`](il-v1.md)：三层定义（第 3 节）、最大性与其理论价值的说明（第 4、7 节）、空真的边界（第 5 节）、与 `compose` 的连接（第 6 节）。
2. [`il-v2.md`](il-v2.md)：编码结构；第 0 节是摘要，第 5 节是层分离表，第 7 节是可实现性的刻画与缺失条件。
3. [`il-v3.md`](il-v3.md)：在线解码；第 2 节是分块不变性，第 3 节是在线可实现的定义，第 5 节是刻画。
4. [`il-v4.md`](il-v4.md)：一般在线刻画与有限资源；第 1 节是精确码表的必要性，第 4–6 节分别是缓存、状态与有限载体，第 8 节是识别、帧、观察、存储的分离见证。
5. [`il-v5.md`](il-v5.md)：剩余等价与最小状态；第 3、4 节是同状态 ⇒ 剩余等价与状态下界，第 6 节是最小性，第 8 节是 `{00, 10}` 的状态压缩实例，第 9 节是必要与充分条件之间的缺口。
6. [`il-v6.md`](il-v6.md)：计算性边界；第 3、4 节是由有限状态解码器构造剩余表与有限状态刻画，第 5 节是离线与在线，第 6 节是即时拒绝，第 7 节是可实现性层次。
7. [`il-v7.md`](il-v7.md)：回到 HTTP；第 1 节审计所用定理，第 3 节是三层的归约与反例，第 4 节是后缀稳定性与量化消除。
8. [`il-v8.md`](il-v8.md)：写出器条件 `qw_ok` 与 Persistent IL 的精确关系；第 0 节是两层回答，第 4–5 节是对象层（表示差异），第 6 节是字节层见证，第 7、8 节是规范片段及其前提表。
9. [`il-v9.md`](il-v9.md)：声明式接收与发送语言；第 0 节区分两种层次，第 4 节是发送语法定义，第 6、7 节是构造性重建与块长一致性，第 10 节是剩余义务。
10. [`il-v10.md`](il-v10.md)：独立接收语法与发送缺口的分解；第 1 节是独立性审计，第 2–4 节是语法树及其可靠性、完备性，第 6、7 节是规范性子句与 `SendBO = RecvBO ∩ Canonical`，第 8 节区分缺口等价与分类并列出逐类见证。
11. [`il-v11.md`](il-v11.md)：HTTP 语言的可计算语法与在线实现；第 1 节是可计算性审计，第 3、4 节是语法树恢复及其可靠性、完备性，第 5 节是精确码表，第 7 节是在线可实现性与 Persistent 投影的区别。
12. [`il-v12.md`](il-v12.md)：HTTP 语言的状态下界；第 1 节是两种资源模型与「状态」「比特」的含义，第 3 节是分帧下界，第 4 节是完整观察下界，第 5 节是在各语言中重新证明分离性质。
13. [`il-v13.md`](il-v13.md)：可表示性的判定与 Persistent 语言的在线实现；第 1 节是 `qwrite` 中无限表示来源的审计，第 2–4 节是有限表示、上界与判定，第 5 节是 Persistent 精确码表与在线实现，第 6 节是 `x_inc` 与可达性分类。
14. [`il-v14.md`](il-v14.md)：Weak 语言的语言论刻画；第 1 节是 `weak_at` 的审计，第 2–5 节是前缀闭包、可延伸性、拒绝闭包与 `ONeedMore` 的语义，第 6 节是刻画，第 7 节是判定性归约，第 8 节是抽象分离。
15. [`il-v15.md`](il-v15.md)：等待语义与可延伸性；第 1–2 节是执行审计与 fuel，第 3 节是由 `Req` 定义的接受语言与前缀闭包，第 4–5 节是等待的完备性、可靠性反例与 `LiveP` 的否定，第 6–7 节是写出上的判定归约与判定桥。
16. [`il-v16.md`](il-v16.md)：写出上 Weak 判定性的精确边界；第 1 节是构造逻辑审计，第 2–4 节是受限域、等待分类与受限归约，第 5–7 节是可判定片段、证书与判定定理，第 8 节是剩余边界。
17. [`il-v17.md`](il-v17.md)：IL 与 ES 执行语义的连接；第 1 节是接口审计，第 2–3 节是读取器投影与写出、观察桥，第 4–5 节是接受性桥与精确桥，第 6–7 节是执行保持与关闭语义，第 8 节是假设审计，第 9 节登记 IL-Open-01。
18. [`il-v18.md`](il-v18.md)：IL 与 SD 请求走私定义的连接；第 1 节是三种边界的审计，第 2–3 节是消息结束位置与执行、边界桥，第 4 节是三层比较，第 5 节是 RFC 实例与端到端定理，第 6 节是完整性边界。
19. [`il-v19.md`](il-v19.md)：统一入口、审计与冻结。

**IL v1.0 已冻结。** 先读 [`interoperability-language-summary.md`](interoperability-language-summary.md)：第 1 节是最终保证（主定理 `ILConsolidate.il_e2e_recv`）及其边界，第 2–8 节回答互操作语言的核心问题，第 9 节是可信基与假设审计，第 10 节是开放问题登记，第 11 节是冻结。

### 意图保持

**IP v1.0 已冻结。** 先读 [`intent-preservation-summary.md`](intent-preservation-summary.md)：第 1 节是核心问题与最终回答，第 4 节是定理地图，第 8 节是信息损失与边界表，第 9 节是假设审计，第 10 节是开放问题登记与主线交接；需要细节时再读下面的阶段报告。

1. [`ip-v1.md`](ip-v1.md)：转换之后意图是否还在；第 0 节是结论摘要，第 8 节回答 `CommitSemIntegrity` 是否是 IP 实例，第 9 节是退化情形的处理。
2. [`ip-v2.md`](ip-v2.md)：逐字段保持何时推出联合保持；第 0 节是结论摘要，第 7 节是条件格，第 8 节是充要条件及其为何不是循环定义，第 9 节是 n ≥ 3。
3. [`ip-v3.md`](ip-v3.md)：任意有限观察者族的充要条件；第 0 节是结论摘要，第 4 节是「至多一个维度有歧义」的三种形式及其构造性前提，第 10 节比较三种「两两」性质，第 14 节是对 `ip-v2.md` 过强表述的更正。
4. [`ip-v4.md`](ip-v4.md)：只要求可靠或完备时逐字段条件何时提升；第 0 节是精确/可靠/完备三列总表（含源侧与目标侧量化），第 6 节是相对矩形闭包及其接近定义展开的如实评估，第 8 节是量词顺序，第 9 节是严格分离实例。
5. [`ip-v5.md`](ip-v5.md)：授权改写；第 0 节是结论摘要，第 2 节是对 `ip-v4.md` 约束 V 表述的更正，第 6 节是逐字段与联合授权，第 8 节是与 SD 的 `HopSpec`、`Conforms`、`seq`、`EConf` 的对应，第 9 节是授权精确不给出的东西（其中关于消息数量与来源的两句已按 `ip-v6.md` 更正）。
6. [`ip-v6.md`](ip-v6.md)：多消息意图与消息身份；第 0 节是结论摘要，第 2 节是对 IP50 的更正与 SD 边界定义的非形式对应，第 5 节是来源性质的独立性与构造性计数，第 9 节是顺序与身份的分离，第 10 节是关系层与序列层的桥接。
7. [`ip-v7.md`](ip-v7.md)：SD 边界定义与多消息 IP 的形式对应；第 0 节是结论摘要，第 2 节是 SD 定义审计（每个定义量化什么），第 7 节是投影丢失的写方唯一性，第 8、9 节是 `CommitSemIntegrity` 与 `RequestIntegrity` 的两层对应，第 10 节是带身份意图的统一表达及其如实范围，第 11 节是分离与前提最小性。
8. [`ip-v8.md`](ip-v8.md)：多跳归属与精确组合；第 0 节是结论摘要，第 2 节是对 `SDTransMulti`、`HopSpec.seq` 与已有组合定理的审计，第 4 节是逐性质的封闭条件（存在是唯一需要中间界的性质），第 6 节是与 `Path`、`srcN` 的对应总表，第 7 节是三个层次（实际中间消息 ⊊ 关系复合 ⊊ `seq`），第 8 节是组合定理与一致性条件，第 9 节是局部与全局。
9. [`ip-v9.md`](ip-v9.md)：资源敏感的意图保持与统一表达；第 0 节是结论摘要，第 5 节是陷阱（存在匹配不等于归属排他）及唯一性、目标有效下的精确关系，第 6 节是 `RequestIntegrity ⇔ LinearSound` 及前提极小性，第 9 节是多重集与消息身份，第 10 节是不要 `WellAnchored` 时的三分解与无条件统一的边界，第 11 节是 IP-IV 总结与信息损失表。
10. [`ip-v10.md`](ip-v10.md)：IP 在主线 H2/H3→H1 联合执行上的实例化；第 2 节是主线对象审计，第 3 节是通用桥接与复合归属，第 4 节是两个实例定理，第 5、6 节是计数、不复用与单一见证，第 9 节是三个层次与内容策略的确切范围（不是完整 HTTP 语义），第 10 节是假设审计。
11. [`ip-v11.md`](ip-v11.md)：HTTP 字段语义与授权策略审计；第 2 节是 `request`、`Preserve`、`HopSpec` 等对象的表达范围，第 4 节是 `Preserve k` 作为投影观察者之交（目标 A）及它看不到的分量，第 7 节是三个规约的 `AFixes` 判定，第 8 节是具体 nginx 组合策略下的最终保证与成帧缺口，第 9 节是共享见证下的联合字段保证（目标 B），第 10 节是语义覆盖表，第 11 节是假设审计与 IP-VI 开放项。
12. [`ip-v12.md`](ip-v12.md)：精确组合与联合执行统一；第 2 节是 `chain_spec`、`chain_conforms`、`ChainIntegrity3` 与多跳组合定理的依赖审计，第 3 节是单跳、组合规约、精确组合、联合执行四种保证的成帧对照，第 4、5 节是精确组合 `XEConf` 及其对 `chain_spec` 的保守性与严格性（含精度说明），第 6 节是成帧不变量的已证与未决，第 7 节是 H2/H3 联合执行上加强的字段保证，第 8 节是各类保证的关系，第 9 节是统一定理与带定理名的结构图，第 10 节是证明范围、假设审计与闭合评估。

### 闭源 Profile

1. [`profile-research-summary.md`](profile-research-summary.md)：最初的问题与答案、v2 基线、依赖图、信任假设、正反例。
2. 需要细节时再读 [`profile-inference.md`](profile-inference.md)、[`profile-v1.md`](profile-v1.md)、[`impl-evidence.md`](impl-evidence.md)。

### 实现与代码层证明

1. [`assurance.md`](assurance.md)：逐实现的模型与代码关系、按结论的等级矩阵。
2. [`implementations/README.md`](../implementations/README.md)：代码层证明的组织原则。
3. [`nginx-port.md`](nginx-port.md)、[`nginx-bridge.md`](nginx-bridge.md)、[`impl-closure.md`](impl-closure.md)、[`caller-composition.md`](caller-composition.md)：nginx 从 C 到组合定理的每一环；`impl-closure.md` 的 CH、CL、UL 节讲调用方之间的交接、被调方合同的链接（链接等级 L1–L3）与结构体布局的统一。
   [`main-contracts.md`](main-contracts.md)：主定理实际依赖的 18 条被调合同，逐条的迁移闭包与闭合状态（MC）。
4. [`trusted-base.md`](trusted-base.md)：顶层定理每个前提的分类。

### 独立评价

1. [`ev-protocol.md`](ev-protocol.md)：冻结的研究协议；第 3 节是事实基准的独立性规则，第 4 节是两个评价维度（事实符合程度与知识创新程度），第 5 节是版本规则。
2. [`ev-v1.md`](ev-v1.md)：EV-I 阶段报告。开头的结论概要与第 10 节对五个验收问题的回答；第 7 节是 fv-http 相对原始文献增加了什么。数据在 `evidence/ev/`，由 `make check-ev` 检查。
3. [`ev-protocol-v2.md`](ev-protocol-v2.md)、[`ev-v2.md`](ev-v2.md)：EV-II 的协议与报告。第 1 节是 R1–R4 四层与不升级规则，第 4 节是被引用定理的确切范围，第 7 节回答「已知修复时 fv-http 还能多告诉什么」。
4. [`ev-protocol-v3.md`](ev-protocol-v3.md)、[`ev-v3.md`](ev-v3.md)：EV-III 的协议与报告。协议第 4 节是 N0–N4 等级与最低证据；报告开头回答「fv-http 是否证明了文献没有论证的原则关系」，第 4 节是文献优先性检索，第 6 节区分能公开主张的内容与仍需外部确认的内容。
5. [`ev-protocol-v4.md`](ev-protocol-v4.md)、[`ev-v4.md`](ev-v4.md)：EV-IV 的协议与报告。协议第 2 节冻结评价对象，第 3 节是依赖边类型，第 4 节是 R3a–R3d；报告开头回答「组合定理是否真正依赖 VST 成果」，第 6 节是实现保证矩阵，第 8 节是未清偿义务与允许的公开主张。
   主线对 EV-IV 的回应见 [`vst-link.md`](vst-link.md)（VL）：七个 VST 单元与组合定理在同一内核中检查（`implementations/nginx/e2e/`），合同前提由 Ltac 从 funspec 对象读出，决策的每类调用都是已证合同的实例，`Joint.nginx_c_sat` 在同一次运行上给出跨层前提的联合满足；第 5 节列出仍是合取而非蕴含的部分。
6. [`ev-protocol-v5.md`](ev-protocol-v5.md)、[`ev-v5.md`](ev-v5.md)：EV-V 的协议与报告。协议第 2 节是三个评价组的材料范围，第 4 节是强度与增量类型；报告第 3 节是增量知识矩阵，第 5 节是证明项级依赖。
7. [`ev-protocol-v6.md`](ev-protocol-v6.md)、[`ev-v6.md`](ev-v6.md)：EV-VI 的协议与报告，即最终评价；[`ev-protocol-v7.md`](ev-protocol-v7.md) 是 EV-FINAL 的冻结前勘误（报告第 9 节），之后 EV v1.0 闭合，不开启 EV-VII。
   - 协议第 3 节是陈述核对与解释边界：谓词名不是已证性质，见证只支持存在性。
   - 协议第 5 节是分维评分。
   - 报告开头回答五个最终问题，第 2 节是 18 处陈述问题，汇总块的 EV59 是对外主张清单。
8. [`ev-limitations.md`](ev-limitations.md)：样本、来源、方法、版本、修复保证、独立性、文献检索、实现保证、对照评价与最终评价的局限。

EV 不是新的理论，而是对其他分支结论的外部检验：一条 Rocq 定理通过，只说明形式化命题成立，不说明它对历史文献的解释正确。

### 协议安全基础

1. [`ps-v1.md`](ps-v1.md)：PS-I 阶段报告。PS01、PS02 是 Kettle *HTTP/1.1 Must Die* 的主张表与分类（每条注明原文章节与是否在范围内）；PS04、PS05 是 `req_unique` 与 `stream_comparable` 的量词审计；PS10 是条件分帧定理的陈述、自然语言解释与它不说明的事。
2. `theories/PSDefs.v`：与协议无关的读方之间的四种差异、共同接受唯一性的判据（`below_common_coaccept`）及其必要性（`coaccept_unique_join`）、三层性质的强弱与反例。
3. `theories/PSH1.v`：HTTP/1.1 实例、非空性与 `ps1_conditional_framing`。
4. [`ps-v2.md`](ps-v2.md)：PS-II-A。PS13 是三层行为集合的对应表，PS15 是 `Covered` 与 RFC 符合的关系，PS19 是三类保证的关系表与 Expect 实例，PS20 是 PS-I 各结论的重新归属。代码在 `theories/PSConform.v`（通用）与 `theories/PSH1Conform.v`（fv-http 实例）。
5. [`ps-v3.md`](ps-v3.md)：PS-II-B。开头的核心关系表给出五种翻译状态下安全性质与见证的迁移方向；PS27、PS28 是 `ob82`、`ob100` 的审计表；PS29 是 `Allowed` 与 MUST 级符合的已有与缺失关系；PS30 是 PS-I、PS-II-A 各结论的重新归属。代码在 `theories/PSAdequacy.v`（通用）与 `theories/PSH1Adequacy.v`（fv-http 实例）。
6. [`ps-v4.md`](ps-v4.md)：PS-II-C。PS34 是可表达性的充要条件，PS37、PS38 是迁移表，PS39 把 PS-II-B 的结论逐条改写为带可实现性前提的形式，PS40 区分自由上下文结论、可实现上下文结论与外部义务。代码在 `theories/PSRealize.v`（通用，复用 PF）与 `theories/PSH1Realize.v`。
7. [`ps-v5.md`](ps-v5.md)：PS-III-A。PS44 是局部保证与系统保证的关系矩阵，PS46、PS47 是单跳与多跳的条件陈述，PS50 是系统组合保证矩阵。
8. [`ps-v6.md`](ps-v6.md)：PS-III-B。PS52–PS54 是中继合同，PS59 是有限链 HTTP 组合定理，PS60 是 HTTP 组合保证矩阵。代码在 `theories/PSH1Chain.v`。
9. [`ps-v7.md`](ps-v7.md)：PS-III-C1。PS64 是四类字段合同及其策略保持条件，PS68 是多跳字段组合定理，PS70 是字段策略保证矩阵。代码在 `theories/PSH1Field.v`。
10. [`ps-v8.md`](ps-v8.md)：PS-III-C2。PS72 是保证来源（继承、建立）的定义，PS75 是固定重写独立建立后端策略的条件，PS80 是 K17 防御评价矩阵。代码在 `theories/PSH1Defense.v`。
11. [`ps-v9.md`](ps-v9.md)：PS-III-D1。PS81 是既有最弱条件理论的盘点，PS83–PS84 是最弱性与唯一性，PS86 是复合，PS87 区分部分正确性与进展。代码在 `theories/PSWlp.v`。
12. [`ps-v10.md`](ps-v10.md)：PS-III-D2。PS92 是流级最弱条件，PS95 是逐消息可分解的充要条件，PS96、PS97 区分完整交付与前缀交付，PS100 是最弱性评价矩阵。代码在 `theories/PSStream.v`。
13. [`ps-iii.md`](ps-iii.md)：PS-III 总结与冻结。先读这一篇：六个问题的回答、系统组合总矩阵、核心定理与依赖图、K03/K09/K17/K18 的组合评价与开放问题 PS-Open-01–18 都在这里。
14. [`ps-v11.md`](ps-v11.md)：PS-IV-A。PS101 是三种协议已有定理的盘点，PS103、PS104 是共同观察与协议专有观察，PS108 是观察适切性审计，PS110 是第一张跨协议保证矩阵。代码在 `theories/PSCross.v`。
15. [`ps-v12.md`](ps-v12.md)：PS-IV-B。PS111 是帧层已有证明的盘点（输入、可变参数、固定状态），PS112 区分唯一解码、共同接受唯一与完整消费，PS117 是帧层到消息层的组合，PS120 是第二版跨协议矩阵与 K13 数学成分的评价。代码在 `theories/PSFrame.v`。
16. [`ps-v13.md`](ps-v13.md)：PS-IV-C。开头是 PS-F28、PS-F29（HTTP/3 精确字节分解与字节边界一致），PS121 是身份理论盘点，PS123 把身份安全与交付侧性质分开，PS127 是可达执行上的身份，PS130 是第三版跨协议矩阵。代码在 `theories/PSSplit.v`、`theories/PSIdent.v`。
17. [`ps-v14.md`](ps-v14.md)：PS-IV-D1。开头是 PS-F31、PS-F32（PS127 的措辞与身份级恰好一次提交），PS131 是已有翻译定理盘点，PS132 是翻译保证的统一形式，PS134–PS138 按边界、内容、目标、Host、身份逐项给出，PS140 是翻译保证矩阵。代码在 `theories/PSTrans.v`。
18. [`ps-v15.md`](ps-v15.md)：PS-IV-E。PS141 把 K13–K15 拆成带量词、范围与比较对象的子主张，PS143 核对边界唯一能推出什么，PS147 是降级的证明义务分配，PS149 是 K13–K15 的证据与结论矩阵，PS150 是 PS-IV 综合评价。代码在 `theories/PSClaims.v`。
19. [`ps-ii.md`](ps-ii.md)：PS-II 总结与冻结。先读这一篇：核心定理表、依赖图、迁移方向总表、K01–K20 的当前评价与开放问题都在这里。

PS 与 EV 的区别：EV 检验 fv-http 自己的结论，PS 检验外部提出的协议安全主张。一条主张与模型「一致」不等于被证明：PS-I 只在已形式化片段中证明分帧层面的结论，经验、概率与工程判断只登记不评价。
20. [`ps-iv.md`](ps-iv.md)：PS-IV 总结与冻结。先读这一篇：核心定理与依赖图、`PROVED` 与 `REFUTED_IN_MODEL` 的审计、共同观察的信息损失、边界/内容/身份/交付/组合五维矩阵、K13–K15 的最终评价与开放问题 PS-Open-19–25 都在这里。
21. [`ps-v16.md`](ps-v16.md)：PS-V。PS152 区分充分、必要与唯一，PS153 是 HTTP/1.1 条件安全定理及其完整前提，PS154、PS155 评价 K16 的「唯一」与「长期可行」，PS156–PS158 评价 K17 各项，PS160 是 K01–K20 的最终评价。本阶段没有新增定理。
22. [`ps-final.md`](ps-final.md)：PS-FINAL，PS 分支的闭合文档。第 1 节是五个最终问题，第 3 节是 K01–K20 的最终评价，第 4 节审计全部否定性结论，第 5 节是保证矩阵，第 6 节是开放问题归属，第 9 节说明闭合检查。

### 证明资产登记

1. [`asset-registry.md`](asset-registry.md)：登记表的字段、证明状态的四个维度（源码、编译、独立内核检查、公理审计）为什么分开、可信前提与可计算性的分类、各证据等级体系怎样原样引用。
2. [`ar-i.md`](ar-i.md)：现有索引的盘点、31 条试点、`rocqchk` 重检结果与局限。
3. [`ar-ii.md`](ar-ii.md)：依赖图的节点与边、哪些边只能来自机器证据、信任为什么不沿依赖传播、CI 证据与新鲜度规则、试点发现。
4. [`ar-iii.md`](ar-iii.md)：精化条件的完整性、信任项的处置、外部证据登记表的结构、主张分层与状态、独立性怎样计算、生命周期与冲突。
5. [`ar-iv.md`](ar-iv.md)：全局一致性规则、改动影响怎样沿证明、语义、证据三条路径传播、门禁的三档、PR 报告怎样读。
6. [`ar-final.md`](ar-final.md)：条件集合审计、四阶段追溯、历史回放、四类研究结论、证据边界、可信基、剩余局限与 AR v1.0 冻结声明；[`ar-interface.md`](ar-interface.md)：查询命令与兼容性规则；[`ar-maintenance.md`](ar-maintenance.md)：新增资产、更新证据、复核语义关系与版本迁移的流程。
7. 查一条结论时，先运行 `python3 scripts/ar-query.py asset <编号>`（或 `ar-final.py trace`）一次看到四个阶段；需要细节时运行 `python3 scripts/ar-graph.py explain <编号或名字>` 看它依赖什么、哪些前提没有证明、各假设有哪些证据；再用 `python3 scripts/ar-evidence.py explain <证据或主张编号>` 看某条证据从哪来、是否独立、是否仍有效；最后在 `registry/assets.json` 中按 `evidence_levels` 与 `indexes` 回到各研究线的原始记录。

### Profile–执行–走私对应

1. [`pes-v1.md`](pes-v1.md)：PES-I 阶段报告。PES06 是 `E2EContracts` 16 项合同的分类表，PES07 是执行到 SD 观察的映射表，PES09 是统一定理的陈述与证明链，PES10 是 P3 所需的表达能力清单与待证义务。
2. `theories/PESH1.v`：单跳 HTTP/1.1 统一定理 `pes09_h1`、`pes09_ext`，读取器合同的推导，非空性与边界见证。
3. `theories/PESContracts.v`：`E2EContracts` 中由 Profile 推出的四项与 `pes06_contracts`。
4. [`pes-v2.md`](pes-v2.md)：PES-II-A。PES13 是写出方契约，PES14、PES15 是规范层面的相容关系及其由组件条件推出，PES18 是双组件统一定理，PES19 是非空实例与前提审计。代码在 `theories/PESWriter.v`。

### Profile 3.0
5. [`pes-v3.md`](pes-v3.md)：PES-II-B。PES22 是有状态合同，PES24、PES25 是可达状态上的契约与忠实性，PES27 是有状态执行与 `CompTrace` 的对应，PES28 是单跳 SD 安全，PES29 是无状态特例。代码在 `theories/PESState.v`。

1. [`p3-v1.md`](p3-v1.md)：P3-I 阶段报告。P302 是无状态性的刻画，P303 是接口及其与 PES-I 清单的对照，P308 是观察范围，P309 是严格性及其对观察域的依赖，P310 是待证义务。
6. [`pes-v4.md`](pes-v4.md)：PES-II-C。PES31 是事件与状态对照表，PES35 是对应范围，PES37、PES38 是两个方向的模拟，PES39 是同一执行上的统一定理，PES-F02 是稳定性差距。代码在 `theories/PESInc.v`。
2. `theories/P3Core.v`：协议无关的接口、轨迹语义、无状态性刻画与抽象见证；`theories/P3Embed.v`：HTTP/1.1 实例、v1/v2 嵌入、契约提升与严格性；`theories/P3Baseline.v`：汇总定理。
7. [`pes-v5.md`](pes-v5.md)：PES-III-A。PES41 是对 PES18 无状态写出方假设的审计，PES43 是写出方契约，PES44 是写出历史与实际写出记录的对应，PES47 是双端执行，PES48 是双端 SD 安全与归属，PES49 是无状态特例。代码在 `theories/PESJoint.v`。
3. [`p3-v2.md`](p3-v2.md)：P3-II-A 阶段报告。P3-F01 是普通前向模拟不足的反例，P317 是前缀与完整观察的区分，P319 是包含与模拟的关系，P318 是嵌入上的保持范围。
8. [`pes-f001-review.md`](pes-f001-review.md)：PES-F04 与 PES-R01–R07。第一部分是两端都有状态的 PES48 实例（代码在 `theories/PESJointInstance.v`），第二部分是 F001 跨层审查，PES-R07 是 G1–G4 的评价（字段由 `scripts/check-pes-review.py` 检查）。
4. [`p3-v3.md`](p3-v3.md)：P3-II-B 阶段报告。P321 是已有增量语义的审计，P325 是完整与增量观察的包含方向，P326 是分段一致性的条件与反例，P329 是与 `lstep` 的对应；`theories/P3Inc.v` 是增量语义，`implementations/nginx/bridge/P3LifeBridge.v` 是桥接。
9. [`pes-v6.md`](pes-v6.md)：PES-III-B。PES52 是内部、接口与外部事件的区分，PES54 是投影保留与隐藏的信息，PES55 是可靠性，PES56 是非唯一性与可辨识条件，PES57 是策略假设与组件合同的分层，PES59 是统一入口。代码在 `theories/PESObs.v`。
5. [`p3-v4.md`](p3-v4.md)：P3-II-C 阶段报告。P3-F02 是四种确定性，P333–P335 是三档稳定性与两个反例，P336 是增量观察保持，P337–P339 是契约提升、`SLe` 对应与嵌入保守性；`theories/P3Stable.v` 的稳定性定义与 PES 线程共用。
10. [`pes-v7.md`](pes-v7.md)：PES-III-C1。PES61 是 16 项字段与 P3 对象的重新审计，PES63、PES64 是编解码同步合同由组件合同推出及其适用域，PES65、PES67 是 `c_info`、`c_ctx`、`c_hv` 的归属，PES66 是翻译器与 ES 路径的对应与差异，PES68 是精化下的保持，PES69 是统一合同迁移定理，PES70 是来源矩阵。代码在 `theories/PESCodec.v`、`theories/PESCross.v`、`theories/PESTrans.v`、`theories/PESMigrate.v`。
6. [`p3-v5.md`](p3-v5.md)：P3-III-A 阶段报告。P3-F03 是前缀精化的三种可能，P341 是已有组合机制的审计，P345 是重建与状态封装，P347 是哪些精化可组合；`theories/P3Compose.v` 是协议无关的组合，`theories/P3PContract.v` 是 HTTP 实例上的前缀契约。
7. [`p3-composition-audit.md`](p3-composition-audit.md) 与 [`p3-f001-review.md`](p3-f001-review.md)：组合定理的适用范围（矩阵、前提、证明义务、能支持的系统声明）与 F001 专项审查（对象比较、覆盖层次、契约差异、责任边界、证据地位、G1–G4 评价）；辅助引理在 `theories/P3Audit.v`。两份独立报告与 PES 线报告的联合归档见 [`f001-joint-review.md`](f001-joint-review.md)。
8. [`p3-v6.md`](p3-v6.md)：P3-III-B 阶段报告。P351 是现有契约与证据等级的审计，P352、P353 是适用范围与三种满足关系，P355 是分解合同，P357 是系统精化定理，P359 是实例与独立性，P360 是系统 Profile 契约与证据义务的汇总。
9. [`p3-v7.md`](p3-v7.md)：P3-F06 与 P3-III-C1 阶段报告。P3-F06 区分状态投影与状态所有权，P361 是已有编解码器与翻译器的审计，P366 是编解码组合的消息保持，P368 是翻译器的语义对应，P369 说明 `system_refines` 何时适用，P370 是合同清单与证据边界。
10. [`p3-v8.md`](p3-v8.md)：P3-III-C1-B 阶段报告。P371 是审计，P372–P374 是联合不变量接口，P376 是组合定理，P377 是特例，P378 是编解码器实例，P379 是前提的必要性，P380 是汇总与适用范围。
11. [`p3-v9.md`](p3-v9.md)：P3-III-D1 阶段报告。A01 是同步假设的审计，A02 是带缓冲组合，A03–A04 是异步联合不变量接口与同步特例，A06 是组合定理，A07 是编解码器实例，A09 是前提的必要性，A10 是汇总与适用范围。
12. [`p3-v10.md`](p3-v10.md)：P3-III-C2-A 阶段报告。开头的表给出四项 ES 流式合同各自的可靠性前提、存在性前提与适用域；P381 是审计，P383–P385 是翻译器，P386–P387 是验证器，P388 是流水线上的联合不变量，P389 是 HTTP 实例与反例，P390 是汇总。
13. [`p3-v11.md`](p3-v11.md)：P3-III-C2-B 阶段报告。开头的表给出 `RdOnline` 与 `c_ef` 的组件层前提；P391 是审计（含 `kp`），P392–P395 是读取器、写出方、核算与生命周期，P396 是写出方与读取器的联合不变量，P397 是 `RdOnline` 的推导，P398 是提前响应，P399 是 RFC 实例，P400 是汇总。
14. [`p3-v12.md`](p3-v12.md)：P3-F07 编号规则与 P3-III-D2 阶段报告。开头的表给出异步系统精化的各层结论；P3-101 是同步与异步的差异，P3-102–P3-105 是分解、初始条件、步对应与隐藏，P3-106–P3-107 是系统精化，P3-108 是轨迹与 `KBy` 的保持，P3-109 是实例，P3-110 是汇总。
15. [`p3-v13.md`](p3-v13.md)：P3-F08 与 P3-III-D3 阶段报告。开头的表给出观察层次；P3-F08 是顺序信息损失的反例，P3-111 是接口审计，P3-112–P3-115 是顺序观察、投影、恢复条件与预序，P3-116–P3-117 是保序条件与顺序合同，P3-118 是系统定理的迁移，P3-119 是安全性质，P3-120 是汇总。
16. [`p3-v14.md`](p3-v14.md)：P3-IV-A 阶段报告。开头的表给出 PC 符合性与 P3 顺序包含的关系；P3-121 是审计，P3-122–P3-125 是适配接口，P3-126–P3-127 是精化与前缀范围，P3-128 是合成与 nginx 实例，P3-129 是证据等级，P3-130 是统一入口。
17. [`p3-v15.md`](p3-v15.md)：P3-IV-B 阶段报告。开头的表分两层给出结论；P3-F09 是 PC 基线，P3-131–P3-134 是 nginx 组件层的具名实例与见证，P3-135–P3-137 是链级事件与投影，P3-138 是系统级定理，P3-139 是 PES 入口，P3-140 是汇总与 N16–N18 的安排。
18. [`p3-v16.md`](p3-v16.md)：P3-IV-B-FINAL 阶段报告。P3-F10 区分三种非空见证；P3-141 是与 PES 入口的接口表，P3-142–P3-143 是 RFC 参考后端实例，P3-144 是联合执行见证，P3-145 是证据等级与适用范围。
19. [`p3-v17.md`](p3-v17.md)：P3-IV-C 冻结前审计。P3-148 是观察与精化关系的蕴含矩阵，P3-149 是组合定理的条件表，P3-152 是开放义务的最终状态，P3-153 是给 MT 的接口说明；覆盖表在 [`profile-v3-coverage.md`](profile-v3-coverage.md)。
11. [`pes-v8.md`](pes-v8.md)：PES-III-C1-B。PES71、PES72 是量化范围与三种输入域，PES73–PES75 是受限域合同的迁移及其与原合同的关系，PES74 含 ES 响应成帧的受限域版本，PES76、PES77 是四层观察与复合，PES78 是联合不变量，PES79 是合成验证。代码在 `theories/PESDomain.v`、`theories/PESJointInv.v`。
20. [`p3-final.md`](p3-final.md)：Profile 3.0 正式冻结。P3-156 是依赖分类与外部依赖的版本管理，P3-157 是冻结清单与变更规则，P3-159 是剩余义务的归属；冻结记录在文末。
12. [`pes-v9.md`](pes-v9.md)：PES-III-C2-A。PES81、PES82 是四个流式合同的量化范围与组件投影，PES83–PES86 是由组件推出的四个字段（`c_prefix` 只在合法域上），PES87 是 `c_lim` 的独立性，PES88 是合法域、可达域与全称合同的关系，PES89 是扩展的合同入口，PES90 是更新的来源矩阵。代码在 `theories/PESStream.v`、`theories/PESStreamMigrate.v`。
13. [`pes-v10.md`](pes-v10.md)：PES-III-C2-B。PES91、PES92 是响应合同的审计与组件投影，PES93–PES96 是 `c_online`、`c_ef` 的推导，PES97 是 `PrefixC` 使用位置的审计表，PES98 是合法请求类型上的实例化，PES99 是两个统一入口，PES100 是更新的来源矩阵。代码在 `theories/PESResp.v`、`theories/PESEntry.v`。
14. [`pes-v11.md`](pes-v11.md)：PES-III-D1。PES101 是执行状态中请求类型的出现位置，PES102–PES106 是遗忘映射、状态对应、单步模拟与可达状态，PES107 是 `SafeS` 的迁移，PES108 是交付计数结论的量化范围，PES109 是原实例上的合法域安全入口，PES110 是矩阵与未决义务的最终状态。代码在 `theories/PESExec.v`、`theories/PESExecEntry.v`。
15. [`pes-v12.md`](pes-v12.md)：PES-F11、PES-III-D2。PES-F11 是双层合同矩阵，PES111–PES112 是语义接口与 `JExec`、`aseq` 的对应，PES113 是双端执行的顺序观察，PES114 是各性质依赖的观察信息，PES115–PES117 是 `Guar`、`Causal`、归属的迁移，PES118 是执行对应合同，PES119 是统一定理与合成实例，PES120 是汇总。代码在 `theories/PESSys.v`、`theories/PESSysEntry.v`。
16. [`pes-v13.md`](pes-v13.md)：PES-IV-A。PES121–PES122 是对应合同的关系审计与前提来源，PES123–PES125 是由局部义务构造 `StateCorr`、`OrdCorr`，PES126 是经观察包含的充分条件，PES127 是关闭事件的观察范围，PES128 是不枚举的合成实例，PES129–PES130 是接入统一定理与 P3-IV-A。代码在 `theories/PESCorr.v`、`theories/PESCorrEntry.v`。
17. [`pes-v14.md`](pes-v14.md)：PES-F12、PES-IV-B。PES-F12 区分接受存在性、进展与活性，PES131–PES132 是 PC 链、P3 与 PES 的观察范围与事件分类，PES133–PES134 是链的 PES 投影，PES135–PES137 是参考组件义务、来源与链到缓冲组合的包含，PES138 接入 `pes130_on`，PES139 是 RFC 后端与非空实例，PES140 是联合定理、依赖链与缺口。代码在 `theories/PESChain.v`、`theories/PESChainInst.v`。
18. [`pes-v15.md`](pes-v15.md)：PES-F13、PES-IV-B-FINAL。PES-F13 区分 `KA_s` 的三个命题，PES141–PES142 是接口表与复用的 RFC 结论，PES143 是 nginx 实现模型与 RFC 后端的具名定理，PES144 是联合执行见证上的实例，PES145 是最终依赖矩阵与四级成果。代码在 `implementations/nginx/bridge/PESNgxChain.v`、`implementations/nginx/bridge/PESNgxRfc.v`。
19. [`pes-v16.md`](pes-v16.md)：PES-IV-C，PES 1.0 冻结前的审计。PES146 是定理清单，PES147 是 ES-FINAL 矩阵核对，PES149 是性质关系矩阵（`theories/PESRel.v`），PES150 是 `pes143`、`pes144` 的实际证明依赖（`scripts/pes-deps.py`、`docs/pes-deps.txt`），PES152 是 PES-O1–O50 的归属，PES155 是统一入口 `implementations/nginx/bridge/PESPreFreeze.v` 与候选冻结清单（`scripts/pes-freeze.py`、`docs/pes-v1-candidate.txt`）；覆盖范围见 [`pes-coverage.md`](pes-coverage.md)；统一审计是 `scripts/pes-audit.sh`。
20. [`pes-final.md`](pes-final.md)：PES 1.0 正式版本（FROZEN）。PES-F14 是 PES-O50 按 PC 新证据的拆分，PES157 是冻结清单的外部依赖边界与版本变更规则，PES159 是最终性质关系矩阵，PES160 是冻结后必须保留的逻辑区别与研究分工。入口是 `implementations/nginx/bridge/PESFinal.v`，清单是 [`pes-v1-frozen.txt`](pes-v1-frozen.txt)，审计是 `scripts/pes-audit.sh`。

### 元理论 MT

1. [`mt-v1.md`](mt-v1.md)：MT-I 阶段报告。开头的结论是总览；MT01–MT03 是研究域、双层语义与观察，MT04 是上下文等价，MT05 是独立标准与 DA 候选，MT06–MT08 是三个性质，MT09 是退化模型表，MT10 是终极命题、有限实例与 Profile v3、SD v1.0 的义务清单。代码在 `theories/MT*.v`，基础文件先读 `theories/MTUniverse.v` 与 `theories/MTCentral.v`。
2. [`mt-v2.md`](mt-v2.md)：MT-I 复审修正与 MT-II-A。MT-F01 是语义命题的强度（NV6b），MT-F03 是有效命题与 Σ 类型判定器，MT11–MT13 是上下文等价与商语义，MT14–MT20 是可表达性的必要条件、充分条件、反例与表示定理。代码在 `theories/MTSemanticStrength.v`、`theories/MTEffective.v`、`theories/MTEquivalence.v`、`theories/MTCharacterization.v`、`theories/MTMinimal.v`、`theories/MTRepresentation.v`。
3. [`mt-v3.md`](mt-v3.md)：MT-II-A 补强与第一个 HTTP 研究域。MT-F05、MT-F06 是有效命题的约化与固定候选，MT-F07 是商空间表述，MT21–MT29 是 H1 研究域、Profile v3 后端空间、过近似、上下文等价与证明义务，MT30 是第一份 HTTP 表达能力评估。代码在 `theories/MTHttp.v`、`theories/MTHttpHap.v`。
4. [`mt-v4.md`](mt-v4.md)：MT-II-B 复审修正与上下文精确性。MT-F08 是观察见证与不可表达，MT-F09 是静默步与非空性，MT-F10 是有效表示边界，MT31–MT35 是端口轨迹与 `Par` 组合性，MT36–MT37 是上下文等价与反向迁移，MT38 是缓冲式后端的精确实例，MT39 是环境相对精确性，MT40 是 HTTP 表示定理。代码先读 `theories/MTPortTrace.v`，再读 `theories/MTHttpCompose.v`、`theories/MTHttpBuf.v`、`theories/MTHttpEff.v`。
5. [`mt-v5.md`](mt-v5.md)：MT-II 收尾与 MT-III-A。MT-F11 是 H1X 最大性，MT-F12 是表示的四个层次，MT41–MT45 是执行层标准、观察充分性与三阶段分解，MT46 是独立标准清单，MT47–MT50 是 H1 执行层与独立 HTTP 基准。代码在 `theories/MTSufficiency.v`、`theories/MTHttpCrit.v`。
6. [`mt-v6.md`](mt-v6.md)：MT-III-B。MT-F13 是三个固定基准，MT-F14 是固定模型上的非平凡性，MT-F15 是五个性质的分类；MT51–MT54 是 SD 载体、锁步执行、观察携带的信息与观察到载体的义务，MT55–MT57 是良构性、基准迁移与条件性保持，MT58 是复用登记，MT59 是受限 H1 实例。代码先读 `theories/MTSDCarrier.v`，再读 `theories/MTBaseline.v`。
7. [`mt-v7.md`](mt-v7.md)：MT-III-B2。MT-F16–MT-F18 是 MT-III-B 的量词与关系更正；MT61 是术语与量词表，MT62–MT65 是三层等价、包含、反例与精化，MT66 是性质族，MT67 是完整行为与性质族的精确关系，MT68 是四种独立性，MT69 是继承矩阵，MT70 是八维报告与范围。代码在 `theories/MTPropExpr.v`。
8. [`mt-v8.md`](mt-v8.md)：MT-III-C。MT71 是 SD 1.0 主张清单，MT72 是三种完备性，MT73 是独立标准来源，MT74–MT76 是分阶段的忠实性与迁移，MT77 是不同标准，MT78 是研究域，MT79 是与 EVAL 的接口，MT80 是语义评价报告。代码先读 `theories/MTSemAdequacy.v`，再读 `theories/MTSDAssess.v`。
9. [`mt-v9.md`](mt-v9.md)：MT-III-D。MT-F23–MT-F26 是 MT-III-C 的复审更正，MT81–MT83 是系统级性质与系统等价，MT84–MT85 是单向迁移与跨模型统一，MT86 是上下文，MT87–MT89 是有限证据、EVAL 接口与假设登记。代码在 `theories/MTSystem.v`。
10. [`mt-v10.md`](mt-v10.md)：MT-IV-A。MT91 是现有定义审计，MT92 是三个层次，MT93–MT95 是表示与翻译，MT96–MT98 是统一性与计算依据，MT99 是抽象实例。代码在 `theories/MTEffPres.v`。
11. [`mt-v11.md`](mt-v11.md)：MT-IV-B。有限性分类与分离矩阵、到可判定性的附加条件矩阵、计算依据矩阵。代码在 `theories/MTFinite.v`，合成实例在 `theories/MTFinInst.v`。
12. [`mt-v12.md`](mt-v12.md)：MT-IV-C。三种可判定、计算性主张审计、外部库评估与依赖决策。代码在 `theories/MTComput.v`。
13. [`mt-v13.md`](mt-v13.md)：MT-IV-D。语义充分性到抽象判定器的条件与反例。代码在 `theories/MTRelDec.v`。
14. [`mt-v14.md`](mt-v14.md)：MT-IV-FINAL。四层传递条件、否定结果分类、对研究目标第三项的义务矩阵。代码在 `theories/MTSynth.v`。
15. [`mt-v15.md`](mt-v15.md)：MT-V-A。四项研究目标的联合形式化与平凡满足审计。代码在 `theories/MTJoint.v`。
16. [`mt-v16.md`](mt-v16.md)：MT-V-B1。候选准入、判定器分离、评价结果层与 Profile v3、SD v1.0 的字段映射。代码在 `theories/MTAdmit.v`。
17. [`mt-v17.md`](mt-v17.md)：MT-V-B2。目标与字段依赖、解释三层关系、兼容矩阵与证据等级。代码在 `theories/MTEval.v`。
18. [`mt-v18.md`](mt-v18.md)：MT-V-C。跨分支综合、联合义务总表与当前证据边界。想知道四项研究目标现在各自到哪一步，先读它的第 0、9、10 节。
19. [`mt-final.md`](mt-final.md)：MT-FINAL。最终报告，可以单独读。只读一篇时读它；它的第 13 节是各阶段报告的索引，第 11 节是核心定理索引。

### 理论解释能力评价 EVAL

1. [`eval-protocol.md`](eval-protocol.md) 与 [`eval-protocol-v2.md`](eval-protocol-v2.md)：冻结的评价协议；v2 只写改动（五维外部判断、读取状态与可靠性、未达到原因次序、条件推导覆盖率、历史锚定）。v1 第 2 节是来源途径与逐节穷举，第 3 节是评价单位与去重键，第 5 节是 L0–L5 的必要证据，第 6 节是前提依据的 I、S、O 三类与独立性检查，第 8 节是七项指标与分母。
2. [`eval-v1.md`](eval-v1.md)：EVAL-I 报告。第 0 节是交叉评审后的修正，第 2 节是目录与全文取得后的更正，第 5 节是已有成果索引，第 6 节是验收问题的自查，第 8 节是需要研究负责人决定的事项，第 9 节是脚本生成的汇总与现象清单。
3. [`eval-protocol-v3.md`](eval-protocol-v3.md) 与 [`eval-v2.md`](eval-v2.md)：EVAL-II 的协议与报告。报告第 3 节是定理审计（陈述更正、普遍性、前提依据、可满足性、结论泄漏），第 4 节是现象—定理对应，第 5 节是 L1、L2 判定的理由，第 7 节是已经建立的结论及其适用边界，第 9 节是脚本生成的汇总与逐现象判定。
4. [`eval-protocol-v4.md`](eval-protocol-v4.md)、[`eval-v2b.md`](eval-v2b.md) 与 [`eval-v3.md`](eval-v3.md)：EVAL-II 的更正与 EVAL-III。协议 v4 第 1、2 节是主张级对应与严格、条件蕴含的规则，第 3、4 节是两套指标与证据强度，第 5 节是表示的判据；round-2b 报告第 1 节复核 PH-09；EVAL-III 报告第 2 节是嵌入与组合项审查，第 3 节是三个维度的判定，第 5 节是结论与证据边界。
5. [`eval-protocol-v5.md`](eval-protocol-v5.md) 与 [`eval-v4.md`](eval-v4.md)：EVAL-IV。协议第 1 节是 SD 的判定对象与对象来源，第 2 节是外部五维与 SD 性质的单向对应，第 3 节是可比较条件与等级，第 4 节是检索清单；报告第 4、5 节审计边界与数目判断，第 7 节是四个对照，第 9 节是结论与使问题可回答所需的工作。更正见 [`eval-protocol-v6.md`](eval-protocol-v6.md) 与 [`eval-v4b.md`](eval-v4b.md)：协议第 1 节是对象的证据状态，第 2、3 节是两类一致性与能检验误报的判断；报告第 3 节更正 `eval-v4.md` 第 9 节。
6. [`eval-protocol-v7.md`](eval-protocol-v7.md) 与 [`eval-v5.md`](eval-v5.md)：EVAL-V。协议第 0 节是三种证据等级与三条约束，第 1 节是联合表示的四部分，第 2 节是前提依据的四类，第 3 节是条件推导与独立解释的条件，第 6、7 节是 L4、L5 的两套统计；报告第 5 节列出全部条件推导的蕴含式，第 9 节是一般主张，第 10 节是结论与证据边界。
7. [`eval-protocol-v8.md`](eval-protocol-v8.md) 与 [`eval-final.md`](eval-final.md)：EVAL-VI，第一阶段的最终报告。报告第 0 节是裁决与三个命题，第 2 节回答 EQ1–EQ6，第 4 节是推导拆分，第 6 节是敏感性分析，第 8 节是第二阶段比较基线的两层与 JD-I 的对应；汇总块是最终能力矩阵。

### 第二阶段与联合设计评审 JD

1. [`phase-2.md`](phase-2.md)：第二阶段的目标、职责、各阶段入口条件与评价程序。
2. [`jd-v1.md`](jd-v1.md)：JD-I 报告。先读第 0 节的结论，再读第 4 至 6 节（层次、解释集合、不足的原因）与第 9 节的决策准则。数据在 `evidence/jd/round-1/`，程序是 `scripts/jd_eval.py`。
3. [`jd-ii-a-v1.md`](jd-ii-a-v1.md)：JD-II-A 报告。第 0 节是结论与矩阵；接口清单在第 2 节，剩余义务在第 10 节。定理在 `theories/JDDomain.v`、`theories/JDCarrier.v`、`theories/JDProfile.v`、`theories/JDSystem.v`。
4. [`jd-ii-b-v1.md`](jd-ii-b-v1.md)：JD-II-B 报告。第 0 节是结论，第 10 节是系统级能力矩阵。定理在 `theories/JDLift.v`。
5. [`jd-c1-eval-v1.md`](jd-c1-eval-v1.md)：TD-Σ-L2-C1 的第一轮独立评价。开头是结论，第 9 节是结果、裁决与原因；第 2 节是评价单位与分母，第 5 节说明这一轮能说明什么。
4. [`jd-c-v1.md`](jd-c-v1.md)：JD-C-I 报告，多个候选理论的比较。第 0 节是结论，第 4 节是比较关系，第 5 节是退化情形，第 6、7 节是三个候选。定理在 `theories/JCOrder.v`、`theories/JCLocal.v`、`theories/JCBound.v`、`theories/JCCompare.v`。
5. [`jd-c-ii-v1.md`](jd-c-ii-v1.md)：JD-C-II 报告。第 0 节是结论，第 1 节是 T₂ 的适用范围，第 7 节是执行与组合的信息差距。定理在 `theories/JCComp.v` 与 `theories/JCBound.v`。
6. [`jd-c-iii-v1.md`](jd-c-iii-v1.md)：JD-C-III 报告。第 0 节是结论与消除了哪些假设，第 9 节是解释能力准入矩阵。定理在 `theories/JCReady.v`。
7. [`jd-c-co08-v1.md`](jd-c-co08-v1.md)：CO-08 报告，nginx 接进 T₁。第 3 节是从 C 程序到 T₁ 的链条与卡住的一层。定理在 `theories/JCNgx.v`。
8. [`jd-c-iv-v1.md`](jd-c-iv-v1.md)：JD-C-IV 报告。第 0 节是结论，第 9 节是五个问题的回答。定理在 `theories/JCIndep.v`。
9. [`jd-c-co10-v1.md`](jd-c-co10-v1.md)：CO-10 报告，不依赖 nginx 解析器的读方。第 2 节是正常请求类，第 5 节更新五个问题的回答。定理在 `theories/JCLen.v`、`theories/JCLenNgx.v`。
10. [`jd-c-co11-v1.md`](jd-c-co11-v1.md)：CO-11 报告，单独的 LF 作为读方参数。第 1 节是参数的来源，第 4 节是见证。定理在 `theories/JCLf.v`。
11. [`jd-c-v-v1.md`](jd-c-v-v1.md)：JD-C-V 报告，候选的统一比较。第 2 节是研究域限制的来源，第 6 节是比较关系。提交新候选看 [`jdc-contract-v1.md`](jdc-contract-v1.md)。定理在 `theories/JCContract.v`。
12. [`jdc-final-v1.md`](jdc-final-v1.md)：JDC-FINAL 报告，契约的最后一轮修订与冻结。第 2 节是关系与适用范围，第 4 节是证据变化，第 7 节是 CO-06。提交新候选看 [`jdc-contract-v1.md`](jdc-contract-v1.md)。
13. [`jdc-closure-v1.md`](jdc-closure-v1.md)：JDC 闭合登记与联合观察的准入判定。第 3 节是 TD-F08，第 4 节是 CO-06。定理在 `theories/JCAdmit.v`。
6. [`td-v1.md`](td-v1.md)：TD-I 报告，现有理论的基本假设哪些必要、哪些是选择。第 0 节是结论，第 4、5 节是假设与限制的登记，第 10 节是下一阶段的问题。定理在 `theories/TDAudit.v`。
7. [`td-ii-a-v1.md`](td-ii-a-v1.md)：TD-II-A 报告，必须保留的信息分别来自目标还是架构。第 0 节是结论，第 10 节是综合表。定理在 `theories/TDContext.v` 与 `theories/TDJoint.v`。
8. [`td-ii-b-v1.md`](td-ii-b-v1.md)：TD-II-B 报告，组件描述与执行观察能否分开。第 0 节是结论，第 9 节是参数化合同，第 10 节是三种结构的对照。定理在 `theories/TDLayer.v` 与 `theories/TDContract.v`。
9. [`td-iii-a-v1.md`](td-iii-a-v1.md)：TD-III-A 报告，两个内部概念及其去留。第 0 节是结论，第 3 节是报文语言合同，第 5 节是关系观察，第 6 节是设计审查。定理在 `theories/TDAlpha.v` 与 `theories/TDBeta.v`。
10. [`td-iv-a-v1.md`](td-iv-a-v1.md)：TD-IV-A 报告，TD-α 的数学定义草案。第 0 节是结论，第 3 节是保证的四个层次，第 5 节是证据与判定，第 6 节是解释输出。定理在 `theories/TDAlphaDef.v`。
11. [`td-iv-b-v1.md`](td-iv-b-v1.md)：TD-IV-B 报告，固定语言族上的 TD-α。第 0 节是结论，第 1 节是整改对应，第 4 节是矩形之并与有限族的边界，第 6 节是命题 C。定理在 `theories/TDAlphaMulti.v`。
12. [`td-iv-c-v1.md`](td-iv-c-v1.md)：TD-IV-C 报告，可达历史、解释充分性与组件对应。第 0 节是结论，第 1 节是整改，第 4 节是四种可达性，第 6 节是解释比较，第 7 节是组件表示义务，第 8 节是冻结准备。定理在 `theories/TDAlphaReach.v`、`theories/TDAlphaEntry.v`。
13. [`td-v1.0.md`](td-v1.0.md)：TD-α v1.0 冻结报告。第 2 节是正式数学对象与迁移，第 3 节是证据一致性，第 8 节是变更规则，第 9 节是冻结验收。[`td-final.md`](td-final.md) 是 TD01–TD80 的总结，冻结之后的状态变化见 [`td-updates-v1.md`](td-updates-v1.md)。
14. [`td-sigma-v1.md`](td-sigma-v1.md)：TD-Σ-I 报告，已有理论作为异构理论族的子理论各自能解释到哪一层。第 0 节是结论，第 3 节是资产清单，第 4、5 节是历史分类与证据层次，第 10 节是交给 TD-Σ-II 的义务。登记在 `evidence/td-sigma/`。
15. [`td-sigma-ii-a-v1.md`](td-sigma-ii-a-v1.md)：TD-Σ-II-A 报告，几套已有理论放在一起后多了什么。第 0 节是结论，第 4 节是保守扩展的反例，第 8 节说明 D1 原型为什么归约到 T1，第 10 节是可恢复性矩阵。定理从 `theories/TSFamily.v` 的 `theory` 与 `says_emb` 读起，再读 `theories/TSProto.v` 的 `union_is_t1`。
16. [`td-sigma-v0.1.md`](td-sigma-v0.1.md)：TD-Σ v0.1 报告，第一个有实际成员的异构候选。第 2 节是 17 项理论的审阅，第 4 节是成员清单，第 5 节是各成员安全谓词的差异，第 7 节是解释能力登记。定理从 `theories/TSCand.v` 的 `P`、`Sys`、`SD` 与 `SDSig_emb` 读起。
17. [`td-sigma-v0.2.md`](td-sigma-v0.2.md)：TD-Σ v0.2 报告，候选怎样接受一个问题。第 2 节是两个评价族，第 4 节是输出实例，第 5 节是七项 PARTIAL 的重新审查。定理从 `theories/TSEval.v` 的 `D1.app` 与 `D1.d1_answer` 读起。
18. [`td-sigma-v0.3.md`](td-sigma-v0.3.md)：TD-Σ v0.3 报告，候选怎样算出自己的输出。第 2 节是输出记录，第 4 节是完整实例，第 5、6 节是事实与独立性登记。定理从 `theories/TSOut.v` 的 `Out.explain` 与 `Out.explain_correct` 读起。
19. [`td-sigma-v0.4.md`](td-sigma-v0.4.md)：TD-Σ v0.4 报告，独立的组件语义能让候选多说什么。第 2 节是 IV 的对应与缺的定理，第 3 节是从独立事实到判断的示例。定理从 `theories/TSIV.v` 的 `reads_legal` 读起。

### 独立评价基准 EB

[`eb-v1.md`](eb-v1.md)：EB-I 报告。第 0 节是结论，第 6 节是正反例的证据标准，第 7 节说明本项目内哪些独立性声明成立，第 9 节说明怎样区分「候选失败」与「文献不够」。数据格式与合成案例在 `evidence/eb/round-1/`，检查程序是 `scripts/check-eb.py`。

[`eb-ii-a-v1.md`](eb-ii-a-v1.md)：EB-II-A 报告，历史材料能支持多少结论。第 0 节回答五个验收问题，第 8 节是敏感度，第 9 节是契约修订建议。数据在 `evidence/eb/round-2/`，检查程序是 `scripts/eb_pilot.py`。

[`eb-ii-b-v1.md`](eb-ii-b-v1.md)：EB-II-B 报告，怎样复核「前提充分」与「前提不充分」。第 1 节是两种主张的举证责任，第 5 节是条件解释，第 9 节是进入独立重复编码的准入条件。给编码者的规范是 [`eb-coding-guide.md`](eb-coding-guide.md)。

[`eb-ii-c1-v1.md`](eb-ii-c1-v1.md)：EB-II-C1 报告，冻结的方法契约。第 2 节是第三版格式，第 4、5 节是双编码实验与统计分析计划，第 8 节是冻结清单与准入条件的现状，第 10 节是冻结复审后的修正。数据在 `evidence/eb/round-4/`，检查程序是 `scripts/eb_bundle.py` 与 `scripts/eb_freeze.py`。

[`eb-ii-c2-v1.md`](eb-ii-c2-v1.md)：EB-II-C2 报告，按批次补充。第 1、2 节是两名编码者共同使用的可读材料与受影响的条目（EB41，`eb-method/1.1`，已冻结），第 3 节是编码之前的接触，第 5 节是第一份编码与 EB-II-B 的比较（EB42–EB45），第 6、7 节是第二份编码、揭盲与稳定性统计（EB46–EB50，含三项标明的事后分析），第 8 节是最后一轮修正（EB-F20–F24，候选 `eb-method/1.2`），第 9 节是 EB-II-FINAL。运行登记、承诺、揭盲后的全部内容与分歧登记在 `evidence/eb-runs/`。
15. [`lr-v1.md`](lr-v1.md)：LR-I 报告，本项目的结论与已有理论的关系。第 0 节是结论，第 3 至 8 节按理论逐项对照，第 9 节是新颖性清单与下一阶段。定理在 `theories/LRCorr.v`。续篇 [`lr-v2.md`](lr-v2.md) 讲服务、解码延迟与合同的边界，第 0 节是结论，第 4 至 7 节逐项说明，第 8 节是既有的 HTTP 形式化工作；定理在 `theories/LRServe.v`。再续 [`lr-v3.md`](lr-v3.md) 与这些工作逐条比较，第 5 节讲两种量词结构，第 8 节是 LC-31 允许的表述；定理在 `theories/LRBaseline.v`。[`lr-v4.md`](lr-v4.md) 用抽象解释回答 TD 与 JD 的开放问题，第 4、5 节是主要结果，第 8 节是建议；定理在 `theories/LRAbs.v`。[`lr-v5.md`](lr-v5.md) 讲多个局部理论怎样组织、联合评价与提取公共抽象，第 3 节讲标签何时就是答案，第 9 节区分数学与历史证据；定理在 `theories/LRHet.v`。[`lr-v6.md`](lr-v6.md) 回答多个不完整的理论联合起来多回答了什么，第 2 节讲增益，第 3 节讲冗余，第 7 节比较 D1 上的资产；定理在 `theories/LRComp.v`。[`lr-v7.md`](lr-v7.md) 讲压缩理论时怎样保留解释能力，第 4 节是 Weak 与 Strong 的条件，第 7 节是八步检查；定理在 `theories/LRExpl.v`。[`lr-v8.md`](lr-v8.md) 把这些工具用在 TD-Σ v0.1 的成员上，定理在 `theories/LRSigma.v`。

### 具体实现验证 IV

1. [`iv-v1.md`](iv-v1.md)：IV-I 基线报告。先读开头的三个问题，再读 IV07（三个前提的审计）与 IV08（组合定理）。代码在 `theories/IVHapPES.v` 与 `implementations/nginx/bridge/IVNgxHap.v`；前置阅读是 `theories/PESChain.v` 的文件头与 [`pc-final.md`](pc-final.md)。
2. [`iv-v2.md`](iv-v2.md)：IV-II-A 试点报告。先读三个问题与 IV19 的拆分表。代码从 `implementations/nginx/bridge/IVNgxClose.v` 读起，再读 `implementations/nginx/proofs/ngx_http_handler-proof/KaDefs.v` 与 `KaRun.v`，最后读合并两者的 `implementations/nginx/e2e/KeepLink.v`。`nh_pes` 中参考读取器的含义见 [`iv-reference-reader.md`](iv-reference-reader.md)。
3. [`iv-v3.md`](iv-v3.md)：IV-II-B1 报告。先读 IV21 的分解表与 IV28 的剩余合同。代码从 `implementations/nginx/model/SpecHeadersIn.v` 读起，再读 `implementations/nginx/bridge/IVNgxHand.v`，最后读 `implementations/nginx/e2e/HandLink.v`。
4. [`iv-v4.md`](iv-v4.md)：IV-II-B2 报告。先读 IV31 的表，它区分原始 target、URI 与 Profile 的观察值。代码从 `implementations/nginx/model/SpecTarget.v` 读起，再读 `implementations/nginx/bridge/IVNgxTarget.v`，最后读 `implementations/nginx/e2e/TargetLink.v`。
5. [`iv-v5.md`](iv-v5.md)：IV-II-B3 报告。先读 IV45 的六种结局与 IV47 的观察边界。代码从 `implementations/nginx/model/SpecHostCheck.v` 与 `SpecProcessHost.v` 读起，再读 `implementations/nginx/bridge/IVNgxHost.v` 与 `implementations/nginx/proofs/ngx_http_process_host-proof/HostDefs.v`，最后读 `implementations/nginx/e2e/HostLink.v`。
6. [`iv-v6.md`](iv-v6.md)：IV-II-B4 报告。先读“剩余条件一览”与 IV-F10。代码从 `implementations/nginx/model/SpecPrhCall.v` 读起，再读 `implementations/nginx/bridge/IVNgxPrh.v`，最后读 `implementations/nginx/e2e/PrhLink.v`。
7. [`iv-v7.md`](iv-v7.md)：IV-II-C1 报告。先读开头的两个定理与“剩余的人工前提”。代码从 `implementations/nginx/bridge/IVNgxReqState.v` 读起，再读 `implementations/nginx/bridge/IVNgxState.v`，然后读 `implementations/nginx/e2e/StateMem.v`，最后读 `implementations/nginx/e2e/StateLink.v`。
8. [`iv-v8.md`](iv-v8.md)：IV-II-C2-A 报告，只想使用 nginx 的实现语义、不接触任何候选理论时从这里开始。先读“核心问题”与“接口、覆盖与可信前提”。代码从 `implementations/nginx/bridge/IVNgxReqState.v`（状态、配置、联合运行）读起，再读 `implementations/nginx/bridge/IVNgxSemRun.v` 与 `implementations/nginx/bridge/IVNgxSemObs.v`；`wire_example` 是一个从字节流开始的完整例子。
9. [`iv-v9.md`](iv-v9.md)：IV-II-C2-B 报告，想知道 nginx 怎样一步步处理一个请求、哪些顺序已证明时读这一份。先读“核心结论”、IV81 的审计表与 IV90 的状态表。代码从 `implementations/nginx/bridge/IVNgxCaller.v`（阶段与转换）读起，再读 `implementations/nginx/bridge/IVNgxCallerRun.v`；`pieces_example` 是分五次读取的完整例子。
10. [`iv-final.md`](iv-final.md)：nginx 阶段性闭合报告。想判断 nginx 的结论能用到哪里、还依赖什么时，先读这一份：IV-F25 是覆盖矩阵，IV-F23 是剩余前提与可信基，IV-F26 是给候选理论的接口与使用条件。代码从 `implementations/nginx/bridge/IVNgxCaller.v` 的 `outcome_of` 与 `may_cut` 读起，再读 `implementations/nginx/e2e/SemCaller.v` 的 `contracts_refine`。
11. [`iv-hap-v1.md`](iv-hap-v1.md)：HAProxy 的独立实现语义。想知道 HAProxy 的结论依赖什么、还缺什么时先读 IV100 的覆盖矩阵。代码从 `implementations/haproxy/model/HapState.v` 的 `hapreq` 与 `HStage` 读起，再读 `HapObs.v` 的 `hrun_done` 与 `hrun_result`；与参考模型的关系在 `implementations/haproxy/bridge/IVHapCand.v`。
12. [`iv-hap-v2.md`](iv-hap-v2.md)：HAProxy 头部解析的 C 证明怎样成为语义中的一个阶段。先读 IV101 的对照表与缺口，再读 `implementations/haproxy/h1/theories/MachStage.v` 的 `mach_ok` 与 `body_head`。
13. [`iv-hap-v3.md`](iv-hap-v3.md)：HAProxy 正文处理的 C 证明。先读 IV111 的发现与 IV115 的三种结束，再读 `implementations/haproxy/theories/Verif/BodySpecs.v` 的 `h1_parse_msg_data_spec` 与 `BodyObs.v` 的 `data_run`；一次调用在语义中是什么，见 `model/HapBody.v` 的 `BodyRun`。
14. [`iv-hap-v4.md`](iv-hap-v4.md)：HAProxy 分多次读取头部时会发生什么。先读 IV121 的发现与 IV126 的四个问题，再读 `implementations/haproxy/model/HapInc.v` 的 `IncOk` 与 `HapIncObs.v` 的 `inc_run`、`quiet_result`；标签机怎样满足它，见 `h1/theories/MachInc.v` 的 `mcall`。想找分段方式影响结果的地方，看 `MachIncWit.v`。
15. [`iv-hap-v5.md`](iv-hap-v5.md)：HAProxy 的调用者怎样把各阶段组成一个请求。先读 IV131 的发现与 IV138 的五种结束，再读 `implementations/haproxy/model/HapDemux.v` 的 `DStep` 与 `HapDemuxSem.v` 的 `RSem`、`demux_sem`；完整的运行见 `h1/theories/MachDemux.v` 的 `run_ok`。
16. [`iv-hap-final.md`](iv-hap-final.md)：HAProxy 部分的总结，只想使用结论时从这里开始。IV142 是证明链，IV144 是剩余前提，IV149 说明怎样引用。对应的文件是 `implementations/haproxy/model/HapFinal.v`。
17. [`iv-iv.md`](iv-iv.md)：在自己的研究中使用 nginx 或 HAProxy 的实现语义时，先读 IV157 与 IV158，再看例子 `implementations/interfaces/IVBoth.v`。
18. [`iv-v-a.md`](iv-v-a.md)：需要“每次接受都消费输入”或“同一条流只有一个接受结果”时，从 IV165 与 IV170 的引用清单开始。
19. [`iv-v-b.md`](iv-v-b.md)：需要“nginx 写给上游的字节怎样分段”时，先看三个时点与 IV172 的前提，再看 IV180 的引用清单。
20. [`iv-vi-a.md`](iv-vi-a.md)：需要“nginx 读到的就是 HTTP 规定的那个请求”时，先看开头的义务表与 IV188 的方向，再看引用清单。对应的文件是 `implementations/conformance/NgxHF.v`。
21. [`iv-vi-b.md`](iv-vi-b.md)：需要“一个请求占用哪些字节、何时算读完、什么不能算放弃”时，先看 IV191 的事件表与 IV199 的四点说明，再看引用清单。对应的文件是 `implementations/lifecycle/NgxLife.v`、`HapLife.v` 与 `LifeHS.v`。
22. [`iv-vi-c.md`](iv-vi-c.md)：需要“同一连接上第二个请求从哪里开始”时，先看 IV204、IV205 的缺失合同，再看引用清单中每条的前提。对应的文件是 `implementations/lifecycle/NgxReuse.v`、`HapReuse.v` 与 `ConnHS.v`。
23. [`iv-vi-d1.md`](iv-vi-d1.md)：需要“流水线中的后续请求从缓冲区哪里开始”时，看 IV211 的两种初始状态与 IV220 的剩余合同。对应的文件是 `implementations/lifecycle/NgxEntry.v`。
24. [`iv-vi-d2.md`](iv-vi-d2.md)：需要“新请求的字段从哪里来”时，先看 IV224 的分配合同与 IV229 的前提表。代码从 `implementations/nginx/model/SpecRequestInit.v` 读起，再读 `implementations/nginx/proofs/ngx_http_create_request-proof/` 的 `ReqMem.v`、`InitRun.v` 与 `CreateRun.v`。

### HTTP 标准安全性 HS
25. [`iv-vi-d3.md`](iv-vi-d3.md)：需要“后一个请求从哪些字节开始”时，先看 IV240 的覆盖表与 C 定理的前提。代码先读 `implementations/nginx/model/SpecHandoff.v`，再读 `implementations/nginx/proofs/ngx_http_create_request-proof/` 的 `Cells.v`、`KeepRun.v` 与 `Handoff.v`。
26. [`iv-vi-d4.md`](iv-vi-d4.md)：需要“正文之后的字节怎样留到下一个请求”时，先看 IV241 的观察位置与 IV250 的覆盖表，再看 IV249 中 `Left` 换成了什么。代码先读 `implementations/nginx/model/SpecBodyEnd.v`，再读 `implementations/nginx/proofs/ngx_http_create_request-proof/` 的 `BodyEnd.v`，最后读 `implementations/lifecycle/NgxBody.v`。
27. [`iv-vi-d5.md`](iv-vi-d5.md)：需要“各段 C 证明之间还差什么”时，先看 IV251 的对应表与 IV260 的前提清单。代码先读 `implementations/nginx/model/SpecJoin.v` 与 `implementations/lifecycle/NgxExit.v`，再读 `implementations/nginx/e2e/SemEntry.v`。
28. [`iv-vi-d.md`](iv-vi-d.md)：nginx 双请求结论的总入口。先看量化方向与 IV269 的前提清单，再读 `implementations/lifecycle/NgxTwo.v` 与 `implementations/lifecycle/NgxTwoHS.v`；要转到 HF 连接语义时看 IV270。
29. [`iv-vi-e.md`](iv-vi-e.md)：nginx 满足 HF 的哪些连接级义务。先看 IV280 的状态表，再读 `implementations/lifecycle/NgxTwoHF.v`；偏差见 `implementations/lifecycle/HFWit.v`。
30. [`iv-vi-f.md`](iv-vi-f.md)：从 nginx 的执行到 HS 安全性质的完整证明链。先看 IV290 的环节表与剩余前提，再读 `implementations/lifecycle/NgxTwoSafe.v`；见证与适用边界在 `implementations/lifecycle/SafeWit.v`。
31. [`iv-vii-a.md`](iv-vii-a.md)：HAProxy 怎样在一条连接上依次读取多个请求。先看 IV292 的分解与 IV310 的前提，再读 `implementations/haproxy/bridge/HapNext.v` 与 `implementations/lifecycle/HapMany.v`；关心读方何时停止读取时看 `implementations/haproxy/bridge/HapMode.v`，关心代理组合时看 IV307、IV308。
32. [`iv-vii-c.md`](iv-vii-c.md)：HAProxy 的连接复用为什么满足 HF 的持久连接条件。先看 IV320 的三步，再读 `implementations/haproxy/bridge/HapStream.v` 与 `implementations/lifecycle/HapServer.v`；与 nginx 的差别见 IV329。
33. [`iv-vii-d.md`](iv-vii-d.md)：怎样把 HS 的安全性质迁移到一个实现。先读与实现无关的 `implementations/lifecycle/ConnSafe.v`，再读 `HapSafe.v`；两条证明路线所需前提的对照见 IV348。
34. [`iv-vii-final.md`](iv-vii-final.md)：要引用 HAProxy 的连接级结论时先读这一篇。IV351 是引用接口，IV352 与 IV353 是必须一并写出的限制与前提；IV360 说明 HAProxy 到 nginx 的组合还缺什么。

1. [`hs-v1.md`](hs-v1.md)：HS-I 报告。第 0 节是结论，第 4 节是合规执行的定义与四类条件的区分，第 9 节是剩余义务，第 10 节回答每轮的三个问题。定理从 `theories/HSDomain.v` 的 `WriterCompliant`、`ReaderCompliant`、`pi` 读起，再读 `theories/HSMain.v` 的 `HSNo`、`hs_h1_no` 与 `hs_h1_reduction`。
2. [`hs-ii-a-v1.md`](hs-ii-a-v1.md)：HS-II-A 报告。第 1 节是 RFC 9112 发送方覆盖清单，第 3 节是 `RfcSends` 的四类条件，第 9 节是剩余义务。定理从 `theories/HSSend.v` 的 `RfcSends`、`selfdelim_of_req`、`hs_h1v2_no` 读起。
3. [`hs-ii-b-v1.md`](hs-ii-b-v1.md)：HS-II-B 报告。第 2 节是 `theories/Grammar.v` 对 RFC ABNF 的逐条审计，第 4、6 节是字节层的规范发送方与接收方义务，第 9 节是剩余义务与可信假设清单。定理从 `theories/HSSpec.v` 的 `SpecSends`、`RfcFramesOn`、`spec_sends_covered`、`spec_end`、`hs_h1v3_no` 读起；第 12 节是交叉评审 HS-F10–F13 的整改。
4. [`hs-ii-c-v1.md`](hs-ii-c-v1.md)：HS-II-C 报告。第 1 节是边界证明实际使用的前提审计，第 3 节是义务与边界正确性的等价，第 5、6 节回答 HS-O7 与 HS-O8，第 10 节是剩余假设与交付给 TD 的理论知识，第 13 节是交叉评审 HS-F14–F17 的整改。定理从 `theories/HSRecv.v` 的 `SpecFrames`、`frames_end`、`frames_on_iff`、`be_spec_frames`、`hs_h1v4_no` 读起。
5. [`hs-iii-a-v1.md`](hs-iii-a-v1.md)：HS-III-A 报告。第 1 节是可复用执行语义的盘点，第 2 节是 RFC 关于请求生命周期与连接管理的义务清单，第 3、4 节是执行域与观察映射，第 7 节是可达状态上的边界不变量，第 8 节是条件的三层登记与 `PrefixStable` 的独立性（已证）与必要性（未证），第 11 节是剩余义务与交付给 TD 的理论知识，第 14 节是交叉评审 HS-F18–F22 的整改。定理从 `theories/HSExec.v` 的 `XStep`、`XReader`、`x_boundary`、`xpi`、`hs_h1v5_no` 读起。
6. [`hs-iii-b-v1.md`](hs-iii-b-v1.md)：HS-III-B 报告。第 1 节是 RFC 完整性与增量处理义务的形式化读法，第 2 节是三类生命周期事件，第 7 节是 `PrefixStable` 的削弱，第 8 节是只凭完整性义务得到边界保证的主结果，第 11 节是条件来源、剩余义务与交付给 TD 的理论知识，第 14 节是交叉评审 HS-F23–F27 的整改。定理从 `theories/HSLife.v` 的 `frames_prefix_unique`、`CommitsComplete`、`y_boundary`、`hs_h1v6_no`、`x_in_h1v6` 读起。
7. [`hs-iii-c-v1.md`](hs-iii-c-v1.md)：HS-III-C 报告。第 1 节是独立核对的规范义务清单，第 2 节是五件事分别表示的对照表，第 3 节是连接生命周期事件，第 5 节是消费边界与报文边界的对齐，第 7 节是两条义务推出提交义务及 (A) 单独不够的反面见证，第 10 节是条件的三层登记、剩余义务与交付给 TD 的理论知识，第 13 节是交叉评审 HS-F28–F32 的整改。定理从 `theories/HSConn.v` 的 `ClaimsComplete`、`ConsumesClaimOn`、`claims_commits_complete_on`、`z_boundary_on`、`hs_h1v7_on_no` 读起。
8. [`hs-iii-d-v1.md`](hs-iii-d-v1.md)：HS-III-D 报告，也是 HS-III 的阶段性总结。第 1 节是与逻辑消费有关的规范义务，第 2 节是四个位置，第 3 节是分帧语义对逻辑消费的定义，第 8 节是主结果，第 9 节是 H1-v8 的 NO 与预读见证，第 11 节是已证性质、规范解释与额外假设三张表。定理从 `theories/HSCons.v` 的 `cbuf`、`CStep`、`framing_gives_obligations`、`c_boundary`、`hs_h1v8_no` 读起。
9. [`hs-iv-a-v1.md`](hs-iv-a-v1.md)：HS-IV-A 报告。第 1 节是形式化协议定义的盘点，第 2 节是协议定义／解析算法／执行模型／安全假设的区分，第 3 节是冻结的执行域与量化范围，第 4 节是「定义不隐含结论」的两条证据，第 6–8 节是前提来源审计与剩余覆盖义务，第 9 节是无附加条件的安全定理（第 9.1 节区分「冻结域无附加条件」与「完整协议无附加条件」），第 11 节是三个验收问题与 HS-IV-B 计划，第 12 节是协议域的冻结登记 HS-Proto v1.0。定理从 `theories/HSProto.v` 的 `ProtoRecv`、`ProtoExec`、`proto_framing`、`hs_proto_no` 读起。
11. [`hs-iv-c1-v1.md`](hs-iv-c1-v1.md)：HS-IV-C1 报告。第 1 节是响应事件与请求身份，第 2 节是临时响应、最终响应与处理完成的区分及条款依据，第 3 节是事件顺序不变量与「答复先于提交」的见证，第 4 节是 §9.3 两支义务与 HS-F34 的对照表（含「已解决一半」说法的撤回），第 5 节是观察映射，第 6、7 节是与 HS-IV-B 的双向对应、观察集合相等与不变量迁移，第 9 节是三个二值结论、规范依据表与剩余义务，第 13 节是 HS-F46–F50 的整改表。定理从 `theories/HSResp.v` 的 `LStep`、`l_resp_ord`、`l_committed_consumed`、`hs_resp_no` 读起。
12. [`hs-iv-c2-v1.md`](hs-iv-c2-v1.md)：HS-IV-C2 报告，开头有按 HS-F51–F56 与 HS-IV-C2-R 审计修订的说明框。第 1 节是头部阶段标记与 HS-O17a，第 4 节是「放弃未消费字节」这个动作，第 5 节是那条提交侧守卫以及「这是不是把安全条件塞进域定义」的回答，第 8 节是观察的忠实性（已按审计改写），第 9 节是第四个二值结论与见证的逐步说明，第 10 节是规范依据与剩余义务，第 14 节是 HS-F51–F56 的整改表。定理从 `theories/HSKeep.v` 的 `KStep`、`k_boundary`、`hs_keep_no`、`hs_keep_yes` 读起。
13. [`hs-iv-c2-r-v1.md`](hs-iv-c2-r-v1.md)：HS-IV-C2-R 审计报告。第 0 节是修订后的对外结论，第 1 节是两个域的准确差异，第 2 节是守卫与 RFC 9112 §9.3 的对应审计（含四条撤回），第 3 节是术语与类型，第 4、5 节是 H1 观察映射的前提与忠实性的验收标准，第 6 节是头部标记与完整头部的区分，第 7 节是完整性／归属／消费，第 8 节是两侧可信假设，第 9 节是四种解释的判定与 `MODEL_OBSERVATION_VIOLATION` 的登记，第 10 节是撤回、改名与义务表。定理从 `theories/HSObs.v` 的 `ofoot`、`Contiguous`、`opi_kpi_of_contiguous`、`keep_yes_observation_artifact`、`hs_keep_no_faithful` 读起。
14. [`hs-iv-c3-a-v1.md`](hs-iv-c3-a-v1.md)：HS-IV-C3-A 报告。第 0 节是三问答复，第 1 节是请求头部完成的定义与它同已有解析器的关系，第 2 节是请求身份与头部的关系（`rel_rfc_head` 是本轮的枢纽），第 3 节是规范生命周期执行域与它的不变量，第 4 节是 Expect／100-continue 与它的字节串见证，第 5 节是正常终止，第 6 节是本域中观察忠实性的证明，第 7 节是 HS-IV-B 的互相嵌入，第 9 节是见证执行与第五个二值结论的覆盖表，第 10 节逐条对照本轮研究约束，第 11 节是未解决问题（含新增 HS-O23、HS-O24），第 12 节是距离最终目标的分解。定理从 `theories/HSHead.v` 的 `HeadFull`、`head_end`、`rel_rfc_head`、`NStep`、`n_contiguous`、`hs_norm_no`、`rreach_to_nreach` 读起。
16. [`hs-iv-c3-c-v1.md`](hs-iv-c3-c-v1.md)：HS-IV-C3-C 报告。第 0 节是四问答复，第 2 节是依赖核对与三次基线重建，**第 3 节是 HF 的 Expect 列表读法的接入与既有结论的复核**，第 4 节是 SD-II 需要 HS 提供什么，第 6 节是依赖登记 HS-D1–HS-D6，第 8 节写明本轮没有做的事。定理从 `theories/HSBridge.v` 的 `ExpectsContinueL`、`expects_continue_list`、`expect_send_ok_l_stronger`、`hs_norm_expect_l_no`、`npi_response_blind` 读起。
15. [`hs-iv-c3-b-v1.md`](hs-iv-c3-b-v1.md)：HS-IV-C3-B 报告。第 0 节是四问答复，第 1 节是 Expect 的发送方**部分**义务与它没覆盖的三处，第 2 节是符合规范的生命周期与「等待不是要求」，第 5 节是报文内部的四个位置，**第 6 节是那条光标性质，以及它的结论为什么只到 H1 观察**，第 7 节是「更强的状态限制继承安全定理」与五行登记表，第 8 节是异常终止与观察盲区，第 10 节是覆盖表，第 13 节把「域的约束有多少来自协议」分成四层。定理从 `theories/HSObl.v` 的 `ExpectSendOk`、`NoGapConsume`、`no_gap_not_sufficient_h1`、`keep_noskip_safe`、`noskip_strictly_stronger`、`hs_obl_no`、`hs_norm_expect_no` 读起。
10. [`hs-iv-b-v1.md`](hs-iv-b-v1.md)：HS-IV-B 报告。第 1 节是 `Spec.Req`、`Allowed`、`Exec.spec`、`ReqFwd.be_spec` 的准确关系，第 2 节是 soundness 与 completeness 的量化范围与前提，第 3 节是「关系允许的」与「函数选择的」的逐维对照，第 4 节是以协议关系为准入条件的执行语义，第 5 节是「定义没有预设结论」的三条证据，第 6、7 节是与冻结域的对应与关系域上的安全定理，第 8 节是第二个二值结论、HS-O16 的处理与 HS-IV-C 计划。定理从 `theories/HSRel.v` 的 `RelRfc`、`ProtoRel`、`rel_rfc_iff`、`rel_rfc_unique`、`hs_rel_no` 读起。
17. [`hs-iv-d-v1.md`](hs-iv-d-v1.md)：HS-IV-D 报告。第 0 节是四问答复，**第 1 节是本轮的九条结果与两点不要读成更强结论的说明**，第 2 节是 HF-III-A 实际交付物的核对（含 Expect 只有 417 一处），第 3 节是 HS-D1 到 HS-D6 的逐条更新，第 4 节是 SD-II 两条引理的适用范围，第 5 节写明本轮没有做的事。定理从 `theories/HSOct.v` 的 `OctetSender`、`hs_octet_no`、`xw_octets`、`octets_not_h1v2`、`octet_one_cut` 读起。
18. [`hs-iv-e-v1.md`](hs-iv-e-v1.md)：HS-IV-E 报告。第 0 节是四问答复，第 1 节是本轮八条结果的来源对照，**第 2 节写明前提里出现的是什么、不是什么（组合方式仍是 HS 的）**，第 3 节是 HS-D 登记的更新（D6d 已接入），第 4 节写明本轮没有做的事，第 5 节是 HS-O30–O33。定理从 `theories/HSTrip.v` 的 `TripSent`、`server_says_allowed`、`trip_cut_exact`、`trip_boundary`、`hs_hf_no` 读起。
19. [`hs-iv-f-v1.md`](hs-iv-f-v1.md)：HS-IV-F 报告。第 0 节是四问答复，第 1 节是本轮结果与来源对照，**第 2 节写明这一轮前提里到底有什么（没有 `gexec`、没有 `Steady`／`Framings`、没有边界假设）**，第 3 节是 HS-F81 的四条门槛登记，第 4 节是上游复用，第 5 节写明本轮没有做的事，第 6 节是 HS-O34–O37 与三条关闭。定理从 `theories/HSJoint.v` 的 `WriteSpan`、`ReadSpan`、`conn_span_match`、`ncut`、`conn_obs`、`conn_obs_si`、`hs_conn_no`、`hs_conn_final` 读起。
35. [`iv-viii-a.md`](iv-viii-a.md)：HAProxy 如何把读到的请求写给服务器。先读 IV382 的关口评估与 IV381 的可信前提，再读 `implementations/haproxy/bridge/HapHtx.v`、`implementations/haproxy/bridge/HapEmit.v`（函数模型）与 `implementations/lifecycle/HapForward.v`（结论）。
36. [`iv-viii-b1.md`](iv-viii-b1.md)：一个实现写出的字节如何成为另一个实现的输入。先读 IV394 的剩余前提，再读 `implementations/lifecycle/HapNgx.v`；只需要 nginx 一侧、写方任意时，读 `implementations/lifecycle/NgxTwoHS.v` 中关于 `TextJoined` 的部分。
37. [`iv-viii-b2.md`](iv-viii-b2.md)：多个请求如何排在一条后端连接上。先读 IV397 的三个层次与 IV411 的前提，再读 `implementations/haproxy/bridge/HapBack.v`（函数模型）与 `implementations/lifecycle/HapBackConn.v`（定理）。
38. [`iv-viii-c.md`](iv-viii-c.md)：两个客户端请求经过 HAProxy 到 nginx 的端到端对应。先读 IV413 的执行域与 IV417 的调度规则，再读 `implementations/lifecycle/HapOrigin.v`（来源）与 `implementations/lifecycle/HapToNgx.v`（三组定理）。
39. [`iv-ix-a.md`](iv-ix-a.md)：第二跳的 HF 连接运行。先读“输出为什么持久”与 `implementations/lifecycle/HapKeep.v`，再读 `implementations/lifecycle/NgxTextHF.v`（任意文本）与 `implementations/lifecycle/HapToNgxHF.v`（组合）。
40. [`iv-ix-b.md`](iv-ix-b.md)：HAProxy 的转发与 HF 的 18 项代理义务。先读义务状态表，再读 `implementations/lifecycle/HapRules.v`；连接选项的改写见 `implementations/lifecycle/HapOptions.v`，反例与见证见 `implementations/lifecycle/HapRulesWit.v`。
41. [`iv-ix-final.md`](iv-ix-final.md)：HAProxy 到 nginx 请求方向的总报告，IV-VIII 与 IV-IX 的入口。只想引用结论时从这里开始，总陈述在 `implementations/lifecycle/HapToNgxFinal.v`。
42. [`iv-x-a.md`](iv-x-a.md)：IV-X-A 报告。先读六个关口问题与 IV529 的责任表，再从 `implementations/lifecycle/HapFwdC.v` 的 `req_fwdc` 读起；前置阅读是 [`sd-ii-r-v2.md`](sd-ii-r-v2.md) 与 [`iv-ix-final.md`](iv-ix-final.md)。
43. [`iv-x-b.md`](iv-x-b.md)：IV-X-B 报告。先读主定理与 IV558 的表，再从 `implementations/lifecycle/HapReqC.v` 的 `request_history` 读起；与实现无关的请求投影在 `implementations/lifecycle/ReqProj.v`。前置阅读是 [`iv-x-a.md`](iv-x-a.md)。
44. [`iv-x-c1.md`](iv-x-c1.md)：IV-X-C1 报告。先读主定理与 IV569 的前提表，再从 `implementations/lifecycle/HapRelay.v` 的步骤与 `relay_forwarded` 读起，反例在 `implementations/lifecycle/HapRelayRules.v`。前置阅读是 [`iv-x-b.md`](iv-x-b.md)。
45. [`iv-x-c2.md`](iv-x-c2.md)：IV-X-C2 报告。先读主定理与 IV600 的前提表，再读 `implementations/lifecycle/NgxRespGen.v` 的步骤、`implementations/lifecycle/HapRespOut.v` 的 `hap_text` 与 `implementations/lifecycle/NgxToClient.v` 的 `relayed_read`。前置阅读是 [`iv-x-c1.md`](iv-x-c1.md)。

20. [`hs-iv-g-v1.md`](hs-iv-g-v1.md)：HS-IV-G 报告。第 0 节是四问答复，第 1 节是结果与来源对照，**第 5 节写明已证的充分条件与没有证的必要性（按 HS-F87、HS-F88 整改过）**，第 6.5 节逐条登记归属性质的强度边界，第 8 节是 OPEN。
21. [`hs-iv-h-v1.md`](hs-iv-h-v1.md)：HS-IV-H 报告。第 0 节是四个问题的答案，第 1 节是结果与来源对照，第 3 节是 `Framings` 的规范依据与它唯一的缺口，**第 4、5 节是两个计数界的分别判定与那条见证说明了什么、没说明什么**，第 7 节是二值结论现在的样子，第 10 节是 OPEN。
46. [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)：IV-X-C2 与 HCC v1 的对接。先读主定理与 IV629 的前提清单，再读 `implementations/lifecycle/HccLife.v` 开头的四份视图与 `hcc_obs`。前置阅读是 [`iv-x-c2.md`](iv-x-c2.md) 与 `theories/HCCv1.v`。
47. [`iv-x-c3.md`](iv-x-c3.md)：IV-X-C3 报告。先读 IV632 的四种事实与 IV658 的非等价审查，再读 `implementations/lifecycle/NgxClose.v` 的 `crun`、`implementations/lifecycle/HapClose.v` 的 `hrun` 与 `implementations/lifecycle/HccClose.v` 的 `closed_observed`。前置阅读是 [`iv-x-c2-hcc.md`](iv-x-c2-hcc.md)。
48. [`iv-x-d1.md`](iv-x-d1.md)：IV-X-D1 报告。先读 IV662 的共同字段表与 IV671 的指针表，再读 `implementations/lifecycle/NgxJoint.v` 的 `jstep`、`implementations/lifecycle/HapPtr.v` 的 `pstep` 与 `implementations/lifecycle/HccJoint.v` 的 `Joint`。前置阅读是 [`iv-x-c3.md`](iv-x-c3.md)。
49. [`iv-x-d2.md`](iv-x-d2.md)：IV-X-D2 报告。先读 IV693 的五种事实与 IV719 的状态表，再读 `implementations/lifecycle/HapPartial.v` 的 `hap_ip`、`implementations/lifecycle/NgxPartial.v` 的 `ngx_ip` 与 `implementations/lifecycle/HccPartial.v` 的 `Reading`。前置阅读是 [`iv-x-d1.md`](iv-x-d1.md)。
50. [`iv-x-d3a.md`](iv-x-d3a.md)：IV-X-D3-A 报告。先读 IV723 的三类信息性响应与 IV729 的执行域，再读 `implementations/lifecycle/NgxInterim.v` 的 `istep`、`implementations/lifecycle/HapInterim.v` 的 `qstep` 与 `implementations/lifecycle/HccInterim.v` 的 `IJoint`。前置阅读是 [`iv-x-d2.md`](iv-x-d2.md)。
51. [`iv-x-d3b1.md`](iv-x-d3b1.md)：IV-X-D3-B1 报告。先读 IV742 的三个时刻与 IV750 的执行域，再读 `implementations/lifecycle/HapFeed.v` 的 `sstep`、`implementations/lifecycle/HapFeedOut.v` 的 `body_prefix` 与 `implementations/lifecycle/HccFeedWit.v` 的 `waits_run`。前置阅读是 [`iv-x-d3a.md`](iv-x-d3a.md)。
52. [`iv-x-d3b1r.md`](iv-x-d3b1r.md)：IV-X-D3-B1-R 报告。先读 IV772 的两个程序状态与 IV780 的执行域，再读 `implementations/lifecycle/NgxLate.v` 的 `rstep`、`implementations/lifecycle/NgxLateNext.v` 的 `exchange` 与 `implementations/lifecycle/HccLateWit.v` 的 `both_wait`。前置阅读是 [`iv-x-d3b1.md`](iv-x-d3b1.md)。
53. [`iv-x-d3b2a.md`](iv-x-d3b2a.md)：IV-X-D3-B2-A 报告。先读 IV803 的状态与 IV810 的执行域，再读 `implementations/lifecycle/NgxFate.v` 的 `fate_open` 与 `reuse_done`、`implementations/lifecycle/HccEarlyWit.v` 的 `early_runs`，最后读 IV829 的缺口。前置阅读是 [`iv-x-d3b1r.md`](iv-x-d3b1r.md)。
54. [`iv-x-d3b2b.md`](iv-x-d3b2b.md)：IV-X-D3-B2-B 报告。先读 IV840 的主定理与 IV839 的前提审计，再读 IV855 的判定表与 IV859 的原因分类。代码先读 `implementations/lifecycle/HccWhose.v` 的 `whose`，再读 `implementations/lifecycle/HccXRun.v` 的文件头与 `run_seen`。前置阅读是 [`iv-x-d3b2a.md`](iv-x-d3b2a.md)。
55. [`iv-x-d3b2c.md`](iv-x-d3b2c.md)：IV-X-D3-B2-C 报告。先读 IV878 与 IV879 的两条主定理，再读 IV880 对循环与空真的审计。代码先读 `implementations/lifecycle/HccXSafe.v` 的文件头、`Settled` 与末尾一节，再读 `implementations/lifecycle/HccXLook.v` 的 `Fits`。前置阅读是 [`iv-x-d3b2b.md`](iv-x-d3b2b.md)。
56. [`iv-x-e1.md`](iv-x-e1.md)：IV-X-E1 报告。先读 IV891 的证据清单与 IV913、IV915 的主定理，再读 IV909 与 IV919 的审计。代码先读 `implementations/lifecycle/HccTwoSeen.v` 的文件头与 `seen_two`，再读 `implementations/lifecycle/HccTwoSafe.v` 的 `Settled2` 与末尾一节。前置阅读是 [`iv-x-d3b2c.md`](iv-x-d3b2c.md)。
57. [`iv-x-final.md`](iv-x-final.md)：IV-X 总报告，引用 IV-X 时从这里开始。先读 IV921 的主定理与量化范围，再读 IV922、IV923 的前提与证据等级，最后读 IV925 的单跳与整链关系。代码只需先读 `implementations/lifecycle/HccTwoFinal.v`。
58. [`iv-xi.md`](iv-xi.md)：语义差分试点。先读 IV934 的关联问题与 IV935 的主定理，再读 IV940 的收益表。代码先读 `implementations/delta/DeltaSem.v` 的 `Pair` 与 `implementations/delta/DeltaTwo.v` 的 `Straight`，再读 `implementations/delta/DeltaFinal.v`。前置阅读是 [`iv-x-final.md`](iv-x-final.md) 与 [`semantic-delta.md`](semantic-delta.md)。
59. [`iv-xii-a.md`](iv-xii-a.md)：独立于安全定义的执行语义。先读四个问题与 IV949，再读 IV950 的缺口表。代码先读 `implementations/delta/DeltaDuo.v` 开头的说明与 `lead`，再读 `implementations/delta/DeltaUp.v` 的 `up_on`、`implementations/delta/DeltaBoth.v` 的 `two_on` 与 `implementations/delta/DeltaWhose.v` 的 `Carried`
60. [`iv-xii-b.md`](iv-xii-b.md)：响应执行语义。先读 IV951 的字段表与两个方向，再读 IV952 的六个位置和 IV960 的缺口。代码先读 `implementations/lifecycle/RplyPlus.v` 的 `pstep` 与 `path_up`，再读 `implementations/delta/DeltaPast.v` 的 `final_past` 与 `implementations/delta/DeltaReply.v` 的 `up_looks`
61. [`iv-xii-c.md`](iv-xii-c.md)：跨两条连接的联合执行。先读 IV961 的执行域与源码核对，再读 IV964 的三类时间事实和 IV970 的评估。代码先读 `implementations/delta/DeltaJoint.v` 的 `Prec`、`JointRel` 与 `joint_on`，再读 `implementations/delta/DeltaSent.v` 的 `DFol`、`UFol`
- [`delta-i.md`](delta-i.md)：独立的实现差分语义库。先读第一节的范围与第三节的差分清单，再读第六节与 IV 的对应。代码先读 `implementations/models/common/Compose.v` 的端口与 `jo_step`，再读 `implementations/models/nginx/NgxOrigin.v`、`implementations/models/haproxy/HapProxy.v` 开头的说明与步骤，最后读 `implementations/models/joint/JointCorr.v`。

22. [`hs-iv-i-v1.md`](hs-iv-i-v1.md)：HS-IV-I 报告。第 1 节是本轮八项任务的完成情况，第 2、3 节是字节一致性与区间不移动的两条结论及其「要说准」，**第 4 节是 `Steady` 在 HF 响应证明里的逐条用途审查、五件事分开的判定表与三条充分条件**，第 7 节是 OPEN。
- [`delta-ii-a.md`](delta-ii-a.md)：nginx 接 nginx 的消息对应。先读第一节的执行域与前提、结论的划分，再读第四、五节。代码先读 `implementations/models/joint/ReqAgree.v` 与 `RespAgree.v` 开头的说明和主定理，再读 `PairRun.v` 的四个时刻。
- [`delta-ii-b.md`](delta-ii-b.md)：nginx 接 nginx 的连续事务。先读第二节的审计与第五节的复用条件，再读第八节的三条定理。代码先读 `implementations/models/joint/ReuseAgree.v` 与 `PassOn.v` 开头的说明，再读 `PairTwo.v` 的三个时刻。
- [`delta-iii-a.md`](delta-iii-a.md)：默认配置建模的限制与第一批扩展。先读第一、二节与第三节的清单，再读第四节的拒绝。代码先读 `implementations/models/nginx/NgxRefuse.v` 开头的说明与 `refuses`，再读 `implementations/models/joint/Refused.v`。
- [`delta-ii-c.md`](delta-ii-c.md)：nginx 接 nginx 的通信事实。先读第二节的接口与第九节的 IV 交接表。代码先读 `implementations/models/common/CommFacts.v`，再读 `implementations/models/joint/PairFacts.v` 的 `says`，然后读 `PairCause.v`、`PairStop.v` 开头的说明，最后读 `PairSD.v` 的两组规则。
- [`delta-iii-b.md`](delta-iii-b.md)：拒绝与错误响应。先读第二节的规则登记表与第六节的见证，再读第七节。代码先读 `implementations/models/nginx/NgxRefuse.v` 的 `refuses` 与 `implementations/models/nginx-proxy/NgxProxyWide.v` 的 `pwide`，再读 `implementations/models/joint/RefusedReads.v` 与 `BothRefuse.v` 开头的说明，最后读 `RefusedRun.v` 的 `Ready`、`Relayed`。
- [`iv-xv.md`](iv-xv.md)：客户端、nginx 代理、nginx 源站没有 SD 2.0 失步。先读第一节的前提与第五节的覆盖表。代码先读 `implementations/pair/PairLined.v` 的 `Lined`，再读 `ClientRun.v` 的 `wstep` 与 `client_facts`，然后读 `WholeSafe.v` 开头的说明，最后读 `WholeWit.v`。
- [`delta-iii-c.md`](delta-iii-c.md)：分块的请求正文。先读第二节的两种字节与第三节的守恒，再读第五节的条件。代码先读 `implementations/models/nginx/NgxContent.v` 与 `implementations/models/nginx/NgxChunk.v` 开头的说明与 `chunk`，再读 `implementations/models/nginx/NgxBodies.v` 的 `content_conserved`，最后读 `implementations/models/joint/ChunkPass.v` 与 `ChunkRun.v`。

23. [`hs-iv-j-v1.md`](hs-iv-j-v1.md)：HS-IV-J 报告。第 1 节是八项任务的完成情况（含两项未开始、一项部分完成的说明），**第 2 节是严格归属命题的固定、「两半强度不一样」与两处不能多读**，第 3 节是区间与客户端记录的对接、三个层次的状态表及其「要说准」，第 4 节是五个阶段的判定表，第 6 节是对 SD 1.0 与 SD-II 候选性质的影响，第 8 节是 OPEN。

24. [`hs-iv-k-v1.md`](hs-iv-k-v1.md)：HS-IV-K 报告。第 2 节是区间里的 `Wrote` 见证，第 3 节是解析与消费偏移，**第 4 节是「存在一条运行原样记下」及其三条「要说准」**，第 6 节是解析确定性与 `SentAs` 的差距，**第 7 节是 HS-O48 的分项判定表（含 HS-O48b 的语义一致／字面相等两项）与剩余条件**，第 9 节是 OPEN。第 3 节另有消费终点的四种强度表。

25. [`hs-iv-l-a-v1.md`](hs-iv-l-a-v1.md)：HS-IV-L A 组报告。第 2 节是队首请求加任意等待队列尾的推广与仍在的限制，第 3 节是三种收尾，第 4 节是组前端的两条禁止，第 5 节是两条通用引理，**第 6 节是 HS232 还差什么的零件表**，第 8 节是 OPEN。

26. [`hs-iv-l-b-v1.md`](hs-iv-l-b-v1.md)：HS-IV-L B 组报告。第 2 节是不变量 `GroupAt` 与三个存在量词放掉了什么，第 3 节是 HS232 与三条判定的对照表，**第 4 节是十个 `KStep` 构造子逐一怎么过**，**第 5 节是前提与适用域的五条**，第 6 节是对 HS-O48b-1 的回答与仍 OPEN 的部分，第 7 节是与 HF #681 的关系。

27. [`hs-iv-l-c-v1.md`](hs-iv-l-c-v1.md)：HS-IV-L C 组报告。第 1 节是序号单调与旧记录不变，第 2 节是交接状态与它必须携带的三件事，第 3 节是沿流水线的迭代，**第 4 节是前提与适用域的五条（尤其是「响应字节要先到齐」）**，第 5 节是对 HS-O48b-1 与 HS-F107 的回答表。

28. [`hs-iv-l-o44-v1.md`](hs-iv-l-o44-v1.md)：HS-O44 接入与三条归属命题的报告。开头是三条命题、三个答案与**各自适用域**的对照表，**第 3a 节是等价性与精确的恢复条件**，第 4a 节是完全关闭后的见证，第 2 节是数量界，**第 3 节是 `RequestAttrib` 的否定见证与它的正面条件**，第 4 节是 `ExceptionAttrib` 的具名例外，第 5 节是 `StrictAttrib` 的处置，**第 6 节是对 SD 1.0 与 SD-II 的影响**，第 7 节是既有定理在新定义上的复核。

29. [`hs-iv-l-got-v1.md`](hs-iv-l-got-v1.md)：部分到达与记录不变量升级的报告。开头是两件事与交付表（每条带适用域），**第 1 节是见证从哪来、为什么必须带 `reads`**，第 2 节是归属跟着升级并与 `SentAs` 版本互推，**第 1a 节是 `HeadKnown` 与 `Steady` 两个前提怎么去掉的**，第 4 节把 HS257 拆成 257a／257b，**第 5 节是写准的限制（`reads` 未证必要、`ByClose` 那一支的正文一致性、HS246–HS247 暂缓）**。

### 语义对应 SC

30. [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md)：`Steady` 实际用途的报告。**第 1 节把整条依赖归结为一句话**（依据是读 HF 的脚本），第 2 节是 `JRun` 自己就给得出那句话、以及唯一的例外在哪，**第 3 节是 HS274 的收窄与它不等于什么**，第 4 节是本批与剩下任务的状态表。

1. [`sc-i-v1.md`](sc-i-v1.md)：SC-I 报告。第 0 节是结论，第 1 节是结果矩阵，第 2 节是共同的观察映射，第 3–6 节逐项对应 L2-1 到 L2-4，第 8 节是观察语义保持审查，第 9 节是 HS 复用，第 10 节是原因归属，第 12 节是路线裁决与三个研究问题的回答。定理从 `theories/SCPair.v` 的 `SD10`、`core_both`、`sdpair_sd10_incomparable` 读起，再读 `theories/SCHS.v` 的 `sc07_cover`、`sc07_nogo` 与 `theories/SCL2.v` 的 `sc01_iff`、`sc07_attribution`。

31. [`hs-iv-m-open-v1.md`](hs-iv-m-open-v1.md)：末条响应按定界方式重做的报告。第 1 节是 `final_case` 的两支与左支为什么不约束 `ck`，第 2 节是 `opens` 与它比 `reads` 弱在哪，第 3 节讲清楚 HS262 与 HS267 各差了什么，**第 3b 节是 HS-F126：以关闭定界的读取必有 FIN，条件弱化为 `live`**，第 4 节是与 HF 的分工。

33. [`hs-iv-m-idle-v1.md`](hs-iv-m-idle-v1.md)：HS273a 的报告。第 1 节是「为什么只差一件事」，第 2 节是不变量的三种情形与 `s_write s <> WOpen` 的来历，第 3 节是客户端各步的归类，**第 4 节把两处未覆盖的状态写成确切命题**，第 5 节是限制。

34. [`hs-iv-m-blank-v1.md`](hs-iv-m-blank-v1.md)：HS273c 第一半的报告。第 1 节是「写出的一组前面不可能有非空的空白前缀」那条链子（`pline` → 状态行非空 → `RHead` → 整组），第 2 节是收紧后的不变量与客户端每一步的保持，**第 3 节写清楚宽松客户端那一半仍未判定**。

32. [`hs-iv-m-free-v1.md`](hs-iv-m-free-v1.md) 的**补节**：`Steady` 要的条件只管已回答的那一段。先是 `IdleUnanswered` 的来历（`conn_log_split` 的 `l ++ o`），然后是它为什么不能逐条继承、靠什么继承，**最后讲准这一步没有做到什么**（状态层面与可达运行的区别、HS274 仍不是判定、`NoIdleRead` 不可能从 `JRun` 推出）。

35. [`hs-iv-m-lax-v1.md`](hs-iv-m-lax-v1.md)：HS274 判定为 NO 的报告。**第 1 节是见证本身**（两个响应的定义、九步运行逐步写出），第 2 节是这条运行落在哪里（`HeadKnown` 空成立、`Steady` 为什么不成立、执行域只差哪一件事），**第 3 节写清楚它说了什么、没说什么**，以及给安全专家的线索，第 4 节是跟着一起判定的 HS275 与 HS277，第 5 节是剩下的收紧版。

36. [`hs-iv-m-later-v1.md`](hs-iv-m-later-v1.md)：HS273b 另一半的报告。第 1 节是 `LaterX` 的终止情形与它为什么不是额外假设，**第 2 节是走进交叉状态的那一步与它和 HF 回答一步（现为 `HFMulti.server_step_q`）的对照**，第 3 节是接回不变量，第 4 节把还差的三件事写成确切命题。

37. [`hs-iv-m-should-v1.md`](hs-iv-m-should-v1.md)：HS273d 的报告，也是 HS-IV-M 的收尾。**第 1 节是不变量的四块**（链做成参数、客户端步、服务器步不带数量界、从 `GotInv` 到归属），第 2 节写清楚它说了什么、没说什么（`SentAs` 只是字节级前段，`rsp_sim` 那一层仍需 `Steady`，`RequestAttrib` 仍是 NO），**第 3 节是与 HS274 的对照表**。

38. [`hs-iv-m-src-v1.md`](hs-iv-m-src-v1.md)：HS-O51 的登记，没有机证内容。第 1 节是四类来源的表，**第 2 节是「为什么序号这套依据在 HF-R4 之后不够用」**，第 3 节是接下来的三步，第 4 节写清楚这次没有做什么。

39. [`hs-iv-n-head-v1.md`](hs-iv-n-head-v1.md)：HS291 判定为 NO 的报告。第 1 节是十步运行逐步写出，并把「服务器收到的字节／客户端已写出的请求／已登记但未写出的请求」三者分开，**第 2 节是「客户端哪一步都没有越界」的逐条对照**并列出 HS274 与 HS291 两类失效来源的分类表，第 3 节是 414 提前拒绝的规范依据存疑与交还 HF 的 HS-O51，第 4 节是顺带闭合的 HS-O38 与 HS-O43，第 5 节是 HS292 与 HS303–HS310 还剩什么。

40. [`hs-iv-n-local-v1.md`](hs-iv-n-local-v1.md)：HS292 的报告。第 1 节说明那条前提只用在哪一支，第 2 节是漂移步的足迹刻画，**第 3 节是换条件之后的定理与「涵盖旧条件」的机证**，第 4 节是严格更弱的见证，第 5 节是与 HS291 的关系，以及本文**没有**证明「至少必须有两个独立条件」这一点和 HS303–HS310 的排期。
2. [`sc-ii-v1.md`](sc-ii-v1.md)：SC-II 报告。第 0 节的表回答「互不蕴含在可构造子域上是否成立」，第 4 节是 SD 1.0 的计数界与 `Excess`，第 5、6 节是 MPAIR、MDEV，第 8 节是关闭约定，第 10 节是共同必要性质，第 11 节是路线重评。定理从 `theories/SCCount.v` 的 `excess_bv`、`common_necessary` 与 `theories/SCSub.v` 的 `tight_pair_sd10`、`mdev_pair_sd10`、`eclose_pair_sd10m` 读起。

41. [`hs-iv-n-oblig-v1.md`](hs-iv-n-oblig-v1.md)：HS303–HS308 的报告。第 1 节是客户端义务 `Keeps` 的协议写法与「服务器每一步自动满足」，第 2 节是服务器义务 `BodyAgrees` 与它同 `Framings` 的等价证明，第 3 节是两项联合的三条结论，第 4 节是两侧都在 `Must` 级的见证，**第 5 节是「各自单独都不够、但互不蕴涵不等于必须恰好两条」的判定表**，第 6 节是边界。
3. [`sc-iii-v1.md`](sc-iii-v1.md)：SC-III 报告。第 2 节是执行级与系统级的关系矩阵，第 3 节是 SD 1.0 在 π 上的终点刻画，第 4 节是来源族，第 7 节是合规 MDEV 的逆向与补充条件，第 9 节是 HO 对齐与实例化条件，第 10 节是分层与路线裁决。定理从 `theories/SCChar.v` 的 `sd10_aligned`、`sd10_srcby` 读起，再读 `theories/SCDev.v` 的 `mdev_pair_iff` 、`theories/SCInt.v` 的 `ri_pair_iff` 与 `theories/SCCore.v` 的 `ri_srcby`、`sdh2_ri`。

42. [`hs-iv-n-rfc-v1.md`](hs-iv-n-rfc-v1.md)：HS309–HS310 的报告。第 1 节是把 HF 的两条条件绑在同一条联合运行上的 `JPathD` 与只保留服务器侧条件的 `JPath`，第 2 节是限额拒绝与客户端请求之间的桥接和合成判定，第 3 节是 HS291 原见证被配置排除，**第 4 节是新执行域上 408 见证与「修正后的语义推不出 `BodyAgrees`」的答案**，第 5 节是 HS274 的重判与那张填满的判定表，第 6 节是仍然留口的三处（含 `CloseOn408`），第 7 节是边界。

43. [`hs-iv-o-close-v1.md`](hs-iv-o-close-v1.md)：HS311–HS325 的报告。第 1 节是条件作参数的 `JPathG`，第 2–3 节是关闭条件对服务器与对客户端各做了什么，第 4 节是「读取停下之后日志不再增长」，第 5 节是连接自身记录与 **HS-F145 那个 OPEN 的关闭**，**第 6 节把第一个问题按客户端条件拆成三档（第一档 NO，另两档 OPEN），并分开说 408 路线上成立与未成立的四件事**，**第 7 节是前提身份的三层清点表（规范原文／HF 的形式化解释／HS 的充分条件）**，第 8 节是交付 SD-II 的两个方向，**第 9 节是 HS323 的两半与边界**。

44. [`hs-iv-p-attrib-v1.md`](hs-iv-p-attrib-v1.md)：HS326–HS345 的报告。第 1 节是三个执行域与最宽那一档的判定，**第 2 节是本轮主结果——拒绝条件的分类与 HS310c 前提的放宽**，第 3 节是跨端关闭保持在宽域上的 NO、不漂移两档的 OPEN，以及那条响应层引理的非循环路线，第 4 节是「只豁免末尾记录」放宽到什么程度、为什么现有归纳套不上，第 5 节把 `DomKeep` 与 `DomKeepSeen` 的剩余义务分开记，第 6 节是服务器等级弥补不了漂移的客户端（不漂移时的作用仍 OPEN），第 7 节是与 SD-II `InstAttribRV` 的共享见证与适用域差别，**第 8 节是三个问题的回答与判定表**，第 9 节是边界。

45. [`hs-iv-q-rhead-v1.md`](hs-iv-q-rhead-v1.md)：HS346–HS355 的报告，HS-IV-Q 的第一批。**第 1 节是头部这一层为什么能绕开分帧**（`Response.RHead` 不含方法参数，四步机证路线），第 2 节是跨端关闭保持的非循环证明，第 3 节是 `CloseKept` 只保留最终响应那部分，**第 4 节是服务器一侧对齐义务的消解与剩下的 `GotAtGroup`**，第 5 节是判定表的变化，**第 6 节写清楚说了什么、没说什么**（正文不在内、客户端读取位置未证、与 `HSFixed.close_not_kept` 的反例不矛盾），第 7 节是检查。

46. [`hs-iv-q-align-v1.md`](hs-iv-q-align-v1.md)：HS353 客户端一半与 HS359–HS360 的报告。第 1 节是客户端读取轨迹（十个构造子的归纳与两条切段引理），**第 2 节写清楚剩下的只有边界对齐、且它不该再被当作 `Framings` 的替身**，第 3 节是「输入非空」这个守卫为什么免费，**第 4 节是「读侧仍开」只在 400 上需要与 `Seen400Step`**，第 5 节是判定表的变化，第 6 节写清楚说了什么、没说什么，第 7 节是检查。

47. [`hs-iv-q-place-v1.md`](hs-iv-q-place-v1.md)：HS353a、HS354a、HS355a–b 与 HS356–HS358 的报告。**第 1 节是「同一字节起点读出同一个头部」**（两种情形的分法，以及为什么不需要读到末尾），第 2 节把起点写成两侧偏移量并给出带区间的条件 `GotAtOffset`，**第 3 节是归纳里框架一致性用在哪**（客户端只需连接自身记录、服务器只用在被答复的序号、`MixRun`），第 4 节是判定表，**第 5 节写清楚说了什么、没说什么**（偏移量相等未证、`MixRun` 不是执行域、服务器那一步没做、副本是刻意的），第 6 节是检查。
- 想知道**两个冻结域上到底还差什么**：读 `theories/HSTimeout.v`。它先用 `jpathg_keep` 把域的路径条件读成 `HFLimits.KeepPath`，经 `HFLimits.late_halts` 得到 408 在日志里的终局性，再把判定写成带全部前提的二值形式与三分分类（`keep400_cases`）。文件开头按 HS-F165 到 HS-F169 列出了**没有**证明的五件事，读结论前先读那一段。
- 想知道**现有不变量是不是比安全性质更强**：读 `theories/HSNeed.v`。`need_not_framings` 给出 `Framings` 失败而归属成立的见证，`strict_needs_only_gotinv` 指出性质只用到 `GotInv`，`gotinv_*_same` 指出哪些步骤根本动不了它。
- 想把**末尾那一条响应单独处理**：读 `theories/HSTail.v`。`gotinv_split_roundtrip` 给出按序号的拆分与合回，`gotinv_of_but_quiet` 给出末尾条款为空的两个条件，`idle_head_but` 是超时项落在这个形状里的例子。
- 想知道**现有不变量是否过强**的判定：读 `theories/HSStrong.v`。`head_desync_mid` 提出 HEAD 失步那条运行的中间状态，`desync_gotinv` 与 `desync_not_minvc` 在同一状态上把性质与不变量分开，`gotinv_not_minvc` 给出否定结论。
- 想看**客户端归纳最少需要什么**：读 `theories/HSDrift.v`。`client_step_idle_nodrift` 是不要级别的客户端步骤，`mixrund_minvc` 是由它得到的无条件不变量，`mixrun_mixrund` 说明去掉级别不丢运行。
- 想给**末尾那一条响应**找一个不依赖分帧的条款：读 `theories/HSHeadTail.v`。`sentas_split` 把 `SentAs` 拆成头部与正文两半，`sentas_of_head` 说记录无正文时只剩头部，`gotat_head_index` 是 HEAD 序号上的成品（只排除 101）。
- 想知道 `DomKeep`、`DomShould` 的判定**为什么**还开着：读 `theories/HSJudge.v`。`desync_not_free`、`lax_not_keep`、`rfc_desync_not_keep` 分别把三条已知反例排除在域外，三者用的是域的三个不同条件；`keep_judgement` 把它们和域内已证的部分合在一处。
- 想把末尾分离的条款沿运行推下去：读 `theories/HSKeepBut.v`。`GroupsKeep` 是服务器那一步要留下的组条件，`gotinvbut_server` 带过服务器步，`gotinvbut_file_advance` 带过客户端步；两处剩下的义务在 `keepbut_obligations` 里写明。
- 想知道「客户端从响应自己的起点开始读」这件事从哪里来：读 `theories/HSStart.v`。`read_starts_at_group` 从 `HSIdle.AheadC` 的组内支和 `HSAhead.minvc_aheadc` 推出同起点，`run_start_gotat` 与 `run_start_gotat_advance` 把它接到 `HSKeepBut.gotinvbut_file`、`gotinvbut_file_advance` 的义务上。
- 想看分离归纳在运行层上真正闭合的那个分支：读 `theories/HSFiled.v`。`run_file_gotinv` 与 `run_file_advance_gotinv` 是成品（后者是最终响应归档并推进序号的那一步，见 `owner_advance` 与 `final_filing_reachable`），`run_file_strict_head` 是它在 HEAD 上的形态（只排除 101），`groups_keep_answer` 处理停下的服务器仍答复 `s_pre` 的那一步。
- 想知道 HS-F170 那三类情形各自是什么状态：读 `theories/HSCases.v`。`HeadDecides` 是判定它们的谓词，`refusal_decides_iff` 说在拒绝上只有 HEAD 满足它，`three_classes` 是那张表。
- 想看冻结域判定所需证明的**形状**：读 `theories/HSInduct.v`。`ButRun` 是那条归纳，`butrun_strict` 是它配上豁免序号条款后的成品，`refusal_body_is_the_gap` 点名剩下两项义务里的第一项。
- 想看归属条款**为什么不需要按方法分类**：读 `theories/HSBody.v`。`AlignedAt` 与 `WroteFor` 是前提的两半（后者是方法相关的那一半，`starts_at_split` 写明拆分），`starts_at_sentas` 是由两半得到的条款（正文为前缀），`refusal_body_closed` 是带正文方法拒绝上的那一句，`alignment_is_what_is_left` 是缺口。
- 想看归纳义务**真的由 HF 转换推出**的那一条：读 `theories/HSGroups.v`。`sstep_said_pre` 是十个构造子的形状，`vgroups_grow_at` 是无前提的单调性，`sstep_groups_keep` 是义务本身，`butrun_server_step` 是它接到 `HSInduct.ButRun` 上的形态，`owner_bound_not_free` 是「那条前提不是白给的」那个反例。
- 想看**客户端的步**怎么接进分离归纳：读 `theories/HSClient.v`。`kstep_got_owner` 是十个客户端构造子到四种形状的分类，`butrun_client_step` 是客户端一步，`butrun_step` 是两侧合起来的一步（前提按转换类型分配），`quiet_from_fresh` 是从 `jfresh` 出发的静默步回归，`step_obligations_named` 是两项逐步充分条件的陈述。同一个文件里 `jrun_final_step` 与 `final_filing_step` 是 HS-F184 要的那条绑定陈述，`SameStart` 与 `same_start_aligned` 是 HS-F186 的语义边界。
- 想知道**序号界到底用在哪一步**：读 `theories/HSLocal.v`。`groups_keep_pre_nil` 与 `groups_keep_pre_final` 是两种无条件成立的情形，`sstep_groups_keep_local` 是局部化后的义务，`keep_failure_needs_unfinished_early` 是「要出问题只能出在未完成的提前响应组上」，`owner_bound_failure_is_not_keep_failure` 是 HS-F188 要求分开登记的那两件事。
- 想看 HS-O52 怎么接进来：读 `theories/HSFramed.v`。`server_step_local` 是接口命题的证明，四条 `_now` 推论是去掉前提之后的原陈述，`strict_without_interface` 是其中最强的一条。
- 想看 Idled–HEAD 这一支还差什么：读 `theories/HSIdleHead.v`。`HeadReadAt` 是这一支需要的全部，`butrun_head_file` 是不带方法条件的归档步，`butrun_head_strict` 是运行层结论，`HeadGroupSingle` 与 `idle_head_obligation_named` 是留下的那条义务。
- 想看空闲序号两侧各判成了什么：读 `theories/HSIdleAnswer.v`。`head_group_single_not_necessary` 是无条件要求那一组存在的反例，`replied_idle_group` 是已答复时那一组的形状（单条、408、头部字节），`idle_record_408` 与 `idle_record_single` 是客户端那边的判定，`filed_needs_group` 是「没有响应组就不可能有归档」（单向），`group_single_without_filing` 是「那一组在而客户端没归档」的可达见证，`butrun_step_local_guarded` 与 `groups_keep_owner_said_at` 是接口整改。注意带 `HFMulti.GotInv` 的那几条都是条件性的（HS-F198）。
- 想看服务器空闲掉一个 HEAD 之后会怎样：读 `theories/HSIdleFrozen.v`。`idle_head_not_idle_framings` 是支点（任何运行上该条件都失败），`locrund_idle_head_is_frozen` 是冻结结论，`idle_head_rules_out_locrund_route` 是「这条路线从该状态起走不通」的负面结果，`idle_head_gap_is_the_pre_group` 是一个带 `HFMulti.GotInv` 的情形二分（条件性的，不是对冻结命题的归结）。
- 想看空闲记录与提前响应组为什么不能并存：读 `theories/HSIdlePre.v`。`PreAt` 是那条不变量，`sstep_pre_at` 是逐构造子的检查，`idled_no_pre` 是结论，`idle_record_408_any` 是去掉序号界之后的 408 判定。读取规则那一侧的依据是 `R1_idle`、`R1_rest` 与 `W_early`。
- 想看归属沿运行怎么保持：读 `theories/HSKeepStrict.v`。`sstep_groups_grow` 是单调性的根据，`sstep_strict` 与 `kstep_strict_nofile` 是两类保持步，`strict_lost_only_when_filing` 是「只可能在归档步丢失」，`fileok_iff_strict` 是整配置归属与单步条件的等价，`dom_keep_not_fileok` 是「冻结域不强制 `FileOk`」的见证。注意等价是按配置量化的，判定冻结域不能走这条路（HS-F202、HS-F203）。
- 想知道 HS 现在手上有什么、还缺什么：读 [`hs-iv-v-review-v1.md`](hs-iv-v-review-v1.md)。第 1 节是最强结论（请求方向要看 `HSJoint.hs_conn_no` 与 `HSJoint.hs_conn_out_no`，不是只看 `HSMain.hs_h1_no`），第 2 节把剩余义务写成四条命题并说明 `FileOk`、来源对应与 `RHccI.LRespI` 三者未证等价，第 3 节是见证与反例各自证明了什么、不证明什么，第 5 节是当前判定表。
- 想知道 HS-V 用的是哪一版候选、哪个执行域、什么解释策略：读 `theories/HSHccFix.v`。`HSafe`／`HViol`／`HGap`／`HIll` 是四值裁决在本实例上的名字，`hcci_parts` 是要分头处理的三项分解，`ExecBase`／`ExecRfc`／`ExecPolicy` 是三层执行域，`hok` 是解释策略。做投影时请从 `HSJoint.WriteSpan`、`HSJoint.ReadSpan`、`HSJoint.conn_span_match` 与 `HFConn.conn_requests` 入手。
- 想知道 HF 的执行怎么变成 HCC 的观察：读 `theories/HSProjReq.v`。`qspan` 是字节区间（由 `HSJoint.ncut` 决定，不是投影的自由选择），`iw_of`／`ir_of` 是请求两侧的列表，`iw_of_faithful`／`ir_of_faithful` 是它们的忠实性，`ReqProj` 是「这个观察是这次执行的请求投影」，`proj_align`／`proj_sem` 是只靠 `HFConn.JRun` 得到的两条主结论。要看哪些情形被排在断言之外，读 `NoPartial`、`NoLateTook` 与 `bodying_not_reqproj`。
- 想知道组里的单个响应各占哪一段字节：读 `theories/HSProjResp.v`。`wrote_chunks` 是划分的来源（`HFDuplex.Wrote` 自己的归纳），`ilens`／`H1Joint.spans_of` 是区间，`resp_instance_spans` 是主定理，`group_inst_count` 把它换成候选的 `RHccI.inst_at` 说法。
- 想知道整条连接的响应区间列表是怎么来的：读 `theories/HSProjIg.v`。`IgSpec` 是这份列表要满足的六个条件，`gtexts_ig` 是构造，`resp_span_ig` 是接到 `HSAnswer.RespSpan` 的入口；`slice_app`、`excl_app`、`nonempty_app` 是归纳步里用到的三条辅助结论。
- 想知道客户端那一侧的响应记录怎么拿到区间：读 `theories/HSProjIc.v`。`tagged_ic` 是记录表的构造，`group_records_spans` 是主定理（含「区间在未读尾巴之前结束」这一条，说明读取真的发生过），`group_lrespi_at` 是它对 `RHccI.LRespI` 的直接贡献。
- 想知道观察为什么良构（而不是被假定良构）：读 `theories/HSProjWf.v`。`qspan_seq` 是请求侧区间顺序性的核心，`reqproj_obswf` 是它对 `RHccI.ObsWF` 的贡献，`group_known` 是 `RHccI.Known` 的单组形态。
- 想知道连接级响应（例如空闲 408）怎么投影、以及它为什么会让候选判 `¬HCCI`：读 `theories/HSProjNone.v`。`IgTagOk` 是标签的忠实性条件（HS459 漏掉的那一条），`idle_forces_none` 是它在空闲序号上的后果，`idle_record_not_hcci` 是候选的判定——按 SD-II 的 R-III-7，那是候选误判而不是协议缺陷。
- 想知道一次 HF 执行怎么变成一份完整的观察、候选又怎么判它：读 `theories/HSProjConn.v`。`conn_projection` 是拼装与判定，`conn_projection_safe` 是裁决，条件表在报告 `docs/hs-v-a-conn-v1.md` 第 3 节——尤其注意那条完整性前提为什么必须写出来。
- 想看具体见证：正常执行读 `theories/HSProjEx.v`（`one_safe`、`two_safe`），差异回归读 `theories/HSProjDiff.v`（`idle_joint`）。后者是 HS-V 要求的联合反例，读它之前请先看报告里的不可转移声明。
- 想知道 HS-V-A 的结论哪些要打折扣：读 [`hs-v-b-fix-v1.md`](hs-v-b-fix-v1.md) 的第一节，每一项整改后面都给了 `theories/HSProjFix.v` 里对应的那条定理；再回看 `hs-v-a-conn-v1.md` 改正后的条件表。
- 想看 HS 怎样接上冻结的 HCC v1：先读 [`hs-v-b-qview-v1.md`](hs-v-b-qview-v1.md) 的「这一段差额是什么」，再看 `theories/HSQview.v` 的 `qv_of`、`qv_faithful`，然后是 `req_sim_eq` 与 `qv_qok`，最后是两条见证 `sim_not_qok`、`sim_not_qt`。
- 想看两个组件的观察怎样各自独立产生：读 [`hs-v-b-read-v1.md`](hs-v-b-read-v1.md) 第二节，再看 `theories/HSProjRead.v` 的 `ic_ev` 与 `ic_ev_spec`，然后是 `theories/HSProjMeet.v` 的 `piece_chunks` 与 `ic_meets_group`。
- 想看两侧的观察怎样对上：读 [`hs-v-b-join-v1.md`](hs-v-b-join-v1.md) 的「为什么不能走 `HSProjIg.IgSpec`」，再看 `theories/HSProjJoin.v` 的 `chunks_unique`，然后是 `ig_of` 与 `inst_at_ig_of`，最后是 `ev_meets_ig`。
- 想看 HCC v1 在一条 HF 连接上到底还要证什么：读 [`hs-v-b-enter-v1.md`](hs-v-b-enter-v1.md) 的第四问，再看 `theories/HSHcc1.v` 的 `one` 与 `one_safe`，右边那三组合取项就是全部剩余义务。
- 想看响应视图怎样接上 HCC v1：读 [`hs-v-b-rview-v1.md`](hs-v-b-rview-v1.md) 的「这一段差额是什么」，再看 `theories/HSRview.v` 的 `rv_of` 与 `rv_interim_nobody`，最后是 `sent_rfwdc` 与 `sent_not_rokc`。
- 想看 F208 怎样闭合：读 [`hs-v-b-seq-v1.md`](hs-v-b-seq-v1.md) 的第二问，再看 `theories/HSProjSeq.v` 的 `ic_ev_seq`（读方）与 `gs_build`（写方），最后是 `conn_projection_ev`，它的 `ig` 与 `ic` 分别来自两侧自己的数据。
- 想看请求一致性还差什么：读 [`hs-v-b-qrun-v1.md`](hs-v-b-qrun-v1.md) 的第四问，那里写着要消除条件就得证「strict 接受的字节任何 profile 读出的请求都相同」；再看 `theories/HSQrun.v` 的 `run_qok` 与 `run_qok_nosp` 两档条件，以及 `HSQview.sim_not_qok` 为什么把条件逼出来。
- 想看 HCC v1 在一条正常连接上还剩什么：读 [`hs-v-b-one-v1.md`](hs-v-b-one-v1.md) 的第二问，再看 `theories/HSOne.v` 的 `normal_safe` 与 `normal_safe_targets` 两条等价式，最后看 `theories/HSOneRun.v` 的 `run_one_targets` 怎样把它接到一条运行上。
- 想看两个组件的响应视图什么时候相符：读 [`hs-v-b-rok-v1.md`](hs-v-b-rok-v1.md) 的第一问，再看 `theories/HSRok.v` 的 `sent_rokc`（内容完整）与 `sent_rokc_nolen`（只拿到开头时仍相符的情形），对照 `HSRview.sent_not_rokc` 的见证。
- 想看响应视图表怎样造出来：读 [`hs-v-b-asm-v1.md`](hs-v-b-asm-v1.md) 的第一问，再看 `theories/HSAsm.v` 的 `gtable` 与 `gtable_close`，以及 `gtable_ext` 为什么能把两个组件的表变成同一个列表。
- 想看 HCC v1 判一条连接安全要运行提供什么：读 `theories/HSSafe1.v` 的 `safe_from_tables` 的前提清单，每一条都是关于运行自身数据的；再看 `theories/HSSafe3.v` 的 `dat_of`、`datr_of` 与 `group_data`，那是这些数据的来源。
- 想看「协议执行本身被判安全」这条定理的域有多大：读 `theories/HSSafe4.v` 的 `Normal`，十二个合取项就是全部前提，每一项都写在运行自己的数据上；再读 [`hs-v-b-wire-v1.md`](hs-v-b-wire-v1.md) 的第四问，那里逐条说明每个限制排除了什么以及怎样消除。
- 想确认 HS490 不是空真的：读 `theories/HSSafe5.v` 的 `one_normal`，它逐项验 `HSSafe4.Normal`；再读 `one_safe_v1`，它把整个观察绑到那次执行上（`ip`、`ic` 与写方实例都在结论里）。
- 想看同一条连接怎样分出安全、冲突与间隙三种判定：读 `theories/HSSafe6.v` 的 `idle_wf_views`、`idle_complete_views`、`idle_cons_views` 三条，再看 `idle_safe_views` 与 `idle_gap_views` 怎样由它们拼出来——差别只在完整性一项。
- 想看一个字段值怎样从「两侧共用的参数」变成「两侧各自的执行结果」：读 `theories/HSQstart.v`，先看 `HeadStart` 的三条性质（唯一、跨 profile 相同、后续字节无关），再看 `start_agree` 的证明怎样只用两侧各自的流（`c_out k ++ c_left k` 与 `s_all s`）把两个数对上。
- 想看「两侧对连接结束的认识可以不同」这件事在 HF 里长什么样：读 `theories/HSEnd.v` 的 `cross_end_differ` 与 `cross_rclose_viol`——服务器用 `CClose` 写出 408，客户端却用 `CKeep` 归档了从那条 408 正文里读出的 200，于是两侧的 `rclose` 一个真一个假。
- 想知道「客户端记下的响应是不是服务器写出的那一条」在 HF 里到底保证到什么程度：读 `theories/HSFull.v`——`SentAs` 只保证读方持有的是内容的前缀，`sentas_not_bodies` 给出前缀严格更短的真实运行，`rsp_sim` 才是「同一条消息」，`full_read_from_sim` 用它推出 `FullRead`。
- 想看「协议允许的一条执行被候选判成间隙」长什么样：读 `theories/HSGap.v` 的 `opts_idle_run` 与 `opts_gap_run`——客户端问 `OPTIONS *`，服务器空闲超时答 408，一切都合规，只是候选无法从星号形式的目标做出身份，于是视图不完整。
- 想知道「标准本身能不能排除候选所定义的通信历史违反」目前的答案：读 `theories/HSDomains.v` 末尾三条——`exec_base_safe_no`、`exec_rfc_safe_no`、`exec_base_noviol_no`，再读报告里那张表，注意前两条是被间隙打掉的、第三条才是被违反打掉的。
- 想核对「那条违反见证的区间到底是不是运行自己的」：读 `theories/HSEvent.v` 的 `cross_trace` 与 `cross_ic_ev`——标签取客户端在归档那一步前后的消费位置，`cross_cpos` 把两个数字直接写出来（`length head408` 与 `length (c_all km5)`，客户端先丢掉了 408 的头部）；再读 `cross_viol_faithful`，它用两端各自的连接结束标志重述同一条违反。
- 想一眼看到「标准本身还剩什么没判」：读 [`hs-v-c-layers-v1.md`](hs-v-c-layers-v1.md) 的十二格表——四层域乘三项命题，只有 `DomShould → forall e, ~ Viol` 还空着；再读 `theories/HSLayers.v` 的 `cross_drifts`，它说明已知的那条违反见证为什么进不了这一格。
- 想知道「客户端守规矩时标准给了什么」：读 `theories/HSShould.v` 的 `dom_should_attributes`——两级归属在冻结 SHOULD 域上成立，但都要先有「两端对 HEAD 一致」（`HFMulti.Framings`）与客户端仍在读；再读 `theories/HSBoth.v` 的 `dom_should_framings_no`，它证明这个前提在该域上不成立，所以剩下的义务是直接处理前提失败的运行。
- 想知道「HTTP 标准自身（双方都遵守 SHOULD、没有额外部署策略）能保证什么」：读 `theories/HSBoth.v` 的 `DomBoth` 定义与 `dom_both_safe_no`，再读 `cross_not_both`——它说明为什么「全部非 Viol」这一格在这个域上还空着，而不是像 `HSHccFix.ExecRfc` 那样已被 HS274 的运行判为 NO。
- 想看 HCC v1 的 408 例外到底要求什么：读 `theories/HSAfter.v` 的 `after_resolves` 与 `after_strip`——前者在 `i = 1` 上逐条给出 `RResolve.Resolves0` 的八项条件，后者给出拿掉那条解决记录之后剩下的历史；再对比 `theories/HSSafe6.v` 的 `oidle_resolves`，那里同样的条件是空满足。
- 想知道「前缀多长都不影响什么」：读 `theories/HSPrefix.v` 的 `tail_safe`，它的前提里只有三处提到前缀（`RResolve.strip` 上的候选判断、状态表、`Resolves0` 自己的两项），没有一处数长度；再读 `tail_noviol`，它说明排除违反比判安全少要三类条件。
- 想知道「某条具体运行到底在哪个执行域里」：读 `theories/HSDomRun.v` 的 `after_dom_both` 与 `idle_dom_both`，再读同文件开头对 `HFLimits.RefusalStep` 为什么在这两条运行上是平凡情形的说明——归属本身不等于那项义务有分量。
- 想知道「离 `DomBoth` 上全部非 `Viol` 还差什么」：读 `theories/HSResolve.v` 开头的五项义务表与 `dom_both_framings_no`，答案是响应归属；再读 `final_status_needs_range`，它说明 `RResolve.FinalOK` 另有一项标准语法不保证的预设。
- 想知道「某项前提缺了会怎样」：读 `theories/HSNeeded.v` 的 `tail_viol_without_resolves`——在这种形状上，例外整包失败的裁决是违反，不是空白。所以 `theories/HSResolve.v` 里写在前提上的那些条件是必需条件，不是便利。
- 想知道「裁掉连接级那条记录之后的历史由谁负责」：读 `theories/HSSplit.v` 的 `run_split_last_record` 与 `strip_hcci`——由客户端填那条记录之前的那个状态负责，加上服务器从未读过的那些请求。
- 想知道「响应归属除了 `HFMulti.Framings` 还能怎么来」：读 `theories/HSBrief.v` 的 `brief_attrib`——拒绝的分帧本身够用，前提是每次拒绝只写一条空正文响应，且这一段里没有服务器自己的空闲 408；`idle_prefix_invs` 把它落到末尾是 408 的运行的前缀上。要知道现在卡在哪，读同文件的 `dom_both_tail_noviol` 与它上面那段注释。

### HTTP 协议形式化 HF
- 想知道「一条按 `HFMulti.Framings` 陈述的定理要怎样才能改用别的前提」：读 `theories/HSPath.v` 的 `recs_p_src` 与它上面那段注释——要换的不是末状态的不变式，而是归纳沿运行携带的那个条件。

### HTTP 语义完整性 SD-II
- 想知道「同一条运行上两个分解点谁在前」：读 `theories/HSPair.v` 的 `split_both_order`——两支都在，哪一支成立还没判定。
- 想知道「`FinalOK` 的状态码范围从哪来」：读 `theories/HSFinal.v`——`dom_both_no_range` 说这个域给不出，`DomRange` 是把它写进去的另一个域，`HSRange.session_range` 说它在角色入口那一层是协议义务。
- 想知道「第二条归属路线在本线的前缀上还要不要额外假设」：读 `theories/HSOnce.v`——`NoIdled` 不要了，`plainly` 在没有拒绝的运行上也不要。
- 想知道「这个域里到底有没有被判 `Viol` 的执行」：读 `theories/HSLow.v`——`dom_both_viol` 给出一条，`low_viol` 说清楚是哪一项前提落空，`HSFinal.DomRange` 则把这条执行排除在外。
- 想知道「换到 `DomRange` 之后旧结论还剩哪些」：读 `theories/HSRegress.v`——正面见证、OPTIONS 见证都还在新域里，042 见证不在。

先读 [`hf-goals.md`](hf-goals.md)：最终目标与验收标准。
- 想知道「观察里的区间凭什么是那些区间」：读 `theories/HSLayout.v`——`LayoutOk` 是条件，`layout_sound` 是结论，`safe_witness_layout` 与 `viol_witness_layout` 是正反两个见证各自的实例。
- 想知道「`StatOK` 还要不要归属」：读 `theories/HSSeam.v`——在布局上不要了，只要末尾区间那一行是 408。
- 想知道「现在离一条无条件的安全定理还差什么」：读 `theories/HSCond.v`——条件按四类列着，剩下的是 `HCCI(strip)` 的运行侧、`Framings`、以及 `reads k` 在末状态上为假这一条。
- 想知道「为什么运行级的证明要放在客户端关闭之前」：读 `theories/HSPre.v`——`told_not_reads` 说明归档里有一条说 close 的响应就不在 `reads` 里，`resolves_pre_run` 给出只问更早状态的形式。
- 想知道「投影的哪些分量已经有来源、哪些还是假设」：读 `theories/HSSides.v`——`after_sources` 与 `low42_sources` 是那张登记表的形式化版本，`ClientSeen` 是仍然假设的那一条。

1. [`hf-i-a-v1.md`](hf-i-a-v1.md)：HF-I-A 报告。第 0 节是结论，第 2 节说明上下文每个字段的来源，第 3 节列出对 RFC 的解释决定，第 6 节是旧定义的偏差与修正，第 7 节是逐条追溯。定义从 `theories/HFContext.v` 的 `ctx` 读起，再读 `theories/HFConditional.v` 的 `Prec` 与 `theories/HFProcessing.v` 的 `Processing`，最后读 `exec` 与 `exec_recommended`。
2. [`hf-i-b-v1.md`](hf-i-b-v1.md)：HF-I-B 报告。先读 `theories/HFMethod.v` 的 `app`、`Asked` 与 `Answers`，再读 `theories/HFStatus.v` 的 `Holds` 与 `ErrorOk`，最后读 `theories/HFExchange.v` 的 `Exchange`。
3. [`hf-i-c-v1.md`](hf-i-c-v1.md)：HF-I-C 报告。先读 `theories/HFClient.v` 的 `ClientReq` 与 `MayRetry`，再读 `theories/HFMethod.v` 的 `rules` 与 `PutAsks`，最后读 `theories/HFTurn.v` 的 `Turn`。
4. [`hf-i-d-v1.md`](hf-i-d-v1.md)：HF-I-D 报告，第 7 节是 HF-I 的逐项归属。先读 `theories/HFProxy.v` 的 `FwdReq` 与 `FwdResp`，再读 `theories/HFReceive.v` 的 `Direct` 与 `theories/HFRelay.v` 的 `Relay`，最后读 `theories/HFAgent.v` 的 `Redirects` 与 `Recovers`。
5. [`hf-ii-a-v1.md`](hf-ii-a-v1.md)：HF-II-A 报告。先读 `theories/HFOrigin.v` 的 `ident_of` 与 `Equivalent`，再读 `theories/HFTargetUri.v` 的 `target_of` 与 `Sends`，然后读 `theories/HFAuthority.v` 的 `Authoritative` 与 `RouteOk`，最后读 `theories/HFRouted.v`。
6. [`hf-ii-b-v1.md`](hf-ii-b-v1.md)：HF-II-B 报告。先读 `theories/HFField.v` 的 `std`、`Takes` 与 `Combines`，再读 `theories/HFMessage.v` 的 `message` 与 `Means`，然后读 `theories/HFTrailer.v` 的 `TrailerGen` 与 `TrailerUse`，最后读 `theories/HFGenerate.v` 的 `generated_relay`。
7. [`hf-ii-c-v1.md`](hf-ii-c-v1.md)：HF-II-C 报告。先读 `theories/HFMedia.v` 的 `MediaText` 与 `SameMedia`，再读 `theories/HFRepr.v` 的 `Applied` 与 `ContentFor`，然后读 `theories/HFMultipart.v` 的 `MultiBody` 与 `PartText`，最后读 `theories/HFValidator.v` 的 `TagsMarked` 与 `rep_arrives`。
8. [`hf-ii-d-v1.md`](hf-ii-d-v1.md)：HF-II-D 报告，第 2 节回答合法性、充分性与可组合性三问。先读 `theories/HFAuth.v` 的 `Group` 与 `Challenges`，再读 `theories/HFAccess.v` 的 `guard`、`Challenged`、`AuthExchange` 与 `Answered`，然后读 `theories/HFRequestFields.v` 的 `RequestContext`，最后读 `theories/HFResponseFields.v` 的 `ResponseContext`。
9. [`hf-ii-e-v1.md`](hf-ii-e-v1.md)：HF-II-E 报告，第 4 节说明与缓存的交接。先读 `theories/HFAccept.v` 的 `Rated` 与 `AcceptField`，再读 `theories/HFNegotiate.v` 的 `judge` 与 `Negotiates`，然后读 `theories/HFVary.v` 的 `SelectedBy`，最后读 `theories/HFNegotiated.v` 的 `negotiated`、`NegExchange` 与 `negotiated_trip`。
10. [`hf-iii-a-v1.md`](hf-iii-a-v1.md)：HF-III-A 报告，第 0 节回答六个问题，第 10 节是 HS 的恢复条件。先读 `theories/HFOctets.v` 的 `ReqOctets` 与 `RspOctets`，再读 `theories/HFServerRead.v` 的 `ServerSays` 与 `ServerThen`，然后读 `theories/HFClientRead.v` 的 `ClientSays` 与 `theories/HFAssoc.v` 的 `Answers`，最后读 `theories/HFDuplex.v` 的 `Trip` 与 `Compliant`。
11. [`hf-iii-b-v1.md`](hf-iii-b-v1.md)：HF-III-B 报告，第 0 节回答五个问题。先读 `theories/HFDecode.v` 的 `Decodes`，再读 `theories/HFGiven.v` 的 `Gives`、`ReqPart` 与 `Course`，然后读 `theories/HFIncr.v` 的 `feed` 与 `Serving`，最后读 `theories/HFSend.v` 与 `theories/HFFlow.v`。
12. [`hf-iii-c-v1.md`](hf-iii-c-v1.md)：HF-III-C 报告。先读 `theories/HFPersist.v` 的 `Persists`，再读 `theories/HFSeq.v` 的 `Sequence`，然后读 `theories/HFServerConn.v` 的 `SStep` 与 `theories/HFClientConn.v` 的 `KStep`，最后读 `theories/HFConn.v` 的 `conn_requests`。
13. [`hf-iii-d-v1.md`](hf-iii-d-v1.md)：HF-III-D 报告。先读 `theories/HFMulti.v` 的 `MInv` 与 `conn_responses`，再读 `theories/HFPipe.v`，第 3 节是模型内见证。
14. [`hf-iii-e-v1.md`](hf-iii-e-v1.md)：HF-III-E 报告。先读 `theories/HFExpect.v` 的 `xst`、事件谓词、`Due` 与 `XStep`，再读 `XInv` 与各定理、`Settled` 与 `CompliantXRun`，最后读 `theories/HFExpectEx.v` 的 `expect_timeline` 与 `hints_then_continue`；第 9 节是首次评审的整改对照。
15. [`hf-iii-f-v1.md`](hf-iii-f-v1.md)：HF-III-F 报告。先读 `theories/HFProxyRun.v` 的 `pst` 与 `PStep`，再读 `PInv`、`PDuty`、`ProxyMet` 与各定理，最后读 `theories/HFProxyRunEx.v` 的 `stream_up`、`proxy_run_e` 与带 100-continue 的三条运行。
16. [`hf-o44-impl-v1.md`](hf-o44-impl-v1.md)：HS-O44 定义修改的报告。先读第 1 节的定义变化，再读 `theories/HFConn.v` 的 `FinFrom`、`theories/HFServerRead.v` 的 `ReqBegun` 与 `theories/HFSeq.v` 的 `Idled`，最后读第 6 节的见证变化。
17. [`hf-iii-g-v1.md`](hf-iii-g-v1.md)：HF-III-G 报告。先读 `theories/HFDuplex.v` 的 `SwitchOk` 与 `theories/HFServerConn.v` 的 `W_switch`，再读 `theories/HFSwitch.v` 的 `server_switch`、`client_switch`、`server_over`，然后读 `proto`、`EarlyOk`、`GStep`、`grun_jrun` 与第 4 节的边界，最后读 `theories/HFSwitchEx.v` 的见证与第 5 节的 `TStep`；第 9 节是首次评审的整改对照。
18. [`hf-iii-h1-v1.md`](hf-iii-h1-v1.md)：HF-III-H1 报告。先读 `theories/HFSeq.v` 的 `R1_head`、`R1_rest`、`R1_drop` 与 `theories/HFServerConn.v` 的 `W_early`、`vgroups`、`vdone`，再读 `theories/HFMulti.v` 的 `Decided`、`Written` 与 `theories/HFLife.v`，然后读 `theories/HFExpectConn.v` 的 `HeadAlone`、`AnsweredNow`、`Owes`、`ExpectStep`、`EPath`、`EJPath`、`ConnSettled`、`bodying_next`，最后读 `theories/HFExpectConnEx.v` 的见证；第 0.1 节是首次评审的整改；第 5 节是给 HS、SD-II、IV 的兼容清单。
19. [`hf-o51-v1.md`](hf-o51-v1.md)：HS-O51 审查报告。先读第 0 节的结论与逐项裁决，再读 `theories/HFDuplex.v` 的 `MethodFixed` 与 `AnswersFor`，然后读 `theories/HFLimits.v` 的 `LimitExceeded`、`LimitBasis`、`RefusalEntry`、`RfcRefusalPath` 与 `refusal_source`，最后读第 4 节 #706 的回归材料。
20. [`hf-iii-h2-v1.md`](hf-iii-h2-v1.md)：HF-III-H2 第 0 部分的报告。先读第 1 节与 `theories/HFProxy.v` 的 `fq_length`、`canon_length`，再读 `theories/HFRoles.v` 的 `ikind`、`ServerOf`、`Duty`，最后读第 2 节 Host 的四段陈述。
21. [双连接执行](hf-iii-h2-v1.md#6-双连接执行)：从 `HFInterleaveEx.expect_relay` 的两个 POST 请求头开始，依次读 `HFInterleave.run`、`HFInterleave.sent_downstream` 和 `HFInterleave.read_source`。
22. [双向流式转发](hf-iii-h2-v1.md#7-双向流式转发)：先对照 `HFRelayFlowEx.before_complete` 和 `HFRelayFlowEx.second_waits`，再读 `HFRelayFlow.copied`、`HFRelayFlow.stream` 与 `HFRelayFlow.resolved`。
23. [消息定位与切换](hf-iii-h2-v1.md#8-消息定位与切换)：先读 `HFPositions.chain` 和 `HFCutEx.crossed_cut`，再读 `HFTunnelLink.joined`、`HFTunnelLink.bridge` 与 `HFTunnelLinkEx.relay_both`。
24. [最终角色入口清单](hf-role-entry.md)：实现者先读第 1 节的公共部分，再读自己角色一节。负窗口的判定从 `HFH2DebtHistory.sender_complies` 与 `HFH2DebtHistory.after_reduction_iff` 读起。
- 想知道「离首要命题还差哪两项」：读 `theories/HSNoViol.v` 的 `dom_range_noviol`——前提里只剩 `HCCI(strip)` 与 `Agree` 两项是候选自己的性质，其余都已归到协议域、执行形状或证明技术条件。

1. [`sd-ii-a-v1.md`](sd-ii-a-v1.md)：SD-II-A 报告。第 0 节回答六个问题，第 2 节是 54 个单元的总表，第 4 节是 SD 1.0 的覆盖、缺口的证据等级与定义层面的覆盖，第 5 节是已有性质，第 6 节是正常行为的自由度，第 7 节是安全要求的维度，第 8 节是观察局限。逐单元的登记在 `evidence/sd-ii/coverage.json`。
2. [`sd-ii-b-v1.md`](sd-ii-b-v1.md)：SD-II-B 报告。第 1 节是规范依据，第 3 节是 R3 的规约，第 4 节是与 `RequestIntegrity` 的差异，第 5 节是 R7，第 6 节是逐单元适用性。
3. [`sd-ii-c-v1.md`](sd-ii-c-v1.md)：SD-II-C 报告。第 1 节是固定的语义策略，第 2 节是解析出的请求上的 R3，第 3 节是改写与重新检查，第 4 节是响应方向，第 5 节是重新评价。
4. [`sd-ii-d-v1.md`](sd-ii-d-v1.md)：SD-II-D 报告。第 0 节回答联合安全性质的问题，第 1 节是联合事件类型，第 3 节是字节级 R1，第 6 节是 R7 及其反例，第 8 节是 `H1Integrity` 与执行域，第 9 节是证明与未满足的条件。定理从 `theories/H1Joint.v` 的 `r7_of_parts` 读起，再读 `h1_transport`、`h1_integrity`。 第 11 节是 SDII-F17–F22 的整改记录；R1Exact 与 SD 1.0 的比较在 `theories/H1Exact.v`。
5. [`sd-ii-e-v1.md`](sd-ii-e-v1.md)：SD-II-E 报告。第 0 节回答“SD 1.0 违反能让人确信什么”，第 2 节是内容层面的独立保证，第 3 节是三种读法与 `ConsHonest` 下的条件性结论，第 5 节是命题 C，第 7 节是 SD250 裁决与 SD 1.0 的使用规则。定理从 `theories/SSOrigin.v` 的 `cons_sound` 读起，再读三个见证。
6. [`sd-ii-f-v1.md`](sd-ii-f-v1.md)：SD-II-F 报告。第 0 节是命题 D 与 E 的回答，第 1 节是事件来源，第 3 节是消费与处理，第 4 节是有效授权。定理从 `theories/SFOrigin.v` 的 `hidden_not_origin`、`cons_origin` 读起，再读 `theories/SFAuth.v` 的 `auth_not_gated`。
7. [`sd-ii-g-v1.md`](sd-ii-g-v1.md)：SD-II-G 报告（第二轮整改稿）。第 6 节是 SD275 的裁决，第 0 节是结论，第 1 节是 `DecPreserve` 与 `AuthOK`，第 3 节是情形 A/B/C 的对照，第 5 节是 HTTP 见证的可达性。定理从 `theories/SGSem.v` 的 `http_pct_kept`、`pinned_auth_violation`、`live_backed` 读起。
8. [`sd-ii-h-v1.md`](sd-ii-h-v1.md)：SD-II-H 报告（首轮整改稿）。第 6 节是 SD285 的裁决，第 0 节是结论，第 3 节是已有见证在三种授权关系下的对照表。定理从 `theories/SHAuth.v` 的 `backed_three`、`live_deleg`、`renews_coarser` 读起。
9. [`sd-ii-i-v1.md`](sd-ii-i-v1.md)：SD-II-I 报告（闭合稿）。第 6 节是 SD295 的裁决（R6 候选 v0.1），第 0 节是结论，第 3 节是 R6 各项违反的含义，第 4 节登记可复用引理 `SHAuth.h1_live`。定理从 `theories/SIChk.v` 的 `result_without_checks`、`u0_r6c` 读起。
10. [`sd-ii-j-v1.md`](sd-ii-j-v1.md)：SD-II-J 报告（闭合稿）。第 6 节是 SD305 的裁决与 HS 接入，第 0 节是结论（第 6 条是 `sh1_h1` 的适用域），第 1 节是四项候选版本的选择，第 2 节是对象绑定 `Bind` 与 SD298–SD300 的审查，第 3 节是违反的含义，第 6 节是 HS 接入建议。定理从 `theories/SJJoint.v` 的 `split_binding`、`sh1_e2e`、`h1_bind` 读起。
11. [`sd-ii-k-v1.md`](sd-ii-k-v1.md)：SD-II-K 报告（闭合稿）。开头是长期指导原则与五个问题，第 0 节回答 SD315 的四个问题，第 3 节是按证据等级的覆盖对照，第 5 节是 `DCore` 违反的含义，第 6 节是适用范围与设计建议，第 7 节是逐单元表，第 8 节是裁决。定理从 `theories/SKHist.v` 的 `u2_first_only`、`sh1_split` 读起。
12. [`sd-ii-l-v1.md`](sd-ii-l-v1.md)：SD-II-L 报告（闭合稿）。第 0 节是评审口径的结论，第 1 节是对应要求与可信基础，第 2 节是四个见证的五问审查，第 3 节是事实清单与 PH-42 复核，第 4 节是后果方向与正常行为的范围，第 5 节是缺失分类与 `ResponseSemanticProcessing`，第 7 节是裁决。定理从 `theories/SLHist.v` 的 `start_inside`、`ph42_core` 读起。
13. [`sd-ii-m-v1.md`](sd-ii-m-v1.md)：SD-II-M 报告（闭合稿）。第 0 节是结论与逐条款表，第 2 节是精确消费、提交来源与终止，第 3 至 6 节是各条款与执行域，第 7 节是历史对应回归与 21 项登记，第 8 节是 DCore v0.2 候选，第 10 节是整改记录。定理从 `theories/SMCore.v` 的 `early_legit`、`r1p_violation`、`core_02` 读起。
14. [`sd-ii-n-v1.md`](sd-ii-n-v1.md)：SD-II-N 第一轮报告（请求目标，第二次整改稿）。第 0 节是结论，第 1 节是资源身份与定义域，第 2 节是具体消息表，第 3 节分开 URI 等价、代理转发与网关改写，第 4 节是按组成部分授权的 `R3tc`，第 6 节是历史覆盖逐项复核，第 9 节是整改记录。定理从 `theories/SNTarget.v` 的 `scheme_missed`、`tgranted_too_wide`、`r3tc_fixes` 读起。
15. [`sd-ii-n-v2.md`](sd-ii-n-v2.md)：SD-II-N 第二轮报告（字段与消息内容）。第 0 节是结论，第 1 节是 `hnf` 与 HF 读法的差别，第 2 节是对照表，第 3 节是按角色要保持的字段，第 4 节是候选 `R3h`，第 6 节是差异与决定，第 7 节是历史回归，第 11 节是评审整改。定理从 `theories/SNField.v` 的 `fwd_misjudged`、`quote_missed`、`ae_missed`、`ae_hop` 读起。
16. [`sd-ii-n-v3.md`](sd-ii-n-v3.md)：SD-II-N 第三轮报告（消息来源、提前终止与响应归属）。第 0 节是结论，第 2 节是 `R1p` 的来源保证，第 3 节是末次部分读取，第 4 节是响应归属，第 6 节是待证明义务。第 10 节是评审整改，第 11 节是复核整改与阶段闭合。定理从 `theories/SNSource.v` 的 `r1p_boundary`、`r7p_of_parts` 与 `theories/SNConn.v` 的 `refuse_unconsumed`、`unsafe_not_yet` 读起。
17. [`sd-ii-o-v1.md`](sd-ii-o-v1.md)：SD-II-O 第一轮报告（HF 正式执行上的事件表示）。第 0 节是结论，第 2 节是事件与记录的表，第 3 节是各条目的消费，第 4 节是边界候选，第 6 节是四类正式对照，第 7 节是义务与登记的问题，第 11 节是第一轮评审的修订。定理从 `theories/SOEvent.v` 的 `trun_srun`、`minv_run`、`took_span` 与 `theories/SOCtl.v` 的 `ctl_idle`、`idle_judged` 读起。
18. [`sd-ii-o-v2.md`](sd-ii-o-v2.md)：SD-II-O 第二轮第一部分报告（写方记录与响应实例来源）。第 0 节是结论，第 1 节是写方记录的层次，第 2 节是完整良构，第 3 节是响应实例来源与值匹配的区别，第 4 节是提前响应的分类审查，第 8b 节是移植到 #690 之后的执行域。定理从 `theories/SOWrite.v` 的 `client_wspans`、`wfrec_run` 与 `theories/SORead.v` 的 `recs_ok`、`inst_source` 读起。
19. [`sd-ii-o-v3.md`](sd-ii-o-v3.md)：SD-II-O 第二轮第二部分第一批报告（组内单条响应的来源与 `Steady` 的审查）。第 0 节是结论，第 1 节是宽松客户端运行，第 2 节是 O-O2-3 的审查；第 7–12 节是第二批（#713 首轮评审：F113–F115、O-O2-3）。定理从 `theories/SOResp.v` 的 `lax_inst_v`、`lax_not_r` 读起，第二批从 `InstAttribRV`、`inst_attrib_rv` 读起。
20. [`sd-ii-o-v4.md`](sd-ii-o-v4.md)：SD-II-O 第三轮报告（去掉 `Steady` 后的响应归属）。第 0 节是结论，第 1 节是三项义务。定理从 `theories/SONs.v` 的 `local_obligations_rv`、`jrunk_xinvn` 读起。
21. [`sd-ii-o-final.md`](sd-ii-o-final.md)：SD-II-O-FINAL 报告。开头是五个问题，第 5 节是 DCore v0.3 候选条款，第 7 节是给 HS 的定理清单与遗留义务。
22. [`sd-ii-rc-a.md`](sd-ii-rc-a.md)：SD-II-RC-A 报告。第 4 节是 `DCore03` 与违反定义，第 5 节是两个见证。定理从 `theories/RCCore.v` 的 `DCore03`、`Viol03` 和 `theories/RCWit.v` 的 `rc_normal`、`rc_violation` 读起。
23. [`sd-ii-rc-b.md`](sd-ii-rc-b.md)：SD-II-RC-B 冻结报告。开头是五个问题，第 1 节是 F129、F130，第 2 节是 21 个单元的逐项回归，第 4 节是跨组边界裁决，第 8 节是冻结的定义与依赖。定理从 `theories/RCB.v` 的 `ph01_03`、`boundary_03`、`cross_group_03` 读起。
24. [`sd-ii-p-i.md`](sd-ii-p-i.md)：SD-II-P-I 报告。第 2 节是逐项结果，第 3、4 节按来源拆分 PH-39 与 PH-40，第 5 节是反方向的独立安全含义，第 7 节是统计。
25. [`sd-ii-p-ii.md`](sd-ii-p-ii.md)：SD-II-P-II 报告。第 1 节是逐项结果，第 3 节是差异来源，第 4 节是 47 项的累计。
26. [`sd-ii-p-iii.md`](sd-ii-p-iii.md)：SD-II-P-III 汇总报告。第 1 节是 47 项的三版本比较，第 2 节解释版本变化，第 3 节审查 17 个定义层面单元，第 4 节是方向建议。
27. [`sd-ii-q-i.md`](sd-ii-q-i.md)：SD-II-Q-I 报告（请求边界单元的严格历史对应）。开头是方法与五个问题，第 1 节是九项结果，第 2 节是逐项审查，第 3 节是更新后的统计。非空性从 `theories/QHist.v` 的 `start_inside_inhabited`、`straddles_inhabited` 读起。
28. [`sd-ii-q-ii.md`](sd-ii-q-ii.md)：SD-II-Q-II 报告。开头是方法与五个问题，第 1 节是八项结果，第 2 节是逐项审查，第 3 节是 SD-II-Q 的总表。非空成员从 `theories/QHist2.v` 的 `content_inhabited`、`cross_group_inhabited` 读起。
29. [`sd-ii-r-v1.md`](sd-ii-r-v1.md)：SD-II-R 第一轮报告。第 0 节是五个问题，第 1 节是 47 项的协议层范围复核，第 3 节是候选与单连接等价，第 4 节是正常行为与过弱检查，第 5 节是九个代表性现象，第 7 节是裁决，第 9 节是交叉评审第四节的五个单元与三个问题，第 10 节是第二次评审整改（F152–F157）。整改后的候选从 `theories/RHccI.v` 的 `HCCI`、`hcci_local`、`resp_conflict` 读起。定理从 `theories/RHcc.v` 的 `HCC`、`hcc_local` 读起，见证在 `theories/RHccEx.v`。
30. [`sd-ii-r-v2.md`](sd-ii-r-v2.md)：SD-II-R 第二轮报告。第 0 节是五个问题，第 2 节是两跳历史与结果 B，第 3 节是正常行为与过弱检查，第 4 节是八个历史单元，第 5 节是裁决。定理从 `theories/RHop2.v` 的 `HCC2`、`hcc2_local`、`hcc2_e2e` 读起，见证在 `theories/RHop2Ex.v`。
31. [`sd-ii-r-v3.md`](sd-ii-r-v3.md)：SD-II-R 第三轮报告。第 1 节是统一裁决与记录完整性，第 2 节是端到端保证，第 3 节是代理记录的来源与 IV 的义务，第 6 节是工作集合与严格对应，第 7 节回答六个问题。定理从 `theories/RHop3.v` 的 `Cons3`、`e2e3`、`single_verdicts` 读起，见证在 `theories/RHop3Ex.v`。
32. [`sd-ii-r-v4.md`](sd-ii-r-v4.md)：SD-II-R 第四轮报告。第 2 节是逐实例回传，第 3 节是固定核心观察，第 4 节是连接级 408，第 6 节是给 HS 与 IV 的接口，第 7 节是冻结条件。定理从 `theories/RHop4.v` 的 `Cons4`、`core_safe_full` 与 `theories/RResolve.v` 的 `HCCIR` 读起。
33. [`sd-ii-r-v5.md`](sd-ii-r-v5.md)：SD-II-R 第五轮报告。开头是五个问题，依次是 408 例外并入两跳、响应观察、目标身份、字段值、执行前缀、完整历史链条、给 HS 与 IV 的接口、整合候选的具体对照、冻结条件（R130 节列出建议冻结的定义）、SD-II-R-FINAL（正式入口、F181 历史统计与冻结清单）。定理从 `theories/HCCv1.v` 的入口读起，再看 `theories/RHop5.v` 的 `Cons5`、`relay_source` 与 `theories/RHist5.v` 的 `ph23_viol5`。
34. [`sd-ii-s1.md`](sd-ii-s1.md)：SD-II-S 第一轮报告。开头是五个问题和冻结锚点，然后是方法、五个单元的事实、表示与推导、证据边界与统计。定理从 `theories/SHist1.v` 的事实谓词与 `ph24`、`ph39`、`ph40_conflict`、`ph13`、`f026` 读起，交叉评审整改（F182–F186）在报告同名一节。
35. [`sd-ii-s2.md`](sd-ii-s2.md)：SD-II-S 第二轮报告。按评审第九节的顺序：PH-05、PH-18、PH-19 迁到 HCC v1，PH-03、PH-07 的组件划分，PH-54 的固定目标身份，其余单元，最后是不严格的原因汇总。定理从 `theories/SHist2.v` 的 `ReadInside` 与 `read_inside` 读起。
36. [`sd-ii-s3.md`](sd-ii-s3.md)：SD-II-S 第三轮报告。第一节是响应记录跨界（F188），第二节是进行中的读取，第三节是目标身份证据，第四节是 47 项总表与 Kettle 24 项回归。定理从 `theories/SHist3.v` 的 `seq_no_inside` 读起。
- **SD-II-U 第一轮：从有限历史事实证明通信不一致（待用户验收）。** 在冻结的 HCC-X v0.1 上重审 16 项条件性对应。写方记录完整时，读方一次不对应任何写出消息的完整读取就是违反（`UHist1.unmatched_viol`），由此读方在写出起点开始而在别处结束（`UHist1.same_start_viol`）、在写出内部开始（`UHist1.starts_inside_viol`）、读到的请求多于写出（`UHist1.more_reads_viol`）都推出违反，不需要下一次读取的起点或进一步后果；PH-20、PH-21、PH-32、PH-06、PH-03（转发实例）、PH-33（Varnish 实例）的已确认读取事实对所有完整历史推出违反（`UHist1.early_end`、`UHist1.late_end`、`UHist1.other_end`、`UHist1.rest_as_new`，且没有满足事实的安全观察，`UHist1.early_end_unsafe`）。PH-29、PH-30、PH-04、PH-15、PH-53、PH-54 各有满足全部已确认事实的安全历史，作为证据不足的依据（`UHist1.w29_safe`、`UHist1.w30_safe`、`UHist1.w04_safe`、`UHist1.w_same_target`）。PH-07、PH-16、PH-41、PH-42 保持条件性。候选缺陷 U-I-D1：写方记录未声明完整时 HCC-X 对早结束的读取判 Gap，而任何完整历史都是违反（`UHist1.early_gap`）。若验收，严格对应由 14/47 变为 20/47（Kettle 9/24 变为 15/24）。另附 HS 042 见证的审查答复：HF 双方都把 042 当作最终响应，而投影把它当作中间响应（`UHist1.low_role_split`），建议登记为异常输入适用域上的过强判定候选。见 [`sd-ii-u1.md`](sd-ii-u1.md)。
- **SD-II-U 第一轮评审整改（F238–F243）。** 评审批准 PH-20、PH-33 为严格（严格对应 16/47，Kettle 11/24）；PH-20 的读取事实改引 F-023，PH-33 改用允许未完成读取的推导（`UHist1F.starts_inside_x`），与已严格的 PH-08 共用 Varnish 机制，新增解释能力为零。PH-06 改用允许未完成读取的越界推导（`UHist1F.crosses_x`），PH-03 改用 Watchfire 的实际观察（F-145 至 F-147，不计入 Kettle 自身事实），两项待用户验收；PH-21、PH-32 保持条件性。安全见证改为保留原始机制事实：PH-04 只在客户端直接按读方划分写出时安全（`UHist1F.w04`），转发者保留其余部分时任何历史都违反（`UHist1F.f04_forwarder`）；PH-54 保留两方取主机的规则仍有安全历史（`UHist1F.w54`）；PH-15、PH-53 保留全部事实时候选仍判 Safe，改登记为观察或定义缺口（路由不在观察中，`UHist1F.w15`、`UHist1F.w53`）。U-I-D1 确认为候选缺陷，补了非空完整扩展见证（`UHist1F.early_ext`、`UHist1F.early_ext_all`）。042 批准登记为异常输入执行域上的过强判定候选。IV-O415a 与 IV829 的三项登记为 HCC-X 后续版本的接口需求。见 [`sd-ii-u1.md`](sd-ii-u1.md)。
- **SD-II-U 第二轮：Kettle 24 项在冻结 HCC-X v0.1 上的完整复核（待用户验收）。** 每项分到一个类别并给出依据：严格 11 项；已有事实足够、待验收 4 项（PH-06、PH-32，以及依据 Watchfire 事实、不计入 Kettle 的 PH-03、PH-02；PH-02 用 F-156 加 RFC 9112 §6.3 的独立协议语义推出提前结束）；证据确实不足 2 项（PH-29、PH-30，限观察层）；现象本身没有确立 Desync 3 项（PH-11、PH-12 的每连接授权与路由策略，保留全部事实时判 Safe，`UHist2.w_first`；PH-26 只陈述协议允许两个字段并存）；安全定义无法表达 1 项（PH-27）；未决 3 项（PH-21、PH-25、PH-28）。若机制按来源所述发生，24 项中有 21 项在 HCC-X 上推出违反。本轮不改登记（16/47、Kettle 11/24）。见 [`sd-ii-u2.md`](sd-ii-u2.md)。
- **SD-II-U 第二轮评审整改（F244–F249，待用户验收）。** 登记更新为严格 19/47、Kettle 自身证据 13/24：PH-06（`UHist1F.crosses_x`）与 PH-32 升级，PH-32 依据补录的 Kettle 2022 Akamai 通信示例（F-271 至 F-273，客户端发送、服务器响应、来源解释分开登记），由 `UHist2.facts32_viol` 经 StartsInsideX 推出违反；PH-03 的 Watchfire 实例严格（不计入 Kettle）；PH-02 撤回为条件性。新结果：PH-26 双重主机表示的安全观察（`UHist2.w26`），PH-25 两个 `:path` 的一致与不一致对照（`UHist2.w25_same`、`UHist2.v25_diff`），PH-28 只改 Host 是允许的重新生成而字段名拆分破坏转换一致（`UHist2.host_remade`、`UHist2.name_split`）。21/24 登记为研究判断并逐项注明依据。PH-27 登记为接口需求 IV-PH27。见 [`sd-ii-u2.md`](sd-ii-u2.md) 第〇节。
- **SD-II-U 第三轮：Kettle 24 项的历史机制补全与统一解释（L1/L2/L3，待用户验收）。** 原始历史事实推出违反 13 项（L1），独立补充证据 1 项（L2，PH-03），完整抽象机制模型 7 项（L3：PH-02、21、25、26、28、29、30，`theories/UMech.v`，用 HF 的降级与读取语义，补充条件都是组件行为，每项有机制事实与只改一个前提的对照），合计 21/24（分层机制解释覆盖率；L3 是具体抽象实例证明，不是机制的全称定理）；PH-11、12、27：已登记的机制事实本身不足以确立通信失步；评审整改 F250–F255 已完成，登记后续版本候选 O-RT-1、O-RT-2；24 项中没有发现机制完整、确实失步而 HCC-X 判 Safe 的情况。冻结的 HCC-X v0.1 未改。见 [`sd-ii-u3.md`](sd-ii-u3.md)。
- **SD-II-V（第一至四轮）：HCC-X 冲突的独立安全意义（待用户验收）。** 在只用执行事实陈述的真实情况与忠实观察条件下，单方向的五种冲突（错误归属、内容被改、重复交付、无写出来源、无匹配写出）、孤立响应的两个方向、ExtraFinal 与 EndConflict 都推出独立定义的通信错误（`UErr.dirconflict_err`、`UErr.orphan_err`、`UErr.extrafinal_err`、`UErr.endconflict_err`）；两跳的 ConvQ、DupRelay、Orphan 同样推出代理的独立错误（`UErr2.convq_err` 等），Dangling、Unrelayed 在物理代理的忠实观察上不成立，只是记录检查（`UErr2.dangling_unfaithful`、`UErr2.unrelayed_unfaithful`）；H1 的 Boundary、CompConflict 推出分界错误（`UErr3.boundary_err`、`UErr3.compconflict_err`），Overlap 是读方自身的事实。v0.1 的冲突条款至此都已归类，并给出非空实例与忠实性不能省的反例（`UErr.unfaithful_unwritten`）；ConvR 登记为过强候选（O-RT-1）。完成性限制 V-C1 至 V-C5 列出候选修正方向；V-C1（合法关闭后无法判 Safe）写成下一版候选 `UClose.HSafeA`，只登记不应用：v0.1 的 Safe 都保留、Viol 都不变（`UClose.viol_not_safeA`），v0.1 的提前响应对照由 Gap 变为 Safe（`UClose.early_safeA`）；RT 正式提交的 O-RT-5（完整发出而未消费）写成候选 `UClose.HSafeU`，没有读方声明时与 v0.1 完全相同（`UClose.safeU_nil`），有读方完整证据时判 Safe（`UClose.sent_unread_safeU`）。另有候选 V-C2（`UCand.samestart_ext`：新增的 Viol 都是被迫的）、V-C6（O-RT-4，`UCand.TSafeR`）与 V-C8（用户裁决为 v0.1 的过强约束：终止性连接级 408 只比较实际字节区间，不比较定界方法；`UViewC.head_viol_safe`、`UViewC.res_only_bd`，抽象见证，HS 执行待补）；V-C3 至 V-C5 依赖 RT、HS 的模块，尚未写成候选。评审整改：ConvQ 的错误定义把读取与转发绑在同一组见证（F261）；V-C8 见证的请求方法改为一致（F262），并登记方法一致性缺口 `UViewC.MethCons`（F263）；PH-29、PH-30 原证明依赖不忠实的空写方记录与 Dangling，已在忠实观察上重建为 Changed 与 EAlter（`UFaith.f30`、`UFaith.f29`，F264）；读取区间由首次解析剩余为空直接证明，不由 SWait 推出（`UFaith.x30_exact`、`UFaith.x29_exact`，F269）。L3 其余五项也已在忠实观察上重建（`UFaith2.f02_viol`、`UFaith2.f21_viol`、`UFaith2.f25`、`UFaith2.f26`、`UFaith2.f28`），PH-02、PH-21 的旧证明所用坐标是重新序列化的长度而不是实际字节；另登记 V-11 至 V-14 与 O-RT-2 至 O-RT-5。F265 把 Changed 分为通信语义差异与定界差异（关闭连接归入通信语义，`UCand2.changed_split`；L3 见证都是语义差异，`UCand2.frame_witness` 是只差定界证据的一个抽象见证）；F266 的 V-C9 把 Dangling、Unrelayed 改为记录检查，Safe、Gap 不变，忠实观察上 Viol 不变（`UCand2.faithful_same`），用户已批准为 v0.2 候选；记录无效不等于没有通信错误（`UCand2.mixed_kept`）。L1、L2 十四项复核（`UFaith3`）：都是区间关系谓词，不受规范化坐标问题（V-15）影响，不依赖 Dangling、Unrelayed，在写方记录恰为实际生成划分的前提下推出独立错误（如 `UFaith3.ph01_err`、`UFaith3.field_err`）；按用户裁决 PH-40 改为 L2（限 CRLF2026 跨响应记录变体），冻结的分层为 L1 12、L2 2、L3 7、非失步 3，21 项都有独立错误证明，未发现忠实观察下判 Safe 的真实失步。安全性与完整性分别维护，除 V-C8 外冲突判定不动。冻结的 HCC-X v0.1 未改。见 [`sd-ii-v1.md`](sd-ii-v1.md)。
- **SD-II-VI：HCC-X v0.2 整合（第一步，待用户验收）。** 按观察有效性、通信一致性、证据完整性三层整合已登记的候选（`UV02.QSafe`、`UV02.QTSafe`）：写方记录完整时 V-C2 不增加冲突（`UV02.q_conflict_C`）；v0.1 与各候选的 Safe 都保持（`UV02.safe_Q`、`UV02.tsafe_Q`）；v0.1 的 Viol 只经 V-C8 的 408 离开（`UV02.viol_out`）；六个代表见证的判定变化在整合后保持。第二步把 HF-X 的运行投影为一跳观察（`UHfx.hx`）：HF-X 的未消费事实推出 V-C7 的条件（`UHfx.unconsumed_proj`），HF-X 自己的运行上 v0.1 判 Gap、整合候选判 Safe（`UHfx.never_consumed_verdict`）；两跳上 HF-X 的 `Forsaken` 推出 V-C6 的放弃请求（`UHfx2.forsaken_abandoned`）；V-C1 的部分读取与合法放弃已从 HF-X 的执行事实推出（`UHfx.given_up_parts`、`UHfxHead.given_up_abandoned`）。冻结的 21 项违反证明在 v0.2 下全部保持违反，前提不变（`UV02R.boundary_Q` 等；PH-29、PH-30 的机制观察被 V-C9 判为记录无效，违反由忠实重建 `UV02R.f29_Q`、`UV02R.f30_Q` 承担）。目标身份与响应转换两个缺陷有了候选：`UTarget.tclass2`（V-C10）、`UConvR.fwd1r`（V-C4）。两跳判定器换上 v0.2 的单跳语义与 V-C4（`UV02T.J21q`）后，两跳历史回归仍判违反（`UV02T.f30_T`、`UV02T.f28_T` 等），PH-29、PH-30 的冲突诊断保持（`UV02T.m29_conf_T`、`UV02T.m30_conf_T`）。21 项登记为持续检查（`evidence/sd-ii-vi/baseline21.json`，`scripts/check-baseline21.py`），逐项的定理类型固定在冻结模块 `theories/UBaseline21.v` 中。HS 的 HEAD 真实执行上，v0.1 判 Viol，V-C8 与整合候选判 Safe（`UHead.head_f260`）。V-16 的第一步：RT-III 执行上已开始交付的响应及其来源表（`UBegun.begun_table`、`UBegun.begun_answered`）。V-C10 接受的身份由 Host 与目标自身路径给出，不与其他资源合并（`UTargetId.origin_ident`、`UTargetId.slashes_apart`）。V-C4 的响应重建字段分了类，Date、Content-Length 与代理认证字段加上重建约束（`UConvR2.fwd1rc`），有效 Date 被改写不再被接受（`UConvR2.date_changed`）。下一轮观察以 desk 为参数，加上客户端开始的流的到达与结束和放弃列表（`UObsD.obsD_of`、`UObsD.startedD_settled`）。desk 上的判定加入 V-16 的归属冲突与了结（`UObsD.DMis`、`UObsD.DDone`、`UObsD.DSafe`）；SD-TR 证明首轮域内 ¬ok 当且仅当 `DMis`，`DDone` 推出 `Settled`（`TRBegun.mis_exactly`、`TRBegun.done_settled`）。报告 [`sd-ii-vi.md`](sd-ii-vi.md)。
- 安全裁决显式包含相容执行域（`UDomain.SafeIn`、`UDomain.gap_undecidable`）；Content-Length 按方法、状态与证据三值判定并接入两跳判定（`UConvR3.cl_judge`、`UObsC.unknown_gap`）。
- v0.2 冻结前的整合（F302、F304–F311）：V-C10 接入 RT，`two_slashes` 在候选第一跳协议下判 Safe（`UTargetRT2.two_slashes_safe`）；长度判定的未知输入判 Unknown、每个转发响应都须在上下文中检查（`UObsC.unknown_in`、`UObsC.safe_covered`），证据取自代理自己生成的表示（`UObsCE.ok_rep`）；请求消费采用 SD-TR-III 的候选 `Intact`，在 HCC-X 观察上的对应条件与之一致（`UConsume.hintactb_ok`、`TRConsumeHcc.intact_seen`），终止依据是独立字段而不是 `brc`（`TRConsumeHcc.brc_no_seal`）；统一最终判定接口把响应归属与请求边界分开（`UFinalI.fviol_kind`、`UFinalI.rest_gap`）。候选 V-C13（响应中的请求专用字段允许去掉，`UConvR4.r_host_dropped`）待裁决；请求边界的接入依赖 SD-TR-IV。
- 冻结前最后一轮（F312–F317，已完成）：最终判定的边界冲突覆盖完整的 `BoundaryOK`（起点、范围、结尾），与 SD-TR 的正式边界规约对应（`TRBoundHcc.ends_seen`、`TRBoundHcc.bound_seen`）；错误宣告结束直接判违反，不因完整性不足落入 Gap（`UFinalB.wrong_end_viol`）。SD-TR 的 13 个 Safe 执行在最终接口上为 Safe（`UFinalS.safe_runs`）；为此修正了 hop A 完成性条件过强的问题（`UFinalS.abandoned_incomplete`）。读方的一位多读标志接入边界冲突，去掉 `Tidy` 前提（`UFinalB.bound_final`、`TRLateHcc.same_seen`）。V-C13 进入两跳判定器，三字段的回归齐全（`UConvR5.host_cases`）。最终冲突分为归属、转换、单跳、边界四类（`UFinalI.fconf_old`、`UFinalK.attr_mis`）。21 项历史违反在最终判定器上保持（`UFinalR.solo_viol`、`UFinalR.r_f28`），SD-TR 的 21 个执行全部保持判定（`UFinalS.viol_runs`、`UFinalS.gap_runs`）。冻结清单、可靠性定理、未覆盖范围和剩余前提见报告第四十六节，是否冻结由用户决定。
- **HCC-X v0.2 限定域冻结（用户 13:28 裁决）。** 冻结的是定义、判定接口（`UFinalI.FSafe`、`UFinalI.FViol`）、回归基线（历史违反 21/21、SD-TR 执行 21/21、HS 单跳部分、REF 边界部分）和已证明的限定域可靠性结论，不是完整的跨版本语义充分性。Safe 推出 SD-TR 的 Safe 仍需没有 V-C4 转发响应变化（`UFinalI.fsafe_dsafe`）且观察在 SD-TR 首轮域内有相容执行（`UFinal.dsafe_in`）。依赖 `Assoc` 或 V-C13 下 `ConvR` 的 Viol 没有独立通信错误解释，不在 Viol 可靠性声明内。未覆盖项（字段比较差异、`Assoc` 与 `ConvR` 的独立解释、REF 两跳投影、响应结束、事务联合充分性）及归属见 [`sd-ii-vi.md`](sd-ii-vi.md) 第四十八节。SD-II 主线进入维护。
- F316 的 REF 部分：REF 的每个可达执行在最终判定器上没有边界冲突，读方标志为假（`UFinalRS.ref_all`）；其余三类冲突需要 REF 到 HCC-X 两跳观察的投影，尚未建立。
- 想知道「哪些执行类别还没被覆盖、附加条件各属哪一类」：读 [`hs-v-c-converge-v1.md`](hs-v-c-converge-v1.md) 第二、四、五节——第二节按协议规范义务／执行范围限制／附加安全策略／当前证明方法依赖四类划分，第四节是六个执行类别，形状条件来自协议与 101 条件的关闭见 `theories/HSConverge.v`。
- 想从一条执行得到请求、响应与归属的事实：读 [`hf-x-i-v1.md`](hf-x-i-v1.md)（HF-X-I）。先读第五节看应用于 HS610 时各项前提的去向；定义从 `theories/HFXRun.v` 的 `xev`、`Occurs` 与 `XRun` 读起，再读 `theories/HFXInst.v` 的四张记录表，最后读 `theories/HXTail.v` 的 `TailRun` 与 `tail_facts`。
- 想知道「HF 的一条执行怎么变成 HCC-X 的一份观察、哪些信息 HF 给不出」：读 `theories/HSXObs.v` 的 `hobs_of` 与 [`hs-vi-a-obs-v1.md`](hs-vi-a-obs-v1.md) 第五节的来源登记表；服务器读取记录为什么是关系而不是函数，看同一节的 `qrd` 一行。
- 想分清代理中「为谁生成、代理选了哪条、交给了谁」：读 [`hf-x-ii-v1.md`](hf-x-ii-v1.md)（HF-X-II）。先读第三节的三个关系与 `theories/HFXPairEx.v` 的 `paired`、`crossed`、`wire_blind`，再读 `theories/HFXProxy.v` 的 `pev` 与 `PStep`；字节来源从 `theories/HFXOctets.v` 读起。
- 想知道「HCC v1 与 HCC-X 到底差在哪」：读 [`hs-vi-a-views-v1.md`](hs-vi-a-views-v1.md) 第六节的差异表，每一行后面都给了对应的定理；最该先看的是第一节——HCC v1 的响应视图在 HCC-X 下永远判不出 Safe。
- 想知道连接关闭或流重置之后还可能发生什么：读 [`hf-x-iii-v1.md`](hf-x-iii-v1.md)（HF-X-III）。先读第二节与第七节的两张表，再读 `theories/HFXEnds.v` 的 `Over`、`Never`、`Unread` 与 `theories/HFXEndsEx.v` 的具体执行；RT 的对应从 `theories/HXRtAbort.v` 的 `cut_history` 读起。
- 想知道「HCC-X 现在能不能判一条真实执行为 Safe、又会在哪里误判」：读 [`hs-vi-a-close-v1.md`](hs-vi-a-close-v1.md) 的第三节与第四节；两条执行只差一个请求方法，裁决从 Safe 变成 Viol，`theories/HSXHead.v` 的 `head_run` 是那条执行本身。
- 想知道 HTTP/2 上一条消息由哪些帧、哪些字节组成，流怎样结束：读 [`hf-x-iv-v1.md`](hf-x-iv-v1.md)（HF-X-IV）。先读第二节与第五节的表，再读 `theories/HFXH2Ex.v` 的具体执行；定义从 `theories/HFXH2Unit.v` 的 `UStep`、`theories/HFXH2Wire.v` 的 `WStep` 读起，H2→H1 从 `theories/HFXH2Front.v` 的 `HStep` 读起。
- 想知道「合法关闭为什么会判成 Gap、协议切换为什么判不出 Safe」：读 [`hs-vi-a-life-v1.md`](hs-vi-a-life-v1.md) 第一节的六行表，每一行给了协议允许什么、观察里的形状、卡住的子句与裁决；为什么「提前响应」不在表里，看第二节。
- 想知道 HTTP/2 两端对同一条连接的理解何时一定相同、何时会静默读错：读 [`hf-x-v-v1.md`](hf-x-v-v1.md)（HF-X-V）。先读第四节与第六节的表，再读 `theories/HFXH2Free.v` 的 `IStep`、`SenderConforms` 与 `consistent`；反例从 `theories/HFXH2FreeEx.v` 的 `skipped` 读起，与 HF-X-IV 的关系从 `theories/HFXH2Into.v` 的 `Behaves` 读起。
- 想知道「候选到底要一条连接长成什么样才判安全」：读 `theories/HSXNormal.v` 的 `NormalDir` 与 `NormalObs` 两个定义，再看 [`hs-vi-a-normal-v1.md`](hs-vi-a-normal-v1.md) 第一节；第二节是 HCC v1 与 HCC-X 已证差异的完整对照表，第三节是交给 SD-II 的问题清单。

- 想知道 HTTP/3 两端对同一条连接的理解何时一定相同、QPACK 在什么条件下会静默读错：读 [`hf-x-vi-v1.md`](hf-x-vi-v1.md)（HF-X-VI）。先读第四节与第八节的表，再读 `theories/HFXH3Plays.v` 的 `Out`、`In_` 与 `fields_agree`；表级见证从 `theories/HFXH3Need.v` 读起，REF 的情形从 `theories/HXH3Ref.v` 读起。
- 想知道「HF-X 的 `HXRead.GenAfterBegun` 是不是可以从域证出来」：读 `theories/HSXBegun.v`——`dom_run_not_genafter` 是域内反例，报告 [`hs-vi-b-begun-v1.md`](hs-vi-b-begun-v1.md) 第二节逐条列出域里为什么没有能排除它的条件。
- 想知道 HTTP/3 两端只靠各自遵守 RFC 9204 能否保证理解一致，缺了哪条义务会读错：读 [`hf-x-vii-v1.md`](hf-x-vii-v1.md)（HF-X-VII）。先读第一节的审计表与第八节的裁决，再读 `theories/HFXH3Joint.v` 的 `JInv`、`Final` 与 `count_window`；反例从 `theories/HFXH3JointEx.v` 的 `final_needed` 读起，容量从 `theories/HFXH3Cap.v` 的 `capacity_agrees` 读起。
- 想在下游证明中引用 HF-X：读 [`hf-x-viii-v1.md`](hf-x-viii-v1.md)（HF-X-VIII）。先读第六节的稳定接口表与第五节三种性质的关系，再读 `theories/HFXConform.v` 的 `H2Conforms`、`H3Conforms`、`h2_both` 与 `h3_both`；静态表阶段从 `theories/HFXH3Static.v` 的 `static_phase` 读起。
- 想描述上游是 HTTP/2 或 HTTP/3 的代理：读 [`hf-x-ix-v1.md`](hf-x-ix-v1.md)（HF-X-IX）。先读第一节的接口表与第八节的边界，再读 `theories/HFXBack.v` 的 `back`、`BStep` 与 `one_source`；具体执行从 `theories/HFXBackEx.v` 的 `story2` 与 `h2_whole` 读起。

### 可执行参考实现

1. [`ref/README.md`](../ref/README.md)：怎样构建、运行和复验。
2. [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)：总定理的前提和结论，HF 入口的逐条判定，适用而未证的义务。定理从 `theories/RefHFConforms.v` 的 `execution`、`SupportedInput`、`Aborted`、`EnvOK`、`ProvedConformance` 读起。
3. HTTP/1.1 的同一次执行：先读 `theories/RefWalk.v` 的 `Walk` 和 `duties`，再读 `RefOriginConform.origin_run`、`RefRelayConform.relay_run`，联合执行读 `RefRelayJoint.Joint` 和例子 `RefH1Ex.one_get`，三个程序的封闭系统读 `RefClosed.moves`、`closed_joint` 和例子 `RefClosedEx.two_gets_served`。
4. HTTP/2：先读 `theories/RefH2Run.v` 的 `next_out`、`hear` 和 `pump`，再读 `RefH2Conform.Http2` 的各字段和例子 `RefH2Ex.two_streams_served`，内部失败的排除读 `RefH2Safe.well`，放弃连接的分类读 `theories/RefH2Fault.v` 的 `breach`。封闭系统读 `RefH2Pair.closed`、`RefH2Origin` 的 `traced` 和 `RefH2Closed` 的 `Closed2`，例子在 `theories/RefH2Flows.v`。
5. HTTP/3：先读 `theories/RefH3Run.v` 的 `running_step` 和 `RefH3Mind` 的 `lane`，再读 `RefH3Safe.sound`、`RefH3Conform.Facts3` 的各字段和 `RefH3Acts.Http3`。放弃连接读 `RefH3Fault.ground`，输入族读 `RefH3Support` 的 `script_ok` 和 `supplied`，来源读 `RefH3Origin`，封闭系统读 `RefH3Pair` 的 `brings`、`closed3` 和 `RefH3Closed` 的 `Closed3`，例子在 `theories/RefH3Ex.v`。取消、复位与 GOAWAY 读 `RefH3Wide` 的 `wide3`、`RefH3Life` 的 `Wide3` 和 `RefH3Through`。动态表读 `RefH3Dynamic` 的 `dyn3_did`、`RefH3Press.press`、`RefH3Joint.joined`，双端模拟读 `RefH3Twin.deep3`、`RefH3Deep.mirrored`，结论读 `RefH3Finish` 的 `Deep3`，任意对端读 `RefH3Any` 的 `Input3`、`Dynamic3` 和 `RefH3Blame.told_off`，公平调度读 `RefH3Fair`，例子在 `theories/RefH3DeepEx.v`。
6. [`ref/TRUST.md`](../ref/TRUST.md)：从定理到进程需要相信的内容，适配层的五条约定，QUIC 与 HTTP/3 的分工。
- 想描述写出不合规请求的客户端或代理：读 [`hf-x-g1.md`](hf-x-g1.md)。先读第一节的参数与第三节的对应，再读 `theories/HXWrite.v` 的 `WStep`、`write_back` 与 `writes`；最小见证从 `theories/HXWriteEx.v` 的 `one_for_two` 读起。
- 想知道已证符合规约的实现在统一安全定义下怎样裁决：读 [`rs-v1.md`](rs-v1.md)。先读 `theories/RSLedger.v` 的 `book`、`observed` 与 `Linked`，再读 `theories/RSH1.v` 或 `theories/RSH3.v` 中两本账的定义，最后读 `theories/RSEx.v` 的 `cut_head_apart`。状态码与裁决的关系读 [`rs-ii-v1.md`](rs-ii-v1.md) 与 `theories/RSStatusEx.v`。历史怎样才算忠实、裁决为何唯一，读 [`rs-iii-v1.md`](rs-iii-v1.md) 与 `theories/RSFaithful.v`。同一批执行在 HCC-X 与 SD-TR 下的裁决有何不同，读 [`rs-iv-v1.md`](rs-iv-v1.md) 与 `theories/RSApart.v`。只有用户与代理的记录时能判定什么，读 [`rs-v.md`](rs-v.md) 与 `theories/RSBlind.v`。要用 REF 检验新的候选，读 [`rs-vi.md`](rs-vi.md) 与 `theories/RSRegress.v`。登记怎样由执行证明属实，读 [`rs-judge.md`](rs-judge.md) 与 `theories/RSGround.v` 的 `Mirror`。

### 往返执行

1. [`rt-i.md`](rt-i.md)：RT-I 报告。第三节列出每个证据字段的来源，第六节是限制。
2. 源码从 `theories/RTSys.v` 的 `move`、`event`、`step` 读起，再读 `theories/RTObs.v` 的 `observed_as`，然后是 `theories/RTEx.v` 的 `same_octets` 与 `theories/RTGen.v` 的 `paired_no_assoc`。
3. [`rt-ii.md`](rt-ii.md)：RT-II 报告。源码先读 `theories/RTProxy.v` 的 `CorrectProxy` 与 `CompleteExec`，再读 `theories/RTRight.v` 末尾的 `right_consistent`、`right_safe`，最后是 `theories/RTRightEx.v` 的实例与反例。
4. [`rt-iii-a.md`](rt-iii-a.md)：RT-III-A 报告。源码先读 `theories/RTAbort.v` 的 `acts`，再读 `theories/RTAbortObs.v` 的 `observed_cut`、`CorrectAbort` 与 `abort_consistent`，最后是 `theories/RTAbortEx.v` 开头的表。
5. [`rt-iii-b.md`](rt-iii-b.md)：RT-III-B 报告，先读第四节与第五节。源码先读 `theories/RTStages.v` 的 `cut_exactly`，再读 `theories/RTSettled.v` 的 `minds` 与 `drop_in_time`，最后是 `theories/RTCutEx.v` 的四条归因。
6. [`rt-iii-c.md`](rt-iii-c.md)：RT-III-C 报告，第七节列出每条主定理适用的执行域。源码先读 `theories/RTOver.v` 开头的 `Over` 与四类原因，再读 `safe_exactly`，最后是 `theories/RTOverEx.v` 开头的表与 `Keeps`。
- 想说明一方已确定消息在哪里结束，或描述写出不合规响应的服务器：读 [`hf-x-g356.md`](hf-x-g356.md)。先读第一节的规则表与第四节的两种承诺，再读 `theories/HXPledge.v` 的 `Reader_pledge` 与 `server_settled`；最小见证从 `theories/HXPledgeEx.v` 的 `two_pledges` 读起。想比较双方对最终响应的认定：读 `theories/HXFinal.v` 的 `Server_final` 与 `theories/HXFinalEx.v`，不要用表示结算的 `Server_done`。

### 事务精化候选

**Desync 的定义见 [`sd-tr-v-d.md`](sd-tr-v-d.md)，建议先读它的前两节**；源码读 `theories/TRSync.v` 的 `Sync`、`Integrity`、`Desync`，再读 `theories/TRSyncEx.v` 的 `same_octets_apart`。各项义务从何时起生效、核心是否充分，见 [`sd-tr-v-e.md`](sd-tr-v-e.md)；源码读 `theories/TRWhen.v` 的 `Sync2` 与 `theories/TRFacts.v`。对这个核心的检验见 [`sd2-i.md`](sd2-i.md)；源码先读 `theories/TRSeven.v`，再读 `theories/TRCut.v` 的 `core_cut`。响应实例与事务生命周期见 [`sd2-ii.md`](sd2-ii.md)；源码先读 `theories/TRDown.v` 的 `next` 与 `Core2`，再读 `theories/TRDownEx.v` 的 `same_octets_two_ways`。核心与实际执行的对应见 [`sd2-iii.md`](sd2-iii.md)；源码先读 `theories/TRServe.v` 的 `Exec`，再读 `theories/TRReader.v` 的 `Agree` 与 `theories/TRServeEx.v` 的 `surplus_unseen`。补上客户端归档的主候选见 [`sd2-iv.md`](sd2-iv.md)；源码先读 `theories/TRStory.v` 的 `Owned` 与 `Down`，再读 `theories/TRLine.v` 的 `acts_of`。事件形式与完整代理执行见 [`sd2-v.md`](sd2-v.md)；源码先读 `theories/TRSafe.v` 的 `SafeE`，再读 `theories/TRPairs.v` 的 `tell` 与 `whole_safe`。需要引用 HTTP/1.1 的结论时见 [`sd2-vi-2.md`](sd2-vi-2.md) 与 `theories/TRPublic.v`；旧接口见 [`sd2-h1.md`](sd2-h1.md) 与 `theories/TRFace.v`。不依赖 HTTP 版本的核心见 [`sd2-vi.md`](sd2-vi.md)；源码先读 `theories/TRCommon.v`，再读 `theories/TRNumber.v`。响应归属与请求边界的参考规约见 [`sd-tr-iv.md`](sd-tr-iv.md)。[`sd-tr-i.md`](sd-tr-i.md)：先读第一节与第八节。源码先读 `theories/TRMach.v` 的 `does`，再读 `theories/TRRun.v` 的 `Misdelivered` 与 `walk_exactly`，然后是 `theories/TREx.v` 开头的表和 `theories/TRHcc.v` 的 `no_reading`。局部检查怎样组合、响应何时算结束，见 [`sd-tr-v.md`](sd-tr-v.md)；源码读 `theories/TRJoin.v` 与 `theories/TREnd.v` 的 `EndAt`、`BadEnd`。四个条件怎样由同一条历史满足，见 [`sd-tr-v-b.md`](sd-tr-v-b.md)；源码读 `theories/TRJoint.v` 的 `Actual`、`Good`，再读 `theories/TRJointEx.v` 的 `apart_not_joint`。代理自产表示时局部规则在哪里出错，见 [`sd-tr-v-c.md`](sd-tr-v-c.md)；源码读 `theories/TRMake.v` 的 `Step`、`good_is`，再读 `theories/TRMakeEx.v`。HTTP/2 实例见 [`sd2-vii.md`](sd2-vii.md)；源码先读 `theories/TRVia2Ex.v` 的 `turned_right` 与 `turned_wrong`，再读 `theories/TRVia2.v` 的 `via_right`。HTTP/3 实例见 [`sd2-viii.md`](sd2-viii.md)；源码先读 `theories/TRConn3.v` 的 `Conn3`，再读 `theories/TRVia3.v` 的 `front3_ok` 与 `theories/TRVia3Ex.v`。
- 想表达 HTTP/3 的一端遵守 RFC 对 QPACK 的要求：用 `HFXBudget.H3Budgeted`，不要只用 `HFXConform.H3Conforms`。读 [`hf-x-f333.md`](hf-x-f333.md)，见证从 `theories/HFXBudgetEx.v` 的 `good_t` 读起。
- 想知道 SD 2.0 的事实提取是否忠实：读 [`sd2-1-a.md`](sd2-1-a.md)。先读第二节的依赖表与第五节的裁决表，再读 `theories/TRMade3.v` 的 `WRun`、`Astray` 与 `plus_exact`。 HTTP/2 的对应与流身份问题见 [`sd2-1-b1.md`](sd2-1-b1.md)。HTTP/1.1 与代理的来源链见 [`sd2-1-b2.md`](sd2-1-b2.md)。三种版本的统一接口、九种组合、最终评价与实现方的义务见 [`sd2-1-c.md`](sd2-1-c.md)，版本管理见 [`sd2-1-release.md`](sd2-1-release.md)，先读前者第三节对“未知”与“确定没有来源”的区分。
- 想描述响应错序或归属错误：读 [`hf-x-g4.md`](hf-x-g4.md)。先读第二节的三个事实，再读 `theories/HXOrder.v` 的 `OStep` 与 `Made`；对照执行从 `theories/HXOrderEx.v` 的 `crossed_half` 读起。
- 想描述头部已写出、正文还在到达的响应：读 [`hf-x-g9.md`](hf-x-g9.md)。先读第二节的四个事件，再读 `theories/HXGrow.v` 的 `IStep`、`grow_back` 与 `grow_on`；实例从 `theories/HXGrowEx.v` 的 `open_to_all` 读起。
- 想知道「有没有一条真实执行的记录是候选判 Safe 的，而且记录不是手工装配的」：读 `theories/HSXFirst.v`——`first_run` 是运行，`first_dirq_same` 与 `first_dirr_same` 是两端记录相同的证明，`first_xf_safe` 是裁决。
- 想说明 HTTP/3 响应是为哪个请求生成的：读 [`hf-x-g10.md`](hf-x-g10.md)。先读第三节的三个事实，再读 `theories/HXMade3.v` 的 `MRun` 与 `Source_of`；实例从 `theories/HXMade3Ex.v` 的 `ahead_all` 读起。
- 要从 HTTP/3 输出帧追到服务器当时所知，先读[直连报告](hf-y-i.md)，再看 `HYDirect3.from_frame` 和 `HYDirect3.positions`。
- 要区分 H1 发送中已经生成的部分与将来正文，读[增量发送报告](hf-y-h12.md)和 `HFYUpload.live_sent`。
- 要核对 408 记录和响应生成之间的新到达，从[空闲报告](hf-y-408.md)和 `HYIdle.before_answer` 开始。
- 想知道「流水线上第二条响应会不会被归档到第一条请求」：读 `theories/HSXPipe.v`——`two_run` 是运行，`two_dirr_same` 是两端响应记录逐行相等（区间、归属键、视图三项），报告 [`hs-vi-b-two-v1.md`](hs-vi-b-two-v1.md) 第二节解释为什么这正是走私见证必须破坏的东西。

### 语义差分架构

1. [`semantic-delta.md`](semantic-delta.md)：为什么不再以公共 Profile 为前提，现有定理对 Profile 的依赖，HAProxy 与 nginx 的实例，三个命题的现状。
2. [`iv-xi.md`](iv-xi.md)：检验这一架构的差分试点，任务、目标定理与裁决标准；当前暂停。
3. [`research-goals.md`](research-goals.md)：三个命题的陈述与优先级；后半部分是候选抽象理论的四项目标。
- 想知道「内容不同的两条响应会不会被弄混归属」：读 `theories/HSXMixed.v`——`mix_run` 是 200 与 404 混排的真实运行，`mix_rows` 逐行列出两端的记录并说明两条响应的状态码与正文确实不同。想知道「客户端自己有没有漏读或跳读」：读 `theories/HSXTile.v` 的 `recs_tiles`。
- 想知道「服务器写出的那些响应有没有缝隙或重叠」：读 `theories/HSXJoin.v` 的 `HSXJoin.srv_texts_tile`；想知道「两个铺砌要满足什么才能逐段相等」：读同一个文件的 `HSXJoin.tilings_agree`，它的四项前提（同起点、同终点、同段数、逐段包含）里没有一项是「两端记录相等」。想知道 `SORead.inst_attrib` 的那两项索引前提从哪里来、什么时候不成立：读同一个文件的 `HSXJoin.Settled` 与 `HSXJoin.settled_of_done`。
- 想知道「客户端读到的那一段是不是正好是服务器为这条请求写出的那一段」：读 `theories/HSXPin.v` 的 `recs_match`，它的前提表逐项标了说的是哪一端；想知道「为什么两套区间的起点能对上」：读同一个文件的 `gtexts_pin`。想知道「两端的响应取值到底一致到什么程度」：读同一个文件的 `exchange_fields`——版本、状态码、原因与字段相似是有的，正文只到前缀，正文相等还差一个长度事实。
- 想知道「客户端归档的响应和服务器写出的那条到底是不是同一条」：读 `theories/HSXSem.v` 的 `delivered_step_pinned`——正文相等、尾部字段相似、状态码相同，条件是服务器写到了这一组且客户端收到了这么多字节；想知道为什么不用 `HFDuplex.SentAs`：读同一个文件的开头与 `HSFull.sentas_not_bodies`。
- 想知道「客户端按序归档是假设还是定理」：读 `theories/HSXIdx.v` 的 `recs_indexed` 与它的域 `FilesInOrder`；想知道「那些区间是不是服务器输出上的区间」：读同一个文件的 `match_bytes`；想看一般定理在三条已有运行上的回归：`HSXPin.two_match` 与 `HSXIdx.first_match`、`HSXIdx.mix_match`。想知道「客户端归档的整组响应和服务器写出的那一组是不是同一组」：读同一个文件的 `recs_full`；想知道离 HCC-X 的视图一致还差什么：读同一个文件的 `fs_sim_not_fsame`。
- 想看 HS-VI-B 第一组最后得到的是什么：读 `theories/HSXConv.v` 的 `normal_match`，以及它在 HS630 运行上的回归 `first_normal`；想知道「归档条件到底写在谁身上」：读同一个文件的 `FiledRun` 与 `first_filed`；想知道离 HCC-X 的字段视图还差什么：读同一个文件的 `fs_sim_not_fkeep_list` 与 `fs_sim_norm`。
- 想知道 HS 在纯 HTTP/2 上能从 HF-X 直接拿到什么、各要什么条件：读 [`hs-vi-b-h2-v1.md`](hs-vi-b-h2-v1.md) 第三节的清单；想看 HS 在 HTTP/2 上的第一条定理：读 `theories/HSH2Origin.v` 的 `h2_stream_origin` 与它的执行域 `H2Normal`。
- 想知道 HTTP/2 的流号替 HS 省下了哪一步：读 `theories/HSH2Pair.v` 的 `inst_unique` 与 `wire_exchange`，再对照 HTTP/1.1 一侧的 `HSXConv.normal_match`；想知道它没有说什么：读同一个文件开头关于 P₃ 与 P₄ 的说明。
- 想看纯 HTTP/2 上的一条具体执行：读 `theories/HSH2One.v` 的 `one` 与 `one_exchange`；想知道它为什么还没有接进安全观察：读 [`hs-vi-b-h2one-v1.md`](hs-vi-b-h2one-v1.md) 第三节，以及 `theories/XOneH2.v` 开头列出的 E1 到 E5。
- 想看 HTTP/2 的流号替代顺序的那一步在具体执行上是什么样：读 `theories/HSH2Two.v` 的 `two_exchange` 与 `two_asks`——答复顺序是反的，归属没有动。
- 想看一条 HTTP/2 执行怎样接进 HCC-X1 的安全判定，而且不走完成假设：读 `theories/HSH2Proj.v` 的 `obs_chrono`（保序观察）、`srv_of`、`two_safehf_chrono`，再读该文件开头列出的、仍未证的几项；`covers_not_circular` 说明为什么客户端的流要从执行本身枚举。
- 想知道帧交错会不会制造新的歧义：读 `theories/HSH2Weave.v` 的 `weave_stream`（已解释单元这一层的一般结论）、`woven_alone`（两条具体执行上读到同一条请求），再读 `shared_state_matters`（原始帧这一层为什么不能推广）。
- 想知道「这条响应是不是对那条请求的答复」在形式化里到哪一步为止：读 `theories/HSH2Src.v` 的 `resp_origin`（协议层面给出的）与 `early_not_after`（协议层面给不出的）；想知道中间响应为什么不能和请求共用一个序号，读同一文件的 `again_no_exchange` 与 `Answers`。
- 想知道 HTTP/2 的双端解释一致到底证到了哪一步：读 `theories/HSH2Both.v` 的 `both_front`（命题 B，一般结论）、`e1_general` 与 `e2_general`（安全观察的 E1、E2 一般化）、`normal_front`（两端各自选配置的域上的同一结论），再读同一文件末尾列出的四项未证，特别是尾巴的两种来源。
- 想知道合法中止与通信缺失怎么区分：读 `theories/HSH2Stop.v` 的 `residue_cases`（残留的两种来源）、`dropped_was_reset`（未保留的残留必定带着读方自己的重置）与 `abort_is_recorded`（判据把中止报成 `Aborted`）。
- 想知道「协议能独立保证到哪一层」：读 `theories/HSH2Cond.v` 的 `Faithful`（条件逐条命名）、`srv_is_ideal`（服务器记录就是理想记录）与 `attribution_forced`（P₃b 的一般形式），再读同一文件开头关于 P₃c 与无条件 `Safe` 的两段。
- 想一眼看到 HTTP/2 这一组的分界线：读 `theories/HSH2Line.v`（四条）与 [`hs-vi-b-h2done-v1.md`](hs-vi-b-h2done-v1.md) 的第一节表格——哪一层由连接事件决定、哪一层要忠实性条件、哪一层必须换到记录了来源的代理层。
- 想知道审计观察看不到什么：读 `theories/HSH2Bound.v` 的 `origin_not_from_conns`（代理来源不可由连接观察确定）、`no_reset_same_obs` 与 `gives_up_states`（两种投影何时等价、何时不等价），以及 `gives_up_open`（合法中止被记下来了，但判定并未因此完整）。
- 想知道 HTTP/2 的消息生命周期能给到哪一步：读 `theories/HSH2Core.v` 的 `said_living`（承诺序列是活的）、`phase_ends`（END_STREAM 即终局），再读 `subs_front`（提取保持执行前缀，终局性必须取自消息种类）与 `early_final_then_reset`、`nothing_after_final`（合法的「答完再重置」只给出条件结论，映射未定）。
- 想知道观察提取能不能信：读 `theories/HSH2Cut.v` 的 `cut_on_a_run`（切分与执行对应的四件事）与 `subs_front_run`（提取保持执行前缀，无旁条件），再读 `theories/HSH2Layer.v` 的 `no_silent_drop`（丢弃必有本端重置，所以信息在控制事件里）。
- 要把 HTTP/2 的事实接到别处（SD 的协议实例、QA、实现差分）：从 `theories/HSH2Face.v` 的 `h2_protocol_facts` 与 `h2_observation_facts` 读起，它们与核心候选无关；接口**不**提供的那几项列在 [`hs-vi-c-h2face-v1.md`](hs-vi-c-h2face-v1.md) 第二节。
- 想知道 HTTP/3 这一段在说哪些执行：先读 `theories/HSH3Dom.v` 的 `H3Dom`（域本身）与 `stream_kinds`（标识符的三组），再读 `read_is_prefix`（传输无条件承载流身份）、`units_carried`（单元切分要两端合规）与 `reading_not_carried`（读法不被承载），最后看 [`hs-vi-c-h3dom-v1.md`](hs-vi-c-h3dom-v1.md) 第二节的语义范围与第七节的局限。
- 想知道 HTTP/3 的请求与响应对到了哪一步：读 `theories/HSH3Inst.v` 的 `DirId`（只到方向级身份）与 `exchange_is_on_a_request_stream`（只是交换定义的结构性质，实际归属 OPEN），再看 [`hs-vi-c-h3inst-v1.md`](hs-vi-c-h3inst-v1.md) 第二、三节——归属的 OPEN 项与撤回的分水岭判断，以及帧与事件之间的 QPACK。
- 想看一条真正载有请求与响应的 HTTP/3 执行：读 `theories/HSH3One.v` 的 `one_request_carried_whole`（一条语句收齐），再按 [`hs-vi-c-h3one-v1.md`](hs-vi-c-h3one-v1.md) 第四节看它停在哪里——字段一致是构造如此，不是被执行强制。
- 想确认见证没有被内容相等或顺序巧合掩盖：读 `theories/HSH3Two.v` 的 `two_requests_reverse_order` 与 `answered_in_reverse`，字段块的可解析性读 `blocks_parse`，再看 [`hs-vi-c-h3two-v1.md`](hs-vi-c-h3two-v1.md) 第七节——归属为什么仍然没有建立。
- 想知道 HS 的分帧条件与 SD-2.0 统一核心是什么关系：读 `theories/HSBlind.v` 的 `head_known_ends`（HS 的条件足以给出 SD 的响应结束）、`head_known_core`（再加三项事实给出整个核心）与 `blind_without_head_known`（反过来由 SD 的见证读出 HS291 的三条否定），再看 [`hs-vi-c-blind-v1.md`](hs-vi-c-blind-v1.md) 第四节的合论与第七节的局限。
- 想知道 HTTP/3 两端对字段的解释在什么条件下一致：读 `theories/HSH3Same.v` 的 `H3Both`（加强后的域：两端按规则出入、同一最大容量、计数在窗口内）与 `fields_as_declared`（交付的字段就是写方声明的字段），再看 [`hs-vi-c-h3same-v1.md`](hs-vi-c-h3same-v1.md) 第一节的前提与第五节「本轮没有建立什么」。
- 想看一条**真的在编码和解码**的 HTTP/3 交换：读 `theories/HSH3Fit.v` 的 `fit_t`（50 个事件）与 `fit_compliant_exchange`（本轮验收合成的一条），阻塞看 `fit_blocks_then_delivers`，执行域为什么不再需要 `CountWindow` 看 `H3Fit` 与 `fit_window`，再看 [`hs-vi-c-h3fit-v1.md`](hs-vi-c-h3fit-v1.md) 第三节与第八节。
- 想知道「同一个字段段会不会被交付两次」：读 `theories/HSH3Once.v` 的 `src_inv`（四项不变式）与 `delivered_once`，放弃流那一条看 `stays_gone` 与 `abandoned_not_delivered`，再看 [`hs-vi-c-h3once-v1.md`](hs-vi-c-h3once-v1.md) 第二节与第四节。
- 想知道「位置」在流上到底对应哪一段字节：读 `theories/HSH3Byte.v` 的 `span_start`、`span_stop` 与 `place_bytes`，不重叠看 `place_once`，具体数字看 `fit_client_spans`，再看 [`hs-vi-c-h3byte-v1.md`](hs-vi-c-h3byte-v1.md) 第二节到第四节。
- 想看「一条流被阻塞时另一条流照常走完」：读 `theories/HSH3Mix.v` 的 `mix_t` 与 `mix_answers_in_reverse`、`mix_blocked_does_not_block`，两条流为什么是异质的看 `mix_blocked_vs_static`，再看 [`hs-vi-c-h3mix-v1.md`](hs-vi-c-h3mix-v1.md) 第二节与第三节。
- 想一步拿到「这个字段段是从哪段字节来的、会不会被第二次交付」：读 `theories/HSH3Src.v` 的 `delivery_source`（六项结论写在一条里），具体数字看 `fit_request_source` 与 `mix_second_source`，再看 [`hs-vi-c-h3src-v1.md`](hs-vi-c-h3src-v1.md) 第一节与第二节。
- 想看「一条流被取消之后会怎样」：读 `theories/HSH3Cut.v` 的 `cut_events` 末尾四个事件与 `cut_after_abandon`、`cut_no_more_reads`，取消是否仍然合规看 `cut_is_a_pair`，另一条流看 `cut_stream4_whole`，再看 [`hs-vi-c-h3cut-v1.md`](hs-vi-c-h3cut-v1.md) 第一节到第四节。
- 想确认「反序完成」是不是消息层的结论：读 `theories/HSH3Fin.v` 的 `fin_upto4`、`fin_order` 与 `fin_four_complete_early`，两条完整交换看 `fin_exchange_zero`、`fin_exchange_four`，不带 content-length 的 200 为什么合法看 `a4_valid`，再看 [`hs-vi-c-h3fin-v1.md`](hs-vi-c-h3fin-v1.md) 第一节到第三节。
- 想知道「一个字段段什么时候算被阻塞、什么时候才能交付」：读 `theories/HSH3Blk.v` 的 `wait_iff`、`table_needs_instruction` 与 `delivery_needs_table`，预算看 `blocked_within_budget`，三条执行的实例看 `fit_blocked_state`、`mix_blocked_state`、`cut_blocked_state`，再看 [`hs-vi-c-h3blk-v1.md`](hs-vi-c-h3blk-v1.md) 第一节到第五节。
- 想知道「哪些读取构成同一条 HTTP 消息」：读 `theories/HSH3Msg.v` 的 `one_instance_per_direction` 与 `content_pieces`，读方那一侧看 `reader_instance` 与 `reader_instances`，写方装得出而读方没有实例的那种执行看 `cut_zero_no_instance`，再看 [`hs-vi-c-h3msg-v1.md`](hs-vi-c-h3msg-v1.md) 第一节到第五节。
- 想知道「读方手里到底有没有这条消息、它由哪些读取构成」：读 `theories/HSH3Read.v` 的 `reads_as` 与 `reads_as_sound`，三态看 `ReaderNone`／`ReaderPart`／`ReaderWhole`，交付时间与结构的分离看 `fit_delivery_after_data`，存在性谓词与取消那条执行看 `theories/HSH3Hold.v` 的 `ReaderMessageExists` 与 `cut_zero_writer_whole_reader_none`，再看 [`hs-vi-c-h3read-v1.md`](hs-vi-c-h3read-v1.md) 第二节到第七节。
- 想知道「写方结束了没有、读方读完了没有、消息成形了没有」这三件事怎么分开：读 `theories/HSH3Live.v` 的 `WriterEnded`／`ReadComplete`／`ReaderMessage` 与 `life_cases`，最小见证看 `fin_not_read`，单调性看 `later_pending_erases`（旧读法为假）与 `instance_never_erased`（新读法成立），三个阶段的执行看 `theories/HSH3Part.v` 的 `par_stage_a`／`par_stage_b`／`par_stage_c` 与 `par_old_whole_at_b`，再看 [`hs-vi-c-h3live-v1.md`](hs-vi-c-h3live-v1.md) 第一节到第五节。
- 想知道「HS 的执行怎么接到冻结的 SD 2.0 上、哪些事实是白拿的」：读 `theories/HSH3Core.v` 的 `lift_ends`（执行加声明即连接）、`one_way_in`／`one_way_pair`（`One_way` 来自读方义务）、`full_frames_of`、`can_end_is_read_complete`（声明要的是读方读完），四条执行的等价式看 `fit_core_iff`／`part_core_iff`／`mix_core_iff`／`cut_core_iff`，逐项登记看 [`hs-vi-c-h3core-v1.md`](hs-vi-c-h3core-v1.md) 第五节。
- 想知道 HS 的某个结论覆盖了 HTTP 标准的哪一部分、离最终目标还差什么：读 [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)（HSD-I）。先读第一、二节的三种执行域与限制标准，再读第四节的总表，最后按版本读第五至七节。
- 想知道 HTTP/1.1 的 HS 判定现在是什么、靠什么解释：先读 [`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) 第二节（空闲 408 的 NO），再读 [`hs-domain-iii-a-v1.md`](hs-domain-iii-a-v1.md) 的两张准入表，最后读 [`hs-domain-iii-b-v1.md`](hs-domain-iii-b-v1.md) 开头的结论与第二节（III-A 执行域下方法未知时的拒绝使每一格都是 NO，以及 §9.3.2 的裁决怎样把形式化域与完整 RFC 合规域分开）。
- 想知道 S₂ 在完整 RFC 合规域上为什么是 YES、这个 YES 依赖哪些前提：读 [`hs-domain-iii-b2-v1.md`](hs-domain-iii-b2-v1.md)。先读开头的结论与第一节的前提表，再按第三至六节读四项核心事实。
- 想知道「已经形成的消息实例会不会消失、什么时候当前的事件表不再是消息」：读 `theories/HSH3Keep.v` 的 `old_reading_not_monotone`（旧读法会丢）、`pend_keeps`（新读法保住）、`formed_mono`（形成过就一直成立）与 `pend2_breaks`（消息结束后再读到帧则当前事件表失效），结构与语义合法的分界看 `upto_is_shape`、`accepted_is_more` 与 `pend3_malformed`，再看 [`hs-vi-c-h3keep-v1.md`](hs-vi-c-h3keep-v1.md) 第一节到第三节。
- 想知道「HTTP/3 的这几条执行到底安不安全」：读 `theories/HSH3Safe.v` 的 `fit_verdict`、`part_verdict`、`mix_verdict`、`cut_verdict`（四条都是 `Core` YES、`Desync3` NO），判定怎么拼出来的看 `verdict_from_domain`，一般结果看 `no_unsourced`（没有无来源消费）与 `sound3_from_fit`，提前声明为什么判不了看 `part_early_not_prompted` 与 `part_early_not_done_then`，再看 [`hs-vi-c-h3safe-v1.md`](hs-vi-c-h3safe-v1.md) 第一节到第四节——**尤其是它属于哪一层执行域**。
- 想知道「HTTP/3 的响应到底凭什么算作某个请求的响应」：读 `theories/HSH3Why.v` 的 `answers_same_stream`（同一流号）、`answers_request_first`（响应开始时请求已读到一个单元）与 `answers_from_any_request`（**这就是全部前提，所以它不是生成关系**），归属与「请求已读完」的界线看 `asked_by_needs_one_unit` 与 `asked_by_without_done`，四条执行的具体事实看 `fit_answers` 一组与 `cut_no_answer_zero`，再看 [`hs-vi-c-h3why-v1.md`](hs-vi-c-h3why-v1.md) 第三节与第五节（缺口的范围与规范审查）。
- 想知道「读方提前宣告消息完整算不算失步」：读 `theories/HSH3Early.v` 的 `part_early_desync3`（算，YES）与 `part_early_not_core`（核心不成立，NO），一般形式看 `declare_short_desync`，判定点看 `part_early_put` 与 `part_early_got`（12 个八位组对 9 个），为什么不需要等价式看 `part_early_full_frames` 一段，再看 [`hs-vi-c-h3early-v1.md`](hs-vi-c-h3early-v1.md) 第一节到第三节——**它是 SD 2.0 定义下的失步判定，不是规范违反判定**。
- 想知道「冻结的归属提取到底能不能看出响应是为谁生成的」：读 `theories/HSH3Made.v` 的 `read_then_answers` 与 `unread_then_stray`（三种来源、同一条投影、同一个事实），未读取那一侧的执行怎么造的看 `ahead_events` 与 `ahead_is_a_run`，写出时间与生成时间的区别看 `grounded_not_from_wire`，再看 [`hs-vi-c-h3made-v1.md`](hs-vi-c-h3made-v1.md) 第四节——**哪些已证、哪些未证、为什么不改冻结定义**。
<!-- END entry guide-paths -->


### 逐文件

[`structure.md`](structure.md) 逐文件说明 `theories/`、`implementations/` 与 `docs/` 中的每个文件。它是参考手册，不适合通读。

## 4. 文档的层次

| 层次 | 文档 | 用法 |
| --- | --- | --- |
| 入口 | `README.md`、`architecture.md`、`theory-guide.md`、`theorems.md`、`limitations.md`、`roadmap.md` | 当前有效的总览 |
| 研究线总结 | `smuggling-theory-summary.md`、`smuggling-core-v1.md`、`profile-research-summary.md`、`intent-preservation-summary.md`、`interoperability-language-summary.md`、DA、ES、PF、IL 与 IP 各阶段文档 | 每条研究线的结论 |
| 独立评价 | `ev-protocol.md`、`ev-v1.md`、`ev-limitations.md`、`evidence/ev/` | 用外部历史材料检验各分支结论，允许否定 |
| 审计与可信基 | `assurance*.md`、`trusted-base.md`、`smuggling-trusted-base.md`、`impl-closure.md`、`nginx-port.md` | 前提、证据与 CI 检查 |
| 历史记录 | `smuggling-definition-v*.md`、`smuggling-trans-v*.md`、`smuggling-claim-audit-v*.md` 等阶段报告 | 保留原样；被后续阶段更正的结论以总结文档为准 |
