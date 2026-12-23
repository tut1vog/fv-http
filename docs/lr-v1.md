# LR-I：文献与理论定位审计（LR01–LR10）

2026-12-22。基线：`main` 的提交 `6511f11c2325e0f081a424431d1eadcbb91366b3`。本轮回答：**fv-http 的数学贡献中，哪些是已有理论的实例，哪些可能是新的？**

LR 与 TD、IV 并行，只作外部审查。没有修改 TD 的设计、JD 的标准与冻结基线，没有读取或修改 EVAL 数据与封存材料，没有提出新的 Profile 或 SD。TD-α 按基线提交评价；另按 TD-IV-A 交叉评审的要求，补充了提交 `d3e4eb4` 中的 `TDAlphaDef.lift`。

**2026-12-23 按 LR-I 交叉评审修订（LR-F01–F06）**：区分一般完备壳与最粗的稳定划分（第 0、4 节）；补读 Giacobazzi–Ranzato–Scozzari 2000 原文；`Serves` 改称首条报文服务（第 7 节）；收紧 LK-07、LK-15、LK-19、LK-25、LK-34、LK-36、LK-37 的评级或来源，拆出 LK-39、LK-40，并为每条对应注明依据；写明 LK-29 的构造性方向；LC-31 的等级单列评审状态。新的定义、证明与反例在 [`lr-v2.md`](lr-v2.md)。

标记：**[证明]** 有 Rocq 定理；**[文献]** 由注明的来源支持；**[判断]** 是人工判断；**[未决]** 尚无结论。登记在 [`evidence/lr/round-1/`](../evidence/lr/round-1/)，`make check-lr` 核对。新增 `theories/LRCorr.v`，为有争议的对应提供小规模证明，不含公理，也不声称是新数学。

## 0. 结论

1. **一般数学部分，目前没有一条命题有证据列为创新。** 36 条代表性命题中，抽象一侧（充分性、可表达性、最小性、典范见证、精确转移、三值判断）基本是核、商、像与逆像的初等性质，只需要基础集合论。它们在三个领域已有同义的表述：抽象解释的完备性、数据库的视图决定性、粗糙集的可定义性。[证明][文献]
2. **当前困难有现成的解释（Q2）。** 「充分」只是对一个常量的完备性。没有固定操作时，最粗的充分观察就是答案本身（`MTPropExpr.fameq_coarsest`），所以「充分且最小」本身给不出好的 Profile。把「继续执行」或「组合」列为操作以后，完备性才有内容：在执行上的等价关系中，最粗的稳定充分关系是「经任意操作序列后答案仍相同」（`LRCorr.nerode_coarsest`）。这不是一般抽象域的完备壳，后者可以严格更小（`LRServe.shell_not_part`）。执行上充分、组件上不充分，是经典的「观察等价不是同余」。[证明]
3. **RFC 报文语言是经典意义的前缀码。** `TDAlpha.rfc_code` 与无前缀冲突等价（`LRCorr.first_prefix_free`）。但它不是 TD-α 安全结论的必要前提：允许拒绝时，任何语言都有满足合同的读方。编码条件真正决定的是**服务**：对每条流都给出正确首条报文的读方存在，当且仅当语言唯一可译；只看所取字节的这类读方存在，当且仅当语言是前缀码（`LRCorr.serves_iff_code`、`LRCorr.stream_iff_prefix`，前提是成员关系可判定）。[证明]
4. **JD 的 Strong 是确定答案加两个条件，但不等于解释力。** 两个条件是独立结论已知与解释集非空。照抄答案的候选同样得到 Strong（`MTJoint.trivial_joint`、`MTAdmit.oracle_passes`）。[证明]
5. **最有说服力的创新位置（Q5）在领域一侧与交叉处。** 首先是跨全部 RFC 选择的分帧一致（`Ambiguity.req_unique`，领域 N3 **候选**），其次是语言、部分消费与拒绝三者结合的合同与编码理论。前者有更早的相近工作 lean-http1，另有先后未核对的 ironhttp，陈述新颖性之前必须逐条对照。[判断]

最重要的限制：检索按已知理论名定向进行，没有系统的引用追踪，不能支持「没有先例」。34 项来源中 9 篇直接检索了全文，19 项经摘录工具阅读（其中 3 项只是软件仓库的 README），6 项只取得书目或目录。

## 1. 研究范围（LR01）

| 编号 | 对象 | 状态 | 说明 |
| --- | --- | --- | --- |
| LO-01 | 元理论 MT v1.0 | 冻结 | 术语、量词与评价标准不由 LR 修改 |
| LO-02 | Profile v3 | 冻结 | 与 SD v1.0 尚不能装配为完整候选（见 docs/mt-final.md） |
| LO-03 | SD v1.0 | 冻结 | 只作为被分析的语义对象 |
| LO-04 | JD 与 JDC | 冻结 | JDC 已正式关闭，合同 1.1 冻结；T₀、T₁、T₂ 是候选形式 |
| LO-05 | PS、PF 与 Profile 近似一线的一般数学结果 | 一般结果 | 仓库没有名为 PA 的代码前缀；任务中的 PA 按 Profile 近似一线（Approximation、BestApprox、AcceptFilter、MeetClosure）解读 |
| LO-06 | TD 已公开的候选概念 | 研究中 | TD-α 按基线提交评价；另按 TD-IV-A 评审的要求补充 d3e4eb4 中的 lift；TD-β 暂停 |
| LO-07 | RFC 语义定理 | 一般结果 | 相对于仓库转写的 RFC 文法 |
| LO-08 | IL 的编码与解码理论 | 一般结果 | TD-α 的编码结论与它重叠，故一并登记 |

对应分七级：EXACT（两个方向都有推导）、INSTANCE（代入即得的特例）、COROLLARY（已有定理的直接推论）、CONDITIONAL（加前提才推出）、ANALOGY（只有结构相似，不支持任何定理）、SEPARATED（有反例证明不同）、OPEN。创新分 N0 至 N4 与 UNASSESSED，对数学、机械化、领域应用分别评价。N3、N4 须写明检索范围并经独立评审，本轮只登记候选。

## 2. 核心命题与创新评价（LR02、LR10）

每条的数学陈述、量词、前提与 HTTP 专有结构见 `claims.json`。表中全部定理经 `Print Assumptions` 确认不依赖公理；`MeetClosure.galois_em` 把排中律写成显式前提。「集合论」一列说明证明是否只需要基础集合论。

| 编号 | 定理 | 去掉 HTTP 术语后的含义 | 集合论 | 数学 | 机械化 | 领域 |
| --- | --- | --- | --- | --- | --- | --- |
| LC-01 | `MTSufficiency.obs_sufficient_iff` | 谓词经映射分解的条件是映射的核包含于谓词的核 | 是 | N0 | N0 | N1 |
| LC-02 | `PSRealize.expressible_iff`、`PFExpress.Expressible` | 同 LC-01，限制到子集 W | 是 | N0 | N0 | N1 |
| LC-03 | `PFExpress.preserves_not_expresses` | 蕴涵弱于等价：可靠不推出精确 | 是 | N0 | N0 | N1 |
| LC-04 | `MTSufficiency.canonical_witness`、`MTSufficiency.witness_unique` | 沿满射到像的分解唯一；见证是直像 | 是 | N0 | N0 | N1 |
| LC-05 | `MTPropExpr.suff_iff_incl`、`MTPropExpr.fameq_coarsest` | 映射族联合核的极大性 | 是 | N0 | N0 | N1 |
| LC-06 | `MTMinimal.class_bound`、`MTMinimal.count_not_sufficient` | 鸽巢原理及其逆的反例 | 是 | N0 | N0 | N1 |
| LC-07 | `MTRelDec.no_total_abstract`、`MTComput.diagonal` | 信息充分不推出可计算的分解 | 否 | N1 | N1 | N1 |
| LC-08 | `PFTransfer.exact_transfer_iff`、`MTSystem.exact_all_iff` | 逆像与直像下全称量词的保持 | 是 | N0 | N0 | N1 |
| LC-09 | `MTCharacterization.quot_corr` | 两层等价关系的双向对应，即满抽象的形状 | 否 | N1 | N1 | N1 |
| LC-10 | `MTContext.mono_not_ctx`、`MTSystem.syseq_not_ctx` | 观察等价不必是同余 | 是 | N0 | N0 | N1 |
| LC-11 | `MTHttpCompose.ice_iff_traceeq` | 上下文等价被一种不提上下文的等价刻画 | 否 | N1 | N2 | N2 |
| LC-12 | `JCLocal.t1_exact`、`JCLocal.t1_least` | 两方函数在行列等价意义下的最粗精确表示 | 否 | N1 | N1 | N2 |
| LC-13 | `JCOrder.local_rect`、`JCOrder.answer_not_local` | 积映射的纤维是矩形 | 是 | N0 | N0 | N1 |
| LC-14 | `JCComp.comp_gap` | 执行上的充分性不提升到组件上的充分性 | 否 | N1 | N1 | N2 |
| LC-15 | `JCBound.t2_sound`、`JCBound.t2_best`、`JCBound.open_forced` | 不完全信息下的确定答案：对全部完备化取交 | 是 | N0 | N0 | N1 |
| LC-16 | `JCReady.epist_gap` | 逐点三值近似严格弱于对整个族取全称 | 是 | N0 | N0 | N1 |
| LC-17 | `JDLift.weakest` | 存在量化命题的等价只需另一方向 | 是 | N0 | N0 | N0 |
| LC-18 | `JDProfile.split_insufficient` | 具体投影丢失目标信息的反例 | 否 | N1 | N1 | N1 |
| LC-19 | `TDContext.quot_least`、`TDContext.quot_suff` | 上下文等价是最粗的充分商 | 是 | N0 | N0 | N1 |
| LC-20 | `TDContext.stream_bytes` | 足够丰富的上下文类使上下文等价退化为相等 | 否 | N1 | N1 | N2 |
| LC-21 | `TDJoint.ext_lower`、`TDJoint.answers_not_ext` | 右同余：对全部后续不可区分才可合并 | 否 | N1 | N1 | N2 |
| LC-22 | `TDContract.contract_sound`、`TDContract.Writes`、`TDContract.Reads` | 接口集合合同的组合可靠性 | 否 | N1 | N1 | N2 |
| LC-23 | `TDContract.contract_exact` | 保证是使假设推出目标的最弱条件 | 否 | N1 | N1 | N1 |
| LC-24 | `TDAlpha.rfc_code` | 报文语言是前缀码 | 否 | N1 | UNASSESSED | N2 |
| LC-25 | `TDAlpha.rfc_reads`、`TDAlpha.rfc_safe` | 不同方言的读方在公共语言上一致 | 否 | N1 | UNASSESSED | N2 |
| LC-26 | `TDAlpha.verdict_sound`、`TDAlpha.open_safe` | 可靠而不完备的充分条件判定 | 是 | N0 | N0 | N1 |
| LC-27 | `TDAlpha.blame_reader`、`TDAlpha.blame_writer` | 沿合同边界定位违反方 | 否 | N1 | N1 | N1 |
| LC-28 | `ILCode.rel_char`、`ILCode.ud_not_prefix_free` | 即时可译当且仅当前缀码；与唯一可译严格分离 | 是 | N1 | N1 | N1 |
| LC-29 | `MTJoint.strong_weak`、`MTJoint.faithful_strong` | 非空集合上全称推出存在 | 是 | N0 | N0 | N1 |
| LC-30 | `MTJoint.trivial_joint`、`MTAdmit.oracle_passes` | 拟合总是可能的；解释力需要候选类之外的限制 | 是 | N0 | N0 | N2 |
| LC-31 | `Ambiguity.req_unique` | 一族文法的联合无歧义性 | 否 | UNASSESSED | N2 | N3（候选） |
| LC-32 | `Main.spec_accept`、`Main.spec_complete` | 解析器相对文法的可靠与完备 | 否 | N0 | N2 | N1 |
| LC-33 | `MeetClosure.meet_is_intersection`、`MeetClosure.galois_em` | 有限交封闭的语言族给出最佳上近似 | 否 | N1 | N2 | N2 |
| LC-34 | `P3Core.stateless_iff` | 迹语言由单步关系迭代生成的条件 | 否 | N1 | N1 | N1 |
| LC-35 | `TDContract.covered_iff` | 存在接口断言的条件是在接口闭包上安全：合同看不到报文的次序与次数 | 否 | N1 | N1 | N1 |
| LC-36 | `TDAlphaDef.lift`、`TDAlphaDef.hreads_not_needed` | 合同证明对组件行为集合逐点提升；对不可达状态的要求使规则不完备 | 否 | N1 | N1 | N1 |

机械化一列不表示首创：除 LC-24、LC-25 标为未评估外，都是按工作量与适配程度作的判断，没有逐项检索其他证明助手中的先例。

## 3. 充分性、可表达性与最小性（LR04）

设 W 是可达执行，β 是观察，Q 是性质，核 ker β = {(x, y) ∈ W² | β(x) = β(y)}。

| 本仓库 | 经典形式 | 推导 |
| --- | --- | --- |
| `MTSufficiency.obs_sufficient_iff` | Q 经 β 分解 ⟺ ker β ⊆ ker Q | 向右：代入。向左：取 Q 的直像 |
| `PSRealize.expressible_iff`、`PFExpress.Expressible` | 同上，论域限制到 W | 前者就是后者的特征 |
| `MTSufficiency.canonical_witness` | 直像 ∃y. β(y)=o ∧ Q(y) 是见证 | Q 在纤维上恒定时直像与逆像互逆 |
| `MTSufficiency.witness_unique` | 分解在 β 的像上唯一，像外任意 | 满射可消去 |
| `MTPropExpr.fameq_coarsest` | ⋂ⱼ ker Qⱼ 是最大的充分核 | 交的泛性质 |
| `TDContext.quot_least` | 上下文等价是最粗的充分商 | 对全部上下文取交 |
| `MTMinimal.class_bound` | 单射下的鸽巢原理 | 计数 |

以上都只需要基础集合论。例外有两类：`MTRelDec.no_total_abstract` 用到可计算性，`JCLocal.t1_least` 的内容在于具体算出行列等价类，不在「最粗」的存在性。

三个同义的外部表述值得直接引用，不必再证：视图决定性（LK-02）、粗糙集可定义性（LK-01）、前向完备性（LK-03）。视图决定性还带来一个有用的提醒：信息上决定，不等于能在给定语言中写出计算方法，这正是 `MTRelDec.no_total_abstract` 一侧的问题（LK-12，只是结构相似）。

## 4. 抽象解释与完备性（LR05）

**问题一：现行 Profile 是不是抽象域？** 答案取决于「Profile」指什么。

| 对象 | 回答 | 依据 |
| --- | --- | --- |
| 单个 Profile | 不是。它是域中的一个元素 | 定义 |
| Profile v1 的全体（24 个布尔选择） | 是。接受语言在有限交下封闭，相对最大语言构成有限 Moore 族 | `LRCorr.v1_moore`、`MeetClosure.meet_is_intersection` [证明] |
| Profile v3 的全部状态机，按迹包含排序 | 是，但几乎无损：对应的闭包只是补全前缀 | `LRCorr.v3_galois`、`LRCorr.v3_gen` [证明] |
| v3 中有限表示或可判定的子类 | 未决。这才是能计算的抽象 | LK-11 |

**问题二：有没有明确的具体化与抽象化映射？** v1 有：γ 取接受语言，α 取最佳上近似（`MeetClosure.galois_constructive`，需要判定；或 `galois_em`，需要排中律）。并没有对偶的最佳下近似，因为语言的并一般不可表示。v3 有：γ 取迹集合，α 取以整条迹为状态的机器。元理论中的观察 β 也自动给出一对映射，即由划分诱导的闭包 ρ(X) = {x ∈ W | ∃y ∈ W ∩ X, β(x) = β(y)}（`LRCorr.cl_closure`）。

**问题三：MT 的充分性是不是某种完备性？** 是，两种都是。[证明]

- 充分 ⟺ ρ(Q) = Q，即对常量 Q 的前向完备（`LRCorr.suff_forward`；LB-04 §6.1）。
- 充分 ⟺ 对每个 X ⊆ W，ρ(X ∩ Q) = ρ(ρ(X) ∩ Q)，即对过滤 X ↦ X ∩ Q 的后向完备（`LRCorr.suff_backward`）。

它不是对执行步骤或组合的完备性。两个答案对目标充分，对继续读取却不稳定（`LRCorr.suff_not_stable`，由 `TDJoint.answers_not_ext` 得到）。

**问题四：完备壳与完备核的条件是否成立？**

| 情形 | 完备壳 | 说明 |
| --- | --- | --- |
| 前向 | 总存在 | LB-04 引理 6.1 [文献] |
| 后向 | 具体函数连续时存在；过滤与逆像算子保持任意并，满足条件 | LB-03 定理 5.10；LB-33 定理 4.7 [文献] |
| 没有操作的性质族 | 答案的交闭包。它不等于「答案全同」诱导的划分域 | `LRServe.shell_char`、`LRServe.shell_not_part` [证明] |
| 有操作的性质族 | 答案经全部操作序列取逆像后的交闭包 | `LRServe.op_shell`；操作为全操作 [证明] |

**完备壳与最粗划分是两个问题。** `LRCorr.shell_family` 只是充分性的刻画，没有构造壳。`MTPropExpr.fameq_coarsest`、`LRCorr.nerode_coarsest` 的「最粗」只在等价关系中成立。划分诱导的域对补封闭，壳不一定，所以壳可以严格更小；两者何时一致见 [`lr-v2.md`](lr-v2.md) 第 2 节。

壳存在，不等于有限或可计算。TD 已有的下界（`TDJoint.ext_lower`）说明，仅「继续读取」一个操作就迫使观察记住未消费的边界。

**完备核**（后向）只要具体函数单调就存在，连续时还能由迭代算出（LB-03 命题 5.5、定理 5.10；LB-33 定理 4.4）[文献]。上面用到的过滤与逆像算子保持任意并，满足条件。但核对本项目用处不大：它靠丢弃信息取得完备性，极端情形是什么也不区分的域。观察越粗越不可能充分（`MTSufficiency.refine_sufficient` 的逆否），所以观察不充分时，取核不能补救，只能取壳。[判断]

**对项目的含义。** 在 Profile 固定操作族之前，完备性理论不能选出好的 Profile；固定以后，它能给出最粗的合格观察作为比较的下界。这是 LR-II 的入口。

## 5. 语义等价、满抽象与充分性（LR06）

| 概念 | 量化对象 | 本仓库的对应 | 不推出 |
| --- | --- | --- | --- |
| 观察等价 | 两个对象，固定观察 | `MTPropExpr.EqA`、`P3Core.ObsEq` | 放入组合后仍等价 |
| 上下文等价 | 两个对象，全部上下文 | `MTEquivalence.ICE`、`TDContext.CtxW` | 有不提上下文的刻画 |
| 同余 | 一个关系，全部构造 | `MTContext.CompExact`、`LRCorr.Stable` | 关系是最粗的 |
| 适当性 | 语义与观察，一个方向 | `MTJoint.Adequate`（对标准的双向一致，含义与文献不同） | 满抽象 |
| 满抽象 | 语义等同 ⟺ 上下文等价 | `MTCharacterization.quot_corr`、`MTHttpCompose.ice_iff_traceeq` | 语义可计算 |
| 性质保持 | 一个性质，模型到实现 | `PFTransfer.safe_transfer` | 等价或精确表达 |

术语提醒：本仓库的 Adequate 是「标准 ⟺ 安全谓词」，不是满抽象文献中的适当性。对外写作时应改名或注明。

三个定理的严格核对：

1. **`MTCharacterization.quot_corr` 具有满抽象的形状，但可定义性是假设出来的。** 满抽象文献中最难的一步通常是证明每个语义元素都能由程序定义（LB-08 判据 2.1）；这里 Onto 直接要求每个 Profile 都有实现。去掉它结论不成立（`MTCharacterization.eqpres_needs_onto`）。
2. **`MTHttpCompose.ice_iff_traceeq` 符合满抽象的一般定义，但不是某篇论文定理的实例。** 上下文是 H1 连接，右边不提上下文。它与 Java Jr. 的定理 1 只是结论形状相同（LK-39），不涉及真实程序语言。
3. **`JCComp.comp_gap` 说明执行级关系不提升到组件级。** 每条执行上 T₁ 都精确，但若写方摘要只含边界，不论读方摘要怎样选取都不充分。原因是量词次序：执行级先固定读方，组件级要求写方摘要对全部读方有效，而读方可以按字节作决定。读方类缩小时，结论随之改变。

## 6. 假设–保证与合同（LR07）

| 角色 | TD-α 中的对象 |
| --- | --- |
| 环境假设 A | 读方的输入由 M 中的报文首尾相接而成 |
| 组件保证 G | 在报文起点拒绝，或认定的终点恰好是第一条的终点 |
| 满足 | `TDContract.Reads`（读方）、`TDContract.Writes`（写方保证 A） |
| 组合可靠性 | `TDContract.contract_sound` |
| 最弱性 | `TDContract.contract_exact`：Reads 恰好是对全部守约写方都安全 |
| 相容性、细化、合取 | 没有定义 [未决] |
| 合同完备性 | 对单个组合不成立：`TDContract.early_stop_lost`、`TDAlpha.open_safe` |

- **归类。** 它是经典假设–保证合同的有条件实例（LK-21）。因为写方先于读方，没有相互依赖，用不到 Abadi–Lamport 处理循环推理的机制。`contract_sound` 的实际内容是「A 与 G 合起来推出两个目标不发生」，这一步是领域证明。
- **`TDContract.covered_iff` 是一个抽象的完备条件。** 合同只通过「写方用到哪些报文」看写方：令 α(W) 为用到的报文集合，γ(M) 为 M 中报文的全部有限序列，则 W ⊆ γ(M) ⟺ α(W) ⊆ M（`LRCorr.writes_adjoint`）。存在覆盖合同，当且仅当读方在 γ(α(W)) 上安全（`LRCorr.covered_set`）。所以合同漏掉的安全组合，恰好是安全性依赖报文次序或次数的那些。[证明]
- **`TDAlphaDef.lift` 对无状态读方是逐点提升，对带状态读方还要对历史作归纳。** 后者先固定整个输入，再用 `TDAlphaDef.walk_hist`、`TDAlphaDef.hsafe` 对已读过的报文归纳；`TDAlphaDef.guar_rect` 的任意配对来自两侧条件互不提及。数学上是常规的，价值在于把义务分到组件。集合是否覆盖真实行为，不由合同理论回答。
- **带状态读方为什么失去必要性。** `TDAlphaDef.HReads` 对任意由 M 组成的历史提出要求，包括读方到不了的历史。文献中的对应做法是只对假设下可达的状态提出义务。限制以后能否恢复必要性，等 TD 给出可达历史的定义后再判断，登记为 LN-5。[未决]
- **`TDAlpha.rfc_reads`、`TDAlpha.rfc_safe`** 的内容不在合同理论，而在每个按文法读取的读方，不论取哪组选择，都满足同一个 G。它依赖第 7 节的语言性质与 `Ambiguity.req_unique` 一线。
- **`TDAlpha.verdict_sound`** 是可靠而不完备的充分条件检查，反向由 `TDAlpha.open_safe` 否定（LK-23）。
- **归责**与合同归责文献只是相似（LK-24）：没有运行时监控，也没有完整监控定理，不应引用那里的「归责正确」来支持这里的结论。
- **拒绝改变了什么。** 满足 Reads 对语言没有任何限制，因为什么都不读的读方总满足（`LRCorr.silent_reads`；TD-IV-A 的 `TDAlphaDef.refuse_all` 是同一现象）。因此「存在满足合同的读方」不能作为合同非平凡的证据，应改问是否存在**不拒绝**的读方。

## 7. RFC 报文语言与编码（LR08）

记 M 为报文语言。`TDAlpha.rfc_code` 的量词是：两条报文 x、y 属于 M，后缀 ts、us 是**任意字节**，x·ts = y·us 推出 x = y。

`LRCorr.Serves` 只要求读方对每条流都给出正确的**首条**报文，不约束关闭标志，因此称为**首条报文服务**。读方可以收下第一条就关闭。对完整序列的服务另行定义，下面两个等价对它同样成立（`LRServe.full_iff_code`、`LRServe.stream_full_iff_prefix`，见 [`lr-v2.md`](lr-v2.md) 第 4 节）。

| 条件 | 定义 | 与读方的关系 |
| --- | --- | --- |
| 无要求 | — | 存在满足 Reads 的读方（`LRCorr.silent_reads`） |
| 唯一可译 | M 的两条报文流相等则逐条相等（`LRCorr.Code`、`LRCorr.code_factorisation`） | 存在 Valid、Tight 且满足首条报文服务的读方 ⟺ M 唯一可译（`LRCorr.serves_iff_code`） |
| 前缀码（即时可译） | 没有报文是另一条的真前缀 | 存在 Stream 且满足首条报文服务的读方 ⟺ M 是前缀码（`LRCorr.stream_iff_prefix`） |

等价式的前提：M 不含空报文，成员关系有布尔判定。由服务推出编码条件的方向不需要判定。两级严格不同：{a, ab} 唯一可译，有看全部输入的读方，没有 Stream 读方（`LRCorr.code_no_stream`）。

逐项核对：

- **后缀。** 后缀任意时，条件与无前缀冲突等价。若只允许后缀是 M 的报文流，得到的是较弱的唯一可译。
- **空词。** 只有空词的语言也无前缀冲突，但不是码；`TDAlpha.rfc_lang` 另行排除了空报文。
- **有限解码延迟**介于两级之间：读方可以多看有限个字节。RFC 语言已在最强一级，不需要延迟。延迟按字节还是按报文计、界是否统一，都不等价，见 [`lr-v2.md`](lr-v2.md) 第 5 节。
- **拒绝。** 有拒绝时安全不需要编码条件；要服务才需要。
- **RFC 语言两者兼得。** 存在一个 Stream 读方，对任何由 RFC 报文组成的流都给出正确的首条报文（`LRCorr.rfc_served`）；这个读方不关闭，所以也完整地服务每条流（`LRServe.stream_full_iff_prefix`）。这是抽象存在性，不表示某个实现做到了。

经典结果已覆盖的部分：前缀码推出唯一可译，逆不成立，即时可译等价于前缀码。本仓库的 `ILCode.rel_char` 已包含这一内容，TD-α 应直接引用。HTTP 的贡献只在于**验证这个宽松文法满足条件**。这不是自动成立的：`TDAlpha.RfcMsg` 的定义明确排除了允许字段名与冒号之间有空白的选择。

## 8. 历史解释与不完全信息（LR09）

以 I(h) 表示候选认为与事实相容的解释集，V(a) 表示候选的判定在 a 上是否等于已知结论。

| 本仓库 | 定义 | 文献对应 |
| --- | --- | --- |
| Weak | 结论已知，且存在 a ∈ I(h) 使 V(a) 成立 | 可能答案 |
| Strong | 结论已知，I(h) 非空，且每个 a ∈ I(h) 都有 V(a) | 确定答案，加两个条件 |

- **Strong 是不是确定答案的实例？** 是，但要分两侧：已知结论为「是」时，对应原查询的确定答案；为「否」时，对应相反查询的确定答案，这比「原查询不确定」更强（`LRCorr.strong_iff`）。
- **构造性边界。** 结论为「否」时，Weak 就是「存在解释使查询为假」。它推出「原查询不是确定的」（`LRServe.neg_dir`）；反过来需要排中律，或者查询可判定且候选解释有限（`LRServe.neg_finite`）。
- **Weak 是不是可能答案的实例？** 同样是（`LRCorr.weak_iff`）。
- **非空条件的作用。** 解释集为空时，任何结论与它的否定都是确定的（`LRCorr.empty_certain`）；非空时不可能两者都确定（`LRCorr.certain_consistent`）。它等于要求事实在候选中可满足，与逻辑溯因的一致性要求相同。
- **事实增多时。** 只要解释集仍非空，Strong 保持（`LRCorr.certain_shrink`）；Weak 可能失去（`LRCorr.possible_lost`）。
- **独立结论与事实编码分离增加了什么？** 标准定义只有一个数据库和一个查询，没有外部的正确答案。分离以后可以谈「候选的回答是否正确」，因而可以被否定。这是评价方法上的内容，不是新的逻辑。
- **从逻辑一致到真实的解释力还缺什么？** 至少三项，都不是解释集与结论之间的逻辑关系能表达的：候选不是由答案构造的；它对没有用于构造的案例仍成立；解释内容对应实际机制，并在某种意义上最小。`MTAdmit.oracle_passes` 说明缺少第一项时，Strong 没有区分能力。

## 9. 创新性定位（LR10）

**清单一：确定属于经典理论。** LC-01、LC-02、LC-03、LC-04、LC-05、LC-06、LC-07、LC-08、LC-09、LC-10、LC-13、LC-15、LC-16、LC-17、LC-18、LC-19、LC-23、LC-26、LC-27、LC-28、LC-29、LC-30、LC-34、LC-35、LC-36。其中 LC-07、LC-09、LC-23、LC-27、LC-28、LC-34、LC-18、LC-35、LC-36 不全是初等集合论，但方法与结论形状都是已知的。

**清单二：可能具有独立的 HTTP 领域贡献。** LC-11、LC-12、LC-14、LC-20、LC-21、LC-22、LC-24、LC-25、LC-31、LC-32、LC-33。

**清单三：可能具有一般数学创新。** 无。最可能产生这类结果的位置是下面两处，目前都只是问题：

- 语言 M、部分消费与拒绝同时存在时，「安全、服务、流式」与编码条件的完整对应。单读方、整条消费的情形已由第 7 节给出，方法是经典的。
- 对目标与组合同时完备的最粗观察，以及它何时有限。

**清单四：证据不足。** LC-24、LC-25、LC-31。LC-24、LC-25 须先与 ironhttp 对照；LC-31 沿用 [`ev-v4.md`](ev-v4.md) 第 9 节的限定，仍是候选；它的陈述在 [`lr-v2.md`](lr-v2.md) 第 8 节收窄，因为查到一个更早发布、结论高度重叠的已验证解析器。

三种原创性要分开说：数学上没有主张；机械化上有较大的工作量（LC-11、LC-31、LC-32、LC-33），没有确认首创；领域上的主张集中在完整 RFC 文法与跨选择的一致。

**对原始问题的回答。** Q1，哪些由经典定理直接得到：清单一。Q2，哪些理论的适用条件解释了当前困难：操作完备性、同余、决定性与可重写性之别、可靠而不完备。Q3，哪些工具能评价未来的 Profile 与 SD：前向完备性与右同余（下界）、满抽象（组合层）、唯一可译与前缀码（服务层）。Q4，哪些超出直接推论：清单二中依赖具体文法与边界论证的部分。Q5，创新位置：见第 0 节第 5 条。

### 下一阶段的建议

| 编号 | 顺序 | 研究线 | 问题 | 什么会否定它 |
| --- | --- | --- | --- | --- |
| LN-1 | 1 | LR-IV 与 LR-V 合并提前 | 在允许拒绝、部分消费和多种读方选择的条件下，报文语言 M 上「安全」「不拒绝」「流式」三项各自等价于哪一类编码条件？ | 找到已有定理直接覆盖三项；或加入部分消费后等价不再成立 |
| LN-2 | 2 | LR-II | 固定继续与组合两类操作后，对 Q-CROSS、Q-END 完备的最粗观察是什么，是否有限？ | 最粗观察就是全部字节或全部未消费长度，没有更粗的可用表示 |
| LN-3 | 3 | LR-VI | 能否给出不依赖答案构造的可检验条件，使照抄答案的候选被排除而真实机制不被排除？ | 任何只看候选与案例的条件都被某个照抄候选满足 |
| LN-5 | 4 | LR-IV | 把读方义务限制到固定语言下可达的历史之后，合同对该语言的全部写方是否既可靠又必要？它与已有的可达性不变式、最一般环境方法是什么关系？ | 可达性不得不借助「此前边界都安全」来定义；或存在限制后仍不必要的读方 |
| LN-4 | 5 | 先例核对 | ironhttp、lean-http1 与 Proven-Commons 的边界定理与 rfc_code、req_unique 的关系是什么？ | —（事实核对） |

建议把 LR-IV 与 LR-V 合并提前，因为它们能直接约束 TD-α，且已有第一批精确结果；LR-II 随后。**第一个研究问题是 LN-1。**

### 建议停止的工作

- 继续为 ObsSufficient 写新的等价形式或单纯的核、商定理。依据：LK-01 至 LK-05：已是初等结果。
- 把「充分且最小」单独作为 Profile 的成果。依据：没有操作时最粗的充分观察就是答案本身。
- 把三值判断、确定答案或非同余反例表述为新理论。依据：LK-16、LK-18、LK-19。
- 用逻辑一致加蕴涵来支持「解释了历史案例」。依据：LK-31。

## 10. 对应关系登记

来源后的位置见 `correspondence.json`，机械化定理见同一文件的 `mechanised`。

级别说明关系的强弱，依据说明它从哪里来：**代入**是代入原文定义；**自证**是本仓库独立证明了两个定义的关系，不表示原文有同一定理；**初等**是集合论推论；**原文定理**是某条具体定理的直接实例。本轮没有一条属于最后一种。

| 编号 | 级别 | 依据 | 命题 | 来源 | 数学关系 | 缺少的前提或限制 |
| --- | --- | --- | --- | --- | --- | --- |
| LK-01 | EXACT | 自证 | LC-01、LC-02 | LB-25 | 取论域 W、等价关系 β(x)=β(y)。Q 可在观察上表达，当且仅当 Q 的下近似与上近似相同，即 Q 是粗糙集意义下的可定义集。BoxW、DiaW 就是两种近似 | 无 |
| LK-02 | EXACT | 代入 | LC-01 | LB-24 | 把执行当作数据库实例，β 当作视图 V，Q 当作布尔查询。V 决定 Q 的定义（视图相同则查询结果相同）逐字就是 ConstW | 无；原文另研究有限实例与具体查询语言，那些结论不随之转移 |
| LK-03 | EXACT | 自证 | LC-01、LC-05 | LB-04 | 令 ρ(X) = {x∈W \| ∃y∈W∩X, β(x)=β(y)}。ρ 是闭包；充分性当且仅当 ρ(Q)=Q，即抽象域对常量 Q 前向完备 | 无 |
| LK-04 | EXACT | 自证 | LC-01 | LB-04、LB-05、LB-34 | 充分性当且仅当对每个 X ⊆ W，ρ(X∩Q)=ρ(ρ(X)∩Q)，即 ρ 对过滤算子 X ↦ X∩Q 后向完备 | 无 |
| LK-05 | INSTANCE | 自证 | LC-05 | LB-04 | 把性质族 Q_j 当作语言 L 的原子公式的语义。在「执行上的等价关系」这一候选空间里，最粗的充分核就是逻辑等价的划分，对应最粗的强保持划分。shell_family 只刻画充分性，不构造完备壳 | 一旦加入时序算子，对应的是带算子的强保持，本条不覆盖。一般抽象域（任意 Moore 族）里的完备壳可以严格更小，见第二轮 LK-41 |
| LK-06 | CONDITIONAL | 自证 | LC-05、LC-21 | LB-04 | 加入操作 op_k 后，核对操作稳定，当且仅当每个闭集的 op_k 逆像仍是闭集，即划分诱导的抽象域对各逆像算子前向完备。最粗的稳定充分「关系」是「经任意操作序列后答案仍相同」；它的最粗性只在等价关系之间成立，不是引理 6.1 中一般抽象域的完备壳 | 要先固定操作族（继续执行、组合、写方增长），且操作在合法执行内全定义；现行 Profile 没有登记这样的操作族。与一般完备壳的差别见第二轮 LK-41、LK-42 |
| LK-07 | CONDITIONAL | 代入 | LC-21 | LB-27 | 「继续任意多步后答案相同」与 Nerode 右同余形状相同；TDJoint.ext_lower 给出它在同一剩余总长下的一个下界 | 操作是部分的：只有合法的读取才能继续。要成为标准右同余的实例，须给出把部分操作补成全操作（例如加入吸收的非法状态）的转换并证明答案保持；本仓库没有做 |
| LK-08 | SEPARATED | 自证 | LC-21 | LB-04 | 充分性不推出对操作的完备性：两个答案对目标充分，但对继续读取不稳定 | — |
| LK-09 | INSTANCE | 代入 | LC-33 | LB-02、LB-01 | v1 可接受的语言在有限交下封闭，相对最大语言构成有限 Moore 族，故最佳上近似 α 存在，γ 取接受语言，(α,γ) 是 Galois 连接 | α 的存在用到判定或排中律；并不等于语言的并，所以没有对偶的下近似 |
| LK-10 | INSTANCE | 代入 | LC-34 | LB-01、LB-02 | 把 Profile v3 的全部状态机按迹包含排序，γ 取迹集合，α 取以整条迹为状态的机器，则 α(L) ≤ P ⟺ L ⊆ γ(P)。对应的闭包就是前缀闭包 | 这个域几乎无损，除补全前缀外什么也不近似；单个 Profile 是域中的一个元素，不是一个域 |
| LK-11 | OPEN | 无 | LC-34 | LB-03、LB-04 | 对可判定、有限或由参数给出的 v3 子类，最佳抽象是否存在、是否对组合与继续操作完备，都未建立 | 子类的定义、子类上的最佳近似、与组合相容的转移函数 |
| LK-12 | ANALOGY | 无 | LC-07 | LB-24 | 两边都说明「信息上决定」不推出「存在给定语言中的重写」。模型不同：那里是查询语言与判定问题，这里是抽象可计算性模型中的对角化 | 没有把一边的结果翻译成另一边 |
| LK-13 | COROLLARY | 初等 | LC-04 | LB-25 | 见证取上近似；见证唯一性是满射到像上的消去律 | 无 |
| LK-14 | COROLLARY | 自证 | LC-08 | LB-10 | 行为集等于像时，模型上的全称性质与实现上的拉回性质等价；只有包含时得到细化保持性质的单向结论 | 精确对应需要行为集相等，不只是包含 |
| LK-15 | INSTANCE | 代入 | LC-09、LC-11 | LB-08 | 取实现层上下文等价 ICE 与 Profile 层上下文等价 PCE，quot_corr 的结论就是满抽象定义的等式形状；ice_iff_traceeq 是同一定义在 H1 连接上下文、以迹为语义时的一例 | 只对应一般定义，不对应任何一篇论文的具体定理。Onto 直接假定了每个 Profile 都有实现，可定义性没有证明 |
| LK-16 | SEPARATED | 自证 | LC-10、LC-14 | LB-08 | 观察等价不推出上下文等价；执行上的充分性不推出组件上的充分性。后者的原因是写方摘要必须对全部读方充分，而读方可以看字节 | 把读方类限制为只看边界的读方时结论不再适用 |
| LK-17 | INSTANCE | 代入 | LC-12、LC-13 | LB-28 | 以写方记录为行、读方记录为列，目标是布尔矩阵。TwoSided 观察对应行类乘列类，最粗的单侧划分是相同行（列）的类 | T₁ 与行列等价类的吻合是领域计算，不是一般定理 |
| LK-18 | EXACT | 自证 | LC-15 | LB-20、LB-26 | 把 Fits lo hi 的全部系统当作完备化集合，查询为「能否发生目标」。非 Open 的回答恰好是对全部完备化都成立的答案 | 无 |
| LK-19 | ANALOGY | 无 | LC-16 | LB-26 | 部分 Kripke 结构上，逐点三值语义可以给出未知，而对全部完备化取全称（彻底语义）给出真。epist_gap 展示了形状相同的差别：逐事件的上下界答 Open，而系统族的每个成员都满足目标 | 没有给出从两元系统族与上下界语义到部分 Kripke 结构及其完备化的实例化映射 |
| LK-20 | INSTANCE | 代入 | LC-19、LC-20 | LB-08 | CtxW 是以读方为上下文的观察等价；quot_least 是「最粗的适当商」的标准论证 | stream_bytes 的内容（商保留全部字节）是具体计算，依赖读方类含探针 |
| LK-21 | CONDITIONAL | 代入 | LC-22、LC-23 | LB-13、LB-11 | 取环境假设 A = 输入由 M 中报文组成，读方保证 G = 拒绝或取完整第一条。饱和合同 (A, A→G) 的实现关系就是 Reads；写方输出满足 A，组合即安全 | 还需证明 A∧G 推出 Q-CROSS、Q-END 都不发生（contract_sound 的实际内容）；Abadi–Lamport 的循环推理在这里不需要 |
| LK-22 | OPEN | 无 | LC-22 | LB-15、LB-14 | TD-α 没有登记合同的细化序、合取与并行组合，相容性只以「存在非空语言」的方式出现 | 合同运算；两篇文献的全文 |
| LK-23 | SEPARATED | 自证 | LC-26 | LB-13 | 合同不满足不推出不安全：Reads、Writes 是充分条件，单个组合的安全不等于合同成立 | — |
| LK-24 | ANALOGY | 无 | LC-27 | LB-16 | 都是「遵守合同的一方不被归责」。那里归责由运行时监控在边界上给出，并有完整监控定理；这里由离线比较给出第一处分歧 | 运行时监控语义、所有权标注与完整性定理 |
| LK-25 | EXACT | 自证 | LC-24、LC-28 | LB-18 | 「两条报文后接任意字节相等则报文相等」当且仅当语言无前缀冲突，故 RfcMsg 是前缀码 | 空词须另行排除（Lang）；书中定义编号未核对 |
| LK-26 | EXACT | 自证 | LC-22、LC-24 | LB-17 | 对可判定且不含空报文的 M：存在不拒绝 M 的流且满足 Reads 的合法读方，当且仅当 M 唯一可译 | 允许拒绝时没有任何要求（LRCorr.silent_reads）；所以安全结论本身不需要编码性质，不拒绝的服务才需要 |
| LK-27 | EXACT | 自证 | LC-20、LC-24、LC-28 | LB-18 | 对同样的 M：存在只依据所取字节作决定（Stream）又不拒绝的读方，当且仅当 M 是前缀码 | 书中定理编号未核对；等价由本仓库直接证明 |
| LK-28 | SEPARATED | 自证 | LC-28 | LB-17、LB-18 | {a, ab}（b 为另一字节）唯一可译但不是前缀码：有看全部输入的读方，没有 Stream 读方 | — |
| LK-29 | INSTANCE | 代入 | LC-29 | LB-20、LB-22 | 以与事实相容的解释为可能世界，以 sd 为布尔查询，Q(a) 表示 sd 在 a 上为真。结论为真时，Strong 是 Q 的确定答案，Weak 是可能答案。结论为假时，Rocq 证明的是 Strong ⟺ 每个 a 都有 ¬Q(a)，Weak ⟺ ∃a,¬Q(a)。前者就是 Q 不可能；后者推出 ¬∀a,Q(a)（Q 不确定）只有这一个方向是构造性的 | 「∃a,¬Q(a)」与「¬∀a,Q(a)」的等价需要排中律，或 Q 可判定且候选解释有限（LRServe.neg_finite）。另有两项附加条件不在标准定义中：独立结论已知（Known），解释集非空 |
| LK-30 | SEPARATED | 自证 | LC-29 | LB-21 | 解释集为空时，任何结论与它的否定都「确定」。非空条件排除这种情形，等于要求事实在候选中可满足 | — |
| LK-31 | SEPARATED | 自证 | LC-30 | LB-23 | 逻辑溯因要求解释与理论一致并推出现象；Strong 满足这两条，但照抄答案的候选也满足。因此一致性加蕴涵不等于解释力 | 需要的附加条件是候选独立于答案构造、对未见案例仍成立，以及解释的最小性或机制内容；三者都不是逻辑关系 |
| LK-32 | OPEN | 无 | LC-31 | LB-18 | 经典理论讨论单个文法的歧义。这里是一族 Profile 两两之间的一致。可以把族合并为一个文法的并，但没有找到能直接给出本结论的定理 | 合并文法的无歧义性一般不可判定，只能逐个证明；更全面的先例检索 |
| LK-33 | ANALOGY | 无 | LC-24、LC-25 | LB-30、LB-31、LB-29 | ironhttp 陈述了「合法报文头不是另一报文头的真前缀」和端到端边界定理，与 rfc_code、rfc_safe 最接近。文法、宽严选择与读方类不同 | 逐条对照对方的定义与证明；核对先后 |
| LK-34 | COROLLARY | 初等 | LC-17、LC-03、LC-06、LC-18 | — | 只用到像、逆像、蕴涵与鸽巢原理，是初等集合论的推论，不归于某篇文献的定理 | LB-04 讨论的强保持与弱保持只是相近的背景，不是来源 |
| LK-35 | ANALOGY | 无 | LC-32 | LB-19 | 同属「解析器相对规约可靠且完备」的一类结果，规约语言与机械化路线不同 | 两种规约语言的翻译 |
| LK-36 | INSTANCE | 自证 | LC-35 | LB-02、LB-13 | 令 α(W) = W 用到的报文集合，γ(M) = M 中报文的全部有限序列。W ⊆ γ(M) ⟺ α(W) ⊆ M，是 Galois 连接，不需要前提。在 premises 所列前提下，存在覆盖合同 ⟺ 读方在 γ(α(W)) 上安全。前提：写方集合中每个序列都满足 JCComp.WOk（没有空报文）；读方满足 Valid；读方满足 Tight（继续时恰好取到报文终点）；读方无状态 | 抽象 γ∘α 丢掉次序与次数，early_stop_lost、order_lost 正是这种损失 |
| LK-37 | COROLLARY | 自证 | LC-36 | LB-13、LB-11 | 把 LK-21 的合同对写方集合与读方族逐点取全称。无状态时直接逐点提升；带状态时先固定整个输入（fix_input），再对已读过的报文历史作归纳（辅助引理 walk_hist、hsafe），不是单纯的逐点提升。同一接口语言下的任意配对来自「对 W 的条件」与「对 R 的条件」是合取，互不提及 | 集合是否覆盖真实组件，是合同理论之外的义务 |
| LK-38 | OPEN | 无 | LC-36 | LB-12、LB-15 | 带状态读方的合同要求它在不可达的历史之后也守约。文献中的常见做法是把义务限制在环境假设下可达的状态；这样限制后是否恢复必要性，要等 TD 的可达历史合同给出定义 | 可达历史的定义，且定义不能提到目标是否发生；LB-15 全文 |
| LK-39 | ANALOGY | 无 | LC-11 | LB-09 | Java Jr. 的定理 1 说明该语言构件的测试等价与迹等价一致。ice_iff_traceeq 的结论形状相同，对象是 H1 连接而不是程序 | 两种上下文与两种迹之间的翻译；可定义性论证 |
| LK-40 | CONDITIONAL | 代入 | LC-24 | LB-19 | 强前缀性质说：解析器的结果只取决于它消费的字节。对本仓库的读方，这就是 Stream 的第二条。它约束一个解析器，不是一个语言；由它得到语言的前缀性还需要解析器在语言上不拒绝（LRCorr.stream_prefix） | EverParse 的解析器类型与 rdesc 之间的翻译；rdesc 另有声明终点与关闭两项 |

## 11. 检索与文献（LR03）

检索协议、25 个检索主题、纳入与排除标准、未取得的材料见 `search-log.json`。阅读程度分三级：**全文**，直接检索原文；**摘录**，取得全文但经摘录工具阅读，措辞可能不完全；**书目**，只有书目、摘要或目录，所用内容来自转述。

| 编号 | 文献 | 方向 | 阅读程度 |
| --- | --- | --- | --- |
| LB-01 | P. Cousot, R. Cousot, [Abstract Interpretation: A Unified Lattice Model for Static Analysis of Programs by Construction or Approximation of Fixpoints](https://doi.org/10.1145/512950.512973), POPL 1977, 238–252 | 抽象解释 | 摘录 |
| LB-02 | P. Cousot, R. Cousot, [Systematic Design of Program Analysis Frameworks](https://doi.org/10.1145/567752.567778), POPL 1979, 269–282 | 抽象解释 | 摘录 |
| LB-03 | R. Giacobazzi, F. Ranzato, F. Scozzari, [Making Abstract Interpretations Complete](https://www.math.unipd.it/~ranzato/papers/jacm00.pdf), JACM 47(2), 361–416 | 抽象解释 | 全文 |
| LB-04 | F. Ranzato, F. Tapparo, [Generalized Strong Preservation by Abstract Interpretation](https://arxiv.org/abs/cs/0401016), arXiv 稿；期刊版 J. Logic and Computation 17(1), 2007 | 抽象解释 | 全文 |
| LB-05 | R. Giacobazzi, F. Ranzato, F. Scozzari, [Making Abstract Domains Condensing](https://arxiv.org/abs/cs/0204016), arXiv 稿；期刊版 ACM TOCL 6(1), 2005 | 抽象解释 | 全文 |
| LB-06 | F. Ranzato, F. Tapparo, [Generalizing the Paige–Tarjan Algorithm by Abstract Interpretation](https://arxiv.org/abs/cs/0612120), arXiv 稿；期刊版 Information and Computation 206(5), 2008 | 抽象解释 | 全文 |
| LB-07 | R. Milner, [Fully Abstract Models of Typed λ-Calculi](https://doi.org/10.1016/0304-3975%2877%2990053-6), Theoretical Computer Science 4(1), 1–22 | 语义等价 | 书目 |
| LB-08 | P.-L. Curien, [Definability and Full Abstraction](https://doi.org/10.1016/j.entcs.2007.02.011), ENTCS 172, 301–310 | 语义等价 | 摘录 |
| LB-09 | A. Jeffrey, J. Rathke, [Java Jr.: Fully Abstract Trace Semantics for a Core Java Language](https://doi.org/10.1007/978-3-540-31987-0_29), ESOP 2005, LNCS 3444, 423–438 | 语义等价 | 摘录 |
| LB-10 | M. Clarkson, F. Schneider, [Hyperproperties](https://doi.org/10.3233/JCS-2009-0393), Journal of Computer Security 18(6), 1157–1210；CSF 2008 | 安全与三值 | 摘录 |
| LB-11 | M. Abadi, L. Lamport, [Conjoining Specifications](https://doi.org/10.1145/203095.201069), ACM TOPLAS 17(3), 507–535 | 合同 | 摘录 |
| LB-12 | M. Abadi, L. Lamport, [Composing Specifications](https://doi.org/10.1145/151646.151649), ACM TOPLAS 15(1), 73–132 | 合同 | 摘录 |
| LB-13 | S. Kastenbaum, B. Boyer, J.-P. Talpin, [A Mechanically Verified Theory of Contracts](https://arxiv.org/abs/2108.13647), arXiv 稿；ICTAC 2021 | 合同 | 摘录 |
| LB-14 | A. Benveniste 等, [Contracts for System Design](https://doi.org/10.1561/1000000053), Foundations and Trends in EDA 12(2–3), 124–400 | 合同 | 书目 |
| LB-15 | L. de Alfaro, T. Henzinger, [Interface Automata](https://doi.org/10.1145/503209.503226), ESEC/FSE 2001, 109–120 | 合同 | 书目 |
| LB-16 | C. Dimoulas, R. Findler, C. Flanagan, M. Felleisen, [Correct Blame for Contracts: No More Scapegoating](https://doi.org/10.1145/1926385.1926410), POPL 2011, 215–226 | 合同 | 摘录 |
| LB-17 | M. Dalai, R. Leonardi, [On Unique Decodability](https://arxiv.org/abs/0809.1043), arXiv 稿；IEEE Trans. Information Theory 54(11) | 编码与文法 | 全文 |
| LB-18 | J. Berstel, D. Perrin, C. Reutenauer, [Codes and Automata](https://doi.org/10.1017/CBO9781139195768), Cambridge University Press，第 3 章前缀码（107–176），第 5 章解码延迟（199–224） | 编码与文法 | 书目 |
| LB-19 | T. Ramananandro 等, [EverParse: Verified Secure Zero-Copy Parsers for Authenticated Message Formats](https://www.usenix.org/conference/usenixsecurity19/presentation/delignat-lavaud), USENIX Security 2019, 1465–1482 | 编码与文法 | 全文 |
| LB-20 | L. Libkin, [Certain Answers as Objects and Knowledge](https://doi.org/10.1016/j.artint.2015.11.004), Artificial Intelligence 232, 1–19；KR 2014 | 不完全信息 | 摘录 |
| LB-21 | T. Imieliński, W. Lipski, [Incomplete Information in Relational Databases](https://doi.org/10.1145/1634.1886), JACM 31(4), 761–791 | 不完全信息 | 摘录 |
| LB-22 | S. Abiteboul, P. Kanellakis, G. Grahne, [On the Representation and Querying of Sets of Possible Worlds](https://doi.org/10.1016/0304-3975%2851%2990007-2), Theoretical Computer Science 78(1), 159–187；SIGMOD 1987 | 不完全信息 | 摘录 |
| LB-23 | T. Eiter, G. Gottlob, [The Complexity of Logic-Based Abduction](https://doi.org/10.1145/200836.200838), JACM 42(1), 3–42；STACS 1993 | 不完全信息 | 摘录 |
| LB-24 | A. Nash, L. Segoufin, V. Vianu, [Views and Queries: Determinacy and Rewriting](https://doi.org/10.1145/1806907.1806913), ACM TODS 35(3), 第 21 篇 | 信息与核 | 摘录 |
| LB-25 | Z. Pawlak, [Rough Sets](https://doi.org/10.1007/BF01001956), Int. J. Computer and Information Sciences 11(5), 341–356 | 信息与核 | 摘录 |
| LB-26 | G. Bruns, P. Godefroid, [Generalized Model Checking: Reasoning about Partial State Spaces](https://doi.org/10.1007/3-540-44618-4_14), CONCUR 2000, LNCS 1877, 168–182 | 安全与三值 | 摘录 |
| LB-27 | A. Nerode, [Linear Automaton Transformations](https://doi.org/10.1090/S0002-9939-1958-0135681-9), Proc. AMS 9(4), 541–544 | 信息与核 | 书目 |
| LB-28 | A. Yao, [Some Complexity Questions Related to Distributive Computing](https://doi.org/10.1145/800135.804414), STOC 1979, 209–213 | 信息与核 | 书目 |
| LB-29 | Alpay & Alpay, [Layer Order Semantics](https://arxiv.org/abs/2606.10649), arXiv 稿，2026 年 6 月 | HTTP 相关工作 | 全文 |
| LB-30 | peterk（GitHub 仓库）, [ironhttp](https://github.com/peterk/ironhttp), 软件仓库，Verus 证明 | HTTP 相关工作 | 摘录 |
| LB-31 | keithadler（GitHub 仓库）, [lean-http1](https://github.com/keithadler/lean-http1), 软件仓库，Lean 证明 | HTTP 相关工作 | 摘录 |
| LB-32 | quinneydavid（GitHub 仓库）, [exunique](https://github.com/quinneydavid/exunique), 软件仓库 | HTTP 相关工作 | 摘录 |
| LB-33 | R. Giacobazzi, F. Ranzato, [Completeness in Abstract Interpretation: A Domain Perspective](https://doi.org/10.1007/BFb0000474), AMAST 1997, LNCS 1349, 231–245 | 抽象解释 | 全文 |
| LB-34 | R. Giacobazzi, F. Ranzato, [Incompleteness of States w.r.t. Traces in Model Checking](https://arxiv.org/abs/cs/0404048), arXiv 稿 v2；期刊版 Information and Computation 204(3), 2006 | 抽象解释 | 全文 |

## 12. 局限

- 检索是定向的，在一天内完成，没有使用 Web of Science、Scopus 等数据库，没有追踪引用。它能支持「某结论已知」，不能支持「某结论没有先例」。
- Giacobazzi–Ranzato–Scozzari 2000 读的是作者主页上的稿本，编号以它为准，没有与出版版逐页核对。
- 摘录阅读的来源，定理编号可能与正式出版版本不同。
- 三个 HTTP 形式化仓库在本轮只读了 README；[`lr-v2.md`](lr-v2.md) 第 8 节另查到一个结论更接近的已验证解析器；ironhttp 的先后没有核对；Proven-Commons/http 的一个相关 PR 没有读到。
- 创新等级是单人判断，没有独立评审。
- 检查脚本核对引用与登记的一致性，不核对数学解读是否正确。

## 13. 复现

`make check-lr` 运行 `scripts/check_lr.py` 与它的测试；`theories/LRCorr.v`、`theories/LRServe.v` 随 `dune build theories` 编译。
