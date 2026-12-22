# MT-III-C：SD 1.0 的语义忠实性（MT71–MT80）

本阶段回答第二个基础问题：**在什么数学意义上，SD 1.0 忠实表达了独立确定的请求走私安全目标？**

分工：
- MT 负责数学语义、性质充分性与定理强度。
- 公开历史材料上的外部解释能力评价由 EVAL 负责，本文只给出 EVAL 结论能够支持的数学主张边界（MT79）。

新增文件：
- `theories/MTSemAdequacy.v`：基础文件，不含 HTTP、SD、DA 名称。内容是 MT72 与 MT74–MT79 的一般定理。
- `theories/MTSDAssess.v`：实例文件。把已有的 SD、DA、MT-III-B 结论放进上述分层。它不对 SD 证明新事实，每条定理都是已有命名结论的推论。

**不修改 SD、DA、ES、INV、EV、Profile v2/v3 的任何定义，不修改 README。** 没有 `Admitted`，没有新的全局公理。

本文的每条结论都标注五种状态之一（PROVED、DISPROVED、CONDITIONAL、OPEN、NOT COMPARABLE），并标注证据来源（ROCQ、AUDIT、REVIEW、EXTERNAL、MIXED，见 [`mt-v7.md`](mt-v7.md) 第 3 节）。

## 0. 结论

1. **SD 1.0 不是「请求走私」的唯一忠实定义，而是若干独立标准中的一部分的忠实定义。**
   - 相对 `DADefs.DToken`（来源真实且起始标记唯一），SD 在全部跳上忠实，没有前提（`MTSDAssess.sd_dtoken_faithful`）。
   - 相对 `DADefs.DAuth`，SD 在写方两两覆盖（`PairCover`）的跳上忠实（`MTSDAssess.sd_dauth_faithful`）。
   - 相对文献读法 `MTBridge.NoReading`，可靠性要求写方 `WellAnchored`，完备性要求排中律作为前提。
   - 相对 HTTP 提交基准，SD 只对计数完整性可靠，而且不完备（`MTSDAssess.sd_count_sound`、`MTSDAssess.sd_count_not_complete`）；对语义完整性既不可靠也不完备（`MTSDAssess.sd_sem_neither`）。
2. **一个固定的安全定义不能同时忠实于语义不同的两个标准（MT77）。**
   - 两个标准都与同一谓词一致时，它们在研究域上相互等价（`MTSemAdequacy.faithful_unique`）。
   - 一个区分两者的点，就构造性地排除了同时忠实（`MTSemAdequacy.faithful_excl`）。
   - 实例一：SD 同时忠实于 `DToken` 与 `DAuth`，所以二者在 `PairCover` 跳上等价（`MTSDAssess.dtoken_dauth_agree`），这是一个由忠实性推出的新等价，没有直接证明。
   - 实例二：缓冲式后端上，计数完整性与视图对应在一个可达运行上不同，所以**任何**载体谓词，包括 SD，都不能同时忠实于二者（`MTSDAssess.no_count_view_faithful`）。
3. **三种完备性互不替代（MT72）。**
   - 内部分类完备：违反谓词恰好是命名类的并。SD 的 `BoundaryViolation` 在写方锚定、并以排中律为前提时，恰好是三种文献读法的并（`MTSDAssess.sd_internal`）。
   - 语义完备：相对一个独立标准，标准成立推出 SD 安全。
   - 外部覆盖：与带标签的有限样本一致。
   - 一般结论：内部穷尽推不出语义完备（`MTSemAdequacy.exhaustive_not_complete`），语义完备推不出内部穷尽（`MTSemAdequacy.complete_not_exhaustive`），研究域未被样本覆盖时，有限样本一致推不出忠实（`MTSemAdequacy.sample_not_faithful`）。
4. **忠实性分阶段，每个阶段有两个方向（MT74–MT75）。**
   - 执行标准 → 观察标准 → 载体标准 → SD 谓词，三个阶段的可靠方向组合成整体可靠，完备方向组合成整体完备（`MTSemAdequacy.compose_sound`、`MTSemAdequacy.compose_complete`）。
   - 只要有一个阶段只有可靠方向，整体就可以只可靠而不完备（`MTSemAdequacy.one_way_stage`）。
   - 从违反方向回推安全方向，对一切命题恰好需要双重否定消去（复用 `MTAdequacy.contra_dne`）。
5. **忠实性推出性质充分性（MT76）。**
   - 一个标准若与载体上的某个谓词一致，它就对载体映射观察充分（`MTSemAdequacy.faithful_suff`）。
   - 反过来，一个对载体映射不充分的标准，在这个载体上没有任何忠实的定义（`MTSemAdequacy.not_suff_no_faithful`）。
   - 这把 MT-III-C 接回 MT-III-B2：载体选择先决定能表达哪些标准，SD 谓词的选择只在可表达的标准之间进行。
6. **研究域（MT78）。**
   - 忠实性对子域保持（`MTSemAdequacy.faithful_sub`），可以在并上粘合（`MTSemAdequacy.faithful_union`），不能从子域推回全域（`MTSemAdequacy.sub_not_sup`）。
   - 在某个子域上两个标准都恒真时，它们在那里等价，但这不说明它们含义相同（`MTSemAdequacy.vacuous_equiv`）。因此任何子域上的忠实性报告都要同时报告标准在该子域上是否有区分力（`MTSemAdequacy.Discriminating`）。

## 1. MT71：SD 1.0 主张清单

| 主张 | Rocq | 前提 | 状态（证据） |
| --- | --- | --- | --- |
| 一跳走私定义为 ¬`HopSI` ∨ ¬`Exclusive` | `SDAudit.BoundaryViolation` | — | 定义，不是主张 |
| 无走私等价于各跳边界完整与排他 | `SDCore.no_smuggling_iff` | — | PROVED（ROCQ） |
| 保守扩展：良构 H1 跳上与冻结的 K3 定义等价 | `SDConsolidate.h1_msg_boundary` | `UWF`、`DWF`、`InRange` | CONDITIONAL（ROCQ） |
| 链级保守扩展 | `SDCore.h1_smuggling_chain` | 良构 H1 链 | CONDITIONAL（ROCQ） |
| 边界违反推出请求完整性违反 | `SDAudit.boundary_not_integrity` | — | PROVED（ROCQ） |
| 走私是请求完整性违反的真子类 | `SDConsolidate.corruption_strict` | 有限模型 | PROVED（ROCQ） |
| 请求完整性的三项最小形式 | `SDConsolidate.ri_general`、`SDConsolidate.ri_anchored` | 最小性只针对选定的性质 | CONDITIONAL（ROCQ） |
| 内容保持分三级，规范化与字段语义互不蕴含 | `SDConsolidate.norm_not_sem`、`SDConsolidate.sem_not_norm` | — | PROVED（ROCQ） |
| 链级局部条件与端到端条件互不蕴含 | `SDChainInt.e2e_not_local`、`SDChainInt.local_not_e2e` | — | PROVED（ROCQ） |
| 生命周期保证要另加 | `SDCore.ci3_not_life`、`SDCore.life_not_ci3` | — | PROVED（ROCQ） |
| 具体 H2/H3 联合执行无链级走私 | `SDCoreJoint.h2_joint_full`、`SDCoreJoint.h3_joint_full` | 读写契约，中间节点与后端的 `HopSpec` | CONDITIONAL（ROCQ + 外部义务） |
| 内部分类：违反 = 三种文献读法的并 | `MTSDAssess.sd_internal` | 写方 `WellAnchored`；排中律作前提 | CONDITIONAL（ROCQ） |
| 相对 `DToken` 忠实 | `MTSDAssess.sd_dtoken_faithful` | — | PROVED（ROCQ） |
| 相对 `DAuth` 忠实 | `MTSDAssess.sd_dauth_faithful` | `PairCover` | CONDITIONAL（ROCQ） |
| 相对文献读法可靠 / 完备 | `MTBridge.sd_v10_readings_sound`、`MTBridge.sd_v10_readings_complete` | `WellAnchored` / 排中律 | CONDITIONAL（ROCQ） |
| 相对计数完整性可靠，不完备 | `MTSDAssess.sd_count_sound`、`MTSDAssess.sd_count_not_complete` | 缓冲式后端 | PROVED / DISPROVED（ROCQ） |
| 相对语义完整性既不可靠也不完备 | `MTSDAssess.sd_sem_neither` | 缓冲式后端 | DISPROVED（ROCQ） |
| 是现实中一切被称为走私的现象的完整刻画 | — | — | OPEN（EXTERNAL），仓库明确不主张 |
| ¬`Exclusive` 有外部文献支持 | — | — | OPEN（EXTERNAL）：见 [`da-external-v2.md`](da-external-v2.md)，目前无文献支持 |

## 2. MT72：三种完备性

| 层次 | 形式 | SD 1.0 的结论 | 能支持的主张 |
| --- | --- | --- | --- |
| 内部分类完备 | `Exhaustive WF V Vs`：在良构点上，违反恰好是命名类的并 | `MTSDAssess.sd_internal`：CONDITIONAL（写方锚定；排中律作前提） | 定义内部的分类是穷尽的 |
| 语义完备 | `Complete W alpha S Q`：标准成立推出安全谓词成立 | 相对 `DToken` 无条件；相对 `DAuth` 需 `PairCover`；相对计数完整性不成立 | SD 与一个指定的独立标准适用范围相同（与可靠方向合起来） |
| 外部覆盖 | `SampleAgree`：与有限的带标签样本一致 | 由 EVAL 管理 | 指定材料范围内的解释一致性 |

三者互不替代，有一般证明：
- `MTSemAdequacy.exhaustive_not_complete`：违反谓词恰好是它唯一的命名类，安全谓词却对「总是安全」这个标准不完备。
- `MTSemAdequacy.complete_not_exhaustive`：谓词对自己的标准忠实，命名类列表却是空的。
- `MTSemAdequacy.sample_not_faithful`：对任何有限样本列表，只要研究域中有一个点不在列表里，就存在一个标准，在每个样本上与谓词一致，但在研究域上不忠实。

## 3. MT73：独立标准的来源

| 候选标准 | 原始来源 | 数学对象 | 规范选择 | 已证对应 | 未证前提 | 适合作独立基准？ |
| --- | --- | --- | --- | --- | --- | --- |
| `DADefs.DAuth` | 来源真实与授权唯一（安全工程中的认证原则） | SD 载体上的跳 | 「授权」读作写方报文的锚点与足迹 | `MTSDAssess.sd_dauth_faithful`（`PairCover`） | 共享载体本身是建模选择 | CONDITIONAL（REVIEW）：与 SD 共用载体，独立的只是谓词 |
| `DADefs.DToken` | 起始标记的来源真实与一次使用 | SD 载体上的跳 | 起始标记读作锚点 | `MTSDAssess.sd_dtoken_faithful`（无前提） | 同上 | CONDITIONAL（REVIEW）：与 SD 数学等价、共享载体；能否作独立证据取决于规范来源审查 |
| `MTBridge.NoReading` | RFC 9112 §11.2、PortSwigger、T-Reqs、Gudifu 的读法 | SD 载体上的三种读法 | 文献概念到 `Hidden`、`Overread`、`DupRead` 的转述 | 可靠需 `WellAnchored`，完备需排中律 | 转述是否代表作者原意 | CONDITIONAL（REVIEW + EXTERNAL） |
| `MTBaseline.CountIntegrity` | 「不提交多于收到的请求」 | 缓冲式后端的可达运行 | 计数而非内容 | SD 可靠、不完备 | 规范条文未引用 | 适合，但较弱：只能检验 SD 的可靠方向 |
| `MTBaseline.CommitCorrespondence` | 前端转发视图 `ReqFwd.faithful` | 同上 | 方法、目标、内容的顺序对应 | 与 SD 互不蕴含；不是载体性质 | 视图是否为规范 | 适合，用来说明 SD 不刻画请求内容 |
| `MTBaseline.SemanticIntegrity` | RFC 字段值规范化（`SpRun`） | 同上 | SP 等价的人工解读 | 与 SD 互不蕴含 | RFC 解读 | 适合，同上 |
| `SDAudit.RequestIntegrity` | SD 分支自己的请求完整性理论 | 首跳与末跳的跳、提交与策略 | 与 SD 由同一分支提出 | 走私是其违反的真子类（`SDConsolidate.corruption_strict`） | — | 不适合作独立基准：同源，见 MT68 的源码独立 |
| PES `PESJoint.Attr` / `PESSys.GuarE` | 执行层归属与外部观察保证 | 联合执行状态；写方观察 | 执行层与外部观察的区分 | PES 分支内的对应 | 与 SD 载体的映射 | NOT COMPARABLE：属于另一研究对象（执行），作为 MT-III-C 的阶段一而非标准 |

候选性质都不默认是「请求走私」的同义定义。关于 `DToken` 要分开四个判断（MT-F26）。数学等价本身不能说明两个定义的制定过程缺少独立性。

| 判断 | 依据 |
| --- | --- |
| `DToken` 与 SD 数学等价 | Rocq 定理（`MTSDAssess.sd_dtoken_faithful`） |
| 二者共享载体 | 定义依赖与数学结构 |
| 二者规范来源是否独立 | 历史与规范来源审查（REVIEW） |
| 二者能否作为独立证据 | 独立性评价；本文未完成（OPEN） |

## 4. MT74–MT76：分阶段的忠实性

记执行为 `t`，观察为 `β t`，载体为 `α (β t)`。四个谓词依次是执行标准 `Q_T`、观察标准 `Q_O`、载体标准 `Q_A`、SD 谓词 `S`。

| 阶段 | 可靠方向 | 完备方向 | 已有结果 |
| --- | --- | --- | --- |
| 执行 ↔ 观察 | `Q_O (β t) → Q_T t` | `Q_T t → Q_O (β t)` | 缓冲式后端：`MTHttpCrit.buf_commit_sufficient`（观察充分） |
| 观察 ↔ 载体 | `Q_A (α (β t)) → Q_O (β t)` | 反方向 | `MTSDCarrier.carrier_factor`（读取器合同下）；合同外 `MTSDCarrier.reader_hidden` |
| 载体 ↔ SD | `S → Q_A` | `Q_A → S` | 相对 `DToken`、`DAuth`、读法，见第 1 节 |

- `MTSemAdequacy.compose_faithful`：两组方向都成立时，整体忠实。
- `MTSemAdequacy.one_way_stage`：一个阶段只有可靠方向时，整体可以只可靠。
- `MTSemAdequacy.viol_from_sound`：可靠方向构造性地给出「标准违反 ⇒ 载体违反」。从违反方向回推安全方向，对一切命题需要双重否定消去（`MTAdequacy.contra_dne`）。

**迁移（MT76）。**
- `MTSemAdequacy.faithful_reencode`：在另一个载体上判决相同，忠实性就迁移过去。
- `MTSemAdequacy.faithful_refine`：原载体经更细的载体分解时，忠实性迁移到更细的载体。
- `MTSemAdequacy.faithful_suff`、`MTSemAdequacy.not_suff_no_faithful`：忠实推出观察充分。`MTBaseline.view_not_on_carrier`（两个模型的并上没有判定视图对应的载体谓词）因此说明：在缓冲式后端的 SD 载体上，没有任何谓词忠实于视图对应。
- `MTSemAdequacy.adequate_pointwise`：MT07 的 `Adequate` 就是可达观察上的 `Faithful`。

## 5. MT77：不同标准下的忠实性

| 定理 | 内容 | 状态 |
| --- | --- | --- |
| `MTSemAdequacy.faithful_unique` | 同时忠实于两个标准，推出二者在研究域上等价 | PROVED |
| `MTSemAdequacy.faithful_excl` | 一个区分两个标准的点排除同时忠实 | PROVED（构造性） |
| `MTSemAdequacy.sound_weaken`、`MTSemAdequacy.complete_strengthen` | 可靠性传给更弱的标准，完备性传给更强的标准 | PROVED |
| `MTSemAdequacy.between` | 忠实谓词对更强标准完备，对更弱标准可靠 | PROVED |
| `MTSDAssess.dtoken_dauth_agree` | `DToken` 与 `DAuth` 在 `PairCover` 跳上等价 | PROVED（由忠实性推出） |
| `MTSDAssess.no_count_view_faithful` | 任何载体谓词都不能同时忠实于计数完整性与视图对应 | DISPROVED（同时忠实） |

强弱标准各自能支持的主张：
- 若 SD 忠实于某个标准 `Q`，它对每个蕴含 `Q` 的标准完备，对每个被 `Q` 蕴含的标准可靠（`MTSemAdequacy.between`）。
- 严格更强（研究域中有一点满足 `Q` 而不满足该标准）时，对它完备且不可靠（`MTSemAdequacy.strictly_stronger`）。
- 严格更弱（研究域中有一点满足该标准而不满足 `Q`）时，对它可靠且不完备（`MTSemAdequacy.strictly_weaker`）。
- 与 `Q` 等价的标准上同样忠实（`MTSemAdequacy.equiv_faithful`）。
- 计数完整性比视图对应弱。SD 对计数可靠，所以「SD 安全保证不多提交请求」成立。但 SD 对计数不完备，所以「不多提交就是 SD 安全」不成立。

## 6. MT78：研究域敏感性

| 定理 | 内容 | 状态 |
| --- | --- | --- |
| `MTSemAdequacy.faithful_sub` | 全域忠实推出子域忠实 | PROVED |
| `MTSemAdequacy.faithful_union` | 两个域上分别忠实推出并上忠实（反方向的附加条件） | PROVED |
| `MTSemAdequacy.sub_not_sup` | 子域忠实推不出全域忠实 | DISPROVED |
| `MTSemAdequacy.vacuous_faithful` | 标准与谓词都恒真时平凡忠实 | PROVED |
| `MTSemAdequacy.vacuous_equiv` | 两个标准在子域上都恒真而等价，在全域上不等价 | PROVED |

报告要求：任何子域上的忠实性结论都同时给出该子域上标准的区分力（`MTSemAdequacy.Discriminating`）。例如 `MTBaseline.h1_instance` 只是一个运行上的贯通，不构成区分力。

## 7. MT79：证据与主张强度

| 已有证据 | 能支持的结论 | 不能支持的结论 | 一般定理 |
| --- | --- | --- | --- |
| 定义内部穷尽定理 | 内部分类完备 | 相对独立标准的完备 | `MTSemAdequacy.exhaustive_not_complete` |
| 独立标准双向等价 | 指定研究域上的语义忠实 | 其他标准下的忠实；更大研究域上的忠实 | `MTSemAdequacy.faithful_excl`、`MTSemAdequacy.sub_not_sup` |
| 单向安全迁移 | 指定方向的安全保证 | 反方向 | `MTSemAdequacy.one_way_stage` |
| 有限历史材料评价（EVAL） | 指定材料范围内的解释一致性 | 普遍完备性 | `MTSemAdequacy.sample_not_faithful` |
| 独立评价者一致（EVAL） | 评价过程的可重复性 | 评价标准本身的正确性；评价者是否真正独立 | 一致程度可作数学或统计形式化（本文未做）；独立性与依据忠实性登记为 EXTERNAL |

**不从有限历史材料评价直接推出普遍完备性（MT-F23 更正）。**
- 研究域被样本完全覆盖时，样本一致就是忠实（`MTSemAdequacy.sample_cover_faithful`）；样本在研究域内时，忠实推出样本一致（`MTSemAdequacy.faithful_sample`）。
- 研究域中有一点不在样本内时，样本一致一般不足以推出忠实（`MTSemAdequacy.sample_not_faithful`）。反例中的标准是按样本构造的，所以它反驳的是这条推理规则，不能据此断言某个事先固定的外部标准在样本外失败。

## 8. MT80：SD 1.0 语义评价

1. **SD 1.0 已经严格证明了哪些内部性质？** 保守扩展（良构 H1 跳与链）、走私是请求完整性违反的真子类、请求完整性的三项形式、内容保持三级、链级局部与端到端条件互不蕴含、具体 H2/H3 联合执行无走私（在契约下）。内部分类完备在写方锚定且以排中律为前提时成立。
2. **它与哪些独立数学标准有已证对应？** `DToken`（无条件等价）；`DAuth`（`PairCover` 下等价）；文献读法（锚定下可靠，排中律下完备）；计数完整性（可靠）。
3. **哪些对应只在附加条件下成立？** `DAuth`（`PairCover`，且 `MTBridge.dauth_cover_needed` 说明不能去掉）；文献读法（`WellAnchored`、排中律）；观察到载体的映射（读取器合同）；具体执行无走私（读写契约与 `HopSpec`）。
4. **哪些独立标准与它不等价？** 计数完整性（SD 可靠、不完备）；视图对应与语义完整性（互不蕴含）；`SDAudit.RequestIntegrity`（SD 违反是其违反的真子类）。
5. **哪些结论依赖人工规范选择？** 共享载体（锚点与足迹）；文献概念到三种读法的转述；`req_sim` 的 RFC 解读；前端转发视图作为规范；`DAuth` 中「授权」的读法。
6. **EVAL 的外部证据能进一步支持什么？** 指定材料范围内的解释一致性，以及评价过程的可重复性。它不能支持普遍完备性，也不能替代第 2、3 问中的数学对应。
7. **哪些关于现实 HTTP 请求走私的普遍主张不成立或尚未建立？**
   - 「SD 刻画了一切被称为走私的现象」：OPEN，仓库不主张。
   - 「SD 保证请求内容正确」：DISPROVED（`MTSDAssess.sd_sem_neither`）。
   - 「SD 等价于计数完整性」：DISPROVED（`MTSDAssess.sd_count_not_complete`）。
   - 「¬`Exclusive` 对应现实走私类别」：OPEN，无文献支持。
   - 「Profile v3 对目标走私性质观察充分」：OPEN，没有一般结论。

### 八维报告

| 维度 | 结论 | 状态（证据） |
| --- | --- | --- |
| Expressiveness | 忠实推出观察充分；载体先决定可表达的标准 | PROVED（ROCQ） |
| Adequacy | 相对 `DToken` 忠实；相对 `DAuth` 条件忠实；相对 HTTP 提交基准不忠实 | PROVED / CONDITIONAL / DISPROVED（ROCQ） |
| Soundness | 相对 `DAuth`、计数完整性可靠；相对文献读法在锚定下可靠 | PROVED / CONDITIONAL（ROCQ） |
| Completeness | 内部分类完备（排中律前提）；相对计数、语义不完备；三种完备性互不替代 | CONDITIONAL / DISPROVED（ROCQ） |
| Effectiveness | 本阶段未研究 | OPEN |
| Decidability | 本阶段未研究 | OPEN |
| External Validity | 有限样本不推出普遍忠实；文献读法的转述依赖人工审查 | PROVED（ROCQ）/ OPEN（EXTERNAL） |
| Limitations | 见下节 | — |

## 9. 范围、局限与后续

范围包括：
- 忠实性的一般分层理论；
- 已有 SD、DA、MT-III-B 结论的重新分类；
- 与 EVAL 的接口。

明确排除：
- 修改 SD 或任何冻结定义；
- 修改 README（首页主问题的调整由单独的 MT-R01 处理）；
- 历史案例评价（EVAL 负责）；
- 真实软件上的实验；
- 漏洞或 PoC。

局限：
- `MTSDAssess` 的 HTTP 实例只在缓冲式后端一个模型上。
- `DToken`、`DAuth`、`NoReading` 与 SD 共用载体：它们的独立性只在谓词层面，载体本身是共同的建模选择。
- 「适合作独立基准」一栏是 REVIEW 证据，不是机器证明。
- 有效性与可判定性没有在本阶段研究。

后续：

| 阶段 | 主题 |
| --- | --- |
| MT-III-D | 与 EVAL 结果对接：指定材料范围内的解释一致性 |
| MT-IV | 可判定性边界：`EffectiveUniform` 的严格性、HTTP 子研究域上的判定过程 |
| MT-V | 统一元理论 |
