# MT 最终报告：HTTP 安全形式化的候选无关评价框架（MT-FINAL，MT181–MT190）

本文总结元理论分支 MT，可以单独阅读。MT 研究一个问题：怎样精确地说「一套 HTTP Profile 与走私定义足够好」，以及这句话的哪些部分已经证明、哪些被否定、哪些没有答案。

MT 不设计 Profile，也不评价具体软件。它给出命题、关系与义务；候选、历史证据和实现验证由其他研究线提供。

## 0. 五个问题的回答

**1. 什么是 fv-http 当前的终极命题？** 是否存在一个事先准入的候选（抽象、Profile 组合的语义、走私定义、事实读取规则、判定器），在同一个良构的研究上下文里同时做到：把实现的执行连到抽象，表达指定的安全性质，与独立的走私标准一致，在覆盖必要组合的判定域上被正确判定，并对预先固定的历史案例给出足够比例的强解释。Rocq 形式是 `MTAdmit.ResearchGoal`。它与路线图中更早的终极命题不是同一个命题（第 2 节）。

**2. 哪些一般性数学关系已经获得机器证明？** 五组，见第 3 至 7 节。最重要的几条：

- 观察能表达一个性质，当且仅当观察相同的合法执行在该性质上真值相同（`MTSufficiency.obs_sufficient_iff`）。
- 抽象上的安全能迁移到实现，只需要单向的观察包含（`MTSystem.transfer_all_iff`）。
- 抽象充分、抽象值可判定、像有统一的精确列表，三者合起来给出系统级判定（`MTSynth.system_dec`）。
- 在读取由事实派生、且候选充分的前提下，强解释只取决于证据是否已定案（`MTAdmit.strong_derived`）。
- 判定为真推出实现安全；要反过来，恰好还需要 `Preserving`（`MTJoint.impl_guarantee`、`MTAdmit.preserving_exact_verdict`）。

**3. 哪些结论被严格反例否定？** 下列推理都不成立：

- 各项目标分别可满足，就能同时满足（`MTJoint.separate_not_joint`）。
- 定义在逻辑上有答案，就能在给定的计算模型里计算（`MTComput.mod_not_computable`）。
- 有正确的 Rocq 判定器，就有模型内的程序（`MTEval.diag_exists_not_model`）。
- 内部分类穷尽，就相对外部标准完备（`MTSemAdequacy.exhaustive_not_complete`）。
- 满足联合命题，判定就对实现完备（`MTEval.joint_not_preserving`）。
- 实现没有完整编码，联合命题就无法有模型内判定（`MTEval.joint_model_without_impl_code`）。

关于 HTTP 对象，已证否的是：抽象后端研究域 `H1` 可由 Profile 3.0 后端空间精确表达（`MTHttp.h1_not_expressive`）；端口观察跨读取器决定 SD 载体的边界性质（`MTSDCarrier.no_obs_decider`）；SD v1.0 对计数完整性或语义完整性完备（`MTSDAssess.sd_count_not_complete`、`MTSDAssess.sd_sem_neither`）。

**4. 固定候选 Profile v3 与 SD 1.0 已经证明了什么？** 单项结果，没有联合结果。SD 1.0 在任意一跳的载体上与独立写出的 `DToken` 等价，没有前提。Profile v3 后端空间精确表达 `H1` 的可表示子域，并对缓冲式后端给出端口观察上的表达。nginx 与 HAProxy 实现侧模型的组合，在列出的合同下单向地含于联合 Profile。第 8 节给出完整矩阵。

**5. 哪些问题仍然开放，分别需要什么类型的证据？** 联合命题对这个候选是 OPEN，候选本身也只装配了一部分。缺的证据分四类：数学对象与证明（公共抽象、判定域、判定器）；源码级证明（C 到模型）；经验评价（强解释、与历史事实的一致性）；外部审查（标准来源、事实记录）。逐项见第 9、10 节。

## 1. 最终研究基线（MT181）

本文的每条结论相对下列版本。基线之后的结果不计入。

| 对象 | 版本 | 指纹（SHA-256 前缀）或锚点 |
| --- | --- | --- |
| 仓库 | main `19c2d1d`，加上本报告的 PR | — |
| MT 的核心定义与陈述 | MT v1.0 | [`mt-v1-freeze.txt`](mt-v1-freeze.txt)，CI 核对 |
| Profile v3 | 冻结于 `73285fd` | `docs/p3-v3-frozen.txt`，`a3f1f107b737` |
| SD 1.0 | [`smuggling-core-v1.md`](smuggling-core-v1.md) | 接口指纹 `906c8e586a93` |
| PES 1.0 | `db62101` | `docs/pes-v1-frozen.txt`，`da5d8b2dca41` |
| PC v1.0 | `1bc3afe` | `docs/pc-evidence.tsv`，`aac7bcf10469` |
| ES、INV v1.0 | [`es-final.md`](es-final.md)、[`inv-final.md`](inv-final.md) | `93db7e676bad`、`49765be07839` |
| IL v1.0 | [`il-v19.md`](il-v19.md) | `docs/il-v1-freeze.txt`，`c4193a6d2e4a` |
| EV v1.0 | [`ev-v6.md`](ev-v6.md)，协议 v7 | `evidence/ev/freeze.json`，`d0c9985ef07b` |
| EVAL | 协议 v5；基准 `a322ea9`；轮次 `round-2b`、`round-3`、`round-4` | `evidence/eval/freeze.json`，`ec638a820f93` |
| IV | IV-I 与 IV-II-A（`116dc73`） | — |
| 工具链 | `flake.lock` 固定的 Rocq 9.3.0 与标准库；MT 不用外部库 | — |
| 实现版本 | nginx 1.31.10、HAProxy 3.5.0 | 源码审计见 PC |

相对 MT-V-C 的基线，新增的只有 EVAL-IV（协议 v5 与 `round-4`）和 CI 调整。IV-II-B 没有合并，不计入。

**各研究对象的定位。**

| 对象 | 定位 |
| --- | --- |
| Profile v2 | 历史研究成果，兼容性基线 |
| Profile v3 | 当前冻结候选，后续比较的基线 |
| SD 1.0 | 当前冻结的安全定义 |
| MT | 候选无关的数学评价框架 |
| EVAL | 独立的历史证据评价 |
| IV | 具体实现的符合性验证 |
| 后续候选 | 在统一评价标准下独立比较 |

**状态词。** PROVED、DISPROVED：命题或其否定有 Rocq 证明。CONDITIONAL：在列出的前提下已证。PARTIAL：只有一部分或只在子域上有结果。OPEN：既没有证明也没有否定，不表示不成立。

## 2. 两个终极命题与三层目标（MT182）

### 2.1 两个命题的对照

| | 原始终极命题（[`roadmap.md`](roadmap.md)） | 当前联合命题（[`research-goals.md`](research-goals.md)） |
| --- | --- | --- |
| Rocq 形式 | `MTCentral.CentralQuestion`；有效版本 `MTEffective.EffectiveCQ`；固定候选 `MTEffective.EffectiveCQFor` | `MTAdmit.ResearchGoal`；固定候选 `MTJoint.Joint` |
| 首次给出 | MT-I、MT-II（[`mt-v1.md`](mt-v1.md) 至 [`mt-v3.md`](mt-v3.md)） | MT-V（[`mt-v15.md`](mt-v15.md) 至 [`mt-v17.md`](mt-v17.md)） |
| 表达 | 每个实现有 Profile，在一切合法上下文中观察双向相等 | 指定性质族中每个性质由抽象值决定 |
| 充分 | 标准与 SD 在 Profile 组合的可达观察上一致 | 标准与 SD 在合法执行上一致 |
| 判定 | 任意有限合法组合 | 明确的判定域，必须覆盖指定的组合 |
| 历史解释 | 没有 | 强解释比例不低于阈值 $\tau$ |
| 候选范围 | 任意 Profile 空间 | 事先固定的准入类 |
| 已知强度 | 语义版本等价于每个合法实现组合安全或不安全（`MTSemanticStrength.cq_iff_logical`），没有计算内容；有效版本等价于原始输入上的可判定性（`MTEffective.effective_iff_raw`） | 不限准入类时，按答案构造的候选在列出的前提下满足它（`MTJoint.trivial_joint`） |
| 当前状态 | 一般 HTTP 研究域上 OPEN | Profile v3 加 SD 1.0 上 OPEN |

仓库里没有两者互推的定理，结论不能互相转用。`MTHttp.h1_not_expressive` 只否定前者在 `H1` 与该 Profile 空间上的表达项，不否定后者的任何一项。

### 2.2 三层目标

固定上下文 $X=(W,\mathcal Q,Q_s,\mathcal H,\tau,\mathrm{Req})$ 与候选 $c$。上下文先于候选给出；候选属于准入类；上下文要良构：某个必覆盖的组合有实际执行，案例集非空且无重复，阈值满足 $0<\tau\le 1$（`MTJoint.WellPosed`）。

**A. 语义目标。**

```math
\mathrm{SemanticGoal}(c)\equiv
\mathrm{Linked}(c)\land\mathrm{Expressive}_{\mathcal Q}(c)\land
\mathrm{Adequate}_{Q_s}(c)\land\mathrm{Explanatory}_{\mathcal H,\tau}(c)
```

这四项是 `MTJoint.Linked`、`MTJoint.Expressive`、`MTJoint.Adequate`、`MTJoint.Explanatory`。合取本身没有另设 Rocq 名字；再加上「必覆盖的组合都在判定域内」就是 `MTEval.JointBase`。

**B. 有效目标。**

```math
\mathrm{EffectiveGoal}(c)\equiv
\mathrm{SemanticGoal}(c)\land\mathrm{EffectiveDecision}_{\mathcal D,M,e}(c)
```

有效判定要求的内容，与现有三个 Rocq 版本的差别如下。

| 要求 | `MTJoint.Joint` | `MTEval.JointExists` | `MTEval.JointModel` |
| --- | --- | --- | --- |
| 明确的判定域 | 有（`dom`） | 有 | 有 |
| 判定域包含必覆盖对象 | 有 | 有 | 有 |
| 判定域非空 | 由良构与覆盖得到 | 同左 | 同左 |
| 统一判定程序 | 给定的 Rocq 函数 | 存在一个 Rocq 函数 | 模型 $M$ 中的一个程序 |
| 合法输入上停机且正确 | Rocq 函数总停机；正确性有 | 同左 | 有 |
| 输入表示 | 没有 | 没有 | 每个域内系统有代码（`MTAdmit.DomCovers`，只是存在） |
| 求代码的有效数据 | 没有 | 没有 | **没有**（`MTAdmit.EncData` 未要求） |
| 实现组合到代码的有效转换 | 没有 | 没有 | **没有** |
| 代码合法性可判定 | 没有 | 没有 | **没有** |
| $M$ 是标准计算模型 | — | — | **不要求**，$M$ 是参数 |

所以 `JointModel` 比 `EffectiveGoal` 弱。差距记为义务 J9a，没有写进现有定义。

**C. 实现层保证。**

```math
\mathrm{AbstractSafe}(C,\mathbf P)\Rightarrow\mathrm{ImplementationSafe}(C,\mathbf I)
```

与更强的

```math
\mathrm{AbstractSafe}(C,\mathbf P)\iff\mathrm{ImplementationSafe}(C,\mathbf I)
```

| 结论 | 前提 | 定理 |
| --- | --- | --- |
| 单向：抽象安全推出实现安全 | 观察包含 | `MTSystem.transfer_all_iff`（对全部抽象性质，充要） |
| 单向：判定为真推出实现安全 | `Linked`、`Adequate`、`Decides_dom`、组合必覆盖 | `MTJoint.impl_guarantee` |
| 双向：判定为真当且仅当实现安全 | 上一行，再加 `Preserving` | `MTAdmit.preserving_exact_verdict`（充要） |
| 双向的一个充分条件 | 抽象的每个观察都有实现执行 | `MTJoint.impl_exact`、`MTAdmit.exact_preserving` |

`Preserving` 说：实现安全时，它的 Profile 组合也安全。联合命题推不出它（`MTEval.joint_not_preserving`），所以联合命题只保证单向。

## 3. 表达能力（MT183）

「可表达」有两种意思。**精确表达**要求完整行为在一切合法上下文中对应。**性质表达**只要求抽象保留判断指定性质所需的信息。研究目标用的是后者。

| 关系 | 状态 | 依据 |
| --- | --- | --- |
| 有效可表达 ⇒ 函数可表达 ⇒ 精确可表达 | PROVED | `MTExpressiveness.effective_functional`、`MTExpressiveness.functional_expressive` |
| 精确可表达 ⇒ 函数可表达 | CONDITIONAL（排中律与函数选择） | `MTExpressiveness.expressive_functional_classical` |
| 载体可由观察恢复 ⇒ 载体上每个性质可由观察表达 | PROVED | `MTPropExpr.carrier_to_property` |
| 反过来，某个性质可表达 ⇒ 载体可恢复 | DISPROVED | `MTPropExpr.property_not_carrier` |
| 性质族可表达 ⇔ 有统一的抽象谓词 | PROVED | `MTPropExpr.uniform_iff_family` |
| 每个模型各自可表达 ⇒ 跨模型统一可表达 | DISPROVED | `MTPropExpr.per_model_not_uniform` |
| 细化观察保持充分 | PROVED | `MTSufficiency.refine_sufficient` |
| 精确可表达失败 ⇒ 性质表达失败 | 没有这样的定理；观察等价可以严格细于性质等价 | `MTPropExpr.strict_aq` |

## 4. 语义充分性与独立标准（MT184）

充分性分两个方向：可靠（SD 判安全，则标准判安全）与完备（标准判安全，则 SD 判安全）。标准必须独立于 SD 提出；直接读取标准的定义平凡地充分，不算回答（`MTCentral.id_expressive_adequate`）。

SD 1.0 相对各标准：

| 标准 | 域 | 可靠 | 完备 | 依据 | 标准的来源 |
| --- | --- | --- | --- | --- | --- |
| `DToken` | 任意一跳的载体 | PROVED | PROVED | `MTSDAssess.sd_dtoken_faithful` | 人工审查，J13 未完成 |
| `DAuth` | 写方成对覆盖的载体 | CONDITIONAL | CONDITIONAL | `MTSDAssess.sd_dauth_faithful`；条件不能去掉 `MTBridge.dauth_cover_needed` | 同上 |
| 计数完整性 | 缓冲式后端 | PROVED | DISPROVED | `MTSDAssess.sd_count_sound`、`MTSDAssess.sd_count_not_complete` | 规范来源见 [`mt-v6.md`](mt-v6.md) |
| 语义完整性 | 缓冲式后端 | DISPROVED | DISPROVED | `MTSDAssess.sd_sem_neither` | 同上 |
| 公开文献中的历史事实 | 46 个现象 | 没有可比较的数据 | 同左 | [`eval-v4.md`](eval-v4.md) | EVAL 基准 |

最后一行的含义：EVAL-IV 中，边界维 20 个外部判断里可比较的有 0 个，数目维 12 个里有 0 个，一致率无定义。这既不说明一致，也不说明不一致。9 个按来源描述写出的配置与 SD 的判定相合，但只说明定义按设计分类这些形状，不是独立证据。

不能互相代替的几件事：内部分类穷尽不等于外部完备；样本上一致不等于忠实（`MTSemAdequacy.sample_not_faithful`）；观察本身不充分时，任何抽象谓词都不忠实（`MTSemAdequacy.not_suff_no_faithful`）。

## 5. 可判定性（MT185）

### 5.1 三层

| 层 | 说的是什么 | 到下一层 |
| --- | --- | --- |
| 逻辑二选一 | 每个对象满足或不满足 | 没有给出过程；对全部性质要求布尔过程就得到排中律（`MTEffPres.uniform_all_lem`） |
| Rocq 构造性判定 | 有一个 Rocq 布尔函数 | 不保证在给定模型内（`MTComput.mod_not_computable`） |
| 模型内可计算 | 指定计算模型中有程序 | 反向成立：可计算给出 Rocq 判定数据（`MTComput.computable_data`） |

### 5.2 三类停机规约

合法域 $V$ 上的程序可以要求：处处停机且正确（`MTComput.Computable`）；处处停机，只在 $V$ 上正确（`MTSynth.TotalOn`）；只在 $V$ 上停机且正确（`MTRelDec.DecidesOn`）。前者依次推出后者，反向都有反例（`MTSynth.totalon_not_total`、`MTSynth.decideson_not_totalon`）。空的 $V$ 上最弱的规约平凡成立（`MTSynth.empty_domain_vacuous`），所以判定域必须非空。

### 5.3 有效表示

| 编码 | 全 `H1` 上 | 说明 |
| --- | --- | --- |
| 完整对象编码 | 已证没有（`MTHttpEff.h1_no_rawrep`） | 上下文含任意布尔函数；受限的 `H1E` 有编码（`MTHttpEff.h1e_rawrep`） |
| 等价类编码 | 已证没有（`MTHttpEff.h1_no_class_code`） | 组件的上下文等价类太多 |
| 性质相关编码 | OPEN | 没有研究 |

前两行都推不出性质不可判定。`MTEval.joint_model_without_impl_code` 是一个合成反例：实现没有完整编码，候选仍有模型内的判定，而且对每个实现双向正确。例子中的计算模型是只做整除检查的参考模型。

### 5.4 否定结果的范围

本仓库**没有**标准计算模型下的不可判定性定理，也没有任何 HTTP 性质的不可判定性定理。否定结果只有三种：相对参考模型没有程序；某个条件不足以推出判定；对一切实例成立会推出经典原则。

## 6. 解释能力（MT186）

| 概念 | 含义 |
| --- | --- |
| 定案（`MTAdmit.Settled`） | 有独立结论，且所有符合事实的合法执行都支持它。只说证据，不涉及候选 |
| 强解释（`MTJoint.Strong`） | 符合事实的每个抽象解释都支持结论，且至少有一个解释 |
| 强评价（`MTAdmit.StrongE`） | 评价程序对每个解释都给出与结论一致的确定结果 |

| 关系 | 无前提时 | 成立所需的前提 |
| --- | --- | --- |
| 定案 ⇒ 强解释 | DISPROVED（`MTEval.settled_not_strong`） | 读取由事实派生，且候选充分（`MTAdmit.strong_derived`） |
| 强解释 ⇒ 定案 | DISPROVED（`MTEval.strong_not_settled`） | 同上 |
| 强评价 ⇒ 强解释 | DISPROVED（`MTEval.strongE_not_strong`） | 评价可靠（`MTAdmit.strongE_strong`） |
| 强解释 ⇒ 强评价 | DISPROVED（`MTEval.settled_strong_unknown`） | 评价可靠，且每个解释都有确定结果（`MTAdmit.strong_strongE`） |

- **候选独立性。** 两个候选都充分、读取都由同一事实语义派生时，它们对同一案例的强解释相同（`MTAdmit.derived_strong_independent`）。此时解释比例衡量证据，不衡量候选。
- **解释不推出充分。** 丢掉全部信息的抽象可以解释全部案例而不充分（`MTJoint.coarse_explains`）。
- **查表。** 固定读取规则不能单独挡住按事实查答案的候选（`MTAdmit.oracle_passes`）；准入类还需要审查定义的依赖。

**历史评价的限制。** EVAL 的主分母是 46 个现象。34 至 36 个可归入已有类别，14 个有形式描述，3 个达到三项表示判据，0 条登记定理严格蕴含历史主张。这些等级都不是 `MTJoint.Strong`，两者的对应没有定义。强解释覆盖率从未计算。这些数字不给出 Profile v3 表达能力的上限。

## 7. 联合命题与实现保证（MT187）

`Joint`（给定判定器）⇒ `JointExists`（存在判定器）：PROVED，且 `JointExists` 恰好等于换上某个判定器后的 `Joint`（`MTEval.joint_exists_iff`）。`JointExists` 推不出模型内有程序（`MTEval.diag_exists_not_model`）。同一个对角实例满足 `Joint`（`MTAdmit.diag_joint`），所以 `Joint` 也推不出 `JointModel`。反方向没有定理。

- **分别不等于联合。** 四项目标各有候选满足（每次都同时满足 `Linked`），仍可以没有候选同时满足全部（`MTJoint.separate_not_joint`）。
- **准入类影响答案。** 扩大准入类保持存在性（`MTEval.jointin_mono`），缩小则可能失去它（`MTEval.admission_changes_joint`）。不限制时，按答案构造的候选在 `MTJoint.trivial_joint` 的前提下总能成功，所以准入类必须先于案例固定。
- **目标读取的字段不同。** 判定不读 `alpha`（`MTEval.dep_decides_dom_alpha`），解释不直接读 `alpha`（`MTEval.dep_explanatory_alpha`），表达不读 `sd`（`MTEval.dep_expressive_sd`）。

## 8. 固定候选 Profile v3 加 SD 1.0（MT188）

### 8.1 装配状态

装配状态说对象是否给出，与命题是否成立无关。INSTANTIATED：已给出。PARTIALLY_INSTANTIATED：给出一部分，或只在子域上给出。NOT_INSTANTIATED：没有对象。

| 字段 | 装配状态 | 现有对象 | 还缺 |
| --- | --- | --- | --- |
| 候选 `sd` | INSTANTIATED | `MTSDCarrier.SDsafe` | — |
| 候选 `Abs` | PARTIALLY_INSTANTIATED | P3 的观察序列；SD 的单跳载体 | 两者是不同类型，要一个公共的 |
| 候选 `alpha` | PARTIALLY_INSTANTIATED | 缓冲式后端：`MTSDCarrier.alphaX`；合同内由观察得到：`MTSDCarrier.alphaO` | 前端、多组件与跨读取器的情形 |
| 候选 `Sys`、`sem` | PARTIALLY_INSTANTIATED | P3 的过程与二元组合、轨迹集合 | 一般拓扑；观察值换成公共的 `Abs` |
| 候选 `rep` | PARTIALLY_INSTANTIATED | 后端子域与两组件实例上的对应关系 | 对研究域中每个组合的函数 |
| 候选 `read` | NOT_INSTANTIATED | — | 从事实到抽象解释的规则 |
| 候选 `dom` | NOT_INSTANTIATED | P3 的合约范围，不是判定域 | 非空、覆盖必要组合的域 |
| 候选 `dec` | NOT_INSTANTIATED | — | 判定函数，或其不存在的证明 |
| 上下文 `Ex`、`Wd`、`IC`、`impl` | PARTIALLY_INSTANTIATED | `MTHttp.H1` 及其子域 | 目标研究域的最终选择 |
| 上下文 `Qf`、`std` | PARTIALLY_INSTANTIATED | `DToken`、`DAuth`、三个 HTTP 提交基准 | 固定一族，指定一个标准 |
| 上下文 `history`、`facts`、`Known`、`answer` | PARTIALLY_INSTANTIATED | EVAL 基准，46 个主现象 | 编码成 Rocq 对象 |
| 上下文 `Req`、`tau` | NOT_INSTANTIATED | — | 必覆盖的组合；阈值 |
| **候选整体** | **PARTIALLY_INSTANTIATED** | | |

| 问题 | 状态 |
| --- | --- |
| 一般联合命题能否形式化 | 已完成：`MTJoint.Joint`、`MTAdmit.ResearchGoal` |
| 不受约束的候选类能否有平凡解 | CONDITIONAL：`MTJoint.trivial_joint` |
| 固定候选是否已完整装配为 `Candidate` | 没有：PARTIALLY_INSTANTIATED |
| 固定候选是否满足四项目标 | OPEN |

因为装配没有完成，「Profile v3 加 SD 1.0 满足 `Joint`」目前还不是一条具体的 Rocq 陈述。

### 8.2 结论矩阵

| 目标 | 主张 | 候选部分 | 研究域 | 证据 | 结论 |
| --- | --- | --- | --- | --- | --- |
| 精确表达 | 全 `H1` | Profile v3 后端空间 | 域内全部抽象后端 | ROCQ `MTHttp.h1_not_expressive` | DISPROVED |
| 精确表达 | 可表示子域，且最大 | 同上 | `H1X` | ROCQ `MTHttpCompose.h1x_expressive`、`MTHttpCompose.h1x_maximal` | PROVED；域按「有对应 Profile」定义 |
| 性质表达 | 提交类性质由端口观察决定 | 端口观察 | 固定读取器的缓冲式后端 | ROCQ `MTHttpCrit.buf_commit_sufficient` | PROVED |
| 性质表达 | 端口观察跨读取器决定 `HopSI` | 端口观察 | 两个读取器 | ROCQ `MTSDCarrier.no_obs_decider` | DISPROVED |
| 性质表达 | SD 载体跨读取器决定请求内容的对应 | SD 载体 | 两个读取器 | ROCQ `MTBaseline.view_not_on_carrier` | DISPROVED |
| 性质表达 | 载体由端口观察决定 | 端口观察 | 读取器忠实、稳定、消息终点忠实 | ROCQ `MTSDCarrier.carrier_factor` | CONDITIONAL；合同内每条执行都已安全（`MTSDCarrier.contract_sdsafe`） |
| 性质表达 | 目标性质族 | — | 未固定 | — | OPEN |
| 充分 | 相对 `DToken` | SD 1.0 | 任意一跳的载体 | ROCQ `MTSDAssess.sd_dtoken_faithful` | 载体层 PROVED；执行层 OPEN |
| 充分 | 与历史事实一致 | SD 1.0 | 46 个现象 | EMPIRICAL [`eval-v4.md`](eval-v4.md) | OPEN：可比较 0 个 |
| 连接 | HAProxy 实现侧模型含于后端 Profile | Profile v3 | 登记的环境 | ROCQ `MTHttpHap.hap_p3` | CONDITIONAL，单向 |
| 连接 | nginx 与 HAProxy 实现侧模型的组合含于联合 Profile | Profile v3 | 登记的环境与配置 | ROCQ `PCFinal.pcf_p3o45` | CONDITIONAL，单向 |
| 连接 | C 程序符合实现侧模型 | — | 登记的配置 | ROCQ、AUDIT、EMPIRICAL [`pc-statements.md`](pc-statements.md) | OPEN |
| 判定 | 单条写出属于持久互操作语言 | RFC Profile 族 | 单条写出 | ROCQ `ILProfile.ilp_dec_ok` | PROVED；判定的是消息，不是组合 |
| 判定 | 非空组合域上的统一判定器 | 固定候选 | 未固定 | — | OPEN |
| 解释 | 强解释比例不低于 $\tau$ | 固定候选 | 未固定 | — | OPEN |
| 联合 | 同时满足以上目标 | 固定候选 | 未固定 | — | OPEN |

这些行的观察与域不同，不能拼成联合结论。例如「提交类性质由端口观察决定」加「SD 在载体上与 `DToken` 等价」推不出任何执行层结论，因为一个用端口观察，一个用载体。

**关于更换 Profile。** 当前没有建立 Profile v3 在目标研究域上的一般不可能性结论。是否采用其他候选，还可以依据独立、预先规定的理论与经验评价标准决定，例如维护成本、定义的复杂程度、与独立标准的语义一致性、证明义务是否可管理、同一协议下可复现的比较、可理解性与外部有效性。Profile v3 继续作为冻结基线；MT 不判定它失败，也不设计下一个候选。

## 9. 联合义务 J1–J16 的最终状态

类别可以多重：CORE 是联合命题直接要求的；WELL-POSEDNESS 防止真空成立与循环论证；TRANSFER 把抽象保证迁移到实现；STRENGTHENING 是更强的保证；EVIDENCE 是外部有效性与经验评价。状态与依据的细节在 [`mt-v18.md`](mt-v18.md) 第 9 节。

| 编号 | 义务 | 类别 | 最终状态 | 缺的证据 | 承接 |
| --- | --- | --- | --- | --- | --- |
| J1 | 固定研究域、性质族、标准、案例集、阈值 | WELL-POSEDNESS、CORE | OPEN | 一份冻结的上下文 | 研究负责人；案例集由 EVAL |
| J2 | 固定准入类 | WELL-POSEDNESS | OPEN | 构造依赖的审查规则 | 研究负责人 |
| J3 | 一个 `alpha` 同时服务连接、表达与充分 | CORE | OPEN；合同内 CONDITIONAL | Rocq 构造与证明，或不可能性证明 | SD 与 P3 的接口 |
| J4 | 任意元数的 `Sys`、`sem` 与函数 `rep` | CORE（所需元数内）；任意元数与拓扑为 STRENGTHENING | PARTIAL | Rocq 定义与证明 | P3、PES |
| J5 | `Linked` | CORE、TRANSFER | CONDITIONAL（实现侧模型）；C 程序 OPEN | Rocq 证明 | PC、IV |
| J6 | `Expressive` | CORE | OPEN | Rocq 证明 | P3、PS |
| J7 | `Adequate` | CORE | 载体层 PROVED；执行层 OPEN | 依赖 J3 的 Rocq 证明 | SD、DA |
| J8 | 非空的判定域、编码、必覆盖组合 | CORE、WELL-POSEDNESS | OPEN | Rocq 定义与证明 | 未设研究线 |
| J9 | 正确的 `dec` | CORE | OPEN | 判定函数及正确性，或否定证明 | 未设研究线 |
| J9a | 模型内的程序、求代码的数据、实现到代码的转换 | STRENGTHENING（相对 `Joint`）；`JointModel` 要求其中的程序 | OPEN | 标准计算模型上的证明 | 未设研究线 |
| J10 | `Preserving` 或精确覆盖 | STRENGTHENING、TRANSFER | OPEN；已证联合命题推不出它 | 反向包含的 Rocq 证明 | PC、P3 |
| J11 | 事实语义与读取规则 | CORE、WELL-POSEDNESS | OPEN | 先于答案固定的规则 | EVAL 与候选方 |
| J12 | `Explanatory` | CORE | OPEN | 逐案例的强解释 | EVAL |
| J13 | 标准来源的独立性、事实记录的忠实性 | EVIDENCE、WELL-POSEDNESS | OPEN | 独立的外部审查 | DA、EVAL |
| J14 | C 到模型、二进制到 C | TRANSFER、EVIDENCE | OPEN | 源码级证明；二进制层另需编译链证据 | IV |
| J15 | EVAL 三项表示由同一见证同时满足 | EVIDENCE | OPEN | 逐现象的共同见证 | EVAL |
| J16 | `WellPosed` | WELL-POSEDNESS | PARTIAL：有一条联合执行的见证 | 随 J1 重述 | PC |

**逻辑依赖。** 表达、充分与连接要先有 `alpha`；判定要先有 `Sys`、`sem`、`sd`；解释要先有 `read`。

**项目顺序不受此限制。** 判定、解释与实现验证可以独立推进并产生有效成果，只是在证明与同一个候选对应之前，不计入联合命题。任意元数、双向判定、二进制验证与 EVAL 的共同见证，都不是受限判定域上联合命题的必要条件。

## 10. 开放问题与限制

按义务类型归纳：

- **数学对象。** 公共抽象（J3）、一般拓扑（J4）、判定域与判定器（J8、J9、J9a）。需要 Rocq 定义、证明或否定证明。
- **实现符合性。** 模型到 Profile 的反向包含（J10）、C 到模型（J14）。需要源码级证明；目前部分环节依赖人工审计。
- **经验评价。** 强解释（J12）、共同见证（J15），以及 SD 与历史事实的可比较性。EVAL-IV 指出，最近的缺口是两个现象（PH-05、PH-18）已有对象而没有 SD 判定值。
- **外部审查。** 标准来源与事实记录（J13）。数学不能代替。
- **选择。** 研究域、性质族、标准、阈值与准入类（J1、J2），由研究负责人先行固定。

MT 自身的限制：

- 系统只用轨迹集合表示，不涉及活性、公平性与分支时间。
- HTTP 实例集中在一个可变的后端组件加固定的前端，方向是请求。
- 计算模型是抽象接口加几个很小的参考模型，没有接入标准模型。
- 反例多为极小的合成实例，说明推理不成立，不说明真实系统如此。
- 综合与审计由同一代理完成；最终交叉验收由研究负责人完成，其中没有独立重跑 Rocq 全量编译。

## 11. 核心定理索引

`scripts/mt-freeze.py` 读取下表第一列，把每条陈述与它展开到的 MT 定义冻结在 [`mt-v1-freeze.txt`](mt-v1-freeze.txt)。「—」表示除类型参数外没有前提。

<!-- mt-core:begin -->

**表达能力**

| 定理 | 前提 | 结论 | 适用范围 |
| --- | --- | --- | --- |
| `MTExpressiveness.effective_functional` | — | 有效可表达推出函数可表达 | 任意研究域 |
| `MTExpressiveness.functional_expressive` | — | 函数可表达推出精确可表达 | 任意研究域 |
| `MTExpressiveness.expressive_functional_classical` | 排中律、函数选择 | 精确可表达推出函数可表达 | 任意研究域 |
| `MTExpressiveness.witness_not_expressive` | 一个观察见证 | 不可精确表达 | 任意研究域 |
| `MTCharacterization.class_separation` | 全的安全关系 | 不等价的实现对应不等价的 Profile | 任意研究域 |
| `MTCharacterization.expressive_from_reps` | 每个实现类有代表，代表都有像 | 可精确表达 | 任意研究域 |
| `MTCharacterization.pointwise_not_global` | — | 逐点有对应推不出可表达 | 合成实例 |
| `MTMinimal.class_bound` | 可表达；Profile 类有有限代表表 | 两两不等价的实现不多于代表数 | 任意研究域 |
| `MTMinimal.count_not_sufficient` | — | 类数足够推不出可表达 | 合成实例 |
| `MTSufficiency.obs_sufficient_iff` | — | 观察充分 ⇔ 同观察者同真值 | 任意执行集合 |
| `MTSufficiency.refine_sufficient` | 新观察更细 | 充分性保持 | 任意执行集合 |
| `MTPropExpr.suff_iff_incl` | — | 充分 ⇔ 观察等价含于性质等价 | 任意执行集合 |
| `MTPropExpr.uniform_iff_family` | — | 统一充分 ⇔ 性质族逐个充分 | 任意性质族 |
| `MTPropExpr.per_model_not_uniform` | — | 每个模型各自充分推不出统一充分 | 合成实例 |
| `MTPropExpr.carrier_to_property` | 载体是观察的函数 | 载体上每个性质由观察表达 | 任意执行集合 |
| `MTPropExpr.property_not_carrier` | — | 性质可表达推不出载体可恢复 | 合成实例 |
| `MTPropExpr.strict_aq` | — | 观察等价可以严格细于性质等价 | 合成实例 |
| `MTHttp.h1_not_expressive` | — | Profile v3 后端空间不能精确表达 `H1` | HTTP/1.1 抽象后端 |
| `MTHttpCompose.ice_iff_traceeq` | — | 上下文等价 ⇔ 端口轨迹相等 | `H1` |
| `MTHttpCompose.h1x_expressive` | — | 可表示子域可精确表达 | `H1X` |
| `MTHttpCompose.h1x_maximal` | — | 同类限制中它最大 | `H1` 的子域 |
| `MTHttpEff.h1e_expressive` | — | 给定族的缓冲式后端可精确表达 | `H1E` |
| `MTHttpCrit.buf_commit_sufficient` | 读取器固定 | 提交类性质由端口观察决定 | 缓冲式后端 |
| `MTSDCarrier.carrier_factor` | 读取器忠实、稳定、终点忠实 | SD 载体由端口观察决定 | 缓冲式后端 |
| `MTSDCarrier.no_obs_decider` | — | 端口观察不能跨读取器决定 `HopSI` | 两个读取器 |
| `MTBaseline.view_not_on_carrier` | — | SD 载体不能跨读取器决定请求内容的对应 | 两个读取器 |

**充分性与系统级保证**

| 定理 | 前提 | 结论 | 适用范围 |
| --- | --- | --- | --- |
| `MTAdequacy.adequate_traces` | — | 充分 ⇔ 每条合法轨迹上标准与 SD 一致 | 任意研究域 |
| `MTAdequacy.contra_dne` | — | 由违反方向推回安全方向，对全部命题成立 ⇔ 双重否定消去 | 逻辑 |
| `MTCentral.id_expressive_adequate` | — | 直接读取标准的定义平凡地充分 | 任意研究域 |
| `MTSemAdequacy.compose_faithful` | 两段各自可靠、完备 | 合成后忠实 | 任意载体 |
| `MTSemAdequacy.faithful_unique` | 两个标准都忠实 | 两个标准在域上等价 | 任意载体 |
| `MTSemAdequacy.not_suff_no_faithful` | 载体对标准不充分 | 没有忠实的抽象谓词 | 任意载体 |
| `MTSemAdequacy.exhaustive_not_complete` | — | 内部穷尽推不出外部完备 | 合成实例 |
| `MTSemAdequacy.sample_not_faithful` | 有样本外的合法对象 | 有标准与样本一致而不忠实 | 任意有限样本 |
| `MTSDAssess.sd_dtoken_faithful` | — | SD 1.0 与 `DToken` 等价 | 任意一跳 |
| `MTSDAssess.sd_dauth_faithful` | 写方成对覆盖 | SD 1.0 与 `DAuth` 等价 | 满足前提的跳 |
| `MTBridge.dauth_cover_needed` | — | 上一条的前提不能去掉 | 一个具体的跳 |
| `MTSDAssess.sd_internal` | 排中律、写方锚定 | SD 违反被三种文献读法穷尽 | 满足前提的跳 |
| `MTSDAssess.sd_count_sound` | — | SD 1.0 对计数完整性可靠 | 缓冲式后端 |
| `MTSDAssess.sd_count_not_complete` | — | SD 1.0 对计数完整性不完备 | 缓冲式后端 |
| `MTSDAssess.sd_sem_neither` | — | SD 1.0 对语义完整性两个方向都不成立 | 缓冲式后端 |
| `MTSDCarrier.contract_sdsafe` | 读取器合同 | 每条可达执行都满足 `SDsafe` | 缓冲式后端 |
| `MTSystem.transfer_all_iff` | — | 一切抽象安全都可迁移 ⇔ 观察包含 | 任意系统 |
| `MTSystem.exact_all_iff` | — | 一切抽象安全都双向迁移 ⇔ 观察相等 | 任意系统 |
| `MTSystem.all_props_iff_traces` | — | 对全部性质等价 ⇔ 轨迹集合相等 | 任意系统 |

**可判定性**

| 定理 | 前提 | 结论 | 适用范围 |
| --- | --- | --- | --- |
| `MTSemanticStrength.cq_iff_logical` | — | 语义终极命题 ⇔ 每个合法组合安全或不安全 | 任意研究域 |
| `MTSemanticStrength.central_all_iff_lem` | — | 一切研究域满足它 ⇔ 排中律 | 逻辑 |
| `MTEffective.effective_iff_raw` | — | 有效终极命题 ⇔ 原始输入上可判定 | 有原始表示的研究域 |
| `MTEffPres.post_dec_data` | 两个半判定过程；逐点二选一 | 布尔判定过程 | 任意类型 |
| `MTEffPres.uniform_all_lem` | — | 一切自然数性质有布尔过程 ⇒ 排中律 | 逻辑 |
| `MTFinite.reach_dec` | 状态列表、后继函数、状态相等可判定 | 布尔不变量可判定 | 有限状态系统 |
| `MTFinite.image_listing_lpo` | — | 一切布尔序列的像有精确列表 ⇒ 有限全知原则 | 逻辑 |
| `MTComput.computable_data` | 模型内可计算 | 有 Rocq 判定数据 | 任意计算模型 |
| `MTComput.mod_not_computable` | — | 有 Rocq 判定数据而模型内没有程序 | 参考模型 `modM` |
| `MTComput.diagonal` | 程序可枚举 | 对角谓词不可计算 | 任意这样的模型 |
| `MTComput.preserve` | 归约可计算；模型对复合封闭 | 可计算性沿归约传递 | 任意计算模型 |
| `MTComput.reduction_not_enough` | — | 只有数学归约时不传递 | 参考模型 `modM` |
| `MTRelDec.abs_from_rep` | 原性质可判定；有计算的代表元；抽象充分 | 抽象判定器 | 任意抽象 |
| `MTRelDec.no_total_abstract` | 程序可枚举、对取反封闭 | 没有处处停机的抽象判定程序 | 一个合成性质 |
| `MTSynth.object_dec` | 抽象充分；抽象谓词可判定 | 逐对象的抽象判定器 | 任意抽象 |
| `MTSynth.system_dec` | 抽象判定器；像的统一精确列表 | 系统级判定器 | 任意系统族 |
| `MTSynth.totalon_not_total` | — | 域上正确且总停机推不出处处正确 | 参考模型 `modM` |
| `MTSynth.decideson_not_totalon` | — | 域上停机推不出处处停机 | 参考模型 |
| `MTSynth.empty_domain_vacuous` | — | 空域上最弱的规约平凡成立 | 任意计算模型 |
| `MTHttpEff.h1_no_rawrep` | — | 没有完整对象编码 | `H1` |
| `MTHttpEff.h1_no_class_code` | — | 没有等价类编码 | `H1` |
| `MTHttpEff.h1e_rawrep` | 给定族与合法性判定 | 有完整对象编码 | `H1E` |

**解释能力**

| 定理 | 前提 | 结论 | 适用范围 |
| --- | --- | --- | --- |
| `MTJoint.faithful_strong` | 充分；有独立结论；有解释；每个解释来自支持结论的合法执行 | 强解释 | 任意候选 |
| `MTJoint.coarse_explains` | — | 解释全部案例而不充分 | 合成实例 |
| `MTAdmit.strong_derived` | 读取派生；充分 | 强解释 ⇔ 定案 | 任意候选 |
| `MTAdmit.derived_strong_independent` | 两个候选都如此 | 强解释相同 | 任意两个候选 |
| `MTAdmit.oracle_passes` | 标准在某些执行上为真、在某些上为假 | 按事实查表的候选解释一切一致的案例 | 任意上下文 |
| `MTAdmit.strongE_strong` | 评价可靠 | 强评价推出强解释 | 任意候选 |
| `MTAdmit.strong_strongE` | 评价可靠；每个解释有确定结果 | 强解释 ⇔ 强评价 | 任意候选 |
| `MTEval.strong_failure_is_evidence` | 读取派生；充分 | 不强解释则未定案 | 任意候选 |
| `MTEval.settled_not_strong_fault` | 定案；不强解释；读取派生 | 候选不充分 | 任意候选 |
| `MTEval.strong_shared` | 两个候选的读取与判定相对应 | 强解释相同 | 任意两个候选 |
| `MTEval.settled_not_strong` | — | 定案推不出强解释 | 合成实例 |
| `MTEval.strong_not_settled` | — | 强解释推不出定案 | 合成实例 |
| `MTEval.strongE_not_strong` | — | 强评价推不出强解释 | 合成实例 |
| `MTEval.settled_strong_unknown` | — | 强解释推不出强评价 | 合成实例 |

**联合命题与迁移**

| 定理 | 前提 | 结论 | 适用范围 |
| --- | --- | --- | --- |
| `MTJoint.separate_not_joint` | — | 分别可满足推不出联合可满足 | 合成实例 |
| `MTJoint.trivial_joint` | 实现已有判定器；标准两值都有执行；答案是事实的函数；每个案例有独立结论；案例无重复；阈值不超过 1 | 不限准入类时联合命题成立 | 任意上下文 |
| `MTJoint.linked_iff_transfer` | — | 逐实现的连接 ⇔ 一切抽象安全可迁移 | 任意候选 |
| `MTJoint.impl_guarantee` | 连接、充分、判定正确、组合必覆盖 | 判定为真则实现安全 | 任意候选 |
| `MTJoint.impl_exact` | 同上，再加精确覆盖 | 判定为真 ⇔ 实现安全 | 任意候选 |
| `MTJoint.impl_no_converse` | — | 只有前四个前提时反向不成立 | 合成实例 |
| `MTAdmit.exact_preserving` | 精确覆盖 | `Preserving` | 任意候选 |
| `MTAdmit.preserving_exact_verdict` | 连接、充分、判定正确、组合必覆盖 | `Preserving` ⇔ 判定双向正确 | 任意候选 |
| `MTAdmit.preserving_not_exact` | — | `Preserving` 推不出精确覆盖 | 合成实例 |
| `MTAdmit.wellposed_stronger` | — | 必覆盖组合存在推不出良构 | 合成实例 |
| `MTAdmit.copy_joint` | 实现已有判定器；足够多案例定案 | 复制实现的候选满足联合命题 | 任意上下文 |
| `MTEval.joint_exists_iff` | — | `JointExists` ⇔ 换上某个判定器后 `Joint` | 任意候选 |
| `MTEval.diag_exists_not_model` | — | `JointExists` 推不出模型内有程序 | 参考模型 `modnM` |
| `MTEval.joint_not_preserving` | — | `Joint` 推不出 `Preserving` | 合成实例 |
| `MTEval.joint_model_without_impl_code` | — | 实现没有完整编码，`JointModel` 仍可成立 | 参考模型 `modM` |
| `MTEval.jointin_mono` | 准入类扩大 | 存在性保持 | 任意上下文 |
| `MTEval.admission_changes_joint` | — | 缩小准入类可失去存在性 | 合成实例 |

<!-- mt-core:end -->

## 12. 可信性与可复现性审计（MT189）

| 审计项 | 结果 | 怎样核对 |
| --- | --- | --- |
| 未完成的证明 | 没有 `Admitted` | `scripts/check-mt.sh` |
| 公理 | `theories/MT*.v` 的 861 条结果全部在空的全局上下文中成立 | 同上，逐条 `Print Assumptions` |
| 库 | 不引入经典逻辑、函数外延、证明无关或选择的库 | 同上 |
| 依赖方向 | 研究域文件不依赖项目其他模块；基础文件不依赖候选与实例 | 同上，`scripts/mt-indep.py` |
| 核心定义与陈述 | 冻结，改动会使检查失败 | `scripts/mt-freeze.py --check` |
| 定理引用 | MT 各报告引用的 MT 名称都存在；本文引用的其他模块名称也存在 | `scripts/check-mt.sh` |
| 其他研究线的冻结对象 | 本分支没有改动 | 各研究线自己的冻结检查 |
| 引用的非 MT 定理 | `theories/` 与两组件桥接文件中的常量没有公理；IV 的 C 级证明另有 CompCert 与 VST 的信任基 | `scripts/check-axioms.py`；IV 见 [`pc-statements.md`](pc-statements.md) |

**经典逻辑与选择的范围。** 它们只作为陈述中明写的前提、结论或等价的一侧出现，从不作为公理。下面是全部陈述中含有这类原则的结果，由脚本从 Rocq 打印的陈述中找出并与本列表核对：

<!-- mt-classical:begin -->
- 作前提使用，结论依赖它：`MTAdequacy.not_safe_viol`、`MTBridge.sd_v10_readings_complete`、`MTComput.lem_not_computable`、`MTComput.mp_search`、`MTDecision.lem_logical`、`MTEffPres.log_uniform_uc`、`MTExpressiveness.expressive_functional_classical`、`MTFinite.pointwise_bound_lem`、`MTNonVacuity.nv6_oracle`、`MTRelDec.each_not_uniform`、`MTSDAssess.sd_internal`、`MTSemanticStrength.lem_central`。
- 作结论，说明某个要求有多强：`MTEffPres.halt_sem`、`MTEffPres.uniform_all_lem`、`MTEffPres.uniform_halt_lpo`、`MTFinite.image_listing_lpo`、`MTFinite.obs_listing_not_decision`、`MTFinite.uniform_bound_lpo`、`MTPropExpr.bool_uniform_lem`、`MTRelDec.pointwise_not_universal`、`MTSemanticStrength.central_lem`。
- 等价或原则之间的关系：`MTAdequacy.contra_dne`、`MTComput.lpo_forms`、`MTComput.principle_relations`、`MTEffPres.halts_logdec_lpo`、`MTSemanticStrength.central_all_iff_lem`。
<!-- mt-classical:end -->

**存在与数据。** `Prop` 中的存在（例如 `MTAdmit.HasDecider`、`MTAdmit.DomCovers`）不给出可提取的程序；`Type` 中的数据（`MTEffPres.BoolDec`、`MTAdmit.EncData`、`MTSynth.system_dec` 的结果）才给出。本文写「有判定器」时指前者，写「判定数据」或「判定过程」时指后者。

**复现。** 在仓库根目录运行：

```bash
nix develop -c scripts/check-mt.sh            # 构建 theories/MT*.v，并做上表的 MT 检查
nix develop -c python3 scripts/pr-check.py    # 提交前的全部检查
```

有意修改核心定义或陈述时，须运行 `scripts/mt-freeze.py --write`，并在新的基线中说明理由。

## 13. 闭合登记（MT190）

| 阶段 | 内容 | 报告 |
| --- | --- | --- |
| MT-I | 研究域、三个性质、原始终极命题 | [`mt-v1.md`](mt-v1.md) |
| MT-II | 语义与有效强度、上下文等价、第一个 HTTP 研究域 | [`mt-v2.md`](mt-v2.md) 至 [`mt-v5.md`](mt-v5.md) |
| MT-III | 观察充分性、SD 载体、语义忠实性、系统级迁移 | [`mt-v5.md`](mt-v5.md) 至 [`mt-v9.md`](mt-v9.md) |
| MT-IV | 有效表示、有限性、计算模型、判定综合 | [`mt-v10.md`](mt-v10.md) 至 [`mt-v14.md`](mt-v14.md) |
| MT-V | 联合命题、候选准入、固定候选评价、跨分支综合 | [`mt-v15.md`](mt-v15.md) 至 [`mt-v18.md`](mt-v18.md) |
| MT-FINAL | 本报告 | 本文 |

| 项 | 最终状态 |
| --- | --- |
| 评价框架与一般定理 | 完成 |
| 原始终极命题，一般 HTTP 研究域 | OPEN |
| 当前联合命题，Profile v3 加 SD 1.0 | OPEN；候选 PARTIALLY_INSTANTIATED |
| 义务 J1 至 J16 | 按第 9 节移交；没有承接方的已标明 |
| MT 分支 | CLOSED（MT-I 至 MT-V、MT-FINAL，以及交叉评审修正 MT-F01 至 MT-F66） |

**MT v1.0 已完成最终交叉验收，正式闭合。** 冻结基线为 `051a6ed`。固定候选 Profile v3 与 SD 1.0 的联合命题仍为 OPEN，候选装配状态为 PARTIALLY_INSTANTIATED。后续研究继承本阶段的评价框架与证明义务，在新的研究基线上独立推进。

MT 可以在联合命题 OPEN 时闭合：它的产出是命题的精确形式、已证明的关系、已排除的推理，以及带类别和承接方的义务清单。

本报告的冻结点是 `051a6ed`；验收后只更新了闭合状态。之后的结果写进新的基线，不回改本文。早期报告与本文不一致时，以本文为准。
