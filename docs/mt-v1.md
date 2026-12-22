# MT-I：数学基础与研究域（MT01–MT10）

元理论分支 MT 从下面的终极命题开始。README 现在以性质相对的核心问题为主问题，终极命题作为更强的目标保留（[`roadmap.md`](roadmap.md)）：

> 是否存在一个具有充分表达能力的 HTTP 实现 Profile 空间，以及一个可靠、完备的请求走私形式化定义，使得对于该空间中任意有限 Profile 组合，其请求走私安全性均可被有效判定？

MT-I 不证明这个命题，只把命题中的每个数学对象写成 Rocq 定义，使它成为可以证明或证伪的对象，并排除让命题空真的选择。

本阶段新增 `theories/MTUniverse.v`、`MTSemantics.v`、`MTObservation.v`、`MTContext.v`、`MTCriterion.v`、`MTExpressiveness.v`、`MTAdequacy.v`、`MTDecision.v`、`MTCentral.v`（以上九个是**基础文件**），`MTNonVacuity.v`、`MTToy.v`、`MTBridge.v`（实例与桥接），`scripts/check-mt.sh`、`scripts/mt-indep.py` 与本文。**不修改任何冻结定义**：SD v1.0、Profile v1/v2、P3、PES、PC、DA 的文件都没有改动；没有新的全局公理，经典原则只作为定理前提出现（`PFLogic.LEM`、`PFLogic.DNE`、`MTExpressiveness.ChoiceFor`）。

**范围。** 文中的「实现」是研究域中的数学对象，不是任何真实软件；合成实例 `MTToy` 与反例都是合成模型（证据等级 E1），不说明任何产品的行为。

**MT-I 复审更正（见 [`mt-v2.md`](mt-v2.md)）。** (1) `CentralQuestion` 是语义命题：把判决放进代码的**类型**（依赖对，NV6b）时，它恰好等价于「每个合法实现组合安全或不安全」，排中律推出它对一切研究域成立（`MTSemanticStrength.cq_iff_logical`、`MTSemanticStrength.lem_central`），反之亦然（`MTSemanticStrength.central_all_iff_lem`）。下文第 4 条「实质在 Decidable」应读作：在语义命题中，Decidable 也可被 NV6b 满足；实质在有效版本 `MTEffective.EffectiveCQ`。(2) `EffExpressive` 改名为 `MTExpressiveness.FunctionalExpressive`，新增第三层 `MTExpressiveness.EffectiveExpressive`。(3) `MTToy` 不是有限实例：`buf : nat`，组件与消息列表任意长；它说明的是无限研究域中每个具体输入只有一条执行、可有效枚举，且有统一判定过程。(4) `MTDecision.count_not_finite` 是一个单状态循环的无穷轨迹集合，不是无限状态空间。

## 本阶段结论

1. **终极命题有了精确定义。** `MTCentral.CentralQuestion U` 对固定的研究域 `U` 断言：存在 Profile 空间、安全定义、表示和判定过程，使 `Admissible ∧ Expressive ∧ Adequate ∧ Decidable` 成立。研究域先于候选对象给出（`CentralQuestion` 以 `U` 为参数），基础文件不引用任何候选定义（`scripts/mt-indep.py` 检查定义闭包）。
2. **命题可以分解与重组**（`MTCentral.central_decompose`、`MTCentral.cq_for_cq`），并能特化到固定的候选对（`MTCentral.CQFor`）。
3. **三个性质合起来才给出系统级结论。** 可表达性与充分性推出：研究域中任意合法的实现组合，其独立标准下的安全性等于某个 Profile 组合的 SD 安全性（`MTCentral.central_system`）；再加有效转换、组合编码与判定过程，得到实现组合的判定过程（`MTCentral.impl_decision`）。
4. **语义性质单独看总能被退化地满足。** 研究域自身的实现作为 Profile 空间、直接读取标准的 oracle 定义，对每个研究域都满足 Expressive 与 Adequate（`MTCentral.id_expressive_adequate`）。所以命题的实质在 Decidable，以及「SD 独立于标准写出」「Profile 空间有有效表示」这两条构造约束上。后两者不是外延性质（`MTCriterion.ext_cannot_separate`、`MTNonVacuity.nv6_blocked`），由源码审计检查。
5. **退化情况全部有见证。** NV1–NV7 各有定理（MT09）；研究域层面的标准非平凡性 `MTUniverse.CritNonTrivial` 一次排除 NV1–NV5（`MTNonVacuity.nontrivial_excludes`），并迫使任何解的判定过程两种答案都给出（`MTCentral.central_nontrivial`）。
6. **存在非平凡的合成实例。** `MTToy.toy_central`：一个抽象分帧链的研究域，具有内部状态的实现、类型不同的 Profile 轨迹、独立写出的标准与 SD、有效表示与判定过程，三个性质全部成立，且标准非平凡（`MTToy.toy_nontrivial`）。
7. **候选对象已接入框架。** SD v1.0 是一个 `SecDef`（`MTBridge.sd_v10`）；相对 DA 的三个独立标准，它的充分性分别是无条件（`MTBridge.sd_v10_dtoken_adequate`）、需要可达性条件 `PairCover`（`MTBridge.sd_v10_dauth_adequate`，条件不可去掉：`MTBridge.dauth_cover_needed`）、需要排中律（`MTBridge.sd_v10_readings_complete`）。P3 的观察包含 `ObsLe` 恰是 MT04 的单向包含层（`MTBridge.p3_obsle_over`），不是精确等价（`MTBridge.p3_obsle_not_under`）。

## MT01：研究域

`MTUniverse.Universe` 只含以下对象，不含任何 Profile、SD 或判定过程：

| 字段 | 数学对象 | 说明 |
| --- | --- | --- |
| `Impl`、`InDom` | 实现空间 𝓘 | 载体加定义域谓词；受限子域是同一研究域换一个更小的 `InDom`（`MTUniverse.restrict`） |
| `Env`、`EnvOK` | 环境与部署条件 𝓔 | |
| `Ctx`、`arity`、`LegalCtx` | 组合上下文 𝓒_n | 上下文是连接方式（形状），不是组件；实现语义与 Profile 语义读同一个上下文值 |
| `ITr`、`IExec` | 具体执行轨迹 𝓣 | 实现组合在环境中的执行 |
| `Ob`、`obsI` | 安全观察空间 𝓞 | 轨迹的观察 |
| `Crit` | 独立安全标准 Q | 观察上的谓词 |

**合法组合**（`MTUniverse.LegalI`）的显式条件：上下文合法、元数至少为 1、组件个数等于元数、每个组件在定义域中、环境可接受。**非空性**逐项列出（`MTUniverse.NonEmpty`：定义域、正元数合法上下文、可接受环境、有轨迹的合法组合）。**标准的非平凡性**放在研究域层面（`MTUniverse.CritNonTrivial`）：存在一个有轨迹且安全的合法组合，存在一个有违反轨迹的合法组合。它不要求任何单个系统同时有安全与不安全的行为。它推出非空性（`MTUniverse.nontrivial_nonempty`）以及标准在可达观察上把两个观察分开（`MTUniverse.nontrivial_separates`、`MTUniverse.nontrivial_obs_not_const`）。

受限子域：`MTUniverse.legal_restrict`、`MTUniverse.ireach_restrict`（受限域的合法组合与可达观察都属于原研究域），`MTUniverse.restrict_empty_no_legal`（空限制没有合法组合）。

**独立性。** `MTUniverse.v` 不依赖 FvHttp 的任何模块；九个基础文件只依赖 Stdlib、PF、PS 与 MT 自身（`scripts/check-mt.sh` 检查 Require 行）；`scripts/mt-indep.py` 打印基础文件全部定义的闭包（`Set Printing All`），确认其中没有 SD、DA、P3、PES、PC 的常量。

## MT02：实现与 Profile 的双层语义

`MTSemantics.ProfileSpace U` 是固定研究域上的候选 𝓟：profile 载体与成员谓词 `InP`、自己的轨迹类型 `PTr`、在研究域的上下文与环境上的执行关系 `PExec`、到共同观察空间的映射 `obsP`。实现与 profile 不共享状态或轨迹类型，只在 `Ob U` 中相遇。

四件事分开：

1. 实现允许的行为：`IExec`、`MTUniverse.IObs`；
2. profile 允许的行为：`PExec`、`MTSemantics.PObs`；
3. 单个组件的对应：关系 `MTSemantics.Corr`；
4. 组合的对应：组件列表上的 `Forall2 R`，在同一上下文与环境中比较观察集合（`MTSemantics.ObsLeIP`、`MTSemantics.ObsLePI`、`MTSemantics.ObsEqv`，`MTSemantics.obseqv_iff`）。

`MTSemantics.legal_lift`：把定义域映到空间内的关系保持合法性；`MTSemantics.lift_total`：在定义域上全的关系提升到每个合法组合（有限选择，构造性）。P3、PC、PES 的语义以实例接入（`MTBridge`），没有新建 HTTP 执行模型。

## MT03：安全观察与抽象映射

三层三种类型：执行轨迹（`ITr`、`PTr`）、共同观察（`Ob U`）、SD 观察（`OSD SD`）。安全定义 `MTObservation.SecDef` 是 SD 观察类型、映射 `alpha : Ob U -> OSD` 与安全谓词 `SDsafe`；判决是 S(o) := SDsafe(α(o))（`MTObservation.SDverdict`）。

- **信息来源。** α 的类型只读共同观察，不读轨迹、组件或标准。`MTObservation.alpha_blind_traces`：观察相同的实现轨迹与 profile 轨迹得到相同的 SD 判决，与内部状态无关。
- **保留与丢弃。** 特征 `f` 经 α 保留（`MTObservation.Retains`）或被丢弃（`MTObservation.Discards`），二者互斥（`MTObservation.retains_not_discards`）；保留推出在 α 的纤维上为常量（`MTObservation.retains_fibre_const`），有截面时反之亦然（`MTObservation.fibre_const_retains`）。
- **标准作为特征。** 标准在观察集合 `W` 上经 α 可表达，当且仅当它在 `W` 中 α 的纤维上为常量（`MTObservation.crit_factors_iff`，即 `PSRealize.expressible_iff`，取 `U := Ob U`、`pi := alpha`）。
- **不得由 Q 构造 α。** `MTObservation.oracle` 是直接读取标准的定义。它与任何诚实且充分的定义在可达观察上判决相同，所以任何只看判决的谓词都区分不了二者（`MTCriterion.ext_cannot_separate`）。

**独立性审计要求**（外部义务，由 `scripts/mt-indep.py` 对实例检查）：

| 要求 | 检查方式 |
| --- | --- |
| α 与 SDsafe 的源码闭包不含标准 | 打印闭包，查找标准的常量名 |
| 标准的源码闭包不含 α、SDsafe | 同上 |
| 研究域与三个性质的定义不含候选对象 | 基础文件定义的闭包中没有 SD、DA、P3、PES、PC 常量 |
| SD 与标准共享的只有载体 | 与 `scripts/da-indep.py` 相同：载体是建模选择，不是定义 |

## MT04：组合上下文中的安全等价

测试上下文是研究域的合法上下文加一个环境。插入的组件要么全是实现，要么全是 profile；上下文是 `Ctx U` 的值，被 `IExec` 与 `PExec` 各自解释，所以两种上下文不会混淆，也从不形成混合组合。上下文的其他位置由同一关系 `R` 相关的组件填充：

| 关系 | 定义 | 支持的结论 |
| --- | --- | --- |
| `MTContext.CompOver` | 实现观察 ⊆ 模型观察 | 模型安全迁移到实现（`MTContext.over_safe`） |
| `MTContext.CompUnder` | 模型观察 ⊆ 实现观察 | 模型违反在实现中可实现（`MTContext.under_viol`） |
| `MTContext.CompExact` | 双向相等 | 安全与违反双向迁移（`MTContext.secrel_substitution`） |

- `MTContext.exact_iff`：双向包含等于观察集合相等。
- 迁移复用 `PFTrace.safe_antitone`、`PFTrace.violation_monotone`（`MTContext.isafe_sys`、`MTContext.psafe_sys` 把组合写成 PF 的系统）。
- **单向不能升级为双向**：`MTContext.over_not_under`（包含成立，模型的违反不迁移，关系不精确）与 `MTContext.under_not_over`。
- **安全关系** `MTContext.SecRel R` 是把定义域映入空间的 `CompExact R`；`I ≈sec P`（`MTContext.SecEq`）是存在安全关系把二者相关。要求的是对全部组件统一的关系，这正是上下文封闭的来源：单体等价 `MTContext.MonoEq`（只在元数为 1 的上下文中相等）严格更弱。`MTContext.secrel_mono` 给出上下文等价推出单体等价；`MTContext.mono_not_ctx` 中每个实现都与每个 profile 单体等价，但单体等价不是上下文封闭的（两个一致的组件对一对不一致的组件）。`MTContext.agree_eq_secrel` 说明安全关系不空。

## MT05：独立安全标准

标准是研究域的字段 `Crit U : Ob U -> Prop`，先于任何安全定义给出。三者分开：独立要求 `Crit U`；SD 谓词 `SDverdict SD`；二者的对应（`MTCriterion.AgreesOn`，MT07 的 `Adequate`）。

- **轨迹上的标准。** 先在具体轨迹上陈述的要求 `QT` 能写成观察上的标准，当且仅当它在观察相同的轨迹上取值相同（`MTCriterion.trace_crit_factors`，复用 `PSRealize.expressible_iff`）。`MTCriterion.hidden_not_represented`：关于被观察丢弃的信息的要求不是研究域的标准。所以选定 `Ob U` 就决定了哪些要求可以陈述，而这发生在选择 SD 之前。
- **Q := SDsafe ∘ α 不是解。** 这样定义会让充分性按定义成立。它不能由判决的外延性质排除（`MTCriterion.oracle_agrees`、`MTCriterion.ext_cannot_separate`），只能作为源码层面的构造约束（MT03 的审计表）。
- **非平凡性**：`MTCriterion.CritNonTrivialOn`，研究域层面的形式推出可达观察上的形式（`MTCriterion.nontrivial_on_ireach`）；常值标准不是非平凡的（`MTCriterion.const_true_trivial`、`MTCriterion.const_false_trivial`）。

**DA 的独立原则作为候选实例**（`MTBridge`）。DA 的定义不提及 SD v1.0 的任何定义（`scripts/da-indep.py`），与 SD 共享的只有载体（写方报文与读方报文的记录）。

| 候选标准 | 与 SD v1.0 的关系 | 数学条件 | 规范选择 |
| --- | --- | --- | --- |
| `DADefs.DToken`（来源真实、起点令牌只用一次） | 等价，无前提（`DACompare.dtoken_iff`，`MTBridge.sd_v10_dtoken_adequate`） | 无 | 以「起点令牌」为资源 |
| `DADefs.DAuth`（来源真实、授权唯一） | SD 推出它（`DACompare.nobv_dauth`）；反向需要 `PairCover`（`DACompare.dauth_nobv`），不可去掉（`MTBridge.dauth_cover_needed`） | 可达跳上的 `PairCover` | 以「授权」为唯一单位 |
| 文献读法：无 `Hidden`、`Overread`、`DupRead`（`MTBridge.NoReading`） | SD 推出它，需要 `WellAnchored`（`MTBridge.sd_v10_readings_sound`）；反向需要排中律（`MTBridge.sd_v10_readings_complete`） | 可达跳上的 `WellAnchored`；`LEM` 前提 | 读法与文献的对应是解释（`docs/da-external-v1.md`） |

两个实例都只在观察已经是 SD 载体（`hop A`）时适用；从 HTTP 研究域的共同观察到这一载体的映射是 MT-II 的义务。非平凡的合成实例见 `MTToy.toy_crit`：任意两跳对每条消息的读法一致，与 SD 的相邻比较分别写出（`MTToy.toy_agree` 证明二者一致）。

## MT06：可表达性谓词

| 谓词 | 要求 |
| --- | --- |
| `MTExpressiveness.Overapprox` | 一个在定义域上全的关系，使每个组合的实现观察包含于 profile 组合的观察 |
| `MTExpressiveness.Expressive` | 一个全的安全关系（每个上下文中观察集合相等） |
| `MTExpressiveness.FunctionalExpressive` | 这个关系是函数 `Impl U -> Prof PS` 的图（MT-I 原名 `EffExpressive`） |
| `MTExpressiveness.EffectiveExpressive` | 这个函数在一阶代码上计算：研究域给定的实现编码、Profile 解码与作为数据的转换 `list nat -> list nat`（MT-F02，见 [`mt-v2.md`](mt-v2.md)） |

`MTExpressiveness.expressive_pointwise` 给出终极命题的形式 ∀ I ∈ 𝓘, ∃ P ∈ 𝓟, I ≈sec P。强弱关系：`MTExpressiveness.effective_functional`、`MTExpressiveness.functional_expressive`、`MTExpressiveness.expressive_over`；`MTExpressiveness.over_not_expressive`：允许一切的单个 profile 过近似每个实现，却不精确表示任何实现。从 Exact 到 Functional：见证作为数据、定义域可判定时构造性成立（`MTExpressiveness.expressive_sig`）；一般情形需要排中律与函数选择作为显式前提（`MTExpressiveness.expressive_functional_classical`），不引入选择公理。这里的函数是载体上的 Rocq 项，它是否算法取决于实现如何表示，属于 MT08。

**两种表达能力。** Profile 空间对实现的表达能力（本节）不同于观察空间对安全性质的表达能力（PS 分支，`MTObservation.CritFactors`）：`MTExpressiveness.profile_not_property` 给出一个精确可表达的空间，其上取常值 α 时标准不可表达，而 oracle 定义在任何空间上都使标准可表达。

## MT07：充分性谓词

令 S(o) := SDsafe(α(o))。在 profile 合法组合可达的观察上（`MTSemantics.PReach`，可达性条件显式携带）：

- `MTAdequacy.SafetySound`：S(o) → Q(o)；
- `MTAdequacy.SafetyComplete`：Q(o) → S(o)；
- `MTAdequacy.Adequate`：二者合取。

| 结论 | 定理 |
| --- | --- |
| 充分性 = 可达观察上逐点等价 | `MTAdequacy.adequate_iff` |
| 终极命题的轨迹形式（任意元数、合法组合、轨迹） | `MTAdequacy.adequate_traces` |
| 充分性使标准在可达观察上成为 SD 观察的函数（PS 的 `ConstW`） | `MTAdequacy.adequate_factors`、`MTAdequacy.adequate_const` |
| α 合并一个安全、一个不安全的可达观察时不可能充分 | `MTAdequacy.merge_not_adequate` |
| 系统层面：组合在标准下安全 ⇔ SD 安全；每个方向单独 | `MTAdequacy.adequate_system`、`MTAdequacy.sound_system`、`MTAdequacy.complete_system` |
| 经安全关系迁移到实现组合 | `MTAdequacy.adequate_transfer` |

**安全方向与违反方向。** 可靠性推出「标准违反是 SD 违反」，构造性成立（`MTAdequacy.sound_contra`）；反向需要标准稳定（`MTAdequacy.contra_sound_stable`，`PFLogic.Stable`），对全部命题成立恰好等价于 `PFLogic.DNE`（`MTAdequacy.contra_dne`）。带见证轨迹的违反构造性迁移（`MTAdequacy.sound_viol`、`MTAdequacy.complete_viol`）。从「非安全」得到违反见证需要排中律前提（`MTAdequacy.not_safe_viol`），有限轨迹且判决可判定时不需要（`MTAdequacy.finite_not_safe_viol`，复用 `PFDual.finite_dec_not_safe_violation`）。

## MT08：有效表示与可判定性

表示 `MTDecision.Pres` 是代码类型、有效性谓词和三个解码函数（上下文、profile 列表、环境）。可靠（`MTDecision.PresSound`）、完备（`MTDecision.PresComplete`：任意元数的合法 profile 组合都有有效代码）、有效性可判定（`MTDecision.ValidDec`）。`MTDecision.Decidable SD pr D`：在每个有效代码上，`D` 回答 `true` 当且仅当解码出的组合 SD 安全。

`TotalComputable(D)` 的解读：`D` 是代码上的 Rocq 函数，构造上全；它是算法这一点是元层面的结论，前提是 `D` 为一阶代码上闭合、无公理的项（实例用 `Print Assumptions` 检查）。假设中的函数变量不是这样的项，所以没有定理以任意判定函数为前提而不构造它。

| 概念 | 本文 |
| --- | --- |
| 逻辑可判定 | `MTDecision.LogicalDec`；排中律免费给出（`MTDecision.lem_logical`），所以不是算法的证据 |
| 有效可判定 | `MTDecision.Decidable`；推出逻辑形式（`MTDecision.decidable_logical`）；终极命题的统一形式 `MTDecision.decidable_uniform`；结合充分性判定标准（`MTDecision.decidable_crit`） |
| 有界可判定 | `MTDecision.BoundedDec`；安全是所有界的合取（`MTDecision.all_bounds_safe`），界本身不给出判定过程；可计算的截断界才给出（`MTDecision.bounded_cutoff`） |
| 有限轨迹 | `MTDecision.Enum`：每个有效代码的轨迹可枚举、判决可判定时得到判定过程（`MTDecision.enum_decidable`） |

**有限组合不等于有限轨迹。** `MTDecision.count_not_finite`：一个上下文、一个 profile，轨迹有任意长度，不能被任何列表枚举。这个 profile 是单状态循环：无穷的是轨迹集合，不是状态空间；二者与研究域的大小也是不同的量。有限状态表示及完整的可判定性分类留给 MT-IV。

## MT09：非空真性与退化模型

| 编号 | 退化情况 | 定理 | 排除它的约束 |
| --- | --- | --- | --- |
| NV1 | 实现空间为空 | `MTNonVacuity.nv1_expressive`：任何空间（包括空空间）都可表达 | `CritNonTrivial` |
| NV2 | 没有正元数的合法上下文 | `MTNonVacuity.nv2_central`：终极命题成立 | `CritNonTrivial` |
| NV3 | 执行轨迹全空 | `MTNonVacuity.nv3_central`：终极命题在 `unotr` 上成立 | `CritNonTrivial` |
| NV4 | 观察映射为常量 | `MTNonVacuity.nv4_trivial`：标准在可达观察上平凡 | `CritNonTrivial` |
| NV5 | 标准恒真或恒假 | `MTNonVacuity.nv5_true`：常值 SD 与常值判定 `true` 充分且正确；`MTNonVacuity.nv5_false`：常值 SD 充分 | `CritNonTrivial` |
| NV6 | 代码预先携带安全结论 | `MTNonVacuity.nv6_oracle`：给代码加上判决位，得到可靠、完备且被 `snd` 判定的表示（需排中律） | `Admissible` 的可判定有效性：`MTNonVacuity.nv6_blocked`，带判决位的表示若有效性可判定，原问题已可判定；代码不含判决是构造约束 |
| NV7 | 缩小研究域 | `MTNonVacuity.nv7_central`：任何研究域的空限制满足终极命题；`MTNonVacuity.restrict_central`：限制只会让命题更容易 | 研究域先于候选对象固定（`CentralQuestion` 以研究域为参数） |

`MTNonVacuity.nontrivial_excludes`：研究域层面的标准非平凡性同时排除 NV1–NV5。两个边界：

- **受限域上的全称安全可能是有价值的定理。** `MTNonVacuity.toy_restricted_safe`：`MTToy` 限制到 `pick = true` 的实现后，定义域非空、有轨迹，且每个合法组合都安全。这是关于这个受限域的定理，不是空真。区分二者的是非空性，而不是要求每个系统同时有安全与不安全的行为。
- **编码独立性、标准独立性不能只用外延性质证明。** 它们登记为构造约束或外部审计义务（MT03 审计表、`scripts/mt-indep.py`）。

此外还有 MT10 发现的退化解：研究域自身作为 Profile 空间加 oracle 定义总满足 Expressive 与 Adequate（`MTCentral.id_expressive_adequate`）。

## MT10：终极命题

```coq
Record Admissible (U : Universe) (PS : ProfileSpace U) (pr : Pres U PS) : Prop := {
  adm_sound : PresSound pr;
  adm_complete : PresComplete pr;
  adm_valid : ValidDec pr
}.

Definition CentralQuestion (U : Universe) : Prop :=
  exists (PS : ProfileSpace U) (SD : SecDef U) (pr : Pres U PS) (D : Code pr -> bool),
    Admissible U PS pr /\ Expressive (PS := PS) /\ Adequate PS SD /\ Decidable SD pr D.
```

`Admissible` 只承载表示的研究约束，不假设三个核心性质中的任何一个。终极命题的 D 在这里是表示 `pr` 加判定函数 `D`。

| 要求 | 结果 |
| --- | --- |
| 1. 分解与重组 | `MTCentral.central_decompose`、`MTCentral.cq_for_cq`、`MTCentral.central_projections` |
| 2. 固定候选对的特化 | `MTCentral.CQFor` |
| 3. 观察等价与充分性推出系统级安全迁移 | `MTCentral.central_system`；`MTAdequacy.adequate_transfer` |
| 4. 有效转换、组合编码与判定过程给出实现级判定 | `MTCentral.impl_decision` |
| 5. 非平凡合成实例 | `MTToy.toy_central`、`MTToy.toy_nontrivial`、`MTToy.toy_decider_both` |
| 6. Profile v3、SD v1.0 的证明义务清单 | 下表 |

**合成实例 `MTToy`。** 研究域是无限的（`buf : nat`，链长与消息列表任意）；每个有效代码恰有一条执行（`MTToy.toy_en`），一个统一的判定过程覆盖全部代码。 分帧组件链：消息分无歧义与有歧义两种，每个组件对有歧义消息按自己的 `pick` 读，实现还带一个只出现在轨迹中、不出现在观察中的缓冲区大小 `buf`（`MTToy.toy_buffer_forgotten`）。研究域 `MTToy.toyU`，Profile 空间 `MTToy.toyP`（轨迹类型与实现不同），标准 `MTToy.toy_crit`（任意两跳一致），SD `MTToy.toy_sd`（相邻两跳一致，`MTToy.toy_agree`），表示 `MTToy.toy_pres` 与判定过程 `MTToy.toy_D`。三个性质：`MTToy.toy_functional`（函数可表达；一阶代码上的 `MTToy.toy_effective` 见 MT-F02）、`MTToy.toy_adequate`、`MTToy.toy_decidable`，加上 `MTToy.toy_admissible`。

### Profile v3、SD v1.0 的证明义务

`CQFor U P3 SDv1` 要求一个 HTTP 研究域 `U`。下表列出把 Profile v3（P3）与 SD v1.0 代入时的义务与现状。状态：**已有**（现有定理直接给出）、**部分**（只在受限形式或单一方向上成立）、**未开始**。

| 义务 | 内容 | 现状 | 依据 |
| --- | --- | --- | --- |
| O-U1 | 固定 HTTP 研究域：实现、上下文、环境、轨迹、共同观察 | 未开始 | 现有分支各自的观察（P3 顺序观察、PES 外部观察、SD 载体）尚未统一为一个 `Ob U` |
| O-U2 | 独立标准 `Crit`，在 `Ob U` 上陈述 | 部分 | DA 的三个候选只在 SD 载体上陈述（`MTBridge.sd_v10_dauth_adequate` 等）；`Ob U` 到载体的映射未定义 |
| O-E1 | P3 对象作为 Profile 空间：`PExec` 覆盖任意元数的合法上下文 | 部分 | 一元：`MTBridge.p3U`；两组件缓冲组合 `P3Async.aseq` 与 PES 的对应（`PESCorr.pes125`）在条件下成立；一般元数与拓扑未覆盖 |
| O-E2 | Over 层：实现观察包含于 profile 观察 | 部分 | P3 精化 `P3Refine.ObsLe` 是一元 Over 层（`MTBridge.p3_obsle_over`）；PC 符合性经 P3-IV-A 读作环境域上的顺序观察包含（`P3PC.conforms_oobs`），只在实现证据（`Evidence`）为前提时成立 |
| O-E3 | Exact 层：双向观察等价，上下文封闭 | 未开始 | 现有结果都是单向（`MTBridge.p3_obsle_not_under` 说明单向不升级） |
| O-E4 | 有效转换：实现到 profile 的函数 | 未开始 | |
| O-A1 | α：从 `Ob U` 到 SD 观察（跳表、链） | 部分 | PES 把执行映到 SD 观察（`PESH1.pes09_h1` 等），但起点是 PES 执行而非研究域观察 |
| O-A2 | SafetySound | 部分 | 相对 DA 标准在 SD 载体上成立（`MTBridge.sd_v10_dauth_sound`、`MTBridge.sd_v10_dtoken_adequate`） |
| O-A3 | SafetyComplete，显式可达性条件 | 部分 | 相对 `DToken` 无条件；相对 `DAuth` 需要 `PairCover`；相对文献读法需要排中律 |
| O-D1 | P3 profile 与组合的有效表示 | 未开始 | `P3Core.SP` 的状态是任意类型、迁移是命题，一般没有有效表示；需要有限或有效子类 |
| O-D2 | SD 判决可判定 | 未开始 | SD 的足迹是 `U -> Prop`，一般不可判定；良构 HTTP/1.1 的区间足迹是候选子类 |
| O-D3 | 统一判定过程 | 未开始 | 留给 MT-IV |
| O-C1 | 独立性审计：SD 与标准的源码闭包互不包含 | 已有（DA 实例） | `scripts/da-indep.py`、`scripts/mt-indep.py` |

这些义务没有一项因本阶段而消失：P3-140、PES140 的观察包含、接受域限制与实现合同都保留为上表的前提，MT 没有通过重新包装定理消除它们。

## 与已有分支的联系

| 分支 | MT 中的用法 |
| --- | --- |
| SD | 候选安全定义 `MTBridge.sd_v10` |
| DA | 候选标准：`DADefs.DToken`、`DADefs.DAuth`、`MTBridge.NoReading`（DAExternal） |
| PS | 标准与轨迹要求的可表达性：`PSRealize.expressible_iff`（`MTObservation.crit_factors_iff`、`MTCriterion.trace_crit_factors`、`MTAdequacy.adequate_const`） |
| PF | 系统、安全与违反：`PFTrace.Safe`、`PFTrace.safe_antitone`、`PFTrace.violation_monotone`（MT04）；逻辑原则 `PFLogic.LEM`、`PFLogic.DNE`、`PFLogic.Stable`（MT06–MT08）；有限二分 `PFDual.finite_dec_not_safe_violation`（MT07） |
| P3 | 候选 Profile 空间：`MTBridge.p3U`、`MTBridge.p3_obsle_over`、`MTBridge.p3_obseq_secrel` |
| PES、PC | 证明义务 O-E1、O-E2、O-A1 的现有依据 |

## 尚未解决的问题（MT-II 起）

- **MT-O1**：HTTP 研究域的具体选择（义务 O-U1、O-U2），以及它与 PES 外部观察、P3 顺序观察、SD 载体的映射。
- **MT-O2**：组合语义的一般形式（任意元数与拓扑），以及 P3 组合（`aseq`、系统分解）作为 `PExec` 的实例。
- **MT-O3**：Exact 层的第一个 HTTP 结果，或者证明在某个研究域上 Exact 不可能（只能 Over）。
- **MT-O4**：可表达性与可判定性的权衡：在什么受限 Profile 类上 Exact 与 Decidable 能同时成立（MT-IV）。
- **MT-O5**：「SD 独立于标准写出」能否找到比源码闭包更强、但仍可检查的形式。

## 检查

`scripts/check-mt.sh`（CI 的 audit 作业）：

- `theories/MT*.v` 中没有 `Admitted`、公理、经典逻辑或外延性库；全部 `Theorem`、`Lemma` 用 `Print Assumptions` 检查闭合（本阶段 137 条）；
- `theories/MTUniverse.v` 不依赖 FvHttp 的任何模块；九个基础文件只依赖 Stdlib、PF、PS 与 MT，不依赖实例文件；
- `scripts/mt-indep.py`：基础文件定义的闭包不含候选对象；`MTToy` 的标准与 SD 互不引用；SD v1.0 与 DA 的三个标准互不引用；
- 本文引用的 MT 名称都在源码中存在。
