# MT-I 复审修正与 MT-II-A：语义命题的强度、有效命题与表示理论（MT-F01–MT-F04、MT11–MT20）

MT-I（[`mt-v1.md`](mt-v1.md)）把终极命题写成 `MTCentral.CentralQuestion`。本阶段先回答复审提出的四个问题（MT-F01–MT-F04），再研究可表达性本身（MT11–MT20）：它在什么条件下成立、什么时候不可能成立。

新增文件：基础文件 `theories/MTSemanticStrength.v`、`theories/MTEffective.v`、`theories/MTEquivalence.v`、`theories/MTCharacterization.v`、`theories/MTMinimal.v`；实例文件 `theories/MTToyEffective.v`、`theories/MTRepresentation.v`。修改：`theories/MTExpressiveness.v`（三层可表达性，改名）、`theories/MTToy.v`（改名、一阶编码、注释更正）、`theories/MTDecision.v`、`theories/MTNonVacuity.v`（注释）、`scripts/check-mt.sh`、`scripts/mt-indep.py`。**不修改任何冻结定义**，没有 `Admitted`，没有新的全局公理；经典原则只作为前提出现。

**范围。** 研究域、实现与反例都是数学对象与合成模型（证据等级 E1），不说明任何真实软件的行为。

## 本阶段结论

1. **语义终极命题恰好是逐点排中律。** 把判决位放进代码的类型（NV6b）后，`CentralQuestion U` 等价于「每个合法实现组合安全或不安全」（`MTSemanticStrength.cq_iff_logical`）。排中律推出它对一切研究域成立（`MTSemanticStrength.lem_central`）；反过来，它对一切研究域成立也推出排中律（`MTSemanticStrength.central_all_iff_lem`）。所以 MT-I 的 `CentralQuestion` 没有计算内容。保留原命题，改名记作 `MTSemanticStrength.SemanticCQ`。
2. **有效命题 `EffectiveCQ` 有计算内容。** 研究域同时固定原始输入的一阶表示（`MTEffective.RawRep`），Profile 代码、转换与判定过程都是 `list nat` 上的函数。`MTEffective.effective_semantic`：有效命题推出语义命题。`MTEffective.effective_raw_decider`：有效实例直接给出原始输入上的布尔判定器，形式是 Σ 类型（数据），不是存在性命题。
3. **两者之间的差距可以精确定位。** 对任意谓词 `P : nat -> Prop` 构造研究域 `MTEffective.unat`：语义命题 ⇔ `∀ n, P n ∨ ¬ P n`（`MTEffective.unat_semantic_iff`），有效命题 ⇔ `P` 有一个布尔判定器（`MTEffective.unat_effective_decider`、`MTEffective.unat_decider_effective`）。取 `P` 为停机谓词：排中律给出语义命题；有效命题会是判定停机的 Rocq 项。后者不存在是元层面事实，不是本文的 Rocq 定理。
4. **可表达性有三层**：`EffectiveExpressive ⇒ FunctionalExpressive ⇒ Expressive`（`MTExpressiveness.effective_functional`、`MTExpressiveness.functional_expressive`）。选择原理定理改指向函数层（`MTExpressiveness.expressive_functional_classical`）。
5. **可表达性是区分等价类的上下文精确关系；在满射条件下才是商空间嵌入**（MT-F07 更正，见 [`mt-v3.md`](mt-v3.md)）。 实现与 Profile 的单槽上下文等价（`MTEquivalence.ICE`、`MTEquivalence.PCE`）可以提升到多槽（`MTEquivalence.ice_lift`）。安全关系在两侧饱和后仍是安全关系（`MTEquivalence.saturate_secrel`）。全的安全关系把不同的实现类送到不同的 Profile 类（`MTCharacterization.class_separation`），这是必要条件。只需在每类的一个代表上给出安全关系，这是充分条件（`MTCharacterization.expressive_from_reps`）。二者合成表示定理 `MTRepresentation.representation`。
6. **逐点等价推不出全局可表达（MT16）。** `MTCharacterization.pointwise_not_global`：每个实现都和某个 profile 安全等价，各自用一个安全关系，但不存在统一的安全关系；两个安全关系的并不是安全关系（`MTCharacterization.union_not_secrel`）。安全关系族有向时逐点推出全局（`MTCharacterization.directed_expressive`）。
7. **类数是必要条件，不是充分条件（MT18）。** `MTMinimal.class_bound`：可表达时，两两不等价的实现族不长于 Profile 类的任意有限代表表（构造性的 |I/~| ≤ |P/~|）。`MTMinimal.count_not_sufficient`：两类对两类，仍不可表达。
8. **观测越细，可表达越难（MT19）。** 粗化观测保持一切安全关系（`MTMinimal.coarsen_secrel`）。合成实例在丢弃缓冲区大小的观测下可表达，观测保留缓冲区后，对任何观测映射都不可表达（`MTRepresentation.refinement_tradeoff`）。

## MT-F01：NV6b 与语义命题的强度

**构造。** `MTSemanticStrength.SigCode` 是依赖对 `{((C, ps, e), b) | LegalP C ps e ∧ (b = true ↔ SDSafeP SD C ps e)}`；表示 `MTSemanticStrength.sigpres` 的有效性是 `True`，判定过程 `MTSemanticStrength.sigD` 读出 `b`。

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 可靠 | `MTSemanticStrength.sigpres_sound` | 无 |
| 有效性可判定（常值 `true`） | `MTSemanticStrength.sigpres_valid` | 无 |
| `sigD` 是判定过程 | `MTSemanticStrength.sigpres_decidable` | 无 |
| 完备 ⇔ 每个合法 Profile 组合的 SD 判决满足 `P ∨ ¬P` | `MTSemanticStrength.sigpres_complete_iff` | 无 |
| `CentralQuestion U` ⇔ 每个合法实现组合 `ISafe ∨ ¬ISafe` | `MTSemanticStrength.cq_iff_logical` | 无 |
| 排中律 ⇒ 任意 `U` 满足 `CentralQuestion U` | `MTSemanticStrength.lem_central` | `PFLogic.LEM` 作为前提 |
| 任意 `U` 满足 ⇒ 排中律 | `MTSemanticStrength.central_lem` | 研究域 `MTSemanticStrength.upred` |

`cq_logical` 方向用 MT-I 的 `MTCentral.central_system` 与表示的完备性：判定过程的布尔值决定了 `ISafe`。`logical_cq` 方向取研究域自身作 Profile 空间、oracle 作 SD（`MTCentral.id_expressive_adequate`），加上 NV6b 表示。

**为什么不能靠再加一个布尔有效性检查来修补。** NV6b 的代码都有效，有效性检查是常值函数；判决位由代码类型里的证明保证。MT-I 的 `Admissible` 对代码类型没有要求，所以任何外延的有效性条件都挡不住 NV6b。修补的办法是固定代码类型为一阶数据，并要求从原始输入到代码的转换本身是一个函数，即 MT-F03。

**意义。** 语义命题的强度就是逐点排中律：在经典元理论里它总是成立，在构造性元理论里它等价于每个合法组合的安全性在逻辑上可判定。它不说明存在算法。MT-I 第 4 条结论中「实质在 Decidable」需要改读：在语义命题中 Decidable 也会被 NV6b 平凡满足，实质在有效版本。

## MT-F02：三层可表达性

| 层 | 定义 | 内容 |
| --- | --- | --- |
| 关系 | `MTExpressiveness.Expressive` | 存在全的安全关系 |
| 函数 | `MTExpressiveness.FunctionalExpressive` | 安全关系是函数 `Impl U -> Prof PS` 的图（MT-I 名为 `EffExpressive`） |
| 有效 | `MTExpressiveness.EffectiveExpressive` | 研究域给定的实现编码 `MTExpressiveness.ImplEnc`、Profile 解码 `MTExpressiveness.ProfDec`，以及作为数据的转换 `list nat -> list nat`；类型是 Σ 类型 |

蕴含：`MTExpressiveness.effective_functional`、`MTExpressiveness.functional_expressive`；`MTExpressiveness.expressive_functional_classical`（排中律与 `MTExpressiveness.ChoiceFor` 作为前提）只到函数层。函数层的函数可以没有算法；有效层的转换是数据，命题前提给不出它。

实例：`MTToy.toy_functional`、`MTToy.toy_effective`（编码 `MTToy.toy_ienc` 写出 pick 与 buf，转换是恒等）。`MTToy.lossy_not_effective`：同一空间函数可表达，但当实现编码丢掉转换需要的信息（常值编码）时，没有任何转换是精确的。编码属于研究域一侧，先于候选固定。

## MT-F03：SemanticCQ 与 EffectiveCQ

`MTEffective.RawRep U`（与研究域一起固定，不提 Profile、SD 或判决）：

- 原始输入是 `list nat`，有效性是布尔函数 `rvalid`；
- 解码函数 `rctx`、`rimpl`、`renv` 给出上下文、实现列表与环境；
- `r_sound`：有效输入解码为合法组合；`r_complete`：每个合法组合都有有效输入。

`MTEffective.EffectiveCQ U R`（类型，不是命题）的字段：

| 字段 | 要求 |
| --- | --- |
| `e_PS`、`e_SD` | Profile 空间与安全定义 |
| `e_pvalid`、`e_pctx`、`e_pprof`、`e_penv` | Profile 代码（`list nat`）的布尔有效性与解码 |
| `e_psound`、`e_pcomplete` | Profile 代码可靠且完备 |
| `e_R`、`e_total`、`e_secrel` | 全的安全关系（因此 Expressive） |
| `e_adequate` | 充分性 |
| `e_tr` 与 `e_tr_valid`、`e_tr_ctx`、`e_tr_env`、`e_tr_rel` | 原始输入到 Profile 代码的转换：保持上下文与环境，组件逐个落在 `e_R` 中 |
| `e_D`、`e_dec` | Profile 代码上的布尔判定过程，在有效代码上与 SD 安全等价 |

| 结论 | 定理 |
| --- | --- |
| EffectiveCQ ⇒ SemanticCQ | `MTEffective.effective_semantic` |
| 原始输入上的 Σ 类型判定器 `fun r => e_D (e_tr r)` | `MTEffective.effective_raw_decider`、`MTEffective.raw_spec` |
| 判定器覆盖每个合法组合 | `MTEffective.effective_decides_all` |
| `unat P`：语义命题 ⇔ `∀ n, P n ∨ ¬P n` | `MTEffective.unat_semantic_iff` |
| `unat P`：有效实例 ⇒ `P` 的布尔判定器；判定器 ⇒ 有效实例 | `MTEffective.unat_effective_decider`、`MTEffective.unat_decider_effective` |
| 合成实例的有效实例，可运行 | `MTToyEffective.toy_effective_cq`、`MTToyEffective.toy_run_unsafe`、`MTToyEffective.toy_run_safe` |

**候选表示不依赖安全答案。** 代码类型固定为 `list nat`，判决不能放进代码类型。转换可以计算判决并写进 Profile 代码，但那样它本身就是原始问题的判定器：`effective_raw_decider` 正是这个意思。对合成实例，`scripts/mt-indep.py` 检查原始表示（`MTToyEffective.rv` 等）、Profile 解码与转换 `MTToyEffective.toy_tr` 的定义闭包不含标准、SD、判决函数与判定过程。

**合成实例。** 原始输入 `[n; pick₁; buf₁; …; pickₙ; bufₙ; 消息…]`，Profile 代码 `[n; pick₁; …; pickₙ; 消息…]`，转换丢弃缓冲区大小。`MTToyEffective.toy_raw_decider [2; 1; 7; 0; 9; 1]` 用 `vm_compute` 算出 `false`（两跳对有歧义消息读法不同），`[2; 1; 7; 0; 9; 0]` 算出 `true`。

**Rocq 内部与元层面的保证。**

| 保证 | 层面 | 依据 |
| --- | --- | --- |
| `EffectiveCQ` 的每个字段、`effective_semantic`、`raw_spec` 的规格 | Rocq 内部 | 定理 |
| `effective_raw_decider` 是数据（Σ 类型），可以求值 | Rocq 内部 | 定义以 `Defined` 结束，`vm_compute` 求值 |
| 实例是闭合、无公理的项 | Rocq 内部检查 | `scripts/check-mt.sh` 对 `toy_effective_cq`、`toy_raw_decider`、`effective_raw_decider` 等运行 `Print Assumptions` |
| 闭合、无公理的 `list nat -> bool` 项是算法 | 元层面 | 演算的规范化；没有在 Rocq 内部形式化可计算性 |
| 停机谓词下 `unat` 有语义解而无有效解 | 元层面 | 停机不可判定，加上上一行的解读；Rocq 内部只有 `unat_semantic_iff` 与 `unat_effective_decider` |
| 命题前提（排中律、选择）给不出 Σ 类型判定器 | 元层面 | `Prop` 消去到 `Type` 的限制；本文的经典定理都只结论到 `SemanticCQ` |
| 转换与代码不含判决 | 源码审计 | `scripts/mt-indep.py` |

没有形式化图灵机；可计算性的含义是一阶数据上的构造性函数。

## MT-F04：文档更正

- `MTToy` 不是有限实例。`buf : nat`，组件列表与消息列表任意长，研究域是无限的。它说明的是：无限研究域中，每个具体输入（有效代码）恰有一条执行，执行可有效枚举（`MTToy.toy_en`），并且有一个统一的判定过程（`MTToy.toy_D`）。`theories/MTToy.v` 的头注释与 [`mt-v1.md`](mt-v1.md) 已改。
- `MTDecision.count_not_finite` 的 profile 是单状态循环：无穷的是轨迹集合，不是状态空间。无穷轨迹集合、无限状态空间与研究域大小是三个不同的量。

## MT11–MT13：上下文等价与商语义

| 编号 | 定义与结论 | 定理 |
| --- | --- | --- |
| MT11 | 实现上下文等价 `ICE i j`：两者都在定义域中，任何合法组合中把一个槽位的 `i` 换成 `j`，观察集合不变 | `MTEquivalence.ice_refl`、`MTEquivalence.ice_sym`、`MTEquivalence.ice_trans`（定义域上的等价关系） |
| MT11 | 单槽定义提升到同时替换任意多个槽位 | `MTEquivalence.ice_lift`、`MTEquivalence.ice_legal` |
| MT12 | Profile 上下文等价 `PCE`，同样的性质 | `MTEquivalence.pce_refl`、`MTEquivalence.pce_sym`、`MTEquivalence.pce_trans`、`MTEquivalence.pce_lift` |
| MT13 | 安全关系两侧按 `ICE`、`PCE` 饱和后仍是安全关系 | `MTEquivalence.saturate_secrel`、`MTEquivalence.saturate_incl` |
| MT13 | `SecEq` 在两侧等价下不变 | `MTEquivalence.seceq_ice`、`MTEquivalence.seceq_pce` |

所以可表达性只依赖商 `I/ICE` 与 `P/PCE`。

## MT14–MT15：必要条件与充分条件

| 编号 | 结论 | 定理 | 前提 |
| --- | --- | --- | --- |
| MT14 | 全的安全关系反映等价：像 `PCE` 等价 ⇒ 原像 `ICE` 等价 | `MTCharacterization.secrel_reflects` | `Total`、`SecRel` |
| MT14 | 不同实现类的像在不同 Profile 类中 | `MTCharacterization.class_separation`、`MTCharacterization.expressive_separates` | 同上 |
| MT14 | 关系满射到 Profile 定义域时还保持等价 | `MTCharacterization.secrel_preserves` | `MTCharacterization.Onto`、`SecRel` |
| MT15 | 只需在每个 `ICE` 类的一个代表上给出安全关系 | `MTCharacterization.expressive_from_reps` | 代表集合与一个在其上全的安全关系 |

必要条件的含义：Profile 空间必须能用上下文区分任何两个可区分的实现类。

## MT16：全局一致性

问题：逐点 `∀ I ∃ P, I ≈sec P` 是否推出 `Expressive`？

**否。** 研究域取 MT-I 的 `MTContext.uagree`（观察是全部组件是否一致），Profile 空间 `MTCharacterization.punit` 只有一个 profile，组合总是观察到 `true`。

- `MTCharacterization.punit_pointwise`：`true` 与 `false` 各自由一个安全关系 `MTCharacterization.rconst` 与唯一的 profile 相关（全是同一值的组合总是一致）；
- `MTCharacterization.punit_not_expressive`：全的关系必须同时含两者，组合 `[true; false]` 观察到 `false`，profile 组合只观察到 `true`；
- `MTCharacterization.union_not_secrel`：两个安全关系的并不是安全关系；
- `MTCharacterization.pointwise_not_global`：逐点成立、全局不成立，且安全关系族不是有向的。

同一研究域上 MT-I 的 `MTContext.agree_eq_secrel` 给出可表达的空间，所以失败来自 Profile 空间，不是研究域。

**正面条件。**

| 条件 | 结论 | 定理 |
| --- | --- | --- |
| 安全关系族有向（任意两个包含于第三个） | `SecEq` 本身是安全关系 | `MTCharacterization.directed_seceq` |
| 有向 + 逐点 | `Expressive` | `MTCharacterization.directed_expressive` |
| 逐点 + `SecEq` 上下文精确 | `Expressive` | `MTCharacterization.pointwise_exact_expressive` |
| 可表达 | 逐点 | `MTCharacterization.pointwise_of_expressive` |

证明的关键是 `MTCharacterization.forall2_directed`：一个组合只有有限个槽位，有向性把各槽位的关系合并成一个；空关系是安全关系（`MTCharacterization.empty_secrel`），因为合法组合至少有一个槽位。

## MT17：组合闭包

| 结论 | 定理 |
| --- | --- |
| 安全关系与 Profile 到 Profile 的安全关系 `MTCharacterization.PSecRel` 复合，仍是安全关系 | `MTCharacterization.secrel_compose` |
| 可表达空间经一个全的 `PSecRel` 到另一个空间，后者可表达 | `MTCharacterization.expressive_compose` |
| 有向族中两个安全关系的并是安全关系 | `MTCharacterization.directed_union` |
| 饱和保持安全关系 | `MTEquivalence.saturate_secrel` |

抽象的抽象仍是抽象：实现 → 细 Profile → 粗 Profile 的链条可以逐段证明。

## MT18：最小表示

| 结论 | 定理 |
| --- | --- |
| 全的安全关系把两两不 `ICE` 等价的有限实现族送到两两不 `PCE` 等价的 profile 族 | `MTMinimal.class_family` |
| 若有限表 `reps` 覆盖每个 `PCE` 类，则两两不等价的实现族长度 ≤ `length reps`（构造性的 \|I/~\| ≤ \|P/~\|） | `MTMinimal.class_bound` |
| 类数界不充分：`uagree` 有两个实现类，`MTMinimal.phead`（观察第一个 profile）有两个 Profile 类，仍不可表达 | `MTMinimal.count_not_sufficient`、`MTMinimal.agree_two_classes`、`MTMinimal.head_two_classes` |

`class_bound` 只是单向的必要条件，没有提升为等价。

## MT19：观测细化

| 结论 | 定理 |
| --- | --- |
| 用任意映射 `g` 粗化观测，安全关系保持 | `MTMinimal.coarsen_secrel`、`MTMinimal.coarsen_expressive` |
| 合成实例的观测是细观测丢弃缓冲区 | `MTRepresentation.toy_coarse_obs` |
| 细观测保留缓冲区后，只有 pick 的 profile 对任何观测映射都不可表达 | `MTRepresentation.fine_not_expressive` |
| 合起来：同一 Profile 空间，粗观测可表达，细观测不可表达 | `MTRepresentation.refinement_tradeoff` |

观测粒度与可表达性此消彼长：观测越细，独立标准能区分的越多，Profile 空间要保留的信息也越多。

## MT20：表示定理

`MTRepresentation.representation`：设 `S` 是定义域中的实现集合，且与每个 `ICE` 类相交。则

  `Expressive PS` ⇔ 存在安全关系 `R`，在 `S` 的每个元素上有像。

`MTRepresentation.representation_on`：此时还可以要求 `R` 只涉及 `S` 中的实现。与 MT14 合起来：可表达性是一个区分等价类的上下文精确关系，并且只需在代表上检查。它诱导良定义的单射商映射 I/ICE → P/PCE 还需要满射条件 `MTCharacterization.Onto`（`MTCharacterization.quot_corr`）；缺少该条件时等价保持可以失败（`MTCharacterization.eqpres_needs_onto`）。界限：逐点等价不够（`MTCharacterization.pointwise_not_global`），类数界也不够（`MTMinimal.count_not_sufficient`）。

实例：`MTRepresentation.toy_buf_ice`（合成实例中缓冲区大小对上下文不可见，每类有缓冲区为 0 的代表）；`MTRepresentation.toy_reps_expressive` 只用缓冲区为 0 的实现上的关系得到可表达性（`MTRepresentation.secrel_sub`：安全关系的子关系仍是安全关系）。

## 对终极命题证明义务的推进

| 义务 | 本阶段 | 现状 |
| --- | --- | --- |
| 命题的强度 | 语义命题 ⇔ 逐点排中律（MT-F01） | 已定位：语义命题在经典元理论中平凡 |
| 有计算内容的命题 | `EffectiveCQ` 与 Σ 类型判定器（MT-F03） | 定义完成；HTTP 研究域上未证 |
| Expressive 的结构 | 商语义、必要与充分条件、表示定理（MT11–MT15、MT20） | 抽象层已证；HTTP 研究域上需要先确定 `ICE` 类 |
| Expressive 何时不可能 | 逐点不推全局、类数界不充分、细观测破坏可表达（MT16、MT18、MT19） | 各有严格反例 |
| Expressive 的构造方法 | 代表约化、复合、饱和（MT15、MT17） | 可用于逐段构造 |

## 检查

- `scripts/check-mt.sh`：`theories/MT*.v` 无 `Admitted`、无公理、无经典库；基础文件（现在 14 个，含本阶段 5 个）只依赖 Stdlib、PF、PS、MT，不依赖实例文件；全部定理、引理与例子以及 MT-F02/F03 的 Σ 类型定义闭合（`Print Assumptions`）；本文与 [`mt-v1.md`](mt-v1.md) 引用的 MT 名字都存在。
- `scripts/mt-indep.py`：基础文件定义的闭包不含候选定义；`MTToy` 的标准与 SD 互不引用；`MTToyEffective` 的原始表示、Profile 解码与转换不含标准、SD、判决函数与判定过程；SD v1.0 与 DA 的三个标准互不引用。

## 尚未解决的问题

- HTTP 研究域上的 `RawRep` 与 `EffectiveCQ`：需要先固定研究域与原始输入的编码（MT-O1）。
- HTTP 研究域上的 `ICE` 类：哪些实现差异对一切上下文不可见，决定 Profile 空间至少要保留什么。
- 有向性之外的全局一致性条件；`class_bound` 的逆命题在什么附加条件下成立。
- 在 Rocq 内部表达「不存在判定器」需要可计算性理论；本文只在元层面陈述。
