# MT-IV-D：性质相对的可判定性（MT-F38–MT-F41、MT121–MT130）

问题：给定研究域 `W`、性质 `Q`、抽象 `α`，且 `α` 对 `Q` 语义充分，什么附加条件下能在抽象值上有效判定 `Q`？只用一般数学对象与合成模型，不涉及任何 HTTP 产品。

新增文件 `theories/MTRelDec.v`。MT-F39、MT-F40 在 `theories/MTComput.v`。没有 `Admitted`，没有新的全局公理；原有定义不变。

## 0. 结论

1. **语义充分不给出抽象判定器。** 在程序可枚举且对取反封闭的模型中，存在充分的抽象和可直接判定的性质，却没有可计算的全局抽象判定器（`MTRelDec.no_total_abstract`，实例 `MTRelDec.modn_no_total_abstract`）。
2. **上一实例的障碍来自模型的表达限制，不在像之外（MT-F42 更正）。** `modnM` 实例的研究域是全部 `nat × nat`，抽象像是全部 `nat`（`MTRelDec.modn_domain_total`、`MTRelDec.modn_image_total`），没有像外输入。需要分开登记两个问题：
   - 像上判定扩展到全域判定：判定器只需在像上正确，但要对所有抽象值停机。本实例不涉及。
   - Rocq 判定到模型内程序的转换：`MTRelDec.image_dec` 给出的是带像成员证明的 Rocq 判定数据，与 `MTRelDec.no_total_abstract` 的模型内结论不在同一层。
3. **代表元函数是充分条件**（`MTRelDec.abs_from_rep`）。模型层它不是必要条件（`MTRelDec.no_computable_rep`）；`MTRelDec.rep_not_needed` 只说明常真性质的构造用不到代表元。见第 3 节。
4. **细化要给出因子映射。** 有 `g` 时判定器可传递；模型复合封闭、只有语义细化时仍可能失效（`MTRelDec.effective_refine`、`MTRelDec.semantic_refinement_not_enough`）。
5. **逐个可计算不等于一致可计算**（`MTRelDec.each_not_uniform`）；有限个性质可以合并（`MTRelDec.finite_uniform`）。
6. **合法输入要进入定义。** 只要求在合法输入上停机并正确时，同一性质可以从不可计算变为可计算（`MTRelDec.legal_domain_matters`）。

## 1. MT-F38–MT-F41

| 项 | 处理 |
| --- | --- |
| F38 | `MTFinite.obs_listing_not_decision` 改述为逻辑强度下界，不是不可计算性结论（[`mt-v11.md`](mt-v11.md) 与源码注释已改） |
| F39 | `MTComput.decides_data`：给定程序和正确性证明，直接返回判定数据；`MTComput.div3_decides_runs` 内核求值 |
| F40 | 两个前提分开展示：`MTComput.reduction_must_compute`（模型复合封闭，归约不可计算）；`MTComput.composition_must_hold`（归约和目标都可计算，复合不封闭） |
| F41 | [`mt-v12.md`](mt-v12.md) 第 8、9 节按研究目标分列所需条件，去掉「默认可判定」的概括 |

## 2. MT121：概念审计

| 概念 | 量词与类型 | 定义域 | 依赖 |
| --- | --- | --- | --- |
| `MTSufficiency.ObsSufficient` | `∃ QO : O → Prop, ∀ t ∈ 域`（`Prop`） | 给定域 | 无数据 |
| `MTRelDec.KerSufficient` | `∀ x y ∈ W`，同抽象值则同性质 | 给定域 | 与上一行等价（`MTRelDec.ker_iff_factor`） |
| `MTFinite.ObsRep` | 布尔函数加 `∀ t` 规约（数据） | 全域 | 强于充分性 |
| `MTRelDec.AbsDec` | 给定 `d`，`∀ x ∈ W` 正确 | `W` 的像；像外任意 | `ObsRep` 的受限域版本 |
| `MTEffective.EffectiveCQ`、`EffectiveCQFor` | 记录：翻译与判定器 | 合法代码 | 前者自带候选 Profile 与 SD，后者固定 |
| `MTComput.Computable` | `∃ 程序`，每个自然数上停机并正确 | 全部 `nat` | 给定模型 |
| `MTRelDec.ComputableOn` | 同上，只在合法输入上要求 | `V` | 全域版本是特例（`MTRelDec.decides_on_all`） |

固定候选抽象与按答案构造的抽象要分开：任何可判定性质都有两值充分抽象（`MTFinite.verdict_abstraction`），它不说明预先选定的机制有表达价值。本文的问题中 `α` 事先给定。

与 `MTDecision.Decidable` 对齐：它只要求在合法代码上正确，但函数本身是全函数。`ComputableOn` 是模型层的对应形式，不要求判定合法性。

## 3. MT122–MT124：研究域与传递条件

| 命题 | 状态 | 定理 |
| --- | --- | --- |
| 充分性向更小的域保持 | PROVED | `MTRelDec.sufficient_sub` |
| 合法域上充分 ⇒ 全空间充分 | DISPROVED | `MTRelDec.domain_matters` |
| 抽象判定器 ⇒ 语义充分 | PROVED | `MTRelDec.abs_dec_sufficient` |
| 抽象判定器 ⇒ 原性质可判定（作为 Rocq 函数） | PROVED | `MTRelDec.abs_to_pointwise` |
| 原性质可判定 + 充分 + 代表元函数 ⇒ 抽象判定器 | PROVED | `MTRelDec.abs_from_rep` |
| 存在抽象判定器 ⇒ 存在可计算代表元 | DISPROVED（模型 `parM`，三个对象） | `MTRelDec.no_computable_rep` |
| 存在抽象判定器 ⇒ 存在 Rocq 代表元数据或数学代表元 | OPEN | 无反例，也无证明 |
| `nat` 域、域可判定、抽象值可比较 ⇒ 像上判定器 | PROVED | `MTRelDec.image_dec`（要求像成员的证明） |
| 原性质可判定 + 充分 ⇒ 全局抽象判定器 | DISPROVED（模型内） | `MTRelDec.no_total_abstract` |

代表元分三层：数学代表元 `MTRelDec.MathRep`（`Prop`）、数据 `MTRelDec.RepData`、模型内可计算 `MTRelDec.ComputableRep`。数据给出数学存在（`MTRelDec.rep_data_math`）。`MTRelDec.no_computable_rep` 中研究域非空且有三个抽象值，模型复合封闭，全局抽象判定器可计算，代表元数据存在，却没有可计算的代表元；它反映的是该模型能输出的函数很少。

`MTRelDec.no_total_abstract` 的构造：对象是「程序 `i` 在输入 `i` 上用燃料 `k` 已给出一个位」，性质是该位为 1，抽象丢掉燃料。性质可直接求值（`MTRelDec.qt_dec`），抽象充分（`MTRelDec.total_sufficient`）。全局抽象判定器会区分对角程序的两种回答，取反后自相矛盾。这里的「原性质可判定」指 Rocq 函数；本文没有声称它在同一模型中对配对编码可计算。

## 4. MT125、MT126：独立性与细化

| 抽象映射可计算 | 抽象谓词可计算 | 复合性质 | 实例 |
| --- | --- | --- | --- |
| 否 | 是 | 不可计算 | `MTComput.reduction_must_compute` |
| 是 | 是 | 不可计算（模型不复合封闭） | `MTComput.composition_must_hold` |
| 是（恒等） | 否 | 不可计算 | `MTComput.diagonal` |
| 是 | 是 | 可计算 | `MTRelDec.even_transferred` |

细化（MT-F44）：`MTSufficiency.refine_sufficient` 说明语义充分性沿细化保持。判定器沿细化的情况：

| 情形 | 结果 | 定理 |
| --- | --- | --- |
| 有因子映射 `g`（Rocq 层） | 判定器传递 | `MTRelDec.effective_refine` |
| 模型层有可计算的 `g`、可计算的抽象谓词且复合封闭 | 保持 | `MTRelDec.refine_computable`（复用 `MTComput.preserve`）、`MTRelDec.refine_correct`（MT-F46；原 `MTRelDec.refine_preserves` 以复合后性质可计算为前提，只是改写） |
| 模型复合封闭，只有语义细化 | 可能失效 | `MTRelDec.semantic_refinement_not_enough` |
| `g` 可计算，模型不复合封闭 | 可能失效 | `MTRelDec.refinement_not_effective` |

## 5. MT127、MT128：统一性

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 有限个性质，携带数据的判定器集合 | 返回统一判定数据（索引可比较） | `MTRelDec.finite_uniform_data`，求值 `MTRelDec.finite_uniform_runs`（模型层的分派需要额外封闭性，OPEN） |
| 有限个性质，逐个只知道判定数据存在（`inhabited`） | 只得到统一判定数据的存在（`Prop`） | `MTRelDec.finite_uniform` |
| 一族性质，逐个模型可计算 | 不一定有统一程序 | `MTRelDec.each_not_uniform`（排中律用于选取每个成员的程序） |
| 每个对象可判定 | 不给出「所有对象都满足」的判定；要求统一得到则推出 WLPO | `MTRelDec.pointwise_not_universal` |
| 给定附加结构时的全称判定 | 有限列表、有限状态 | `MTFinite.obs_rep_safety`、`MTFinite.reach_dec`、`MTSystem.repr_safe`（只给归约，不给判定） |

## 6. MT129：模型内传递

| 条件 | 结论 |
| --- | --- |
| 模型中任意程序可接在可计算函数之后（`MTRelDec.PreComposes`）；`f` 可计算；合法输入映到合法抽象值且性质对应 | 抽象上的 `ComputableOn` 传到原性质（`MTRelDec.on_transfer`） |
| 正例 | 奇偶抽象把「是偶数」传到两值域上的「等于零」（`MTRelDec.even_transferred`，模型 `MTComput.parM`） |
| 反例 | 缺少可计算归约或复合封闭性（第 4 节） |

## 7. MT130：适用范围与冻结

本阶段的结论适用于：`nat` 编码上的参数化计算模型，以及 Rocq 层的一般类型。冻结的主张：

- 语义充分性、判定数据、模型可计算性是三层，向下不自动成立。
- 否定结果都相对于具体模型性质（可枚举、取反封闭、复合不封闭），不是任何 HTTP 性质的不可判定性。

OPEN：固定候选 Profile 与 SD 在 HTTP 合法域上的抽象判定器与其计算性；带通用求值器的模型；部分合法性谓词本身不可判定时的处理。

## 8. 八维评价

| 维度 | 结论 | 状态（证据） |
| --- | --- | --- |
| Expressiveness | 不改变表达能力结果 | 见 [`mt-v9.md`](mt-v9.md) |
| Adequacy | 不改变 SD 的评价 | 见 [`mt-v8.md`](mt-v8.md) |
| Soundness | 抽象判定器推出语义充分 | PROVED（ROCQ） |
| Completeness | 语义充分不推出全局抽象判定器 | DISPROVED（ROCQ，模型内） |
| Effectiveness | 给定因子映射或代表元时可传递 | CONDITIONAL（ROCQ） |
| Decidability | 固定 HTTP 候选的可判定性未研究 | OPEN |
| External Validity | 参考模型不是真实编程语言 | OPEN（EXTERNAL） |
| Limitations | 见第 7 节 | — |
