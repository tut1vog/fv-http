# MT-IV-A：有效表示与判定的基础（MT91–MT100）

MT-III 闭合了语义充分性与忠实性的一般理论。MT-IV 回答最后一个基础问题：已经有充分表达能力的形式系统，在什么条件下有有效、统一、终止的判定过程。本批次只处理前提：**一个数学函数的存在，在什么意义下可以称为算法。**

本批次完全在一般形式化验证层面，用合成与非 HTTP 抽象实例，不涉及任何产品判定或漏洞。

新增文件：`theories/MTEffPres.v`（基础文件，只复用 `PFLogic`、`MTDecision`、`MTEffective` 及其依赖）。没有 `Admitted`，没有新的全局公理；唯一选择与排中律只作为前提或结论出现。原有定义全部保留。

## 0. 结论

1. **判定分三层。** `Prop` 中的析取（`MTEffPres.LogDec`）、`Type` 中的和类型（`MTEffPres.SumDec`）与布尔过程（`MTEffPres.BoolDec`）。后两层构造性互换（`MTEffPres.sum_bool`、`MTEffPres.bool_sum`）。第一层恰好是「每一点上存在一个布尔值」（`MTEffPres.log_pointwise`）；要得到一个统一函数需要唯一选择作前提（`MTEffPres.log_uniform_uc`）。
2. **两个半判定加析取就够了。** 若性质和它的否定都能由布尔过程半判定，`LogDec` 就给出 `BoolDec`，用搜索实现，不需要任何公理（`MTEffPres.post_dec`）。
3. **覆盖何时已经给出编码器。** 表示的覆盖只是 `Prop` 中的存在。当研究对象有可判定相等时，搜索直接给出编码器（`MTEffPres.cover_encoder`），任意两个表示之间也有可计算的翻译（`MTEffPres.search_translation`）。没有可判定相等时，`Prop` 层的对应总是存在（`MTEffPres.prop_translation`），不携带任何计算内容。
4. **表示变换下的保持需要翻译数据。** 给定 `MTEffPres.Translation`，代码层判定沿翻译迁移（`MTEffPres.transport_code`）。
5. **过强的统一要求就是经典原则。** 要求每个性质都有判定过程，推出排中律（`MTEffPres.uniform_all_lem`）；要求每个半判定性质都有，推出有限全知原则（`MTEffPres.uniform_halt_lpo`）。在一个实例上答对的函数不是判定器（`MTEffPres.instance_not_decider`）。

## 1. MT91：现有计算性定义审计

| 定义 | 层次 | 计算数据 | 输入有有效表示 | 任意函数参数 | 经典依赖 | 闭合实例 | 可直接求值 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `MTDecision.LogicalDec` | `Prop` | 无 | `Code pr` 任意类型 | — | 无（`lem_logical` 以排中律为前提） | `toy_decidable` 推出 | 否 |
| `MTDecision.ValidDec` | `Prop`（`exists vd`） | 无（存在性） | 否 | `Valid` 任意 | 无 | 语义强度见 `MTSemanticStrength.sigpres_valid` | 否 |
| `MTDecision.Decidable` | `Prop`，带函数参数 `D` | `D` 是给定函数 | 否（`Code` 任意类型） | 是：`D`、`Valid`、`dctx` | 无 | `MTToy.toy_decidable` | 实例可 |
| `MTDecision.BoundedDec` | `Prop`，带 `Db` | 同上 | 否 | 是 | 无 | 本仓库无闭合实例 | — |
| `MTExpressiveness.EffectiveExpressive` | `Type`（`sig`） | 有：`t : list nat -> list nat` | 代码是 `list nat` | 是：`ie`、`pd` 是任意函数 | 无 | `MTToy.toy_effective` | 是 |
| `MTPropExpr.EffectiveUniform` | `Prop` | 无 | 编码 `ej`、`eo` 是任意函数 | 是 | 无 | 一般定理（`bool_eff_iff`） | 否 |
| `MTEffective.RawRep` | `Type` 记录 | 有：`rvalid` 与解码 | 代码是 `list nat` | 解码是记录字段 | 无；覆盖只在 `Prop` | `MTHttpEff.h1c_rawrep`；完整 H1 无（`h1_no_rawrep`） | 解码可 |
| `MTEffective.EffectiveCQ` | `Type` 记录 | 有：`e_tr`、`e_D` | 原始输入 `list nat` | 无（全是记录字段） | 无 | `MTToyEffective.toy_effective_cq` | 是 |
| `MTEffective.EffectiveCQFor` | `Type` 记录 | 有：`f_tr`、`f_D` | 同上 | `PS`、`SD` 固定为参数 | 无 | 无（固定 HTTP 体系开放） | — |
| `ESObsDec.Decidable` / `Executable` | `Prop` / `Type` | `Executable` 有 | 输入是事件列表与 `nat` | 策略任意 | 无 | 见 ES 分支 | `Executable` 实例可 |
| `ILCompute.Decidable` | `Prop`（`exists f`） | 无 | `nat` | — | 无 | — | 否 |

审计依据：源码（REVIEW）。闭合实例列只列本仓库中能找到的项。一个记录是否有效，取决于构造它的项是否闭合，这是项的性质，不是记录类型的性质。

桥接：`MTEffPres.rawrep_pres` 把任何 `RawRep` 读成合法组合上的表示；`MTEffPres.decidable_booldec` 把带给定 `D` 的 `Decidable` 读成合法代码上的 `BoolDec`。两者都不改原定义，也不证明 `D` 可计算。

## 2. MT92：三个层次

| 从 | 到 | 条件 | 定理 |
| --- | --- | --- | --- |
| `SumDec` | `BoolDec` | 无 | `MTEffPres.sum_bool` |
| `BoolDec` | `SumDec` | 无 | `MTEffPres.bool_sum` |
| `inhabited BoolDec` | `LogDec` | 无 | `MTEffPres.bool_log` |
| `LogDec` | 逐点布尔值 | 无 | `MTEffPres.log_pointwise` |
| `LogDec` | 统一函数（`Prop` 中） | 唯一选择 | `MTEffPres.log_uniform_uc` |
| `LogDec` + 两个半判定 | `inhabited BoolDec` | 无 | `MTEffPres.post_dec` |

`LogDec` 不能直接给出数据，因为 `Prop` 中的析取不能消去到 `bool`。这是 Rocq 的类型规则，属于元层面的依据，不是一个内部定理。

## 3. MT93–MT95：表示与表示变换

一个表示 `MTEffPres.EPres` 由合法性判定 `pv`（布尔函数）、解码 `pd`、可靠性（合法代码解出研究对象）和覆盖（每个研究对象有代码）组成。

| 性质 | 在接口中的位置 | 状态 |
| --- | --- | --- |
| Coverage | `pcover`（`Prop`） | 要求 |
| Soundness | `psound` | 要求 |
| Validity | `pv` 是布尔函数 | 要求 |
| Round-trip | `MTEffPres.Encoder`：编码后解码回原对象 | 数据；可判定相等时自动（`cover_encoder`） |
| Canonicality | `MTEffPres.Canonical` | 不要求；`repeated` 不规范，`unary` 规范（`repeated_not_canonical`） |
| Effectiveness | 项是否闭合 | 元层面，不在接口内 |

保持结论：
- 有编码器时，代码层判定给出对象上的判定（`MTEffPres.enc_decides`）。
- 对象层判定总给出代码层判定（`MTEffPres.dom_decides_code`）。
- 没有编码器时，代码层判定只给出逻辑判定（`MTEffPres.code_log`）。
- 换表示要有翻译（`MTEffPres.transport_code`）。抽象上的对应（`prop_translation`）不够。

## 4. MT96–MT97：性质与统一计算

| 陈述 | 量词 | 内容 |
| --- | --- | --- |
| 每个对象有确定真值 | — | 排中律，未假设 |
| 每点一个判决 | `∀x ∃b` | 等价于 `LogDec` |
| 一个统一数学函数 | `∃d ∀x` | `Prop` 中；需唯一选择从逐点得到 |
| 一个统一计算过程 | 数据 `BoolDec` | 不能由上一行在内部推出 |

过强要求：`MTEffPres.uniform_all_lem`、`MTEffPres.uniform_halt_lpo`。MT-I 中「固定候选前的统一命题等价于排中律」是同一现象。

## 5. MT98：计算依据登记

与 L1–L4 实现证据等级分开。

| 证据 | 可以支持 | 不能支持 |
| --- | --- | --- |
| 数学存在定理 | 满足规约的对象存在 | 算法存在 |
| 构造性数据 | 项里有可用的计算内容 | 当它带函数参数时，参数可计算 |
| 闭合无公理项 | 给定演算与输入表示下的计算依据 | 复杂度、现实环境中的运行 |
| `vm_compute` | 指定实例可求值 | 一般判定性（`instance_not_decider`） |
| 抽取与运行 | 外部执行环境中的经验证据 | 证明 |
| 内部可计算性证明 | 相对某个明确计算模型的可计算性 | 本仓库目前没有 |

内部可计算性（例如「`d` 是某计算模型中的可计算函数」）本仓库无法陈述：没有引入计算模型。这一层登记为 OPEN。

## 6. MT99：抽象实例

| 实例 | 展示 | 定理 |
| --- | --- | --- |
| `unary` 与 `even_dec` | 有效表示与统一构造性判定 | `MTEffPres.even_unary`、`MTEffPres.even_unary_runs` |
| `Halts f` 上的 `unary` 表示 | 有语义表示、没有计算依据 | `MTEffPres.halt_sem`、`MTEffPres.uniform_halt_lpo` |
| `unary` 与 `repeated` | 两种表示、有效翻译保持判定 | `MTEffPres.unary_to_repeated`、`MTEffPres.repeated_to_unary`、`MTEffPres.even_unary` |

## 7. MT100：回答

1. **现有各类可判定性定义的实际数学强度？** 见第 1 节表格。`Prop` 中的 `exists` 定义只主张函数存在；带函数参数的定义不保证参数可计算。
2. **哪些已提供计算数据？** `EffectiveExpressive`、`RawRep`、`EffectiveCQ`、`EffectiveCQFor`、`ESObsDec.Executable`。
3. **哪些仍允许任意函数参数？** `Decidable`、`BoundedDec`、`EffectiveExpressive`（`ie`、`pd`）、`EffectiveUniform`。
4. **主张算法存在需要什么额外假设？** 闭合无公理的项，或明确计算模型下的可计算性定理。在 Rocq 内部，唯一选择只能从逐点判定得到数学函数。
5. **如何避免把有限实例求值当作一般判定？** 一般判定必须是对全部输入量化的定理加上闭合的项；`vm_compute` 实例只支持该实例。
6. **MT-IV-B、C 还要解决什么？** 有限状态、有限轨迹、有界语义各保证什么（`bounded_cutoff`、`enum_decidable` 的适用条件）；`BoundedDec` 缺少闭合实例；一般抽象系统的不可判定性边界；是否引入计算模型。

## 8. 局限

- 审计是人工审查（REVIEW），表中事实由源码支持。
- `MTEffPres` 不涉及 HTTP。当前 Profile v3 与 SD 1.0 在任何 HTTP 子研究域上的判定过程仍未给出。
- `cover_encoder` 的搜索只保证终止，不保证效率。
