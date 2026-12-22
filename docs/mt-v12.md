# MT-IV-C：计算模型与一般判定边界（MT-F34–MT-F37、MT111–MT120）

此前的 MT 结果区分了「逻辑上可判定」和「有 Rocq 判定函数」。本阶段补上第三层：相对于明确的计算模型是否存在程序。只用一般数学问题和合成实例。

新增文件 `theories/MTComput.v`（基础文件，只复用 `PFLogic`、`PFDecide`、`MTEffPres` 及其依赖）。MT-F34–MT-F36 在 `theories/MTFinite.v`，相应更正写在 [`mt-v11.md`](mt-v11.md)。没有 `Admitted`，没有新的全局公理；原有定义和 `theories/dune` 的依赖范围不变。

## 0. 决策

**现在不引入外部可计算性理论库。** 理由见第 8 节。若以后需要具体模型下的结论，放在独立的桥接目录，不进入 `theories/`。

## 1. 三种「可判定」

| 名称 | 定义 | 含义 |
| --- | --- | --- |
| 逻辑可判定 | `MTComput.LogicalDecidable` | 每个输入上 `P n ∨ ¬ P n`（`Prop`） |
| 构造性可判定 | `MTComput.ConstructivelyDecidable` | 一个 Rocq 布尔函数加正确性证明（数据） |
| 模型 M 下可计算 | `MTComput.Computable` | `M` 中有一个程序，在每个输入上停机并给出正确的位 |

计算模型 `MTComput.Model` 只要求：程序类型、带燃料的求值器、燃料增加时答案不变。接口不说哪些函数可计算。

| 关系 | 状态 | 定理 |
| --- | --- | --- |
| 模型可计算 ⇒ 有 Rocq 判定数据（`inhabited`） | PROVED | `MTComput.computable_data`（靠搜索，无公理） |
| 模型可计算 ⇒ 逻辑可判定 | PROVED | `MTComput.computable_logical` |
| 有 Rocq 判定数据 ⇒ 在给定模型中可计算 | DISPROVED | `MTComput.mod_not_computable` |
| 在「全部 Rocq 函数」模型中两者等价 | PROVED | `MTComput.all_computable` |
| 逻辑可判定 ⇒ 模型可计算 | DISPROVED（排中律作前提） | `MTComput.lem_not_computable` |

## 2. MT111：计算性主张审计

方法为源码与文档审查（REVIEW）。「函数参数」指陈述中被全称量化或作为输入的函数。

| 主张 | 完整陈述与表示 | 函数参数 | 方向与逻辑原则 | 能支持的主张 | 尚未建立 |
| --- | --- | --- | --- | --- | --- |
| `MTDecision.Decidable` | 给定 `D : Code → bool`，在合法代码上与 `SafeCode` 一致 | `D` | 推出 `LogicalDec` | 有一个满足规约的 Rocq 函数 | 某计算模型中的程序 |
| `MTDecision.lem_logical` | 排中律 ⇒ `LogicalDec` | 无 | 单向 | 只是逻辑可判定 | 任何算法 |
| `MTDecision.enum_decidable`、`bounded_cutoff` | 有枚举或截断界时构造 `Decidable` | `en`、`vb`、`Db`、`B` | 单向 | 相对这些函数的构造 | 这些函数本身可计算 |
| `MTEffective.EffectiveCQ` | 代码为 `list nat` 的翻译与判定记录 | 记录字段 | 与 `RawDecidable` 互推 | 闭合实例是可求值的项 | 「闭合项即算法」是元层面解读 |
| `MTEffective` 中停机分离的说明 | `unat P` 取停机谓词 | — | — | 元层面解读（文件注释和 [`mt-v2.md`](mt-v2.md) 已如此标注） | Rocq 内部定理 |
| `MTEffPres.post_dec_data` | 两个半判定加 `LogDec` ⇒ `BoolDec` | 两个半判定器 | 单向 | 构造性数据 | 半判定器可计算 |
| `MTEffPres.uniform_all_lem`、`uniform_halt_lpo` | 一致判定要求 ⇒ LEM、LPO | — | 单向下界 | 逻辑强度 | 不可计算性 |
| `MTPropExpr.EffectiveUniform` | `Prop` 中的统一性 | — | — | 无数据 | 算法 |
| `MTFinite.reach_dec` | 有限状态不变量的布尔数据 | `next`、状态列表、`good` | 无原则 | 相对输入函数的构造 | 输入函数可计算 |
| `MTFinite.uniform_bound_lpo`、`image_listing_lpo` | 统一上界或像列表 ⇒ LPO | 监视函数 | 单向下界 | 逻辑强度 | 不可计算性 |
| PF 校准（`PFDecide.lpo_iff_seq_total` 等） | 序列族上的判定要求与 LPO、WLPO、MP | 判定器 | 部分为等价 | 逻辑强度 | 不可计算性 |
| `ILCompute.Decidable` | `∃ f : nat → bool`（`Prop`） | `f` | — | 存在 Rocq 函数 | 计算模型 |
| `ILCompute.lp_separation`、`separation_iff` | 以 `¬ Decidable P` 为前提 | — | 条件性 | 条件分离（[`il-v6.md`](il-v6.md) 已说明前提在无公理 Rocq 中不可证） | 无条件分离 |
| `ESObsDec.Decidable` | `∀ o l, Pol o l ∨ ¬ Pol o l` | — | — | **名称叫 Decidable，实际是逻辑可判定** | 算法 |
| `ESObsDec.Executable` | 布尔函数加规约 | `f` | — | 构造性数据 | 计算模型 |

文档中未加限定的「不可判定」：

| 位置 | 实际含义 | 处理 |
| --- | --- | --- |
| [`mt-v1.md`](mt-v1.md) O-D2「一般不可判定」 | 非形式判断，没有定理 | 按 OPEN 理解 |
| [`impl-evidence.md`](impl-evidence.md) §29.4「`SLe` 一般不可判定」 | 设计理由，没有定理 | 按 OPEN 理解 |
| [`smuggling-definition-v5.md`](smuggling-definition-v5.md)、[`smuggling-observation-causality.md`](smuggling-observation-causality.md) | 观察信息不足导致不可定义，与可计算性无关 | 术语重名，不改结论 |
| [`ip-v2.md`](ip-v2.md)「不可判定观察者」 | 前提中的观察者没有判定过程 | 条件性表述 |

这些文件属于已冻结阶段或其他研究线，本阶段只登记，不改动。没有发现把 `¬ LogDec` 或逻辑原则下界写成 Rocq 定理形式的「不可计算」。

## 3. MT112：方案比较

| 方案 | 优点 | 主要限制 |
| --- | --- | --- |
| 只用 Rocq 构造性理论 | 依赖最小，现有证明直接可用 | 「不可计算」只能在元层面解释 |
| 参数化模型接口（本阶段采用） | 计算基础与 HTTP 理论隔离；否定结论对一类模型成立 | 接口能被具体编程语言满足这一点，本仓库只用小参考模型验证 |
| 外部库 Coq Library of Undecidability Proofs | 大量现成归约 | 依赖与定义需审计；见下一节 |

## 4. MT113：外部库隔离试验

一次性本地试验，在仓库之外进行，不在 CI 中（外部经验证据）。

| 项目 | 结果 |
| --- | --- |
| 来源 | `uds-psl/coq-library-undecidability`，分支 `rocq-9.2`，提交 `c7257b73` |
| 声明依赖 | `rocq-core = 9.2.0`、`rocq-stdlib = 9.1.0` |
| Rocq 9.2 环境 | 未建成：本环境代理拒绝下载 stdlib 源码。这是环境限制，不说明库不兼容 |
| Rocq 9.3.0（本仓库固定版本） | `Synthetic/Undecidability`、`TM/SBTM_undec`、`PCP/PCP_undec`、`L/L_undec` 及其依赖编译通过；未编译全库 |
| 公理 | `PCP_undec`、`SBTM_HALT_undec` 的 `Print Assumptions` 为 Closed under the global context |
| 额外依赖 | `L/Tactics`（证明某个具体函数在模型 L 中可计算所用的提取工具）依赖 MetaRocq；固定的 nixpkgs 只有 9.1、9.2 版，未编译 |
| 打包 | 固定的 nixpkgs 中没有该库的包 |

该库的 `undecidable p` 定义为 `decidable p → enumerable (complement SBTM_HALT)`，`decidable` 是「存在 Rocq 布尔函数」。这是合成意义的不可判定性，不是 `¬ decidable p`，也不是某台机器上的不可计算性。引用时要写明。

## 5. MT115：逻辑原则

| 原则 | 定义 | 关系与状态 |
| --- | --- | --- |
| LEM、DNE | `PFLogic.LEM`、`PFLogic.DNE` | 等价（PROVED，`MTComput.principle_relations`） |
| LPO | `PFLogic.LPO`、`MTEffPres.LPO` | 两种写法等价（`MTComput.lpo_forms`）；LEM ⇒ LPO |
| WLPO | `PFLogic.WLPO` | LPO ⇒ WLPO；WLPO ∧ MP ⇒ LPO（`PFDecide.wlpo_mp_lpo`） |
| MP | `PFLogic.MP` | LPO ⇒ MP；`¬¬∃` 变为见证需要它（`MTComput.mp_search`） |
| 构造性搜索 | `MTEffPres.search` | 已有 `∃` 时不需要任何原则 |
| 唯一选择 | `MTEffPres.UniqueChoice` | `LogDec` 得到统一函数的充分条件（`MTEffPres.log_uniform_uc`），必要性未证 |

反向蕴含（例如 MP ⇒ LPO 不成立）需要模型论论证，本仓库没有，记为 OPEN 或元理论依据。

## 6. MT116–MT118：保持性与边界

| 问题 | 结论 | 定理 |
| --- | --- | --- |
| 构造性数据足以证明模型可计算吗 | 否 | `MTComput.mod_not_computable` |
| 可计算性在什么编码变换下保持 | 变换在模型中可计算，且模型对复合封闭 | `MTComput.preserve`、`MTComput.all_composes` |
| 数学上的归约够吗 | 否：「等于零」归约到「是偶数」，后者可计算前者不可计算 | `MTComput.reduction_not_enough` |
| 逻辑限制与计算限制的区别 | `¬ LogicalDecidable` 在排中律下不可能成立；`¬ Computable` 可以无公理证明 | `MTComput.lem_not_computable` |
| 否定结论依赖什么 | 依赖具体模型的性质：程序可枚举时对角谓词不可计算；全函数模型的程序不可枚举 | `MTComput.diagonal`、`MTComput.all_not_enumerable` |

`MTComput.diagonal` 是标准对角化：对任何程序可枚举的模型成立。它针对模型自身的求值器构造谓词，不说明任何 HTTP 性质不可判定。

## 7. MT119：抽象参考实例

| 要求 | 实例 |
| --- | --- |
| 有闭合判定数据的算术性质 | `MTEffPres.div3_dec`；在 `modM` 中可计算（`MTComput.div3_computable`） |
| 有逻辑存在结论、没有有效算法的性质 | `MTComput.Diag`：排中律下逻辑可判定，在可枚举模型中无程序 |
| 跨表示保持判定规约 | `MTEffPres.even_unary`、`MTEffPres.even_repeated`、`MTEffPres.even_unary_runs` |
| 说明接口限制的实例 | `MTComput.modM`（只能做整除检查）与 `MTComput.allM`（全部函数）都满足接口，给出相反的答案 |

`modM` 不对复合封闭，`preserve` 的非空性由 `allM` 给出。同时可枚举、对复合封闭且有通用求值器的模型本仓库没有构造（OPEN），所以「不存在可计算的上界函数」这类需要复合的结论仍为 OPEN。

## 8. MT120：七个问题

1. **fv-http 目前的「可判定」指什么？** 没有单一默认含义，按定义区分（见第 2 节）：`ESObsDec.Decidable`、`MTDecision.LogicalDec` 是逻辑二选一；`ILCompute.Decidable` 是 `Prop` 中「存在布尔函数」；`MTDecision.Decidable D` 是给定 `D` 的正确性规约；`ESObsDec.Executable`、`MTEffPres.BoolDec` 是携带数据的判定；`MTComput.Computable` 是模型内程序。闭合实例是否「可执行」要看实例本身有无公理、能否求值。
2. **哪些结果真正携带计算数据？** `Type` 中的构造：`BoolDec`、`MTEffPres.post_dec_data`、`MTEffPres.div3_dec`、`MTFinite.reach_dec`、`MTFinite.data_bound`、`MTFinite.obs_rep_safety`、编码器与翻译。它们相对各自的输入函数。
3. **哪些只有逻辑意义？** `LogDec` 类结论、`Listed` 类有限性、LEM 与 LPO 的推出、`ILCompute.Decidable` 前提下的结论。
4. **哪些依赖 Rocq 元理论？** 「闭合项是算法」这一解读；`Prop` 不能消去到 `bool` 的说明。
5. **需要引入外部库吗？** 现在不需要。目标定理是给出保证（正面结果），构造性数据已经足够；外部库主要用于证明不可判定，而项目还没有一个需要它的具体命题。库能在固定的 Rocq 版本上部分编译，但没有打包，提取工具缺 MetaRocq。
6. **如果需要，放哪里？** 独立目录，单独的依赖声明和 CI，通过编码与归约引理连接，`theories/` 不依赖它。
7. **MT-IV-D 还需要什么？** 明确每个性质的输入编码；区分性质相对的充分表示（`MTFinite.ObsRep`）与可计算性；若出现「某类性质无法统一判定」的目标命题，先陈述它需要的模型性质（可枚举、复合、通用求值器），再决定是否接入外部库。

## 9. 八维评价

| 维度 | 结论 | 状态（证据） |
| --- | --- | --- |
| Expressiveness | 本阶段不改变表达能力结果 | 见 [`mt-v9.md`](mt-v9.md) |
| Adequacy | 本阶段不改变 SD 的评价 | 见 [`mt-v8.md`](mt-v8.md) |
| Soundness | 模型可计算的判定给出满足规约的 Rocq 判定数据 | PROVED（ROCQ） |
| Completeness | Rocq 判定数据不保证在给定模型中可计算 | DISPROVED（ROCQ） |
| Effectiveness | 可计算归约在复合封闭模型中保持可计算性 | CONDITIONAL（ROCQ） |
| Decidability | 可枚举模型存在不可计算谓词；HTTP 性质的模型内可判定性未研究 | PROVED（ROCQ，对角谓词）/ OPEN |
| External Validity | 参考模型不是真实编程语言；外部库试验不在 CI | OPEN（EXTERNAL） |
| Limitations | 见下节 | — |

所需条件随研究目标而变：

| 研究目标 | 所需条件 | 现状 |
| --- | --- | --- |
| 证明一个具体问题有判定程序 | 明确的模型、输入表示、具体程序及其停机正确性 | 只有合成实例；对 HTTP 性质 OPEN |
| 通过归约继承可计算性 | 另需模型内可计算的归约和适当的复合封闭性 | 一般定理已证（`MTComput.preserve`） |
| 一般对角化 | 程序枚举和求值语义 | 已证（`MTComput.diagonal`） |
| 更强的一般不可计算性结论 | 按具体命题引入额外模型条件（如通用求值器） | OPEN |

## 10. 局限

- 接口只处理 `nat` 到 `nat` 的程序；领域对象要先编码。
- 带合法性谓词的部分判定（只在合法代码上停机）没有进入接口。
- `modM`、`allM` 是参考实例，不是编程语言模型。
