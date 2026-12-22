# EVAL 评价协议 v8（EVAL-VI：第一阶段候选的综合评价与最终裁决）

协议版本 v8，2026-12-22。本文、`evidence/eval/rubric-8.json` 与 `evidence/eval/schema-8.json` 在任何按 v8 写出的数据**之前**单独提交并合并，按散列冻结在 `evidence/eval/freeze.json`。v1–v7 保持冻结。

- 按本文写出的轮次是 `round-6`，它更正 `round-5`。
- 最终报告是 `docs/eval-final.md`。
- EVAL-VI 是 EVAL 分支第一阶段的最后一个阶段，完成后分支闭合。

**本文只写 v8 新增或改动的部分。** 没有提到的规则沿用 v1–v7。本轮不新增历史样本，不新增或修改定理，不修改已冻结的数据与评分。

## 0. 研究负责人提出的四个问题与本轮任务

| 编号 | 问题 | 本文 |
| --- | --- | --- |
| EVAL-F17（P0） | v7 的「联合表示」要求载体、对象、对应、判定四项同时成立，把表示与安全判定绑在一起；PH-36 就是 `C ∧ O ∧ M ∧ ¬V` | 第 2 节 |
| EVAL-F18（P0） | I 类依据混淆了三件事：规范允许某行为，某个形式对象能实现它，被研究的组件确实有它 | 第 3 节 |
| EVAL-F19（P1） | 条件推导中，来源直接接受的前提、定理真正推出的结论、未覆盖的主张部分没有分开；两个对照的蕴含方向有问题 | 第 4 节 |
| EVAL-F20（P1） | 固定字节是否取自来源例子没有检查，却记为 `none`；未检查不是不存在 | 第 5 节 |

| 任务 | 内容 | 本文 |
| --- | --- | --- |
| EVAL51 | 冻结综合评价的范围 | 第 1 节 |
| EVAL52 | 跨轮次数据一致性审计 | 第 6 节 |
| EVAL53 | 最终能力矩阵 | 第 7 节 |
| EVAL54 | 分离表示与判定证据 | 第 2、7 节 |
| EVAL55 | 归纳未达到的原因 | 第 8 节 |
| EVAL56 | 独立性与来源特化的综合审计 | 第 9 节 |
| EVAL57 | 结论的敏感性分析 | 第 10 节 |
| EVAL58 | 回答 EQ1–EQ6 | 第 11 节 |
| EVAL59 | 第二阶段的候选比较基线 | 第 12 节 |
| EVAL60 | EVAL-FINAL：最终报告、冻结记录、复现入口、分支闭合 | 第 13 节 |

## 1. 综合评价的范围（EVAL51）

被评价的候选记为

$$T_0 = (\mathrm{Profile}_3,\ \mathrm{SD}_1)$$

即 Profile v3（`docs/p3-v3-frozen.txt`）与 SD v1.0（接口指纹 `906c8e58…`），被评价对象的基线提交 `db2cf1b`。

本轮引用以下各项，每项的合并提交以 `freeze.json` 为准：

| 项 | 用途 | 取代关系 |
| --- | --- | --- |
| 协议 v1–v7 | 各轮规则 | v8 只增不改 |
| 基准 `eval-benchmark-v1` | 来源、主张、事实、现象；`D = 46`，对照 4 个 | — |
| `round-2b` | 定理审计 62 条、主张级对应 | 取代 `round-2` |
| `round-3` | L1–L3 与五个独立维 | — |
| `round-4b` | SD 判定与可比较性 | 取代 `round-4` |
| `round-5` | 联合表示、依据、条件推导、L4、L5、一般主张 | 由 `round-6` 更正（第 2–5 节） |

被取代的轮次照常保留并公布，矩阵只用取代后的轮次。

EVAL-VI 的结论只适用于 $T_0$ 与这份基准。它是 $T_0$ 的历史评价记录，不是对一切候选的评价。

## 2. 表示与判定分开（EVAL-F17、EVAL54）

由 `round-5/joint.json` 推出两个量，不改动原数据：

$$\mathrm{JointRepresentation} = C \land O \land M \qquad \mathrm{JudgedRepresentation} = C \land O \land M \land V$$

- `C`：载体为 `established`。
- `O`：对象为 `established`。`encoded` 不算。
- `M`：对应为 `theorem`。`encoding` 不算。
- `V`：判定为 `established`。

v7 的「联合表示」就是 `JudgedRepresentation`，原值照常公布。`JointRepresentation` 成立而判定缺失的现象逐个列出，并写明对应的范围。例如 PH-36 只是单组件、局部事实范围内的对应。

## 3. I 类依据的适用范围（EVAL-F18）

`round-5` 中依据为 `I` 的每一行，在 `round-6/ibasis.json` 中登记一个范围：

| 范围 | 能支持的结论 | 不能支持的结论 |
| --- | --- | --- |
| `I-NORMATIVE` | 规范允许或要求这种行为 | 某个被研究的组件采用了它 |
| `I-EXISTENTIAL` | 独立证据说明存在有这种行为的对象 | 目标实例有它 |
| `I-INSTANCE` | 独立证据覆盖目标实例及其设定 | — |
| `I-FORMAL` | 已有定理建立所需的前提 | — |

每行另登记量词是否相称（`quantifier`）。取值如下：

- `match`：依据的量词不弱于前提。
- `weaker`：依据是存在性的或只覆盖一部分，前提是全称的，或说的是另一个对象。

$$\mathrm{Permitted}(B) \not\Rightarrow \mathrm{Actual}(I,B)$$

所以只有 `I-INSTANCE` 或 `I-FORMAL` 且 `quantifier = match` 的依据，才说明「这个历史实例的组件有这一行为」。其余的 I 类依据保留原分类，但在综合报告中不按「组件行为已独立证明」解读。

## 4. 条件推导的拆分（EVAL-F19）

`round-5` 的每一行推导，在 `round-6/splits.json` 中拆成三部分：

| 部分 | 内容 |
| --- | --- |
| `accepted` | 由来源直接接受的机制前提，用 `round-5` 的前提编号 |
| `derived` | 定理陈述真正推出的结论，写成对定理陈述的转述 |
| `uncovered` | 来源主张中没有被 `derived` 覆盖的部分；没有时为空 |

另登记 `direction`，取值如下：

- `forward`：主张的事实是定理的结论。
- `premise_only`：主张的事实只是满足了定理的前提，定理没有推出它。

例如「关闭连接满足前提」不等于「定理证明发生了关闭」。

拆分不改变 `round-5` 的条件推导统计，只在综合报告中说明每行推导实际建立了什么。

## 5. 未检查与未发现（EVAL-F20）

`round-6/checks.json` 对每条推导定理的固定字节登记检查状态：

| 状态 | 含义 |
| --- | --- |
| `confirmed_source_example` | 已逐字比对，字节取自来源的例子 |
| `confirmed_independent` | 已逐字比对，字节不取自来源 |
| `not_checked` | 没有比对 |
| `undetermined` | 比对过，但不能确定 |

`not_checked` 与 `undetermined` 不计为没有来源特化。综合报告中「没有发现循环」一类的说法，都限定在已完成的检查之内。

## 6. 跨轮次一致性审计（EVAL52）

由脚本在 `check-eval.py` 中执行。任何一项不一致都是错误：

1. 各轮的基准版本与合并提交相同；
2. 各轮的基线提交、SD 指纹、P3 冻结清单散列相同；
3. 主分母：`round-3` 的评分、`round-4b` 与 `round-5` 的行覆盖同一组现象，对照另列；
4. `round-2b` 登记的 62 条定理，陈述散列与当前源码相同；
5. `round-5` 引用的前提文字与 `round-2b` 审计相同，推导候选与 `round-2b` 一一对应（v7 已检查，这里重算）；
6. `round-6` 的更正行与 `round-5` 的行一一对应。

汇总块公布每一项的结果。

## 7. 最终能力矩阵（EVAL53、EVAL54）

46 个现象与 4 个对照逐行列出，由脚本从冻结轮次生成，不由人填写：

| 列 | 来源 |
| --- | --- |
| L1、L2、L3 | `round-3` |
| 组件、组合、观察 | `round-3` 的独立维 |
| SD 边界（性质）、SD 数目 | `round-4b` 的可比较性或原因 |
| 载体、对象、对应、判定 | `round-5` |
| JointRepresentation、JudgedRepresentation | 第 2 节 |
| 条件推导、独立解释 | `round-5` |
| L4-ind、L4-cont、L5-ind | `round-5` |
| 一般性 | `round-5` |

## 8. 未达到原因的归类（EVAL55）

各轮的原因代码归入五类，映射登记在 `rubric-8.json`：

| 类 | 含义 | 例子 |
| --- | --- | --- |
| `evidence` | 外部证据缺失或不足 | `E-FACT`、`E-BASIS`、`X-UNDETERMINED`、`X-NOT-MANIFEST`、同源或没有依据 |
| `retrieval` | 检索范围内没有找到所需的项或定理 | `T-NO-CATEGORY`、`T-NO-REPRESENTATION`、`T-UNPROVED`、`X-NO-OBJECT`、`not_found`、`V-NO-DERIVATION`、`V-NO-CRITERION` |
| `scope` | 声明的模型或对应范围之外 | `M-SCOPE`、`scope`；`X-NO-CORRESPONDENCE`（SD 的维与外部判断没有对应，例如数目维只对应「读出更多」，见协议 v6） |
| `proved` | 已有定理证明了限制 | `T-INEXPRESSIBLE`、`T-CONTRA`、`proved_limit` |
| `encoded` | 对象或结论由构造给出，按规则不计入 | `X-ENCODED`、`V-LEAK`、`V-OUTCOME` |

每个现象在每一阶段（L1–L3、SD 边界、SD 数目、联合表示、L4-ind）取第一个未达到的原因，按五类计数。`retrieval` 不能写成 `proved`。

## 9. 独立性与来源特化的综合（EVAL56）

把各轮关于依赖的登记合在一起，每项归入三种状态：

| 状态 | 条件 |
| --- | --- |
| `confirmed_dependent` | 已确认依赖来源：`introduced_for_source`、依据为 S 或 O、`confirmed_source_example` |
| `confirmed_independent` | 已确认独立：依据为 `I-INSTANCE` 或 `I-FORMAL`、`confirmed_independent` |
| `unchecked` | 没有检查，或检查不能确定：`not_checked`、`undetermined`、依据为 `I-NORMATIVE` 或 `I-EXISTENTIAL`、依据为 `none` |

所合的登记包括：
- `round-3` 组件维的 `introduced_for_source`；
- `round-5` 的依据与定义特化；
- `round-6` 的 I 类范围与字节检查。

## 10. 敏感性分析（EVAL57）

在 `round-5` 的数据上，按下列口径重新计算，只改变计算，不改变登记：

| 口径 | 放宽或收紧什么 |
| --- | --- |
| `S0` | 原口径 |
| `S1` | 不要求结论是已命名标准的判定 |
| `S2` | `S1`，并接受同源依据（S）与来源特化 |
| `S3` | `S2`，并接受没有依据的前提，即条件推导就算独立解释 |
| `S4` | `S1`，但 I 类只接受 `I-INSTANCE` 与 `I-FORMAL`（第 3 节） |
| `J1` | 联合表示不要求判定（`JointRepresentation`） |
| `J2` | `J1`，并把 `encoded` 对象当作具体对象 |

检验的核心结论：

| 编号 | 结论 |
| --- | --- |
| C1 | 主分母没有现象得到独立解释（L4-ind = 0） |
| C2 | 独立解释的现象数严格少于条件推导的现象数 |
| C3 | 没有一个缺口是已证明的限制 |
| C4 | SD 两维的可比较数都是 0 |
| C5 | 没有现象得到 `JudgedRepresentation` |

每个口径下逐项公布结论是否仍成立。C3、C4 不随这些口径改变，照常列出。

## 11. 研究问题 EQ1–EQ6（EVAL58）

| 编号 | 问题 |
| --- | --- |
| EQ1 | 是否建立了独立于现有理论定义的历史研究基准？ |
| EQ2 | 既有定理实际建立了哪些形式化结论？ |
| EQ3 | 当前 Profile 候选在既有资产范围内有多少表示证据？ |
| EQ4 | 当前 SD 候选与外部标准的一致性是否得到验证？ |
| EQ5 | 已有解释在多大程度上依赖来源、固定实例与额外假设？ |
| EQ6 | 当前候选是否已经满足项目预期的历史解释目标？ |

每个问题给出明确回答与证据边界。EQ6 允许回答「没有达到」。

回答区分三个命题：
1. 当前候选已经展示出充分的历史解释能力；
2. 当前候选在数学上不可能达到；
3. 是否继续把当前候选作为唯一研究方向。

第三个命题是研究资源的决策，不等第二个命题得到证明。

## 12. 第二阶段的比较基线（EVAL59）

评价要求分两层：

| 层 | 内容 | 来源 |
| --- | --- | --- |
| 候选无关层 | 历史事实、研究域、解释目标、独立性、证据要求、普遍性 | JD-I 的要求 RQ-01 至 RQ-19 与 `phase-2.md` 第 4 节的程序；EVAL 提供基准材料，不另立一套公共标准 |
| 候选适配层 | 各候选自己的形式对象、组合方式、观察语义、判定接口 | 每个候选另行登记 |

EVAL59 逐项登记 EVAL 的指标属于哪一层，写在 `rubric-8.json` 的 `layers` 中。依赖 Profile v3 的类型、SD 谓词名或已有 Rocq 项组织方式的指标属于适配层，只用于 $T_0$ 的内部审计。

EVAL59 还把 EVAL-V 归纳的七项性质对应到 JD-I 的要求：
- Representability（可表示性）
- Compositionality（可组合性）
- Derivability（可推导性）
- Independence（独立性）
- Non-vacuity（非空性）
- Generality（普遍性）
- Faithfulness（忠实性）

有冲突时以 JD-I 为准，冲突逐条列出。

## 13. EVAL-FINAL（EVAL60）

- **最终报告** `docs/eval-final.md`。汇总块由脚本生成，正文数字带标记，由脚本核对。
- **冻结记录**：`round-6` 合并后锚定，EVAL 分支第一阶段闭合。此后对 EVAL 数据的任何改动都开新基准版本或新阶段，不改本阶段的冻结。
- **复现入口**：
  - `scripts/check-eval.py --require-history`；
  - `scripts/test_check_eval.py`；
  - `scripts/check-eval.py --write-summary`。
