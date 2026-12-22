# EVAL 评价协议 v7（EVAL-V：解释的独立性、条件性与普遍性）

协议版本 v7，2026-12-22。本文、`evidence/eval/rubric-7.json` 与 `evidence/eval/schema-7.json` 在任何按 v7 写出的评价数据**之前**单独提交并合并，按散列冻结在 `evidence/eval/freeze.json`。v1–v6 保持冻结。按本文写出的轮次是 `round-5`，报告是 `docs/eval-v5.md`。

**本文只写 v7 新增或改动的部分。** 没有提到的规则沿用 v1–v6。几份协议不一致时以本文为准。Profile 3.0 与 SD v1.0 的冻结语义不变。本轮不新增定理，也不按定理名判断覆盖。

## 0. 范围与证据等级（EVAL41）

### 0.1 要回答的问题

EVAL-II 到 EVAL-IV 回答了「理论能不能分类、描述、表示这些现象，SD 判定与外部判断是否一致」。EVAL-V 回答下面四个问题：

1. 理论对现象的解释，在多大程度上不依赖来源已经给出的结论（独立性）？
2. 哪些解释只是「接受某些前提后可以推出」（条件性）？
3. 被推出的结论是对固定例子、一族参数，还是对一类抽象系统成立（普遍性）？
4. 来源中的 21 条一般主张，各有什么形式对应？

### 0.2 评价对象

| 项 | 来源 | 本轮怎样用 |
| --- | --- | --- |
| 现象 | 基准 `eval-benchmark-v1`：主分母 `D = 46`，对照 4 个 | 全部登记，零结果照常公布 |
| 推导候选 | `round-2b/correspondence.json` 中关系为 `strict` 或 `conditional` 的行（13 行，其中 2 行属于对照） | 逐行审计，不另行检索新的推导 |
| 定理审计 | `round-2b/audit.json` | 前提、量词、可满足性沿用；有改动时写 `corrections` |
| 表示 | `round-3`（协议 v4） | L3 与组件、组合维 |
| SD 判定 | `round-4b`（协议 v6） | 联合表示的判定部分 |
| 一般主张 | `claims.json` 中 `kind = general` 的 21 条 | 逐条审查 |

### 0.3 三种证据等级

本轮把「理论解释了现象」拆成三个不同强度的命题，分别统计，互不合并：

| 等级 | 命题 | 条件 |
| --- | --- | --- |
| `representation` | 现象的组件与组合可以放进同一个形式对象 | 第 1 节的四个部分都成立 |
| `conditional` | 接受前提 P1、…、Pn 后，机器检查的定理推出 Q，Q 覆盖来源主张 | 第 3 节 |
| `independent` | 条件推导的每个前提都有独立依据，且通过第 4、5 节的检查，结论是已命名形式标准的判定 | 第 3.3 节 |

`independent` 蕴含 `conditional`，反之不成立。报告不得把 `conditional` 计为解释成立。

### 0.4 三条约束（研究负责人的要求）

1. **允许零结果。** 任何一项可以是 0；不为提高数字而改变标准、补写定理或扩大推导候选。
2. **条件推导单独登记。** `P1 ∧ P2 ⇒ Q` 形式的结果写在 `derivations.json`，与独立解释分开公布。
3. **检索失败不升级。** 没有找到某个项或定理，只记 `not_found`，不能记为「不可表达」或「不可推出」。记 `proved_limit` 须引用一条已有定理，它的陈述说明所需对象不存在或所需结论不成立。

## 1. 联合表示的证据要求（EVAL42）

v6 第 1 节把 SD 对象分成四个状态。本节把同样的要求推广到「理论表示一个现象」：

| 部分 | 要求 | 取值 |
| --- | --- | --- |
| `carrier` 载体 | Profile 中把各组件组合起来的已有构造（例如 `P3Chain.JProf`），其参数槽能容纳现象的各个角色 | `established`、`missing` |
| `object` 对象 | 一个**具体的**已有项，把每个角色填成具体组件，或给出一次具体运行；不是「任一满足条件的对象」 | `established`、`encoded`、`missing` |
| `correspondence` 对应 | 已有定理或可核对的计算说明该对象就是来源描述的交互，覆盖每个角色 | `theorem`、`encoding`、`missing` |
| `verdict` 判定 | 在该对象上，已命名的形式标准（SD 或另一个已命名标准）有判定值，由已有定理给出 | `established`、`missing` |

规则：

- 四个部分按次序登记，后一个成立须以前一个成立为前提。
- `object = encoded` 指对象按来源结果写出（例如 `SDControls` 的配置），此时 `correspondence` 只能是 `encoding`。这一行最高算「编码表示」，不算联合表示。
- 每个 `missing` 写 `kind`：`not_found`（检索范围内没有找到）、`proved_limit`（有定理说明不存在，写 `ref`）或 `scope`（round-3 为 `M-SCOPE`）。
- 每个成立的部分写 `refs`（源码中已有的项），脚本核对存在。
- 每个现象登记一条途径。round-3 中组合维为 `MET` 时登记以该组合项为载体的途径；否则有 v5 第 1.4 节载体上的对象时登记那条途径（`encoded` 对象即走这条）；都没有时载体为 `missing`。组合维为 `MET` 而另有 `encoded` 对象的现象，在 `why` 中写明。
- 结果分三类：`joint`（四个部分都成立且没有 `encoded`）、`encoded`、`partial`（停在某一部分）。按停下的部分分别计数。

## 2. 前提依据的审计（EVAL43）

### 2.1 审计对象

1. 每个推导候选（第 0.2 节）中定理的每条前提，前提文字取自 `round-2b/audit.json`；
2. round-3 中组件维为 `MET` 的每个组件角色的设定（`setting`）。

### 2.2 四类依据

| 类 | 条件 | 对独立解释 |
| --- | --- | --- |
| `I` 独立 | 标准文本（`via: standard`，写章节）；所解释主张的来源家族之外的另一来源家族的 `mechanism` 事实（`via: source`）；或源代码模型且有实现对应证据（`via: model`，写定理） | 可以 |
| `S` 同源 | 只有所解释主张同一来源家族的 `mechanism` 事实 | 不够 |
| `O` 由结果反推 | 所用事实含 `outcome`，或前提是由结果反推的（`from_outcome = true`） | 循环 |
| `none` | 没有任何事实、标准或模型依据 | 不够 |

- 事实必须**覆盖**前提（`fit = covers`）：事实说的是同一组件、同一条件、不弱于前提。例如事实说「后端对 GET 的内容不读」，不覆盖「后端对每个请求都不读内容」。只部分覆盖的事实写 `fit = partial`，不计入分类。
- 类由脚本按事实的来源家族、角色与 `fit` 推出，评价者登记的 `basis` 须与之相同：有 `from_outcome` 或覆盖事实中有 `outcome` 时为 `O`；否则有 `I` 类依据时为 `I`；否则有覆盖的同源 `mechanism` 事实时为 `S`；否则为 `none`。
- 前提的「所解释主张的来源家族」取使用该定理的全部推导候选的主张所属家族；`via: source` 的事实须来自这些家族之外。
- 组件设定不对应单条主张。它的 `via: source` 要求覆盖的 `mechanism` 事实至少来自两个不同的来源家族，即设定不只由一个家族给出。只有一个家族时为 `S`。

## 3. 条件推导（EVAL44）

### 3.1 登记

每个推导候选一行（`derivations.json`）：

| 字段 | 内容 |
| --- | --- |
| `premises` | 第 2 节的前提编号，须与该定理在 `round-2b/audit.json` 中的前提一一对应 |
| `conclusion` | 定理结论，取自审计 |
| `implication` | 写成 `P1 ∧ … ∧ Pn ⇒ Q`，用前提编号与 `Q` |
| `checked` | 机器检查的定理全名，须存在于源码 |
| `covers` | 结论覆盖来源主张的方式，取自 `round-2b` 的 `parts` |
| `criterion` | 结论是不是已命名形式标准的判定：`SD`、`other`（写名称与定理）或 `none` |
| `quantifier` | 主张的量词与定理的一般性是否相称：`ok` 或 `weaker` |

### 3.2 条件推导成立

`conditional` 成立当且仅当：`checked` 存在，前提一一登记，`covers` 来自 round-2b 的 `conditional` 或 `strict` 关系。条件推导只说明「接受这些前提，定理推出 Q」，不说明前提在真实系统中成立，也不说明来源的结论是理论推出的。

### 3.3 独立解释成立

`independent` 成立当且仅当 `conditional` 成立，并且同时满足：

1. 每条前提的依据为 `I`；
2. 第 4 节三项检查都通过；
3. 第 5 节可满足性为 `formally_satisfiable`；
4. `criterion` 不是 `none`；
5. `quantifier = ok`。

不满足的条件全部列出，并按上面的次序取第一个作为主要原因。

## 4. 循环论证审计（EVAL45）

每条推导定理登记三项（`theorems.json`）：

| 检查 | 失败条件 | 取值 |
| --- | --- | --- |
| 结果泄漏 `leak` | 来源的结果陈述（`outcome` 事实）被直接写进定理的前提或所用定义，而不是由定理算出 | `none`、`leaked`（写出泄漏的部分） |
| 前提独立 `premise_independence` | 有前提依据为 `O`（第 2 节），即删去来源全部 `outcome` 事实后前提写不出 | 由脚本推出：`pass`、`fail` |
| 来源特化 `specialization` | 定理所用的偏差或配置是为表达这个来源而加入的（`definition: introduced_for_source`，写引入的提交），或定理的固定字节取自来源的例子（`instance: source_example`） | 两项分别登记 |

来源特化本身不使推导无效，但按 v1 第 6.2 节 IC3：特化的前提必须有 `I` 类依据，否则独立解释不成立。

## 5. 可满足性审计（EVAL46）

每条推导定理的前提登记一个值：

| 值 | 条件 |
| --- | --- |
| `formally_satisfiable` | 有已有定理或已证的固定例子同时满足全部前提（写 `witness`）。固定例子的陈述本身被证明时，它的前提就是它写死的取值，可满足 |
| `insufficient_evidence` | 没有找到同时满足全部前提的已有项 |
| `vacuous` | 有已有定理证明前提不能同时成立（写 `ref`） |

`formally_satisfiable` 只说明前提在模型中不矛盾，不说明有真实组件满足它们；后者是第 2 节依据审计的问题。`insufficient_evidence` 不能写成 `vacuous`（第 0.4 节第 3 条）。

## 6. L4 的两套统计（EVAL47）

| 统计 | 现象记 `MET` 的条件 |
| --- | --- |
| 独立统计 `L4-ind` | 该现象至少有一行推导候选达到 `independent`（第 3.3 节），不论 L1–L3 |
| 连续统计 `L4-cont` | `L4-ind` 为 `MET`，且 round-3 中 L1、L2、L3 都为 `MET`（v1 的逐级要求） |

不满足时的原因按次序取第一个：

| 代码 | 含义 | 归类 |
| --- | --- | --- |
| `V-NO-DERIVATION` | 推导候选中没有这个现象（检索范围内没有找到，**不是**不可推出） | 未找到 |
| `V-NO-CRITERION` | 结论不是已命名形式标准的判定 | 理论一侧 |
| `V-QUANTIFIER` | 定理的一般性弱于主张的量词 | 理论一侧 |
| `V-UNSAT` | 前提不是 `formally_satisfiable` | 理论一侧 |
| `V-LEAK` | 结果泄漏 | 循环 |
| `V-OUTCOME` | 有前提依据为 `O` | 循环 |
| `V-SPECIALIZED` | 来源特化的前提没有 `I` 类依据 | 外部证据 |
| `V-SAME-SOURCE` | 有前提只有 `S` 类依据 | 外部证据 |
| `V-NO-BASIS` | 有前提依据为 `none` | 外部证据 |

连续统计另加 `V-L3`：L3 不是 `MET`，并附 round-3 的原因。一个现象有多行候选时，取走得最远的一行（按上表次序，原因越靠后越远）。

## 7. L5 的三类一般性（EVAL48）

推导定理的一般性沿用 round-2b 的审计，归为三类：

| 类 | round-2b 的 `generality` |
| --- | --- |
| `fixed_instance` | `fixed_instance` |
| `parametric` | `parametric` |
| `universal` | `universal`、`classification` |

每个现象取其推导候选中最强的一类；没有候选记 `none`。

- `L5-ind`：有 `parametric` 或 `universal` 的推导候选达到 `conditional`，前提 `formally_satisfiable`，并且该现象是它的实例（`instance`：写出实例化的已有项，或说明现象的固定例子满足全部前提）。
- `L5-cont`：`L5-ind` 为 `MET` 且 `L4-cont` 为 `MET`。

固定例子不能支持 L5，不论有多少个。`L5-ind` 不成立时的原因按次序取第一个：`V5-NO-DERIVATION`（没有推导候选）、`V5-FIXED`（只有固定例子）、`V5-UNSAT`（一般定理的前提不是 `formally_satisfiable`）、`V5-NO-INSTANCE`（没有写出现象怎样是一般定理的实例）。`L5-cont` 另加 `V5-L4`：`L4-cont` 不是 `MET`。

## 8. 一般主张（EVAL49）

21 条一般主张逐条登记（`general.json`）：

| 字段 | 内容 |
| --- | --- |
| `reading` | 主张在形式上的读法，并写方向：`sufficient`（条件推出现象）、`necessary`（现象推出条件）、`equivalence`、`definition` 或 `normative` |
| `status` | `formalized`：有已有定理以不弱的量词陈述同一命题；`partial`：只有一个方向、一个特例或较弱的量词；`definitional`：主张对应一个已有定义，没有定理内容；`not_found`：检索范围内没有找到；`out_of_scope`：规范性、经验性或后果层面的主张，不在 SD 与 Profile 的陈述范围内 |
| `refs` | 已有项全名；`formalized`、`partial`、`definitional` 至少一个 |
| `generality` | 所引定理的一般性（第 7 节三类），`definitional` 与没有定理时不填 |
| `source_specialized` | 所引定义或定理是否为表达这个来源而加入 |

`not_found` 不能写成「不可表达」。统计按 `status` 公布，并另列 `formalized` 中 `source_specialized` 的个数。

## 9. 轮次 `round-5`

| 文件 | schema | 内容 |
| --- | --- | --- |
| `object.json` | `eval-indep-object/1` | 评价对象：基准、基线、表示轮次、SD 轮次、推导候选所在轮次及其合并提交 |
| `joint.json` | `eval-joint/1` | 每个现象（含对照）一行，第 1 节 |
| `basis.json` | `eval-basis/1` | 第 2 节，前提与组件设定 |
| `derivations.json` | `eval-derivation/1` | 第 3 节，每个推导候选一行 |
| `theorems.json` | `eval-indep-theorem/1` | 第 4、5、7 节，每条推导定理一行 |
| `general.json` | `eval-general/1` | 第 8 节 |

脚本核对：

- 引用的项都存在于源码；
- 推导候选与 round-2b 的 `strict`、`conditional` 行一一对应；
- 前提文字与 round-2b 审计相同；
- 依据类与脚本推出的相同；
- 联合表示四部分的次序，以及 `scope` 与 round-3 的 `M-SCOPE` 一致；
- 判定部分与 round-4b 一致：round-4b 中该现象没有判定值时，`verdict` 不能为 `established`，除非 `refs` 中的判定定理作用在本行的对象上，并在 `why` 中说明；
- 21 条一般主张齐全。

各项统计、L4 与 L5 的两套结果由脚本推出，不由评价者填写。

## 10. 统计与公布

报告 `docs/eval-v5.md` 的汇总块由 `scripts/check-eval.py --write-summary` 生成，CI 核对。公布：

1. 联合表示：`joint`、`encoded`、`partial`（按停下的部分）的个数，`missing` 按 `kind` 分列；
2. 依据：前提与组件设定按 `I`、`S`、`O`、`none` 分列；
3. 条件推导：成立的行数与涉及的现象数，主分母与对照分开；每行写出蕴含式；
4. 独立解释：成立的行数与现象数，未成立行的全部不满足条件与主要原因；
5. 循环：泄漏、前提独立、来源特化的个数；
6. 可满足性三类的个数；
7. L4-ind、L4-cont、L5-ind、L5-cont 的 `MET` 数与原因分布，分母为 `D`；对照另列；
8. 每个现象的一般性分布；
9. 一般主张按 `status` 的分布。

零结果照常写入，比率的分母为 0 时写「无定义」。

## 11. 冻结

本文与两个 JSON 文件合并后登记合并提交；`round-5` 合并后另开 PR 登记其合并提交。修正已合并的数据时开新轮次，不原地修改。
