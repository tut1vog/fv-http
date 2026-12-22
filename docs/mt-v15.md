# MT-V-A：四项研究目标的联合元理论（MT-F46–MT-F48、MT141–MT150）

问题：四项研究目标能否由同一个候选模型、在一致的研究假设下同时满足？本阶段给出与具体候选无关的形式化框架和逻辑关系，不评价 Profile v3。

新增文件 `theories/MTJoint.v`（基础文件，只复用 `MTSystem` 及其依赖）。MT-F46 在 `theories/MTRelDec.v`。没有 `Admitted`，没有新的全局公理；原有定义不变。

## 0. 结论

1. **分别可满足不等于联合可满足。** 一个小的抽象系统中，候选类里每一项目标都有候选达到，没有候选同时达到（`MTJoint.separate_not_joint`）。
2. **不限定候选类时，联合命题几乎没有信息量。** 只要上下文本身有判定数据、有两种结论的见证、相同事实对应相同结论，按答案构造的候选就同时满足四项（`MTJoint.trivial_joint`）。所以候选类（包括事实读取规则）必须在看到评价集之前固定。
3. **单一标准的表达能力只是「存在某个充分谓词」**（`MTJoint.expressive_std_iff_some_sd`）。当 $Q_s\in\mathcal Q$ 时，充分性推出该项的表达能力（`MTJoint.adequate_expressive_std`），这两条不能算作两项独立进展。
4. **解释能力与表达、充分性相互独立**；在事实忠实的前提下，充分性加非空解释给出强解释（`MTJoint.faithful_strong`）。
5. **实现保证还要求观察覆盖**（`MTJoint.Linked`）。反向的充分条件是覆盖精确（`MTJoint.impl_exact`），但精确覆盖不是必要条件，更弱的条件见 [`mt-v16.md`](mt-v16.md)（`MTAdmit.preserving_exact_verdict`）。

## 1. MT141：版本与量词对照

| 要求 | 终极命题（[`roadmap.md`](roadmap.md)） | 当前研究目标（[`research-goals.md`](research-goals.md)） | README |
| --- | --- | --- | --- |
| 表达 | 每个实现有 Profile 在任意上下文中安全等价（∀I ∃P） | 每项指定性质经抽象分解（∀Q ∃F ∀t∈W） | 保留判断指定性质所需的信息 |
| 充分 | 对任意元数的合法 Profile 组合的执行，Q ⇔ SDsafe | ∀t∈W，Q_s ⇔ SDsafe(α t) | SD 与独立标准等价 |
| 判定 | 任意有限 Profile 组合 | 预先指定的非空判定域上可计算、总终止 | 哪些组合上能保证终止并正确 |
| 解释 | 无 | 强解释覆盖率不低于 τ | 同一套 Profile 和 SD 解释历史案例 |

README 与 research-goals 一致（后者给出公式）。终极命题的表达要求和判定范围更强，且没有解释要求；两者结论不能互推。

## 2. MT142–MT144：形式化

研究上下文 `MTJoint.Context` 先固定：执行与合法执行、性质族与走私标准、实现组合及其执行、判定域必须覆盖的实现组合、历史案例、事实、独立结论和阈值。良构条件 `MTJoint.WellPosed`：有非空的必覆盖实现、评价集非空无重复、0 < τ ≤ 1。

候选 `MTJoint.Candidate` 给出：抽象观察与 α、Profile 组合及其抽象语义、表示映射、SD、事实读取、判定域与判定器。

| 部件 | 定义 | 说明 |
| --- | --- | --- |
| 连接条件（MT143） | `MTJoint.Linked` | 实现执行的抽象值属于代表它的 Profile 组合语义；没有它，Profile 空间与 α 无关 |
| 表达 | `MTJoint.Expressive` | 与研究目标第 1 项一致 |
| 充分 | `MTJoint.Adequate` | 与第 2 项一致 |
| 判定 | `MTJoint.Decides_dom` | 第 3 项；判定域必须含有上下文要求覆盖的组合。这里是 Rocq 函数，模型内可计算是另一项义务（[`mt-v14.md`](mt-v14.md)） |
| 解释 | `MTJoint.Explanatory` | `MTJoint.Strong` 要求独立结论、解释集合非空、所有解释一致；缺结论的案例留在分母 |
| 联合 | `MTJoint.Joint`、`MTJoint.JointIn` | 固定候选版本与「候选类中存在」版本 |

三个层次：一般存在性是 `JointIn X Adm`（结论取决于 `Adm`）；固定候选评价是 `Joint c`；实现保证是下面第 5 节的迁移定理。

## 3. MT145、MT146：分别与联合

`MTJoint.X2` 的执行是一个布尔位。`fine` 保留该位但从事实读不出解释；`coarse` 丢掉该位、判一切安全、任何事实都可读。

| 目标 | `fine` | `coarse` |
| --- | --- | --- |
| 连接、判定 | 是 | 是 |
| 表达、充分 | 是 | 否 |
| 解释 | 否 | 是 |

`MTJoint.separate_not_joint` 中的候选类只有这两个，它说明的是量词不能交换，不说明哪个实际候选类没有联合解。`MTJoint.x2_well_posed` 给出良构性。

| 关系 | 状态 | 定理 |
| --- | --- | --- |
| 充分 ⇒ 标准项的表达能力 | PROVED | `MTJoint.adequate_expressive_std` |
| 表达 ⇒ 充分（SD 已固定） | DISPROVED | `MTJoint.expressive_not_adequate` |
| 充分 ⇒ 整个性质族的表达能力 | DISPROVED | `MTJoint.adequate_not_family` |
| 其他目标不保证给定判定器正确（只是该判定器错误，不说明不存在正确判定器） | PROVED（两个方向的实例） | `MTJoint.decides_independent`；三种否定的区分见 [`mt-v16.md`](mt-v16.md) |

## 4. MT147：解释能力

| 关系 | 状态 | 定理 |
| --- | --- | --- |
| 强解释 ⇒ 弱解释 | PROVED | `MTJoint.strong_weak` |
| 高解释率 ⇒ 充分 | DISPROVED | `MTJoint.coarse_explains` |
| 表达且充分 ⇒ 解释 | DISPROVED | `MTJoint.separate_not_joint`（`fine`） |
| 充分 + 解释非空 + 事实只允许与独立结论一致的合法执行 ⇒ 强解释 | CONDITIONAL | `MTJoint.faithful_strong` |

最后一行的第三个前提关于证据本身，属于 EVAL 的外部审查，MT 不证明。

## 5. MT148：实现保证迁移

| 结论 | 前提 | 定理 |
| --- | --- | --- |
| 全部抽象谓词可迁移 ⇔ 观察覆盖 | — | `MTJoint.linked_iff_transfer`（复用 `MTSystem.transfer_all_iff`） |
| 判定为真 ⇒ 实现执行满足独立标准 | 连接、充分、判定、组合在必覆盖集合中 | `MTJoint.impl_guarantee` |
| 判定 ⇔ 实现安全 | 另加精确覆盖（充分条件，非必要） | `MTJoint.impl_exact` |
| 只有覆盖时的反向 | DISPROVED | `MTJoint.impl_no_converse` |

联合命题应把「连接」作为显式合取项。四项目标全部满足而没有它，不能对实现下结论。

## 6. MT149：平凡满足与循环依赖

| 检查 | 风险 | 依据 | 应对 |
| --- | --- | --- | --- |
| 抽象照抄执行，SD 照抄标准 | 表达与充分成立但无内容 | `MTJoint.trivial_joint` | 候选类预先固定，要求 α 由 Profile 语义产生 |
| 事实读取查表返回答案 | 解释率 100% | `MTJoint.trivial_joint` | 读取规则在评价集之前冻结；读取类型上拿不到结论并不足够 |
| 空评价集 | 解释性真空成立 | `MTJoint.empty_history_vacuous` | `WellPosed` |
| 解释集合为空 | 全称命题真空 | `MTJoint.Strong` 定义中排除 | — |
| 空判定域 | 判定性真空 | [`mt-v14.md`](mt-v14.md) 第 4 节 | 必覆盖集合进入上下文；`WellPosed` 还要求必覆盖组合有执行，强于判定域非空，见 [`mt-v16.md`](mt-v16.md) |
| 缩小研究域或更换评价集 | 预设结论 | 上下文与候选分开 | 上下文冻结 |

`MTJoint.trivial_joint` 的前提是：每个案例都有独立结论、相同事实对应相同结论、有安全和不安全两个执行见证、实现组合上有判定数据。

## 7. MT150：版本冻结与开放问题

冻结版本：`Context`、`Candidate`、`Linked`、`Expressive`、`Adequate`、`Decides_dom`、`Explanatory`、`Joint`、`JointIn`（`theories/MTJoint.v`）。

OPEN：应当固定哪个候选类 `Adm`（本框架不回答）；Profile v3 与 SD v1.0 装配成 `Candidate` 及逐项义务（MT-V-B）；判定器的模型内可计算性；事实读取规则的独立性如何审查。

## 8. 八维评价

| 维度 | 结论 | 状态（证据） |
| --- | --- | --- |
| Expressiveness | 性质族表达能力与单一标准充分性的关系已分清 | PROVED（ROCQ） |
| Adequacy | 固定 SD 的充分性不能由表达能力推出 | DISPROVED（ROCQ） |
| Soundness | 连接、充分、判定给出实现保证 | CONDITIONAL（ROCQ） |
| Completeness | 实现保证的反向需要精确覆盖 | CONDITIONAL（ROCQ） |
| Effectiveness | 本阶段只用 Rocq 判定函数 | 见 [`mt-v14.md`](mt-v14.md) |
| Decidability | 固定 HTTP 候选未研究 | OPEN |
| External Validity | 抽象框架；事实忠实性是外部证据 | OPEN（EXTERNAL） |
| Limitations | 见第 7 节；反例是极小系统 | — |
