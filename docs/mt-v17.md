# MT-V-B2：固定候选的联合证明义务评价与证据边界（MT161–MT170）

问题：联合元理论对一个固定候选的评价，如何才能忠实反映候选本身的能力，而不被评价接口的选择预先决定？本阶段不评价 Profile v3 与 SD v1.0，不设计下一代 Profile，不做历史案例评分。

新增文件 `theories/MTEval.v`（基础文件，依赖 `MTJoint`、`MTComput`、`MTRelDec`、`MTAdmit`）。没有 `Admitted`，没有新的全局公理；冻结定义不变。

状态词：PROVED、DISPROVED、CONDITIONAL、PARTIAL、OPEN、NOT APPLICABLE、NOT COMPARABLE，含义见第 7 节。

## 0. 结论

1. **目标对候选字段的依赖是稀疏的**（`dep_*`）：表达能力只读 `alpha`；充分性读 `alpha` 与 `sd`；解释能力只读 `sd` 与 `read`；连接读 `alpha`、`sem`、`rep`；判定读 `sem`、`rep`、`sd`、`dom`、`dec`。换掉一个目标不读的字段不改变该目标。所以「同一候选满足全部目标」是对字段交叠处的合取，不是五个独立评价（MT162）。
2. **解释失败的归因可以判定。** 读取派生且充分时，强解释失败就是证据未定案（`strong_failure_is_evidence`）；证据已定案而强解释失败，则候选不充分（`settled_not_strong_fault`）。不得把证据不足归因于候选的表达能力（MT163）。
3. **共享强解释结果的条件比派生读取宽。** 两个候选的读取在 `sd` 上对应，就解释同样的案例（`strong_shared`）；`derived_strong_independent` 是特例。适用范围限于解释命题 `Strong`，不涉及 `Explanatory` 的阈值之外的任何其他性质，也没有证明目前 EVAL 使用的协议发生这种退化（MT164）。
4. **三层解释命题互不蕴含。** 无派生读取时强解释不要求证据定案（`strong_not_settled`）；证据定案且强解释成立，评价仍可以全是 `Unknown`，得不到 `StrongE`（`settled_strong_unknown`）（MT165）。
5. **准入范围改变联合命题。** 候选类放大不会使联合命题变假（`jointin_mono`）；缩小可以：同一上下文里不限候选类时联合成立，限于派生读取后不成立（`admission_changes_joint`）。这说明「候选类」是研究问题的一部分，要在评价之前固定（MT166）。
6. **联合命题有三种版本**：给定判定器（`Joint`）、存在判定器（`JointExists`）、模型内判定器（`JointModel`）。`Joint ⇒ JointExists`；`JointExists` 与 `JointModel` 不等价（`diag_exists_not_model`）（MT167）。

## 1. MT161：B1-1 至 B1-9 的证明状态复核

| 编号 | 命题 | 状态 | 依据 |
| --- | --- | --- | --- |
| B1-1 | 端口观察到 SD 载体的映射与读取器无关 | DISPROVED（一般声明） | `MTSDCarrier.reader_hidden`：两个读取器、相同端口轨迹、SD 判定不同 |
| B1-1 | 在忠实、稳定、`MsgFaithful` 的读取器合约下，载体由观察决定 | PROVED（缓冲式后端） | `MTSDCarrier.carrier_factor` |
| B1-1 | 更弱合约下的成立范围 | OPEN | 未研究 |
| B1-2 | 实现到 Profile 的函数 `rep` | OPEN（接口选择） | 冻结版本里只有关系 `ObsLe`、`Refines`；`MTBridge.p3_obsle_over` 给出关系版 |
| B1-3 | P3 组合与 SD 链的对应（任意元数与拓扑） | OPEN；元数 1 的情形 PARTIAL | `MTBridge.p3U` 的元数为 1 |
| B1-4 | 事实语义 `Holds` 与合法解释集 | OPEN（外部对象） | 冻结版本无此对象；`MTAdmit.ReadDerived` 只给接口 |
| B1-5 | `H1` 上的判定输入有有效表示 | DISPROVED | `MTHttpEff.h1_no_rawrep` |
| B1-5 | 有效子域上的表示 | PROVED（子域 `H1E`） | `MTHttpEff.h1e_rawrep` |
| B1-6 | 对角实例的正确判定器 | PROVED 存在，`modnM` 内无程序 | `MTAdmit.diag_has_decider`、`MTAdmit.correct_not_computable` |
| B1-6 | Profile v3 加 SD v1.0 的统一判定器 | OPEN | 未装配 |
| B1-7 | 独立标准的选择与规范依据 | NOT APPLICABLE（外部评价） | 不是数学命题 |
| B1-8 | 评价结果层与 EVAL 等级状态统一规则 | OPEN | 两者对象不同，见 `mt-v16.md` 第 3 节 |
| B1-9 | 排除复制候选的抽象限制 | OPEN（治理选择） | `MTAdmit.copy_joint` |

## 2. MT162：目标与字段依赖矩阵

「读」表示目标的定义提到该字段。`dep_*` 证明目标在不读的字段被替换后不变（替换用 `set_sem` 等）。

| 目标 | `alpha` | `sem` | `rep` | `sd` | `read` | `dom` | `dec` | 上下文 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Linked` | 读 | 读 | 读 | — | — | — | — | `impl` |
| `Expressive` | 读 | — | — | — | — | — | — | `Qf`、`Wd` |
| `Adequate` | 读 | — | — | 读 | — | — | — | `Qf std`、`Wd` |
| `Decides_dom` | — | 读 | 读 | 读 | — | 读 | 读 | `Req` |
| `Explanatory` | — | — | — | 读 | 读 | — | — | `history`、`facts`、`Known`、`answer`、τ |

对应定理：`dep_linked_sd`、`dep_linked_read`、`dep_linked_dom`、`dep_linked_dec`；`dep_expressive_sem`、`dep_expressive_rep`、`dep_expressive_sd`、`dep_expressive_read`、`dep_expressive_dom`、`dep_expressive_dec`；`dep_adequate_sem`、`dep_adequate_rep`、`dep_adequate_read`、`dep_adequate_dom`、`dep_adequate_dec`；`dep_decides_dom_read`；`dep_explanatory_sem`、`dep_explanatory_rep`、`dep_explanatory_dom`、`dep_explanatory_dec`。

推论：`sd` 同时被充分性、判定与解释读取，是联合命题里耦合最强的字段；`read` 只被解释读取，所以事实读取规则的选择不影响其余四项（也因此不能被其余四项检验）。

## 3. MT163：候选固有能力、外部接口能力、证据充分性

| 类别 | 对象 | 例 |
| --- | --- | --- |
| 候选固有能力 | 只由候选字段与上下文的执行语义决定 | `Expressive`、`Adequate`、`Linked`、`Decides_dom` |
| 外部接口能力 | 候选与外部对象的接口：事实语义 `Holds`、答案 `answer`、评价 `ev` | `ReadDerived`、`EvalSound` |
| 证据充分性 | 只由上下文与事实语义决定，不含候选 | `Settled` |

| 命题 | 定理 | 条件 |
| --- | --- | --- |
| 强解释失败 ⇒ 证据未定案 | `strong_failure_is_evidence` | `ReadDerived`、`Adequate` |
| 证据已定案而强解释失败 ⇒ 候选不充分 | `settled_not_strong_fault` | `ReadDerived` |

## 4. MT164：共享强解释结果

`ReadCorr c c' h`：两个候选在案例 `h` 的事实上，每个解释都能在另一方找到 `sd` 值相同的解释。`strong_shared`：`ReadCorr` 推出 `Strong c h ↔ Strong c' h`。

适用范围：只涉及某一个案例的 `Strong`；不涉及 `Explanatory`（它还要看阈值与案例集合）以外的结论，也不涉及表达与判定。反例在 MT-V-A：`fine` 与 `coarse` 的读取不对应，一个解释案例一个不解释（`MTJoint.separate_not_joint`）。

## 5. MT165：三层解释关系

记号：`Settled`（证据，`MTAdmit`）、`Strong`（语义）、`StrongE`（评价）。

| 方向 | 状态 | 定理与条件 |
| --- | --- | --- |
| `Settled ⇒ Strong` | CONDITIONAL | `strong_derived`：`ReadDerived`、`Adequate` |
| `Strong ⇒ Settled` | CONDITIONAL | 同上；无 `ReadDerived` 时 DISPROVED：`strong_not_settled` |
| `Strong ⇒ StrongE` | CONDITIONAL | 每个合法解释都有确定结果（`strong_strongE`，需 `EvalSound`）；否则 DISPROVED：`settled_strong_unknown` |
| `StrongE ⇒ Strong` | CONDITIONAL | `strongE_strong`：`EvalSound` |
| `Settled ⇒ StrongE` | DISPROVED（无条件） | `settled_strong_unknown`：证据定案，评价全是 `Unknown` |
| `StrongE ⇒ Settled` | CONDITIONAL | 经上两行的复合：`EvalSound`、`ReadDerived`、`Adequate` |

## 6. MT166、MT167

候选类（准入）：`jointin_mono` 说明联合命题随候选类单调；`admission_changes_joint` 给出缩小后不成立的实例，即「允许哪些候选」不同于「目标性质」，必须在评价之前冻结。数学准入 `AdmMath` 等价于 `ReadDerived`（`admmath_redundant`）。

判定器：`JointBase` 是不含判定器的部分。

| 版本 | 定义 | 关系 |
| --- | --- | --- |
| 给定判定器 | `Joint c`（含 `dec c`） | `joint_exists_of_joint`：蕴含存在版 |
| 存在判定器 | `JointExists c` | `joint_exists_iff`：等价于某个替换判定器后的 `Joint` |
| 模型内判定器 | `JointModel c M code` | 对角实例：存在版成立，模型版不成立（`diag_exists_not_model`） |

## 7. MT168：固定候选已有定理的兼容矩阵

状态词：PROVED（在声明范围内已证明）；DISPROVED（范围内有严格反例）；CONDITIONAL（需要明确的额外假设）；PARTIAL（只覆盖部分对象或子域）；OPEN（尚未建立）；NOT APPLICABLE（命题不适用于该对象）；NOT COMPARABLE（定义、研究域或量词不同，不能直接比较）。

下表判断：能否把这一行与同一候选的 `Joint` 的某一项同时使用。「同一」要求同一候选、同一研究域、同一观察语义、同一独立标准。

| 已有结果 | 框架 | 对象 | 与联合命题某项的关系 | 状态 |
| --- | --- | --- | --- | --- |
| `MTJoint.impl_guarantee`、`impl_exact` | `Context`、`Candidate` | 任意候选 | 直接是联合命题的推论 | PROVED（范围：满足前提的候选） |
| `MTAdmit.preserving_exact_verdict` | 同上 | 任意候选 | 对 `Decides_dom` 的完备方向 | PROVED（范围：同上） |
| `MTBridge.sd_v10_dtoken_adequate` | `MTAdequacy` 的 `Universe`、`ProfileSpace`、`SecDef` | 任意 `Universe` | 对象是 `SecDef`，不是 `Candidate`；`Adequate PS sd` 与 `MTJoint.Adequate c` 同名不同定义 | NOT COMPARABLE，装配时才能对应 |
| `MTBridge.sd_v10_dauth_adequate` | 同上 | 成对覆盖的可达跳 | 同上，另有条件 | CONDITIONAL，NOT COMPARABLE |
| `MTSDAssess.sd_count_not_complete`、`sd_sem_neither` | `MTSemAdequacy` | 缓冲式后端，计数完整性与语义完整性 | 独立标准不同于 `DToken` | NOT COMPARABLE（标准不同） |
| `MTSDCarrier.carrier_factor`、`reader_hidden` | `MTHttp` 与 SD 载体 | 缓冲式后端 | 与 `alpha` 的两种构造对应 | PARTIAL（范围：缓冲式后端） |
| `MTHttp.h1_not_expressive` | `MTHttp` | `P3B` 在全域 `H1` | 候选 `P3B` 的表达能力 | DISPROVED（范围：全域 `H1`） |
| `MTHttpCompose.h1x_expressive` | `MTHttpCompose` | `P3BX` 在可表示子域 | 同一候选的另一研究域 | PROVED（范围：`H1X`），与上一行 NOT COMPARABLE |
| `P3Final.p3_final` | P3 | `SP` 对象与组合 | 与 `Context` 无关联 | NOT APPLICABLE，直到装配 |

禁止跨候选拼接：`separate_not_joint` 说明每个目标由不同候选满足时，没有候选满足联合；上表任意两行若对象不是同一候选与同一研究域，不得用于推出联合命题。

## 8. MT169：固定候选的证据等级

不扩大已有证明。「候选」指冻结的 Profile v3 与 SD v1.0 经 `MTHttp`、`MTSDCarrier` 的现有映射。

| 研究目标 | 范围 | 状态 | 依据 |
| --- | --- | --- | --- |
| 表达能力 | `P3B` 在全域 `H1` | DISPROVED | `MTHttp.h1_not_expressive` |
| 表达能力 | `P3BX` 在可表示子域 `H1X` | PROVED | `MTHttpCompose.h1x_expressive` |
| 表达能力 | 与 SD 的联合装配 | OPEN | 见第 1 节 B1-1、B1-3 |
| SD 的可靠性与完备性 | `DToken` | PROVED（任意 `Universe`） | `MTBridge.sd_v10_dtoken_adequate` |
| SD 的可靠性与完备性 | `DAuth` | CONDITIONAL | `MTBridge.sd_v10_dauth_adequate` |
| SD 的可靠性与完备性 | 计数完整性：可靠不完备；语义完整性：两者皆无 | PROVED（缓冲式后端） | `MTSDAssess.sd_count_not_complete`、`sd_sem_neither` |
| 可判定性 | 对角实例 | PROVED（存在）/ PROVED（模型内无） | `MTAdmit.decider_levels` |
| 可判定性 | 固定候选的统一判定器 | OPEN | — |
| 解释能力 | 派生读取下 | CONDITIONAL：与候选无关 | `MTAdmit.derived_strong_independent` |
| 解释能力 | 目前 EVAL 协议 | NOT COMPARABLE | 协议尚未形式化为 `Holds`、`read` |
| 实现保证迁移 | 一般 | CONDITIONAL | `MTJoint.impl_guarantee` |
| 联合命题 | 固定候选 | OPEN | — |

## 9. MT170：冻结范围

冻结：`set_*` 与 `dep_*`、`ReadCorr`、`JointBase`、`JointExists`、`JointModel`（`theories/MTEval.v`）；第 1 至 8 节的状态表。冻结的是评价框架与状态记录，不是候选。

## 10. 八维评价

| 维度 | 结论 | 状态 |
| --- | --- | --- |
| Expressiveness | 只读 `alpha`；固定候选的结果有正有反且范围不同 | PROVED / DISPROVED（分范围） |
| Adequacy | 独立标准不同，状态不可混用 | PROVED / CONDITIONAL / NOT COMPARABLE |
| Soundness | 判定为真 ⇒ 实现安全不变 | PROVED |
| Completeness | `Preserving` 弱于精确覆盖 | PROVED |
| Effectiveness | 编码覆盖的五层中有效编码层尚无对象 | PARTIAL |
| Decidability | 联合命题三种版本；固定候选统一判定器未建立 | PROVED（实例）/ OPEN |
| External Validity | 事实语义、案例忠实性、标准依据在外部；`Settled` 不含候选 | OUT OF SCOPE |
| Limitations | 解释评价可退化为证据充分性（仅在派生读取与充分的条件下已证明）；未装配；候选类需先冻结 | — |
| （第九维）Explanatory | 派生读取下与候选无关，更宽的 `ReadCorr` 条件下共享 | CONDITIONAL |
