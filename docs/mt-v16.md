# MT-V-B1：候选准入与语义对应（MT-F49–MT-F53、MT151–MT160）

问题：冻结的 Profile v3（`P3Final`）与 SD v1.0 能否在不改变各自含义的前提下，忠实地放进 MT-V-A 的统一候选框架？本阶段不装配完整的 `Candidate`，不重新设计 P3 或 SD，不做 EVAL 的历史评价。它回答的是：哪些字段已经有对应物，哪些只有条件性对应，哪些缺失，以及装配之前还欠哪些义务。

新增文件 `theories/MTAdmit.v`（基础文件，依赖 `MTJoint`、`MTComput`、`MTRelDec`）。没有 `Admitted`，没有新的全局公理；冻结的 SD、PC、P3、PES、ES、INV、EV 定义与 Profile v2/v3 均未改动。

## 0. 结论

1. **Profile v3 与 SD v1.0 目前不能装配成一个完整的 `Candidate`，也没有任何字段需要占位。** 能够逐字对应的只有 `sd`（`SDsafe`）与 Profile 对象及其观察；`alpha` 在缓冲式后端上由执行构造，仅凭端口观察要加合约才成立；`read`、`dom`、`dec` 在冻结的两个版本里没有对象（MT151）。
2. **准入分三层，数学层只限制事实读取，不含任何目标。** 数学层非空（`admmath_nonempty`），且不蕴含充分性：有准入而不充分的候选（`admmath_not_adequate`）。它与其余目标的关系没有逐项证明（MT-F61 更正）。定义依赖与外部审查两层不进入 Rocq（MT152）。
3. **冻结读取规则是必要的，不是充分的。** 若答案是事实的函数，一个与历史无关的候选就解释所有一致的案例（`oracle_passes`）。读取由上下文级的事实语义派生后，强解释与候选无关（`derived_strong_independent`）。事实同时允许两种结论的合法执行时，充分的派生读取候选不能给出强解释（`derived_blocks_lookup`）；这不等于排除了一切查表构造。复制候选仍然通过（`copy_joint`）。候选的构造是否依赖标准的答案，要由依赖审查判断（MT155、MT158，MT-F61 更正）。
4. **「判定器不存在」有三种不同的否定**：给定的判定器错误、不存在正确的判定器、不存在模型内可计算的正确判定器。对具体的对角实例，三个命题都已定：给定的判定器错误（PROVED）；存在正确的 Rocq 判定器（PROVED，`diag_dec`、`diag_has_decider`）；`modnM` 内没有判定程序（PROVED，`correct_not_computable`）。「不存在正确的 Rocq 判定器」对该实例是 DISPROVED。一般候选是否可能没有正确判定器，仍是 OPEN（`decider_levels`）（MT-F50、MT157）。
5. **评价需要三值结果层。** `Unknown` 不贡献强解释，也不是相反结论（`unknown_not_strongE`、`unknown_not_contrary`）；在每个解释都有确定结果时两层等价（`strong_strongE`）（MT-F51）。

## 1. MT-F49：研究目标

`MTAdmit.ResearchGoal X Adm := WellPosed X ∧ JointIn X Adm`；`MTJoint.Joint`、`JointIn` 保持为基础层。`WellPosed` 要求必覆盖的实现组合有一个实际的执行，强于「判定域非空」：`MTAdmit.wellposed_stronger`（必覆盖组合存在，但没有执行）与 `joint_without_wellposed`（该上下文里候选仍满足联合命题，却不是研究目标）。这一差别在 `mt-v15.md` 第 6 节的「空判定域」行里并没有被标出，已更正。

## 2. MT-F50、MT157：候选与判定器分离

| 概念 | 定义 | 说明 |
| --- | --- | --- |
| 固定的候选语义 | `Candidate`（不含 `dec` 也可用，`dec` 只由 `redecide` 替换） | `joint_redecide`：换判定器不改变其他目标 |
| 正确 | `MTAdmit.Correct c D` | `D` 在 `dom c` 上等价于 `SafeSys` |
| 存在正确判定器 | `HasDecider c` | 蕴含 `dom` 上的安全性逻辑可判定（`hasdecider_logical`，一般性结论，对角实例不需要它） |
| 模型内可计算 | `ModelDecider c M code` | 对编码 `code` 与模型 `M` |

`Decides_dom c` 恰好是 `Correct (dec c) ∧ Covers c`（`decides_dom_iff`）。`decides_independent`（MT-V-A）只说明：其他目标不保证某个**给定**的判定器正确，不说明不存在正确的判定器；`mt-v15.md` 中的表述已更正。

反例（`diag_cand`）：在 `X2` 之上取 Profile 组合为自然数，安全当且仅当对角谓词 `Diag modnM modn_prog` 成立。

| 命题 | 状态 | 定理 |
| --- | --- | --- |
| 该候选连同正确的 `diag_dec` 满足联合命题 | PROVED | `diag_joint` |
| 给定判定器（恒真）不正确，而正确判定器存在 | PROVED | `decider_levels` |
| 任何判定器都不是 `modnM` 内的程序 | PROVED | `correct_not_computable`（`MTComput.diagonal`） |
| 该实例存在正确的 Rocq 判定器 | PROVED | `diag_has_decider`（`diag_dec` 由 `modn_fun` 直接计算，无需排中） |
| 该实例不存在正确的 Rocq 判定器 | DISPROVED | 同上 |
| 一般候选没有任何正确判定器 | OPEN | 需要另一个实例或一般定理，本阶段没有 |

## 3. MT-F51：评价结果层

`MTAdmit.Result := RTrue | RFalse | RUnknown`；评价 `ev : Abs → Result`，可靠性 `EvalSound`：确定结果与 `sd` 一致。`StrongE` 是用结果层表述的强解释。

| 命题 | 定理 | 条件 |
| --- | --- | --- |
| 结果层强解释 ⇒ 语义层强解释 | `strongE_strong` | `EvalSound` |
| 两层等价 | `strong_strongE` | `EvalSound`，每个合法解释的结果非 `Unknown` |
| `Unknown` 无强解释 | `unknown_not_strongE` | 解释存在 |
| 语义强解释没有相反解释 | `strong_not_contrary` | — |
| 恒 `Unknown` 的评价可靠，不产生 `StrongE`，也不与语义强解释矛盾 | `unknown_not_contrary` | — |

与 EVAL 对齐：`docs/eval-protocol-v2.md`、`eval-protocol-v3.md` 的评分行取 `MET`、`NOT_MET`、`UNKNOWN`、`NOT_REACHED`，`docs/research-goals.md` 规定「无法判定不计作一致」；`docs/smuggling-eval-method.md` 把「无法判定」与「不一致」分开登记。EVAL 的等级状态与结果层的值不是同一个对象。依 `docs/eval-protocol-v3.md` 第 4 节：范围内的等级取 `MET`、`NOT_MET`、`UNKNOWN`、`NOT_REACHED`，其中 `NOT_REACHED` 是范围内、前序等级未达到而尚未进入本等级；范围外一律是 `NOT_ASSESSED`，范围内不得使用。等级状态评价「某等级要求是否满足」，`RTrue`、`RFalse`、`RUnknown` 是「某个抽象解释的 `sd` 判定」的结果；`MET` 与 `RTrue` 没有无条件的一一对应，`StrongE` 也不由任何一个等级状态直接给出。哪些案例计入分母由冻结的评价协议决定，这里不改。`¬ sd a` 与「当前证明不了 `sd a`」不同：前者是 `RFalse` 需要的可靠性，后者只是 `RUnknown`。

## 4. MT-F52：精确覆盖不是必要条件

`Exact i`（Profile 允许的每个抽象值都是某个实现执行的像）是充分条件：`exact_preserving`。对固定性质更弱的条件是 `Preserving i`：实现的每个执行满足 `sd` 就推出 Profile 组合满足 `sd`。

| 命题 | 定理 | 条件 |
| --- | --- | --- |
| 精确 ⇒ 保持 | `exact_preserving` | — |
| 保持 ⇔ 判定对实现完备 | `preserving_exact_verdict` | `Linked`、`Adequate`、`Decides_dom`、必覆盖 |
| 保持而不精确（非 HTTP 实例） | `preserving_not_exact` | 实例 `Xn`：实现只产生 0，Profile 允许 0..5，性质为 `x < 10` |

`MTJoint.impl_exact` 中的精确覆盖是充分条件，不是必要条件，已在 `mt-v15.md` 更正。`Linked` 一侧的传递结果复用 `MTSystem.transfer_all_iff`（`MTJoint.linked_iff_transfer`）。

## 5. MT-F53、MT156：研究域、编码与合并

四个对象要分开：实现组合域（`Req`，上下文固定）、候选的抽象组合域（`dom c`）、必须覆盖的抽象像（`ReqImage`）、判定器额外支持的范围（`dom c` 中不在像里的部分），以及判定输入的有效编码（`CodeCovers`）。

| 命题 | 定理 |
| --- | --- |
| 覆盖 ⇒ 抽象像在判定域内；判定域可更大 | `req_image_dom` |
| 同一代表元的两个实现得到同一判定 | `merged_same_verdict` |
| 一个安全一个不安全而合并，则合并后的代表元不安全，判定对安全实现不完备 | `merged_loses_completeness` |

编码覆盖分五层（`MTAdmit`；有效性复用 `MTComput.ComputableFun`、`MTComput.preserve`）：

| 层次 | 含义 | 定义或定理 |
| --- | --- | --- |
| 必覆盖 | 必覆盖系统有代码 | `CodeCovers` |
| 域覆盖 | 整个声明判定域有代码 | `DomCovers`；`domcovers_codecovers` |
| 编码数据 | 给定系统可以返回其代码，并附正确性 | `EncData`；`encdata_domcovers` |
| 有效编码 | 编码转换在指定计算模型内可计算 | 本阶段未定义新对象：需要的是 `Sys` 与 `nat` 之间的转换，`ComputableFun` 只对 `nat → nat` 有定义，装配时才能确定 |
| 表示不变 | 同一系统的不同代码得到同一判决 | `RepInvariant`；`modeldecider_invariant`（正确的模型内程序自动满足） |

MT156 域对应矩阵（状态定义见第 7 节）：

| 对象 | Profile v3 | SD v1.0 | 对应 | 状态 |
| --- | --- | --- | --- | --- |
| 实现组合域 | HTTP 部件 `MTHttp.HComp`，上下文 `CAlone`、`CFront` | — | 上下文固定，不在 P3 内 | EXACT（`MTHttp`） |
| 合法执行 | 环境约束 `henv`、`HDom` | 良构上游/下游（`SDSpec.UWF`、`DWF`、`InRange`） | 两侧各自的合法性不同 | MISMATCH |
| 抽象组合域 | `SP`、`seq`、`aseq`；`p3U` 为元数 1 | 单跳 `hop`；`SDChainInt` 为链 | 元数与拓扑不一致 | PARTIAL |
| 抽象像 | `SObs`/`OObs` | `hop` 载体 | 需要观察到载体的映射 | CONDITIONAL（`alphaO`） |
| 判定输入编码 | `H1E`（`MTHttpEff`）有 `RawRep`；`H1` 没有（`h1_no_rawrep`） | — | 有效子域 | CONDITIONAL |

## 6. MT153：Profile 空间、组合语义与抽象映射

`Linked` 保证的是：实现执行的抽象值被其代表元的语义允许。它不保证（`MTAdmit.linked_top`：语义取全真时 `Linked` 对任何抽象与代表元都成立）：Profile 语义不会过宽、代表元是正确选择、抽象保留性质（`Expressive`）、抽象值是合法的 SD 载体。P3 的 `ObsLe`、`Refines`（`P3System.Refines`，三种类型 `KTrace`、`KBy`、`KStep`）是实现到 Profile 的**关系**，不是函数；`MTBridge.p3_obsle_over` 把它读作 `CompOver`，正是 `Linked` 的一边。把它变成函数 `rep` 需要一个选择（每个实现取哪个 Profile），冻结版本里没有，因此是 CONDITIONAL。

## 7. MT151：字段级映射

状态：EXACT（逐字对应）、DERIVED（由已证明的构造得到）、CONDITIONAL（有对应物，另需列出的条件）、PARTIAL（只对应一部分）、MISSING（冻结版本中没有对象）、MISMATCH（对应物存在但含义不同）。

| `Candidate` 字段 | Profile v3 | SD v1.0 | 状态 | 依据 |
| --- | --- | --- | --- | --- |
| `Ex`、`Wd`、`impl` | — | — | EXACT（来自上下文 `MTHttp`，不是 P3 或 SD 的对象） | `MTHttp.HComp`、`hstepE` |
| `Abs`（P3 观察） | `SObs`、`OObs`：输入输出序列 | — | EXACT | `P3Compose.SObs`、`P3Ord.OObs` |
| `Abs`（SD 载体） | — | `hop U`（`wmsg`、`rmsg` 列表） | EXACT | `SDTrans.hop` |
| 两个 `Abs` 是否同一个 | 序列 | 载体 | MISMATCH：载体含消费位置，端口观察不含（`MTSDCarrier.reader_hidden`） | MT53 |
| `alpha` | — | — | DERIVED：缓冲式后端 `alphaX`（由执行记录）；CONDITIONAL：`alphaO`（只由观察，要读取器忠实、稳定、`MsgFaithful`） | `MTSDCarrier.carrier_factor`、`alphaO_needs_contract` |
| `Sys` | `SP In Out`；组合 `seq`、`seqv`、`aseq` | — | PARTIAL：对象与二元组合有；任意元数与拓扑没有（`p3U` 取元数 1） | `P3Core.SP`、`P3Compose.seq`、`MTBridge.p3U` |
| `sem` | `SObs`（轨迹集合） | — | PARTIAL：轨迹集合有，值类型是序列而非载体 | 同上 |
| `rep` | `ObsLe`、`Refines`、`Meets`：关系 | — | CONDITIONAL：需要为每个实现选 Profile | `P3System.Refines`、`CompContract` |
| `sd` | — | `SDsafe := HopSI ∧ Exclusive`，`¬ BoundaryViolation` 由它推出，反向要双重否定（经典步骤） | EXACT | `MTSDCarrier.SDsafe`、`nbv_iff`、`MTBridge.sd_v10` |
| `read` | — | — | MISSING：冻结版本里没有事实到抽象解释的规则 | `docs/research-goals.md` 项目 4 |
| `dom` | `SImplContract` 等合约给出范围 | — | PARTIAL：合约域不等于判定域 | `P3Contract.SImplContract` |
| `dec` | — | — | MISSING：没有判定过程；`MTRelDec`、`MTSynth` 给出一般条件 | `MTSynth.system_dec` |

没有字段用常值、空集合或默认映射占位。`SDsafe` 的独立标准侧已有结果：与 `DToken` 在所有跳上等价（`MTBridge.sd_v10_dtoken_adequate`），与 `DAuth` 在成对覆盖的可达跳上等价（`sd_v10_dauth_adequate`）；对计数完整性可靠但不完备，对语义完整性两者都不成立（`MTSDAssess.sd_count_not_complete`、`sd_sem_neither`）。所以 `Adequate` 的「独立标准」要先指定是哪个标准，装配时不能默认。

## 8. MT152、MT154：分层准入与定义依赖

| 层 | 内容 | 可在 Rocq 中陈述 | 本阶段 |
| --- | --- | --- | --- |
| 一，数学条件 | 读取的解释都来自合法执行（`ReadLegal`）；解释恰为事实成立的合法执行的像（`ReadDerived`）；`AdmMath` 是两者的合取 | 是 | `admmath_nonempty`（复制候选）、`admmath_not_adequate`（准入不蕴含充分性） |
| 二，定义依赖 | `sd` 不由 `Qf` 的结论定义；候选不由案例答案构造；`alpha` 不由评价集选取 | 部分：依赖要靠构造审查，不是性质 | 记入第 9 节 |
| 三，外部审查 | 独立标准的规范依据；历史案例的忠实性；评价集偏差；事实记录是否带入结论 | 否 | 不包装成公理 |

`AdmMath` 的两项并不独立：`ReadDerived` 推出 `ReadLegal`（`derived_legal`），所以 `AdmMath` 等价于 `ReadDerived`（`admmath_redundant`）。`Admissible` 不定义为 `Joint`，也不含表达、充分或解释。依赖审计（MT154）：

| 依赖 | 要求 | 现状 |
| --- | --- | --- |
| SD v1.0 → 独立标准 | 互不定义 | `SDsafe` 由载体谓词给出；`DToken`、`DAuth` 在 `DADefs` 单独给出；等价是定理（`dtoken_iff`、`nobv_dauth`），不是定义 |
| 候选 → 独立标准 | `alpha`、`sd` 不是由 `Qf` 的取值逐点构造 | 复制候选（`copy`）把 `sd` 取为 `Qf std`：数学上满足所有一致性，却是循环（`copy_joint`）。要排除它必须限制 `sd` 的定义来源，这是第二层 |
| 候选 → 案例答案 | 不使用 `answer` | 数学上不可检验；`ReadDerived` 只在事实允许相反结论的案例上排除强解释，见下节 |

## 9. MT155、MT158：事实读取与平凡构造

事实的语义 `Holds : Facts → Ex → Prop` 属于上下文，在任何候选之前固定。

| 命题 | 定理 |
| --- | --- |
| 答案是事实的函数时，一个与历史无关的候选解释所有一致案例 | `oracle_passes` |
| 读取派生自 `Holds` 且充分：强解释 ⇔ 上下文级的「可定案」`Settled` | `strong_derived` |
| 于是强解释与具体的充分候选无关 | `derived_strong_independent` |
| 同一组事实对两种结论的合法执行都成立时，充分且满足 `ReadDerived` 的候选不能给出强解释 | `derived_blocks_lookup` |
| 复制候选仍通过联合命题 | `copy_joint` |

MT155 的读取规则审计：合法解释（解释来自合法执行，`ReadLegal`）、语义合法（解释在 Profile 的 `sem` 允许范围内，目前没有对象，MISSING）、评价独立（`ev` 不读 `answer`，由外部审查）是三件事，只有第一件已形式化。后果：派生读取下解释率由 `Holds` 与评价集决定，不衡量候选；只有把合法解释限制在 Profile 语义允许的范围内（`A_h(P)` 取决于候选），解释率才重新依赖候选，而这个限制在冻结版本里没有对象。

收紧后的范围：`admmath_not_adequate` 只证明存在满足 `AdmMath` 而不充分的候选，没有逐项证明准入不蕴含其他目标。`derived_blocks_lookup` 只涉及事实允许相反结论的案例，没有证明所有查表构造都被排除；若查表的结果恰好与派生语义的外延一致，仅凭外延无法识别构造来源。四件事各自要靠不同的证据：外延一致性是数学命题（可证）；定义来源独立性要审查候选的构造过程（外部审查）；历史答案依赖要对照案例答案与候选的设计记录（外部审查）；评价前冻结要看版本记录与提交时间（外部审查）。

MT158：数学准入对查表候选的作用限于上述范围；挡不住的是复制候选与「把 `sd` 取为标准」。后者要靠第二层，即审查 `alpha`、`sd` 的构造是否依赖标准的答案。这与抽象保留多少信息是两个问题：保留执行的全部信息可以是合理的建模选择，不因此构成循环；丢弃了信息的抽象也可能是按答案构造的（MT-F61 更正）。这项审查的规则尚未制定，OPEN。一般的非 HTTP 反例都在 `X2`、`Xn`、`X0`、`diag_cand` 中。

## 10. MT159：装配 P3 + SD v1.0 时尚未建立的义务

| 编号 | 义务 | 类别 |
| --- | --- | --- |
| B1-1 | 端口观察到 SD 载体的映射：「与读取器无关」的一般声明已被 `MTSDCarrier.reader_hidden` 否定（DISPROVED）；在忠实、稳定、`MsgFaithful` 的合约下成立（PROVED，`carrier_factor`）；合约之外或更弱合约下的成立范围尚未研究 | 已否定的一般声明 + 受限条件下已证明 + 未研究的部分 |
| B1-2 | 为每个实现选定 Profile（`rep` 作为函数），或改用关系版 `Linked` | 元理论接口 |
| B1-3 | P3 组合（任意元数、拓扑）与 SD 链的对应；`p3U` 元数为 1 | 证明缺口 |
| B1-4 | 事实语义 `Holds` 与合法解释集 `A_h(P)` 的形式对象 | 证据缺口 + 接口 |
| B1-5 | 判定域 `dom` 与编码；`H1` 没有有效表示（`h1_no_rawrep`），需要子域 | 理论极限 |
| B1-6 | 固定候选的统一判定器：对角实例已有 Rocq 判定器、无 `modnM` 程序；Profile v3 与 SD v1.0 装配后的判定器未建立 | 未研究；一般的「无判定器」OPEN |
| B1-7 | 独立标准的选择与规范依据 | 外部评价限制 |
| B1-8 | 评价结果层与 EVAL 评分行的统一规则 | 元理论接口 |
| B1-9 | 候选构造是否依赖标准答案的审查规则（复制候选通过数学准入）；与抽象保留多少信息无关 | 外部评价限制 |

按这一分类，是否需要下一代 Profile 取决于 B1-1、B1-3、B1-4：它们是证明缺口或接口缺失；B1-5、B1-7、B1-9 不能靠新 Profile 解决。

## 11. MT160：冻结

本阶段冻结：`ResearchGoal`、`Correct`、`HasDecider`、`ModelDecider`、`Result`、`EvalSound`、`StrongE`、`Preserving`、`ReqImage`、`CodeCovers`、`ReadLegal`、`ReadDerived`、`AdmMath`（`theories/MTAdmit.v`）与第 7 节的映射范围。冻结的是**映射范围与义务清单**，不是候选。

## 12. 八维评价

| 维度 | 结论 | 状态 |
| --- | --- | --- |
| Expressiveness | 未装配，字段映射已列 | CONDITIONAL |
| Adequacy | 独立标准要先指定；`SDsafe` 对 `DToken` 等价 | PROVED（ROCQ，已有） |
| Soundness | 判定为真 ⇒ 实现安全（MT-V-A）不变 | PROVED |
| Completeness | 保持条件弱于精确覆盖 | PROVED（ROCQ） |
| Effectiveness | 编码覆盖分五层；有效编码层尚未定义新对象 | PARTIAL |
| Decidability | 对角实例：存在 Rocq 判定器，无 `modnM` 程序；一般候选 OPEN | PROVED / OPEN |
| External Validity | 事实语义、案例忠实性、标准依据均在外部 | OUT OF SCOPE |
| Limitations | 不改冻结定义，不做历史评价；字段 `read`、`dec` 缺失 | — |
| （第九维）Explanatory | 派生读取下与候选无关；复制候选未排除 | CONDITIONAL |
