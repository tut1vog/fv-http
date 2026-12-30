# EVAL-FINAL：第一阶段候选的综合评价

EVAL 分支第一阶段的最终报告（EVAL-VI，EVAL51–EVAL60，含 EVAL-F17–F20 的更正）。规则见 [协议 v8](eval-protocol-v8.md)，数据在 `evidence/eval/round-6/`。被评价的候选是

$$T_0 = (\mathrm{Profile}_3,\ \mathrm{SD}_1)$$

即 Profile v3 与 SD v1.0，被评价对象的基线提交 `db2cf1b`。本报告是 $T_0$ 在基准 `eval-benchmark-v1` 上的历史评价记录，不是对一切候选的评价。

## 0. 结论

研究负责人的决定：

> Profile v3 与 SD v1.0 当前形成的理论体系及其既有形式化成果，没有达到 fv-http 对历史研究解释能力的预期。

这个决定区分三个命题：

| 命题 | 回答 | 依据 |
| --- | --- | --- |
| 当前候选已经展示出充分的历史解释能力 | **否** | 主分母 <!-- n:D -->46<!-- /n --> 个现象中，独立解释 <!-- n:main.independent -->0<!-- /n --> 个，JudgedRepresentation <!-- n:main.judged -->0<!-- /n --> 个（第 2 节） |
| 当前候选在数学上不可能达到 | **尚未证明** | 没有一个缺口是已证明的限制（<!-- n:proved -->0<!-- /n --> 个）；缺口主要是检索范围内没有找到所需的项或定理，以及外部证据不足（第 6 节） |
| 是否继续把当前候选作为唯一研究方向 | **否** | 这是研究资源的决策，不等第二个命题得到证明 |

「没有达到」与「不可能达到」是两件事。本阶段的数据支持前者，不支持后者。

## 1. 评价范围（EVAL51）

| 项 | 取值 |
| --- | --- |
| 候选 | $T_0$ = (Profile v3, SD v1.0)；SD 接口指纹 `906c8e58…`；P3 冻结清单散列 `a3f1f107…` |
| 基准 | `eval-benchmark-v1`（`a322ea9`）：主分母 46 个现象，对照 4 个（PH-49 至 PH-52） |
| 协议 | v1–v8，均按散列冻结在 `evidence/eval/freeze.json` |
| 引用的轮次 | `round-2b`（定理审计与主张级对应，取代 `round-2`）、`round-3`（L1–L3 与独立维）、`round-4b`（SD 判定，取代 `round-4`）、`round-5`（独立性、条件性、普遍性） |
| 本轮 | `round-6`：更正 `round-5` 的 I 类依据范围、推导拆分与字节检查状态；不新增历史样本与定理，不改动已冻结的数据 |

## 2. 研究问题的回答（EVAL58）

### EQ1　是否建立了独立于现有理论定义的历史研究基准？

**部分是。** 基准的来源、主张、事实与外部判断五维按协议 v1、v2 在评分之前冻结，外部判断不引用 fv-http 的定义；46 个现象中有现象落在声明的模型范围之外，照常留在分母中。

证据边界：
- 编码与评分由同一个评价者完成，评价者读过 fv-http 的映射文档（`round-3` 的 `evaluator_independence`），没有两名独立编码者，不满足 JD-I 的 RQ-13；
- 对照只有 4 个，没有达到 `phase-2.md` 第 5 节建议的每个目标问题正例与反例各不少于 10 个、来自至少 3 个家族，不满足 RQ-09 的规模要求；
- 没有候选冻结之后才产生的留出案例（RQ-12）。

所以这份基准可以作为 $T_0$ 的开发材料与比较材料，不能单独作为下一个候选的检验材料。

### EQ2　既有定理实际建立了哪些形式化结论？

`round-2b` 审计了 62 条定理，陈述散列与当前源码仍然相同。与历史主张有关的定理，实际建立的是：

- **主分母是固定实例上的读出结果，对照是参数化定理。** 主分母 8 个现象的 11 行推导都是固定实例上的结论：接受来源对某个组件的陈述后，对固定字节读出某些请求或响应。另有 2 行用于对照（PH-51、PH-52），所用定理是参数化的，来源的机制只作为前提被接受。没有一行推出 SD 判定或另一个已命名安全标准的判定。
- **推出的部分与接受的部分要分开读**（EVAL-F19，第 4 节）。例如 CL-111：主张的事实是「出口关闭连接」，定理的前提是「服务器不在发出最终响应后跳过内容」。关闭连接只是满足前提的一种情形，定理推出的是「若如此则没有走私」，没有证明关闭会发生。CL-112 同理：入口改写字段是定理的前提，不由定理确立。这样的行有 <!-- n:splits.premise_only -->2<!-- /n --> 行，主张中有未覆盖部分的有 <!-- n:splits.uncovered -->4<!-- /n --> 行。
- **一般主张。** 21 条一般主张中形式化 2 条（CL-030、CL-042，都用了为来源加入的定义），部分形式化 10 条，只由定义给出 4 条，范围外 5 条（`round-5`）。

### EQ3　当前 Profile 候选在既有资产范围内有多少表示证据？

主分母 <!-- n:D -->46<!-- /n --> 个现象：

| 项 | 现象数 |
| --- | --- |
| L1 分类 | <!-- n:main.L1.MET -->34<!-- /n --> |
| L2 形式描述 | <!-- n:main.L2.MET -->14<!-- /n --> |
| 组件、组合、观察三维同时成立（独立三维，PH-05、PH-18、PH-36） | <!-- n:main.three -->3<!-- /n --> |
| 连续等级 L3（要求 L1、L2 也达到，PH-05） | <!-- n:main.L3.MET -->1<!-- /n --> |
| 组件维 | <!-- n:main.component.MET -->8<!-- /n --> |
| 组合维 | <!-- n:main.composition.MET -->13<!-- /n --> |
| JointRepresentation（载体、对象、对应，PH-36） | <!-- n:main.joint -->1<!-- /n --> |
| JudgedRepresentation（再加判定） | <!-- n:main.judged -->0<!-- /n --> |

**更正（EVAL-F17）。** `round-5` 的报告第 10 节说「没有一个现象在 Profile 中有填好全部角色的具体对象」，这句话不对。PH-36 有载体（`Llhttp.ll_req`）、具体对象与由定理给出的对应（`NodeReq.node_dev_lead_cr`），只缺判定，即 `C ∧ O ∧ M ∧ ¬V`。v7 的「联合表示」把表示与判定绑在一起，PH-36 因此记为 0。分开后：

- JointRepresentation：<!-- n:main.joint -->1<!-- /n --> 个（PH-36）。它是单组件、局部事实范围内的对应：对象是 llhttp 读取器上的一条请求，对应是 Node 的前导 CR 偏差，不涉及两方的组合或安全判定。
- JudgedRepresentation：<!-- n:main.judged -->0<!-- /n --> 个。

按 `round-5` 的停止位置重新计数：载体缺失 25 个，对象缺失 12 个，对象由构造给出（encoded）8 个，只缺判定 1 个（PH-36），四项都具备 0 个。

证据边界：这些数是「在既有资产与本评价的检索范围内找到的」，不是候选的表达上限。

### EQ4　当前 SD 候选与外部标准的一致性是否得到验证？

**没有。** `round-4b` 中边界性质与数目两维的可比较数都是 0（第 6 节的 C4）。原因主要是外部判断不能确定（`X-UNDETERMINED`）、对象由构造给出（`X-ENCODED`）、没有对象（`X-NO-OBJECT`），以及 SD 的数目维只对应「读出更多」一个方向（`X-NO-CORRESPONDENCE`）。

所以本阶段既没有证据说明 SD 与外部标准一致，也没有证据说明它们不一致。按构造写出的对象上的一致不算经验证据（RQ-18）。

### EQ5　已有解释在多大程度上依赖来源、固定实例与额外假设？

**高度依赖，而且有相当一部分没有检查。**

- **额外假设。** 13 行推导都要接受来源对某个组件的陈述作为前提。14 条前提中，确认依赖来源（S 类）的 <!-- n:dep.premise.confirmed_dependent -->9<!-- /n --> 条，确认独立的 <!-- n:dep.premise.confirmed_independent -->0<!-- /n --> 条，未确认的 <!-- n:dep.premise.unchecked -->5<!-- /n --> 条。
- **I 类依据的范围（EVAL-F18）。** 8 条 I 类依据中，<!-- n:ibasis.I-NORMATIVE -->5<!-- /n --> 条只说明规范允许或要求某种行为（I-NORMATIVE），<!-- n:ibasis.I-EXISTENTIAL -->1<!-- /n --> 条只说明存在有这种行为的对象（I-EXISTENTIAL），<!-- n:ibasis.I-INSTANCE -->2<!-- /n --> 条覆盖目标实例（I-INSTANCE，都是 PH-06 的组件设定）。规范允许不等于实例确实如此。PR-08（RFC 9113 §8.1.1）与 PR-03（Klein 的观察）都不能读作「被研究的组件确实有这一行为」。所以推导前提中没有一条被确认是独立的。
- **来源特化。** 6 条定理使用了为同一来源引入的定义，其中 5 条只有同源依据，1 条（`ConnState.pause_desync`）登记了独立依据，而这条依据是 I-EXISTENTIAL。
- **固定实例（EVAL-F20）。** 13 条推导定理的固定字节都没有与来源的例子逐字比对，状态是 `not_checked`（<!-- n:checks.not_checked -->13<!-- /n --> 条）。`round-5` 把它们记为 `instance = none`，那是未检查，不是检查后没有发现。主分母的 8 个条件推导现象都只有固定例子。

合计（第 7 节）：确认依赖 <!-- n:dep.confirmed_dependent -->28<!-- /n --> 项，确认独立 <!-- n:dep.confirmed_independent -->2<!-- /n --> 项，未确认 <!-- n:dep.unchecked -->31<!-- /n --> 项。`round-5` 中「没有发现循环」的说法只在已完成的检查之内成立：结果泄漏与前提独立已检查，字节是否取自来源没有检查。

### EQ6　当前候选是否已经满足项目预期的历史解释目标？

**没有满足。** 主分母没有一个现象得到独立解释，也没有一个现象同时有具体表示与安全判定。条件推导的 8 个现象都只给出固定例子上的读出结果，结论不是已命名标准的判定，前提没有一条被确认独立。

这个回答在第 8 节的所有放宽口径中都有部分保留：只有同时不要求判定标准、接受同源依据与来源特化、接受没有依据的前提时，独立解释才达到条件推导的数目。

## 3. 表示与判定分开（EVAL-F17、EVAL54）

见 EQ3。最终矩阵（汇总块）对每个现象分列载体、对象、对应、判定四项，以及 JointRepresentation 与 JudgedRepresentation。`round-5` 的原值照常有效：它的「联合表示」就是 JudgedRepresentation。

## 4. 推导的拆分（EVAL-F19）

`round-6/splits.json` 把每行推导拆成三部分：来源直接接受的前提（accepted）、定理真正推出的结论（derived）、主张中没有覆盖的部分（uncovered）。拆分不改变 `round-5` 的统计：条件推导仍是主分母 8 个现象 11 行。引用 8/46 的条件推导覆盖率时，须说明它沿用 `round-5` 的冻结判据，不能解释为完整覆盖了这八个历史现象。

| 行 | 方向 | 说明 |
| --- | --- | --- |
| PH-51 CL-111 `ExpectTiming.expect_timing_safe` | premise_only | 主张的事实（出口关闭连接）只满足定理的前提；定理推出「若不跳过内容则没有走私」，没有证明关闭会发生 |
| PH-52 CL-112 `TwoHop.two_hop_no_hv` | premise_only | 入口改写字段是定理的前提（合规重新序列化），不由定理确立；定理推出改写之后变体不到达出口 |
| PH-06 CL-102 | forward | 主张原文的后果（缓存被投毒）不在本行 |
| PH-09 CL-070 | forward | 「前端把 $uri 写进请求行」由作者按源码手写的写出给出，不是模型推出 |

其余 9 行是 forward：主张中的机制是接受的前提，后果由结论给出。

## 5. 未达到原因（EVAL55）

每个现象在每一阶段取第一个未达到的原因，归入五类（协议 v8 第 8 节，计数见汇总块）：

- **L1–L3**：主要是检索范围内没有找到所需的类别、项或定理（retrieval），其次是模型范围之外（scope）。
- **SD 两维**：主要是外部判断不能确定（evidence），其次是没有对象或对象由构造给出。
- **联合表示**：没有找到载体或对象（retrieval）34 个，范围外 4 个，对象由构造给出 8 个。
- **L4-ind**：全部是 retrieval：没有推导（V-NO-DERIVATION）或推导的结论不是已命名标准的判定（V-NO-CRITERION）。

**没有一个缺口归入 proved**（<!-- n:proved -->0<!-- /n --> 个）。检索失败不升级为不可表达的证明。

## 6. 敏感性分析（EVAL57）

在 `round-5` 的数据上按不同证据标准重新计算（汇总块）。核心结论：

| 编号 | 结论 | 原口径 | 何时不再成立 |
| --- | --- | --- | --- |
| C1 | 主分母没有现象得到独立解释 | 成立 | 不要求结论是已命名标准的判定（S1，<!-- n:sens.S1.l4 -->2<!-- /n --> 个：PH-08、PH-19） |
| C2 | 独立解释少于条件推导 | 成立 | 还要接受同源依据、来源特化与没有依据的前提（S3，<!-- n:sens.S3.l4 -->8<!-- /n --> 个） |
| C3 | 没有一个缺口是已证明的限制 | 成立 | 不随口径改变 |
| C4 | SD 两维可比较数为 0 | 成立 | 不随口径改变 |
| C5 | 没有 JudgedRepresentation | 成立 | 不要求判定（J1，<!-- n:sens.J1 -->1<!-- /n --> 个）；再把构造出的对象算作具体对象（J2，<!-- n:sens.J2 -->9<!-- /n --> 个） |

S1 中的 PH-08 与 PH-19 依赖的正是 PR-03 与 PR-08 两条 I 类依据。按 EVAL-F18 收紧（S4，只接受 I-INSTANCE 与 I-FORMAL）后，这两个现象不再成立，L4-ind 回到 <!-- n:sens.S4.l4 -->0<!-- /n -->。PH-08 依赖的是存在性依据（PR-03，I-EXISTENTIAL），PH-19 依赖的是规范依据（PR-08，I-NORMATIVE）。这两个现象依赖于将规范层面或存在性层面的独立依据视为足以支持目标实例的行为；收紧依据适用范围后，两者均不再满足要求。所以 C1 的反例只在「不要求判定标准」并且「把这两类依据当作目标实例的行为」时出现。

## 7. 独立性与来源特化（EVAL56）

见 EQ5 与汇总块。三种状态：已确认依赖、已确认独立、未确认。未确认的项不计为独立，也不计为依赖；它们是第二阶段若沿用这份基准时首先要检查的地方。

## 8. 第二阶段的比较基线（EVAL59）

以后的候选记为 $T_i = (P_i, \mathrm{SD}_i)$。评价要求分两层：

- **候选无关层**：历史事实、研究域、解释目标、独立性、证据要求、普遍性。**这一层直接采用 JD-I 的要求 RQ-01 至 RQ-19 与 [`docs/phase-2.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/phase-2.md) 第 4 节的程序**，EVAL 不另立一套公共标准。EVAL 为这一层提供的是材料：来源、主张、事实、外部判断与对照。
- **候选适配层**：每个候选自己的形式对象、组合方式、观察语义与判定接口。EVAL 中依赖 Profile v3 的类型、SD v1.0 的谓词名或已有 Rocq 项组织方式的指标（L1–L3、SD 可比较性、联合表示的四项、L4 的判定标准、一般主张的形式对应状态）属于这一层，只用于 $T_0$ 的内部审计，不直接用来比较 $T_0$ 与 $T_i$。

每项 EVAL 指标的归属与对应的 RQ 见汇总块。

**比较顺序。** 候选之间按 [`docs/research-goals.md`](research-goals.md#研究优先级) 的研究优先级与 [`docs/phase-2.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/phase-2.md) 第 1 节「候选比较」比较：先看独立材料上的解释能力；按事先登记的规则表现相当时，再依次比较表达能力、可判定范围、与独立标准的完整等价性；证据不足时保留未决，不判为相当。Q-CROSS 与 Q-END 分别报告，不合并为总分。EVAL 第一阶段的数据只为 $T_0$ 的解释能力一栏提供基线；声称安全保证仍须有相应的可靠性证明，历史案例上的覆盖不能代替。七项解释性质对应到 JD-I：

| 性质 | 含义 | JD-I |
| --- | --- | --- |
| Representability | 现象有具体的形式对象 | JD-L2a、JD-L2c、RQ-06 |
| Compositionality | 组件、组合与观察由同一个见证满足 | JD-L2b、RQ-06 |
| Derivability | 结论由定理推出，不是写入的 | JD-L3、JD-L4、RQ-05 |
| Independence | 前提与结论的事实不相交，前提有独立依据 | RQ-02、RQ-03、RQ-17、RQ-18 |
| Non-vacuity | 前提可满足，强解释不靠排除反例 | RQ-05 |
| Generality | 量词与主张相称，不把固定实例升格为一般结论 | RQ-04、RQ-15 |
| Faithfulness | 判定只依赖观察，错误按来源归因 | RQ-07、RQ-10 |

另有一条约束对两层都适用：**不能通过把待解释的结论编码进表示对象来获得免费的解释能力。** 在 EVAL 中它是 `X-ENCODED`、`V-LEAK`、`V-OUTCOME`；在 JD-I 中是 RQ-03 与 RQ-17。

**与 JD-I 的冲突。** 逐条对照后没有发现规则冲突，有三处 EVAL 材料达不到 JD-I 的要求，按 JD-I 为准：

1. RQ-13（两名独立编码者）：EVAL 的编码与评分由一个评价者完成；
2. RQ-09 与 `phase-2.md` 第 5 节（正例与反例各不少于 10 个，来自至少 3 个家族）：EVAL 只有 4 个对照；
3. RQ-12（留出材料）：EVAL 没有封存的留出案例。

这三项是第二阶段使用 EVAL 材料之前要补的，不在第一阶段补做。

## 9. 冻结记录与复现（EVAL60）

- 协议 v1–v8、基准、各轮数据按散列冻结在 `evidence/eval/freeze.json`；`round-6` 合并后锚定，EVAL 分支第一阶段闭合。此后对 EVAL 数据的改动开新基准版本或新阶段，不改本阶段的冻结。
- 复现：
  - `python3 scripts/check-eval.py --require-history`：检查冻结、历史与各轮数据，重算本报告的汇总块与正文数字；
  - `python3 scripts/test_check_eval.py`：检查脚本自身的测试；
  - `python3 scripts/check-eval.py --write-summary`：重新生成各轮报告的汇总块。

## 汇总块

<!-- eval-summary:begin -->

综合评价轮次 `round-6`（协议 v8），候选 T0 = (Profile v3, SD v1.0)，基准 `eval-benchmark-v1`（`a322ea9`），被评价对象 `db2cf1b`；引用 `round-2b`、`round-3`、`round-4b`、`round-5`（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

**跨轮次一致性（第 6 节）**

| 检查 | 结果 | 说明 |
| --- | --- | --- |
| 基准版本与合并提交相同 | 一致 | 5 个轮次 |
| 基线提交、SD 指纹、P3 散列相同 | 一致 | 基线四项 |
| P3 冻结清单散列相同 | 一致 | 1 个取值 |
| 主分母与对照的现象集合一致 | 一致 | round-3 46、round-4b 50、round-5 50；主分母 46，含对照 50 |
| 定理陈述散列与当前源码相同 | 一致 | 62 条 |
| 前提文字与推导候选同 round-2b 一致 | 一致 | 前提 14 条，推导 13 行 |
| round-6 的更正行与 round-5 一一对应 | 一致 | I 类 8、推导 13、定理 13 |

**能力概览（主分母 D = 46）**

| 项 | 达到 | 比例 |
| --- | --- | --- |
| L1 分类 | 34 | 34/46（73.9%） |
| L2 形式描述 | 14 | 14/46（30.4%） |
| 组件、组合、观察三维同时成立 | 3 | 3/46（6.5%） |
| 连续等级 L3 | 1 | 1/46（2.2%） |
| JointRepresentation（C ∧ O ∧ M） | 1 | 1/46（2.2%） |
| JudgedRepresentation（C ∧ O ∧ M ∧ V） | 0 | 0/46（0.0%） |
| 条件推导 | 8 | 8/46（17.4%） |
| 独立解释（L4-ind） | 0 | 0/46（0.0%） |

**未达到原因的归类（第 8 节，主分母，每阶段取第一个原因）**

| 阶段 | 达到 | evidence | retrieval | scope | proved | encoded | 其他 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L1–L3 | 1 | 2 | 34 | 9 | 0 | 0 | 0 |
| SD 边界（性质） | 0 | 31 | 9 | 0 | 0 | 6 | 0 |
| SD 数目 | 0 | 34 | 2 | 9 | 0 | 1 | 0 |
| 联合表示 | 0 | 0 | 34 | 4 | 0 | 8 | 0 |
| L4-ind | 0 | 0 | 46 | 0 | 0 | 0 | 0 |

**I 类依据的范围（第 3 节）**

| 范围 | 条数 |
| --- | --- |
| I-NORMATIVE | 5 |
| I-EXISTENTIAL | 1 |
| I-INSTANCE | 2 |
| I-FORMAL | 0 |
| 其中 I-INSTANCE 或 I-FORMAL 且量词相称 | 2 |

**推导拆分与字节检查（第 4、5 节）**

| 项 | 个数 |
| --- | --- |
| 推导行 | 13 |
| 主张事实只满足前提、定理没有推出（premise_only） | 2 |
| 有未覆盖的主张部分 | 4 |
| 字节检查 confirmed_source_example | 0 |
| 字节检查 confirmed_independent | 0 |
| 字节检查 not_checked | 13 |
| 字节检查 undetermined | 0 |

**依赖的综合（第 9 节）**

| 对象 | confirmed_dependent | confirmed_independent | unchecked |
| --- | --- | --- | --- |
| 推导前提 | 9 | 0 | 5 |
| round-5 组件设定 | 7 | 2 | 6 |
| 推导定理的定义 | 6 | 0 | 7 |
| 推导定理的固定字节 | 0 | 0 | 13 |
| round-3 组件（为来源加入） | 6 | 0 | 0 |
| 合计 | 28 | 2 | 31 |

**敏感性分析（第 10 节，主分母）**

| 口径 | 说明 | L4-ind | 现象 | C1 | C2 |
| --- | --- | --- | --- | --- | --- |
| S0 | 原口径 | 0 | — | 成立 | 成立 |
| S1 | 不要求结论是已命名标准的判定 | 2 | PH-08、PH-19 | 不成立 | 成立 |
| S2 | S1，并接受同源依据与来源特化 | 6 | PH-05、PH-08、PH-09、PH-12、PH-19、PH-32 | 不成立 | 成立 |
| S3 | S2，并接受没有依据的前提 | 8 | PH-05、PH-06、PH-08、PH-09、PH-12、PH-19、PH-32、PH-43 | 不成立 | 不成立 |
| S4 | S1，但 I 类只接受 I-INSTANCE 与 I-FORMAL | 0 | — | 成立 | 成立 |

| 口径 | 说明 | 现象数 | C5 |
| --- | --- | --- | --- |
| J0 | JudgedRepresentation（v7 原口径） | 0 | 成立 |
| J1 | JointRepresentation：不要求判定 | 1 | — |
| J2 | J1，并把 encoded 对象当作具体对象 | 9 | — |

C3（没有一个缺口是已证明的限制）：成立；C4（SD 两维可比较数为 0）：成立。两者不随上述口径改变。条件推导的现象数为 8。

**最终能力矩阵（第 7 节）**

| 现象 | L1 | L2 | L3 | 组件 | 组合 | 观察 | SD 边界 | SD 数目 | 载体·对象·对应·判定 | Joint | Judged | 条件 | 独立 | L4-ind | L4-cont | L5-ind | 一般性 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| PH-01 | MET | MET | UNKNOWN | UNKNOWN | UNKNOWN | MET | X-ENCODED | X-NO-CORRESPONDENCE | ✓EE✓ | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-02 | MET | MET | UNKNOWN | UNKNOWN | UNKNOWN | MET | X-NOT-MANIFEST | X-UNDETERMINED | ✓EE✓ | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-03 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-NO-OBJECT | X-NO-CORRESPONDENCE | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-04 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-NO-OBJECT | X-NO-CORRESPONDENCE | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-05 | MET | MET | MET | MET | MET | MET | X-NOT-INSTANTIATED | X-NO-CORRESPONDENCE | ✓··· | · | · | ✓ | · | V-NO-CRITERION | V-NO-CRITERION | V5-FIXED | fixed_instance |
| PH-06 | MET | MET | UNKNOWN | MET | UNKNOWN | UNKNOWN | X-ENCODED | X-UNDETERMINED | ✓EE✓ | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-FIXED | fixed_instance |
| PH-07 | MET | MET | UNKNOWN | UNKNOWN | UNKNOWN | MET | X-NO-OBJECT | X-NO-OBJECT | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-08 | MET | MET | NOT_MET | NOT_MET | MET | MET | X-ENCODED | X-NO-CORRESPONDENCE | ✓··· | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-FIXED | fixed_instance |
| PH-09 | MET | MET | UNKNOWN | UNKNOWN | UNKNOWN | UNKNOWN | X-NO-OBJECT | X-NO-OBJECT | ···· | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-FIXED | fixed_instance |
| PH-10 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-11 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | UNKNOWN | MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-12 | MET | MET | NOT_MET | NOT_MET | NOT_MET | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-FIXED | fixed_instance |
| PH-13 | MET | NOT_MET | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-14 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-15 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-16 | MET | NOT_MET | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-17 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-18 | MET | NOT_MET | NOT_REACHED | MET | MET | MET | X-NOT-INSTANTIATED | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-19 | MET | MET | UNKNOWN | MET | UNKNOWN | MET | X-ENCODED | X-UNDETERMINED | ✓EE✓ | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-FIXED | fixed_instance |
| PH-20 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-NOT-MANIFEST | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-21 | MET | NOT_MET | NOT_REACHED | MET | UNKNOWN | MET | X-NOT-MANIFEST | X-UNDETERMINED | ✓EE✓ | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-22 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-NO-OBJECT | X-NO-CORRESPONDENCE | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-23 | MET | MET | UNKNOWN | UNKNOWN | UNKNOWN | UNKNOWN | X-ENCODED | X-ENCODED | ✓EE✓ | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-24 | MET | NOT_MET | NOT_REACHED | UNKNOWN | MET | MET | X-UNDETERMINED | X-NO-CORRESPONDENCE | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-25 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-26 | MET | NOT_MET | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-27 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | NOT_MET | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-28 | MET | NOT_MET | NOT_REACHED | UNKNOWN | MET | MET | X-UNDETERMINED | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-29 | MET | MET | UNKNOWN | MET | UNKNOWN | MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-30 | NOT_MET | NOT_REACHED | NOT_REACHED | UNKNOWN | MET | MET | X-UNDETERMINED | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-31 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | NOT_MET | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-32 | MET | MET | UNKNOWN | UNKNOWN | UNKNOWN | MET | X-NOT-MANIFEST | X-UNDETERMINED | ✓EE✓ | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-FIXED | fixed_instance |
| PH-33 | MET | NOT_MET | NOT_REACHED | NOT_MET | UNKNOWN | MET | X-ENCODED | X-NO-CORRESPONDENCE | ✓EE✓ | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-34 | UNKNOWN | NOT_REACHED | NOT_REACHED | UNKNOWN | MET | MET | X-UNDETERMINED | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-35 | UNKNOWN | NOT_REACHED | NOT_REACHED | UNKNOWN | MET | MET | X-UNDETERMINED | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-36 | MET | NOT_MET | NOT_REACHED | MET | MET | MET | X-UNDETERMINED | X-UNDETERMINED | ✓✓✓· | ✓ | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-37 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-38 | NOT_MET | NOT_REACHED | NOT_REACHED | UNKNOWN | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-39 | MET | NOT_MET | NOT_REACHED | UNKNOWN | MET | MET | X-NO-OBJECT | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-40 | MET | MET | UNKNOWN | UNKNOWN | MET | MET | X-NO-OBJECT | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-41 | MET | NOT_MET | NOT_REACHED | UNKNOWN | MET | MET | X-NOT-MANIFEST | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-42 | MET | NOT_MET | NOT_REACHED | UNKNOWN | MET | MET | X-UNDETERMINED | X-UNDETERMINED | ✓··· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-43 | MET | MET | UNKNOWN | MET | UNKNOWN | MET | X-UNDETERMINED | X-NO-CORRESPONDENCE | ···· | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-FIXED | fixed_instance |
| PH-44 | MET | NOT_MET | NOT_REACHED | UNKNOWN | UNKNOWN | MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| 对照 PH-49 | — | — | — | — | — | — | X-UNDETERMINED | X-UNDETERMINED | ✓EE✓ | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| 对照 PH-50 | — | — | — | — | — | — | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| 对照 PH-51 | — | — | — | — | — | — | X-UNDETERMINED | X-UNDETERMINED | ✓EE✓ | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-NO-INSTANCE | parametric |
| 对照 PH-52 | — | — | — | — | — | — | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | ✓ | · | V-NO-CRITERION | V-L3 | V5-NO-INSTANCE | parametric |
| PH-53 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |
| PH-54 | NOT_MET | NOT_REACHED | NOT_REACHED | NOT_MET | UNKNOWN | NOT_MET | X-UNDETERMINED | X-UNDETERMINED | ···· | · | · | · | · | V-NO-DERIVATION | V-L3 | V5-NO-DERIVATION | none |

**评价要求的两层（第 12 节）**

| 指标 | 层 | 对应的 JD-I 要求 |
| --- | --- | --- |
| 来源、主张、事实与来源家族（基准） | 候选无关 | RQ-01、RQ-02、RQ-13 |
| 外部判断五维与证据槽、充分性、可靠性 | 候选无关 | RQ-02、RQ-09、RQ-16 |
| 前提依据 I/S/O/none 与 I 类范围 | 候选无关 | RQ-02、RQ-17 |
| 结果泄漏、删除测试、来源特化 | 候选无关 | RQ-03、RQ-17 |
| 一般性（固定例子、参数化、全称）的概念 | 候选无关 | RQ-04、RQ-15 |
| 一般主张的读法（方向） | 候选无关 | RQ-04 |
| L1 分类（fv-http 中已定义的类别） | 候选适配 | — |
| L2 描述（已登记的 Rocq 陈述） | 候选适配 | — |
| L3 与组件、组合、观察维（Profile v3 的项） | 候选适配 | RQ-06 |
| SD 可比较性、性质值、检索清单（SD v1.0 的谓词名） | 候选适配 | RQ-18 |
| 联合表示的载体、对象、对应、判定（v5 载体、P3 组合项） | 候选适配 | RQ-06 |
| L4 的判定标准（SD 或已命名标准） | 候选适配 | RQ-07、RQ-18 |
| 一般主张的形式对应状态（已有 Rocq 项） | 候选适配 | — |

| 性质 | 对应的 JD-I 层次与要求 |
| --- | --- |
| Representability | JD-L2a、JD-L2c、RQ-06 |
| Compositionality | JD-L2b、RQ-06 |
| Derivability | JD-L3、JD-L4、RQ-05 |
| Independence | RQ-02、RQ-03、RQ-17、RQ-18 |
| Non-vacuity | RQ-05 |
| Generality | RQ-04、RQ-15 |
| Faithfulness | RQ-07、RQ-10 |


<!-- eval-summary:end -->
