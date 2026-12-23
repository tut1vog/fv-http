# ET-VERDICT 预审：TD-Σ 的 EF-D1 执行判定子候选（ET-VERDICT-0.4）

2026-12-23。研究负责人在 TD-Σ v0.4 评审第四节允许 TD-Σ 把 ET-VERDICT-0.4 交给 JD/JDC 独立预审（TDS63）。本文是 JD/JDC 的判断，按 `jdc-contract/1.2` 第 4、5、9 节审查。预审对象是 PR 586 的 `c857472e`，它包含 PR 581 的 `TSOut`。这次判断是准入判断，不是正式评分。登记在 [`evidence/jd/prereview/et-verdict-0.4.json`](../evidence/jd/prereview/et-verdict-0.4.json)，提交项 `TD-SIGMA-ETV-0.4` 与准入判定 AD-02 登记在 `evidence/jd/candidates/registry.json`。没有新增定理，没有接触 EB 或 EVAL 的材料，Profile v3、SD 1.0、EVAL 的冻结内容都没有改动。

## 0. 结论

**有条件准入 ET-VERDICT（CONDITIONALLY_ADMITTED）。** [决策]

| 项目 | 判断 |
| --- | --- |
| 研究域 | D1 全域 |
| 输入 | 去标识化执行记录：评价方 `jd_eval.py export` 的记录经评价方的 `lift`（JD-F10）进入执行入口，候选不提供读取规则（RQ-03） |
| 问题 | Q-CROSS、Q-END |
| 可计算成员 | MT1、MTDB；MSD 保留原生语义，不贡献计算判断 |
| 不在范围 | MTDA 系统入口、EF-PAIR、历史解释能力（ET-EXPLAIN） |

准入的三个条件：

1. 581 与 586 合入 main 后，在合入提交上重跑 RUN-2 并登记散列，结果须相同。
2. 在非合成材料上作答前，补上 RQ-06 要求的 `system` 与 `ref`。现在的答案不带 `system`，评价程序在非合成材料上会拒收（`check_submission`）。
3. 评价数据的独立性由评价方登记（CO-04），封存材料在候选散列固定之后抽取。

**这次准入说明什么，不说明什么。** 在合法执行上，执行入口的判断就是 MT1 的回答 `t1_judge q (t1_obs e)`（`TSET.exec_verdict`），而这个回答等于目标（`TSOut.Out.explain_correct`）。[证明] 所以 ET-VERDICT 的符合性由定理确定：只要评价方的 `lift` 给出合法执行，就不会错判，也不会未决。下面两次运行没有错判，是这一点的实例，不是另外的证据。ET-VERDICT 的成绩只说明判定符合性，不说明抽象能力或现实解释能力，不计入 ET-EXPLAIN，也不改变 TD-Σ 的任何证据等级。[决策]

## 1. 逐项审查

| 编号 | 项目 | 状态 | 依据 | 性质 |
| --- | --- | --- | --- | --- |
| PC-1 | 输入由评价方给出：export 经 lift | MET | `TSET.verdict_pairs`：写方相同、读的 (s, m) 相同的两个合法执行判断相同，lift 补上的消费终点不改变判断；`scripts/td-sigma-verdict.py` 直接调用 `check-jd.py` 的 `lift` | 证明、观察 |
| PC-2 | 答案格式：jd_eval 的 `obs` 与逐问题 `verdict` | MET | V_ANSWER true 对应 UNSAFE，false 对应 SAFE，其他对应 UNKNOWN；`obs` 是 `t1_obs` 的 JSON | 观察 |
| PC-3 | functional 与 invariant 两道门（RQ-07） | MET | RUN-1、RUN-2 都没有失败 | 观察 |
| PC-4 | 判断由 Rocq 求值 | MET | 脚本把记录写成 Rocq 项，对 `TSOut.Out.explain_exec` 做 `vm_compute`，不在 Python 中重算 | 观察 |
| PC-5 | 定义：闭包不含目标、参考判定与案例标识 | CONDITIONAL | 内核层闭包检查通过（第 3 节）；判定是 `t1_obs` 上的精确判定，与目标等价 | 观察、证明 |
| PC-6 | 观察不退化：不是答案（DG-03），也不是整条执行（DG-02） | MET | `JCLocal.t1_least`、`JCLocal.answers_not_local` | 证明 |
| PC-7 | 非合成材料上的 `system` 与 `ref`（RQ-06） | OPEN | 本包只用于合成材料 | 决策 |
| PC-8 | 评价数据独立性 | OPEN | CO-04；演练材料公开，设计时可以接触 | 决策 |
| PC-9 | 预审对象固定在 main 上 | MET | RUN-3：main 的 `b83c4c91` 上重跑 RUN-2，结果与散列相同 | 决策 |
| PC-10 | 契约第 9 节的提交项 | MET | `TD-SIGMA-ETV-0.4`，`make check-jdc` 通过 | 决策 |

## 2. 两次运行 [观察]

两次都在 `c857472e` 上构建 `theories/TSET.vo` 后运行 `scripts/td-sigma-verdict.py`，再用 `jd_eval.py score` 评分。

| 运行 | 材料 | 记录 | 状态 | 门 | Q-CROSS（封存） | Q-END（封存） |
| --- | --- | --- | --- | --- | --- | --- |
| RUN-1 | JD-I 演练，种子 `jd-i-rehearsal`，封存 200 | 476 | ADMITTED | 都通过 | 400 条全对 | 400 条全对 |
| RUN-2 | JD-I 演练，种子 `jd-prereview-et-verdict-0.4-c857472`，封存 1000 | 2076 | ADMITTED | 都通过 | 2000 条全对 | 2000 条全对 |

封存条数含平移孪生。两次都没有未决与无表示的执行。RUN-1 的种子公开，只用来检查格式与门。RUN-2 的种子由 JD 在候选提交固定之后选定，三份文件（export、答案、脚本）的散列登记在证据文件中。两次用的都是合成材料：它们不是 EB 的历史编码，也不是 EVAL 的数据。

评价程序 export 的记录不保存消费终点，所以只因消费终点越界而不合法的执行（TD-Σ 样例中的 ER-5）不会出现在评价方材料中。拒绝路径只能用 `td-sigma-exec-record/1` 的夹具检查。[观察]

**合入后的确认（RUN-3，准入条件 1）。** 581（`57432489`）、586（`9cfb8d06`）、591（`1d9c7d34`）合入后，在 main 的 `b83c4c91` 上重新构建并重跑 RUN-2，种子与条数不变。结果仍是 ADMITTED，两道门都通过；export、答案、脚本三份文件的散列与 RUN-2 逐字相同。条件 1 已满足，条件 2、3 仍待满足。[观察]

## 3. 定义闭包 [观察]

用 `scripts/check-jdc.py` 的 `closure`（Rocq 的 `Print` 加 `Set Printing All`，按内核项跟随常量）从 `TSOut.Out.explain_exec`、`TSOut.legal_dec` 出发求闭包。闭包有 399 个常量，分布在 18 个模块中，不含 `JDDomain.QCross`、`JDDomain.QEnd`、`JDDomain.qcrossb`、`JDDomain.qendb`、`TSEval.truth`、`TSEval.decide`、`TSProto.truth`。闭包中的 `TDAlphaDef.decide`、`TDAlphaEntry.decideAlpha` 是 MTDA 在给定证据上的判定，不是目标。

这比 TD-Σ 自己的文本检查更强，但按 AD-01 的审查做法（[`jdc-closure-v1.md`](jdc-closure-v1.md) 第 3.4 节），闭包检查挡不住换名重写，不单独作为准入依据。实际上 MT1 的判定就是目标在 `t1_obs` 上的重写：D1 上两个目标都是 `t1_obs` 的函数（`JCLocal.t1_exact`）。这对 ET-VERDICT 不构成障碍，因为 ET-VERDICT 检验判定符合性，候选可以从自己的观察精确算出目标。观察本身不退化（PC-6）。所以「定义」一类登记为 CONDITIONAL，不登记为 PROVED。[决策]

## 4. 五类独立性

| 类 | 状态 | 依据 |
| --- | --- | --- |
| 定义 | CONDITIONAL | 第 3 节 |
| 参数 | NOT_APPLICABLE | 没有非通用参数 |
| 研究域 | NOT_APPLICABLE | D1 全域 |
| 机制事实 | NOT_APPLICABLE | ET-VERDICT 不提供机制事实（第 4 节的任务表） |
| 评价数据 | OPEN | CO-04；演练材料公开；封存材料在候选固定后抽取 |

## 5. 给 TD-Σ 的意见

- ET-VERDICT-0.4 可以按第 0 节的范围参加 ET-VERDICT。成绩与 ET-EXPLAIN 分开报告（RQ-23 第 6 项）。
- 要在非合成材料上作答，需要补上 `system`。对直接以执行为输入的执行入口，`system` 可以写明「输入即执行」，并以 `TSET.exec_verdict` 为依据，由审阅者核对（RQ-06）。
- 这次准入不支持任何现实解释能力的结论。四项模型解释与 IV 的对应仍按 TD-Σ v0.4 评审的安排推进。

## 6. 局限

- 两次运行都在合成材料上。EB 的历史执行编码尚未完成，ET-VERDICT 在历史执行上的成绩还没有。
- 闭包检查依赖 `Print` 的输出，不是完整的依赖证明。
