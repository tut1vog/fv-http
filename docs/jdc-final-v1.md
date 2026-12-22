# JDC-FINAL：评价契约的最后一轮修订与冻结（JDC-F15–F20）

2026-12-22。按 JD-C-V 最终交叉评审完成 JDC-F15–F20，把评价契约修订为 `jdc-contract/1.1` 并冻结；随本轮登记 TD-F05 对 CO-06 的核对。此后 JDC 进入等待候选提交的状态。契约正文见 [`jdc-contract-v1.md`](jdc-contract-v1.md)，登记表见 `evidence/jd/candidates/registry.json`，新定理在 `theories/JCContract.v`，全部不含公理。

## 0. 结论

1. **证据不足的表述改正（JDC-F15）。** 契约原来写「补充证据既可能对一方有利，也可能对另一方有利」，容易读成双方都可能获得严格优势。改为：存在产生不同结论的补全方式，且不能仅凭未知维度认定任何一方有缺陷。新证明 `JCContract.insufficient_one_sided`：一方已经优于对方的维度，任何补全都不会让对方严格占优。并注明补全只是比较向量上的逻辑可能性。
2. **关系与适用范围分开（JDC-F16）。** 关系五种：STRICT_A、STRICT_B、EQUAL、INCOMPARABLE、INSUFFICIENT，与 `JCContract.verdict_of` 的五个值一一对应；适用范围三种：GLOBAL、SUBDOMAIN、CONDITIONAL。抽象层次不同的两方登记为 NOT_COMPARABLE，不再记作 INCOMPARABLE。
3. **登记校验修好（JDC-F17）。** 评审指出的五类异常输入现在都按预期处理，并加了回归测试 `scripts/test_check_jdc.py`。
4. **稳定性的适用条件（JDC-F18）。** 证据变化分四类，只有补全证据受 `JCContract.verdict_stable` 保护；`JCContract.revision_unprotected` 给出另外几类改变结论的例子。
5. **数学比较与研究优先级分开（JDC-F19）。** 五类决策问题各用什么规则，登记在 `decision_rules`。
6. **对齐 TD 提交接口（JDC-F20）。** TI-01 至 TI-04 按评审决定写入契约；TD 候选提交模板的各项与契约字段的对应登记在 `td_template_map`。
7. **CO-06 部分解决（TD-F05）。** 见第 7 节。

**解除了哪条阻碍现实解释的假设：没有。** 本轮修订的是比较规则与提交接口，没有新的候选，也没有改变任何候选的证据等级或准入状态。它的作用是让架构不同的候选（系统级、非组件式、使用联合观察的）能进入同一个比较流程，而不在接口上被拒绝。

## 1. JDC-F15：证据不足的含义

评审的例子：A 相对于 B，维度一优，维度二未知。补为优，A 严格占优；补为劣，两者不可比较；B 不可能严格占优。

| 定理 | 结论 |
| --- | --- |
| `JCContract.insufficient_open` | 证据不足时，有两种补全给出不同结论 |
| `JCContract.insufficient_not_defect` | 对每一方都有一种补全，使它不处于严格劣势 |
| `JCContract.insufficient_one_sided` | 已知维度中 A 有优于 B 的，任何补全都不使 B 严格占优；反之亦然 |
| `JCContract.one_sided_example` | 评审的例子：补全只给出 STRICT_A 或 INCOMPARABLE |

契约第 6 节统一用报告的表述，并注明这些补全是抽象比较向量上的逻辑可能性，没有证明每种补全都对应可以实现的候选理论。[证明；表述为决策]

## 2. JDC-F16：比较结果的两个部分

`JCContract.verdict` 原有 `Equal`，契约和登记表漏了它；「条件优势」是适用范围，不是关系。修订后：

- 关系 `relations`：STRICT_A、STRICT_B、EQUAL、INCOMPARABLE、INSUFFICIENT。`JCContract.equal_iff` 证明 EQUAL 恰好是所有维度都已知且相同。
- 适用范围 `scopes`：GLOBAL 在 DOM-D1 上；SUBDOMAIN 写子域；CONDITIONAL 写条件。
- `not_comparable`：NOT_COMPARABLE，两方的 `level` 不同时使用，没有适用范围。

每份提交的 `level` 改为登记值之一（执行观察层、组件描述实例、知识层、系统层），原来的说明移到 `level_note`。已有的三项比较改登记为：

| 比较 | 关系 | 适用范围 | 缺什么 |
| --- | --- | --- | --- |
| T₀ 与 T₁ | INSUFFICIENT | GLOBAL | 解释能力（CO-04）；描述、组合、证明的规模（CO-13、CO-14） |
| T₁ 与 T₂ | NOT_COMPARABLE | — | 层次不同：T₂ 是知识层 |
| DS-04 与 DS-02 | INSUFFICIENT | SUBDOMAIN（DOM-N） | 语义信息与证明成本（CO-14）；同一适用域上的规模（CO-13） |

T₁ 与 T₂ 在 JD-C-V 中登记为「不可比较」，现在改为 NOT_COMPARABLE：它们之间没有逐维度的比较，不是双方各有优势。

## 3. JDC-F17：登记校验

`scripts/check-jdc.py` 的核对改为按集合检查，并拆出 `check(reg)` 供测试调用。评审的测试与现在的结果：

| 输入 | 原来 | 现在 |
| --- | --- | --- |
| 正常登记 | 通过 | 通过 |
| 重复的提交 ID | 通过 | 拒绝 |
| 删除 `level` | 通过 | 拒绝；`level` 还必须是登记值 |
| 调换 C1–C10 的键顺序 | 拒绝 | 通过 |
| C1 为空字符串 | 拒绝 | 拒绝 |
| C1 只含空格 | 通过 | 拒绝 |

复杂度与独立性用同样的逻辑：按集合核对维度与类别，值只含空白算没填，独立性的每一格必须有状态与依据。另外新增的核对：NOT_APPLICABLE 只能出现在 C1、C3 且有理由；系统层的提交必须填 `system` 的三项；比较的关系必须是登记值；STRICT、EQUAL、INCOMPARABLE 必须给出各维度结果，且关系等于按 `verdict_of` 算出的值；INSUFFICIENT 必须写明缺什么；层次不同时只能是 NOT_COMPARABLE；GLOBAL 必须在 DOM-D1 上。`scripts/test_check_jdc.py` 对这些情形各有一个测试，并入 `make check-jdc` 与 `scripts/pr-check.py`。

## 4. JDC-F18：稳定性的适用条件

`JCContract.verdict_stable` 依赖四个前提：比较维度固定；已知维度的判断不变；新证据只填未知位置；研究域与候选版本不变。`revision_kinds` 登记四类证据变化：

| 类 | 受保护 |
| --- | --- |
| EVIDENCE_COMPLETION，补全证据 | 是 |
| EVIDENCE_REVISION，修订已有证据 | 否 |
| CANDIDATE_REVISION，修改候选 | 否 |
| CONTRACT_REVISION，修改评价规则 | 否 |

`JCContract.revision_unprotected`：把一个已知维度从优改成劣，STRICT_A 变成 STRICT_B；加一个维度，STRICT_A 变成 INCOMPARABLE，而加维度不是 `Completes` 意义下的补全。所以已判出的结论只对补全证据稳定。[证明]

## 5. JDC-F19：数学比较与研究优先级

逐维度的 Pareto 式规则保留。决策问题与规则（`decision_rules`，契约第 8 节）：严格优势与能力权衡用数学比较关系；下一阶段优先研究哪个候选用项目研究优先级（现实解释能力优先，其次表达能力、可判定性、完整的标准等价性）；现实评价资格用证据与准入规则；联合研究目标用四项要求的联合验证。两个候选数学上不可比较，仍可按研究目标选一个优先投入；解释能力优先也不能让错误的安全保证获得准入。[决策，按评审]

## 6. JDC-F20：TD 提交接口

评审对 TD-I 的四条接口建议（`docs/td-v1.md` 第 10 节）的决定写入契约（`td_interface`）：

| 编号 | 决定 | 契约中的位置 |
| --- | --- | --- |
| TI-01 | 接受，附条件：系统级判断须给出语义、与目标的关系、与执行级接口的一致性（或哪些指标不适用） | 第 4.1 节，`system_interface` |
| TI-02 | 接受：C1、C3 可填 NOT_APPLICABLE 并附理由 | 第 1 节 |
| TI-03 | 接受：组件输入隔离只用于有独立组件输入的候选，其他候选按自身结构举证 | 第 5 节，`independence_applicability` |
| TI-04 | 接受：联合观察不因不能分解而被认定为答案编码；按是否独立获得、能否用于多个场景、是否依赖预期答案审查 | 第 5 节 |

评审要求 C9「补充适用条件」，也在第 5 节的表中给出：每类独立性在什么样的候选上适用，用什么证据。

TD 候选提交模板（`evidence/td/candidate-template.md`）的十二项与契约字段的对应登记在 `td_template_map`（契约第 9 节）。模板是 TD 的文件，本轮没有改它；模板第 11 项「接口不能容纳的内容」仍交 JD 审查。

TQ-5 联合观察能否通过非循环性准入（TD-F08）归 JDC 判定，等 TD 完成 TD28 交来材料后单独做，不在本轮。

## 7. CO-06：部分解决（TD-F05）

`TDContext.dsl_not_coarsest` 证明：合成语言上，「键加边界」这个充分观察不是最粗的，对任何定界字节集合 `D` 都如此。反例 `u3`、`v3` 拼起来的字节完全相同，只有报文边界不同；`TDContext.dsl_merges` 证明它们在 `InDSL D` 的全部读方上不可区分，矛盾只从边界一项推出。

| 问题 | 状态 | 依据 |
| --- | --- | --- |
| 键加边界是否最粗 | 已否定 | `TDContext.dsl_not_coarsest` |
| `InDSL D` 上所有边界是否必须保留 | 已否定 | `TDContext.dsl_merges` |
| 定界字节位置是否必须完整保留 | 未决 | — |
| 是否存在不直接使用目标的最粗表示 | 未决 | — |

证明只用到边界不同，没有单独否定键的必要性，所以后两项仍未决。〔更新：TD-II-B 的 `TDLayer.key_not_needed`（PR 542）否定了第三项，见 [`jdc-closure-v1.md`](jdc-closure-v1.md) 第 4 节。〕登记表中 CO-06 的 `parts` 按这四项登记，优先级不变。

## 8. 冻结

冻结的内容（`freeze`）：`jdc-contract/1.1`；T₀、T₁、T₂、DS-04 的当前登记；K1–K10；比较关系、适用范围、证据变化分类与决策规则。

未解决的义务保留，不需要清零：

| 义务 | 后续处理 |
| --- | --- |
| CO-04 | 新候选具备准入资格后启动独立评价 |
| CO-08 | 等待 IV 补充实现证据 |
| CO-12 | 等待写方实现证据 |
| CO-13 | 同域描述规模比较，按候选需求触发 |
| CO-14 | 建模与证明成本，按候选需求触发 |
| CO-15 | 性质表达限制，按候选需求触发 |
| CO-16 | 域识别与域外统计，现实评价前处理 |

CO-11 的后续设计已正式转交 TD；JDC 不再自行扩充具体候选的行为描述。

JDC 只在四种情形下重新开始工作：TD 提交新的正式候选；IV 的成果足以改变现有候选的证据等级；EVAL 给出新的独立评价结果；评价契约被发现有实质性逻辑缺陷。[决策，按评审]

## 9. 局限

- 契约本身是决策。机器证明只覆盖逐维度比较规则的性质（稳定性、证据不足的含义、EQUAL 的刻画、修订不受保护），不覆盖字段要求或决策规则是否合理。
- `check-jdc.py` 核对登记的形式：字段是否填了、关系是否与维度结果一致。它不核对字段内容是否真实，也不核对某个维度结果判得对不对。
- 补全是比较向量上的逻辑可能性；没有证明每种补全都对应一个可实现的候选。
- 层次（`level`）的四个取值是按现有候选登记的；新候选的层次不在其中时，按第 8 节的第四种情形修订契约。
