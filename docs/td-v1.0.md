# TD-α v1.0：冻结报告（TD-V，TD-F34–F39，TD71–TD80）

**状态与基线。** 已冻结（v1.0）。依据研究负责人 2026-12-23 的验收：数学核心通过；TD-F40、TD-F41 已整改，JDC 复核（TD80-B）对 PR 554 的 efe3e4fc 给出通过，最终检查（TD80-A）在 PR 556 合入时通过。冻结基线是 PR 556 合入 main 的合并提交 `ac06b61e4337aa64350aa4d0d94641cf95a7e3bb`（登记在 `evidence/td/frozen/manifest.json` 的 `baseline`）。冻结只固定数学候选，不表示任何真实实现满足合同，也不表示解释能力已得到评价。

本报告固定 TD-α v1.0，供独立评价。冻结只表示这个版本的定义稳定，不表示它已经成功。本轮按 TD-IV-C 冻结前交叉评审（PR 554，基线 4c8a136）实施，不增加语言，不修改 JDC 契约，不进入历史评价，不作任何真实实现安全声明，不宣布 TD-α 优于任何现有理论。

冻结清单是 `evidence/td/frozen/manifest.json`。定理在 `theories/TDAlphaReach.v`（TD71、TD72、TD75）与 `theories/TDAlphaEntry.v`（TD72、TD73），全部不含公理。标注：[证明] 有 Rocq 定理；[检查] 由脚本检查；[决策] 是定义上的选择；[论证] 是没有形式化的说理。

## 0. 结论

1. v1.0 的正式读方合同是可达历史合同 `TDAlphaReach.ReadsAllR`（TD-F34）。全历史合同保留为更强的充分条件，它的证据合法迁移（`TDAlphaReach.readsAll_R`、`TDAlphaEntry.migrate`）。迁移没有遇到理论困难：可靠性、语言包含下的单调性、联合保证、判定入口、补全稳定性、语言权衡、并集不是矩形、L_alpha 不完整与弱排中律限制都在新合同上重新证明。[证明]
2. 证据转换只把确立证据推导到未知项；域外与未表示是组件级状态，两个语言上不一致时报告为冲突，不被推导覆盖（TD-F35）。良构证据下，保证恰是 JDC-R1-A 的三种合法组合（`TDAlphaEntry.decideAlpha_iff_wf`）。[证明]
3. 「不拒绝、不分歧」与「完整读取」分开，前者不推出后者（`TDAlphaReach.through_not_complete`，TD-F36）。Parted 的存在可由执行记录恢复，完整元组的恢复是 OPEN（TD-F37）。[证明]
4. 冻结清单固定了版本、入口、语言、规则、证据状态、输出与所需输入、研究域与环境、已证明与开放的主张、实现义务与变更规则；七个 TD 文件的代码散列由 `make check-td` 检查。[检查]

## 1. 整改（TD-F34 至 TD-F39）

| 编号 | 处理 | 位置 |
| --- | --- | --- |
| TD-F34 | 采用可达历史合同作为正式读方合同，见第 2 节 | `TDAlphaReach.ReadsAllR`、`GuarR`；`TDAlphaEntry` |
| TD-F35 | 区分组件级适用状态与语言级证明状态，见第 3 节 | `TDAlphaEntry.WellFormed`、`Conflict` |
| TD-F36 | 改名 `NoRefusalOrDivergence`，新增 `CompleteRead` 与 `NormalInhabited` | `TDAlphaReach` |
| TD-F37 | CS-29 改写；完整元组的恢复登记为 CS-38，OPEN | 第 4 节 |
| TD-F38 | 四种可达性的复用结论收紧；`reach_strict` 注明见证在 Counted 上 | td-iv-c-v1.md 第 0、4 节；`reach_levels`；CS-27、CS-28 |
| TD-F39 | C1、C3、system、complexity 对应正式入口；实现义务按两个语言分开（IO-08、IO-09、IO-16、IO-17）；正式合同、入口与可达性定义进入依赖审计 | `concepts.json`；`iv_obligations`；第 7 节 |

## 2. 正式数学对象（TD71、TD72）

| 对象 | 定义 |
| --- | --- |
| 语言族 | `TDAlphaMulti.L_alpha` = [`TDAlpha.GenMsg`; `TDAlpha.RfcMsg`] |
| 写方合同 | `TDAlphaDef.WritesAll M W` |
| 读方合同 | `TDAlphaReach.ReadsAllR M R`：R 中每个读方满足 `TDAlphaReach.HReadsR M`，可达性 `TDAlphaReach.Visits` 只由读方自己的步骤定义 |
| 研究域 | `TDAlphaDef.InScope R`：读方每个状态 Valid、Tight；环境 EA-1 至 EA-4 |
| 保证 | `TDAlphaReach.GuarR F W R` := InScope R ∧ ∃M∈F, Lang M ∧ WritesAll M W ∧ ReadsAllR M R |
| 入口 | `TDAlphaEntry.AlphaEvidence`、`decideAlpha`、`reportAlpha` |

**迁移。**

| 结论 | 全历史版本 | v1.0 |
| --- | --- | --- |
| 可靠性 | `TDAlphaMulti.guarF_sound` | `TDAlphaReach.guarR_sound` |
| 旧证据可用 | — | `TDAlphaReach.readsAll_R`、`TDAlphaReach.guarF_R`、`TDAlphaEntry.migrate_state` |
| 语言包含下的单调性 | `TDAlphaDef.guar_mono` | `TDAlphaReach.readsR_mono`、`TDAlphaReach.guarR_mono_lang` |
| 命题 A、B | `TDAlphaMulti.guarF_mono`、`guarF_redundant` | `TDAlphaReach.guarR_mono`、`guarR_redundant` |
| 两个语言都不多余 | `TDAlphaMulti.alpha_irredundant` | `TDAlphaReach.alpha_irredundant_R` |
| 并集不是矩形 | `TDAlphaMulti.alpha_not_rect` | `TDAlphaReach.alpha_not_rect_R` |
| L_alpha 不完整 | `TDAlphaMulti.alpha_incomplete` | `TDAlphaReach.alpha_incomplete_R` |
| 有限族不完整 | `TDAlphaMulti.finite_langs_incomplete` | 同一定理：它的对象是无状态的合成读方，在那里两种合同相同（`TDAlphaReach.reach_stateless`） |
| 弱排中律限制 | `TDAlphaMulti.guarF_dec_wlem` | `TDAlphaReach.guarR_dec_wlem` |
| 入口的可靠性、判定条件、补全 | — | `TDAlphaEntry.decideAlpha_sound`、`decideAlpha_iff`、`decideAlpha_iff_wf`、`decideAlpha_stable`、`decideAlpha_final`、`report_joint_alpha` |

`alpha_irredundant_R` 的第二部分用到 `TDAlphaReach.reach_env_strict`：严格读方 picky 连可达历史版本的 RfcMsg 合同也不满足。没有证明在两个正式语言上 v1.0 的覆盖严格大于全历史版本；`reach_strict` 的见证在合成语言 Counted 上。不同时使用两个版本的结论：v1.0 的保证只引用上表右栏。[决策]

## 3. 证据一致性（TD73，TD-F35）

| 情形 | 处理 | 定理 |
| --- | --- | --- |
| 目标项已确立 | 用原始证据，来源 Raw | — |
| 目标项未知，另一语言的对应项已确立 | 推导，来源 Derived | `TDAlphaEntry.derive_only_unknown` |
| 目标项被否定，另一语言的对应项已确立 | 不可构造：两项证明矛盾 | `TDAlphaEntry.decideAlpha_iff_wf` 的证明 |
| 目标项域外或未表示，另一语言的对应项已确立 | 登记冲突，来源 Conflict，不推导 | `TDAlphaEntry.conflict_reported` |
| 其他 | 原样，来源 Missing | — |

`TDAlphaEntry.WellFormed`：写方两项、读方两项各自在「域外、未表示」上一致。良构证据没有冲突（`TDAlphaEntry.wf_no_conflict`）。补全稳定性要求补全后的证据仍良构（`TDAlphaEntry.decideAlpha_stable`）。OUT_OF_SCOPE 在本版本内终局，不会被推导覆盖。[证明]

上表的 Conflict 只在推导的一个方向上出现，是内部报告的来源标记。非良构登记能否成为评价结果由正式评价入口决定，见第 12 节。

## 4. 解释输出（TD74，TD-F37）

| 输出 | 所需输入 | 依据 |
| --- | --- | --- |
| 保证或未决 | 五项证据 | `TDAlphaEntry.decideAlpha` |
| 原始证据、推导证据及来源、逐语言结果、联合结果 | 五项证据 | `TDAlphaEntry.reportAlpha` |
| 未确立的事实及其状态 | 证据 | `TDAlphaDef.reasons` |
| 结局 Finished、Refused、Closed、Parted 与 Parted 的元组 | 组件描述与写方报文（额外输入） | `TDAlphaDef.explain` |
| 是否 Finished | 执行记录与报文条数 | `TDAlphaReach.finished_record` |
| 是否 Parted（即 Q-END） | 执行记录 | `TDAlphaMulti.parted_record` |
| 停止位置 | 执行记录 | `TDAlphaReach.stop_position` |

| 由执行记录恢复 | 状态 |
| --- | --- |
| 是否发生分歧 | 已证明 |
| 第几条首次分歧、写方报文长度、读方认定长度、完整元组的统一恢复函数 | OPEN（CS-38） |
| 拒绝与关闭的区别 | 不能恢复（`TDAlphaMulti.same_record`） |

## 5. 非退化（TD75，TD-F36）

参照 LR 评审对服务性质的命名，只用于命名与登记。

| 性质 | 定义 | 依据 |
| --- | --- | --- |
| Safety | 两个目标都不发生 | `TDAlphaReach.guarR_sound` |
| 存在合法执行 | `∃e, Sys W R e` | `TDAlphaMulti.sys_inhabited` |
| 一次非空完整读取 | `TDAlphaMulti.NonDeg` | `TDAlphaMulti.nondeg_example` |
| 正常输入子域非空 | `TDAlphaReach.NormalInhabited N W` | 定义 |
| 不拒绝、不分歧，允许提前关闭 | `TDAlphaReach.NoRefusalOrDivergence N W R` | `TDAlphaReach.rfc_through`、`refuser_not_through` |
| 完整读取 | `TDAlphaReach.CompleteRead N W R`：全部指定输入都 Finished | `TDAlphaReach.through_not_complete`：上一行不推出这一行 |
| 业务功能正确 | 不定义 | 域外 |

## 6. 实现对应义务（TD76）

`iv_obligations` 现有 17 项，按两个语言分开登记读方与写方：IO-08（ReadsAllR GenMsg，UNKNOWN）、IO-16（ReadsAllR RfcMsg，UNKNOWN）、IO-09（WritesAll GenMsg，UNREPRESENTED）、IO-17（WritesAll RfcMsg，UNREPRESENTED）。合计 CONDITIONAL 5 项，UNKNOWN 6 项，UNREPRESENTED 6 项，没有 PROVED。这些义务不阻止数学冻结，但阻止任何未经证明的真实实现安全声明；不为取得 PROVED 而改变模型条件。[决策]

## 7. JDC 提交包与依赖审计（TD77、TD78）

**提交包。** `evidence/td/concepts.json` 的 TD-α 条目：C1–C10、六维复杂度、五类独立性（CONDITIONAL 带 condition，OPEN 带 obligation）、六条验收规则、系统接口（semantics、target_relation、consistency），定义报告指向本报告。冻结主张及其定理、前提与证据等级在 `claims_status`，清单把它们分为 PROVED（33 项）、PARTIAL（1 项）、OPEN（6 项）。

本轮新增的主张：CS-33（v1.0 的保证可靠、旧证据迁移）、CS-34（单调性与命题 A、B）、CS-35（权衡、并集、不完整与弱排中律的迁移）、CS-36（证据一致性）、CS-37（不拒绝不分歧不推出完整读取）、CS-38（Parted 元组的恢复，OPEN）。

**依赖审计。**

| 检查 | 结果 |
| --- | --- |
| 公理 | 新增定理 `Print Assumptions` 全部为 Closed under the global context；`scripts/check-assumptions.sh` 通过 |
| 答案编码 | `make check-td-measure`：TD-α 的闭包（含 `ReadsAllR`、`GuarR`、`decideAlpha`、`reportAlpha`、`Visits`）不含 Q-CROSS、Q-END、它们的布尔版本、T₁ 的判定与 `JDSystem.Can` |
| 封存材料 | 登记与报告不含案例标识（`make check-td`）；没有读取封存材料 |
| 闭包模块 | Abnf、Bytes、Grammar、JCComp、Spec、TDAlpha、TDAlphaDef、TDAlphaEntry、TDAlphaMulti、TDAlphaReach、TDContract、TDLayer |
| 冻结文件 | 七个 TD 文件的原始字节散列（SHA-256，TD-F41）记在清单中，`make check-td` 检查；共享模块由它们自己的基线负责 |

## 8. 变更规则（TD79）

以下修改产生新版本 TD-α v1.1 或 v2.0，须重新登记并重新评价：新增报文语言；改变正式读方或写方合同；改变联合保证规则；改变解释含义或引入新的额外输入；放宽适用域；改变可能影响评价结论的证据转换规则。

补充既有命题的证明与实现证据，登记为证据更新，候选定义不变。修改冻结文件的代码会让 `make check-td` 失败；确属证据更新时，须说明理由后用 `scripts/check-td.py --freeze` 重新记录。[决策]

## 9. 冻结前验收（TD80）

| 条件 | 负责 | 状态 |
| --- | --- | --- |
| 固定数学定义与合同版本 | TD | 满足（第 2 节） |
| 固定多语言判定接口 | TD | 满足（`decideAlpha`、`reportAlpha`） |
| 可靠性 | TD | 满足 |
| 已知不完备性 | TD | 满足 |
| 非循环的可达性定义与有状态合同精确性 | TD | 满足，前提见 td-iv-c-v1.md 第 3 节 |
| 解释能力边界 | TD | 满足（第 4 节），Parted 元组恢复 OPEN |
| 原始与推导证据一致性 | TD | 满足（第 3 节） |
| 实现对应义务登记 | TD | 满足为登记完整；没有一项成立 |
| 提交包与 jdc-contract/1.1 一致 | JDC | 通过（TD80-B，对应 PR 554 的 efe3e4fc；复核人与 TD 是同一模型的不同会话，不是外部独立评审） |
| 准入、正式比较与历史评价 | JDC、EB | 冻结后进行 |

## 10. 局限

见清单的 `limitations`：一写一读模型；两个语言、十项 RFC 对应；有限族不完整；W 或 R 为空时保证空真成立；良构不比较范围项与读方项；共同语言、多个独立语言合同与合并语言合同互不替代；没有「不安全」一值；解释给不出 Q-CROSS、来源与拒绝和关闭的区别；合同成立性的算法可判定性没有结论；实现义务没有一项 PROVED。

## 11. 检查

- `theories/TDAlphaReach.v`、`theories/TDAlphaEntry.v`：本轮新增与改写的 27 条主要定理 `Print Assumptions` 全部为 Closed under the global context。
- `make check-td`：冻结清单检查（定义存在、主张状态、实现义务、环境假设、证据状态、冻结文件散列）；整改到 TD-F39；TD71–TD80 的命名。`scripts/test_check_td.py` 新增三个测试。
- `make check-td-measure`：TD-α 的闭包仍不含目标与判定。

## 12. 验收整改（TD-F40、TD-F41）

冻结验收提出两个阻断项，本节为整改记录。整改后的状态见本文开头。

**TD-F40：证据一致性与冲突报告。** 原来的 `Conflict` 来源只在推导的一个方向上出现：写方 GenMsg 为域外、RfcMsg 为确立的登记（`conflict_writers` 中的例子）不是良构，读方推导来源为 Derived，不报告冲突，内部联合结果为 Guaranteed。`conflict_reported` 的例子里另一个语言同样可以给出联合保证。整改为在正式评价入口增加一层资格检查，内部的 `decideAlpha` 与它的可靠性定理不变：

- `TDAlphaEntry.conflicts` 逐项比较两个语言的域外与未表示状态，列出不一致的项（写方或读方，以及两边的状态）；`consistent` 为列表为空。`consistent_iff`：检查通过当且仅当 `WellFormed`（CS-39）。
- `TDAlphaEntry.submitAlpha` 是正式评价入口：良构登记给出 `Eligible`（评价报告）；其他登记给出 `Ineligible`，附冲突项、原始证据与内部报告 `reportAlpha`，不作为评价结果。`submit_eligible`：给出 Eligible 当且仅当良构；`submit_ineligible`：非良构登记一律给出非空的冲突项，并保留内部报告；`submit_sound`：Eligible 的联合保证蕴含 `SysSafe`（CS-40）。
- 回归例子：`conflict_writers`（写方方向，内部结果为 Guaranteed，提交结果为 Ineligible）与 `conflict_readers`（读方方向，即 `conflict_reported` 的登记）。

**TD-F41：冻结散列。** 原来的 `code_hash` 去掉注释与全部空白，字符串内的空白也被去掉，`"Host: a"` 改为 `"Host:a"` 散列不变；文件缺失时检查被跳过。现在散列为文件原始字节的 SHA-256，缺失的冻结文件使检查失败。`scripts/test_check_td.py` 的 `test_code_hash_raw_bytes` 覆盖字符串内空白、注释与行尾的改动，`test_manifest_missing_file` 覆盖缺失文件。七个文件的散列按新规则重新记录（含本节对 `TDAlphaEntry.v` 的改动），清单的 `hash_rule` 写明规则。此后只有经复核的证据更新才重新记录清单。

**提交包登记（JDC 初审 P1 至 P4、S1 至 S4）。** 只改登记与文档，定义与证明不变。

- P1，输出：清单 `outputs` 的正式评价输出写明五项证据各自的状态与证据来源等级（两个轴；等级取值 G-SPEC、G-IMPL、G-OBS、G-SAME、G-ASSUME，即 jdc-contract/1.1 的 C6，由提交者逐项登记）、适用域 RD-2、与独立结论比对的项目（`TDAlphaMulti.from_contract`：保证对应两个目标都为否，未决对应未知）。概念登记 C8 同步。
- P2，适用域：RD-2 逐项登记前提的来源与是否在知道被比较实现后选定（Valid 来自 D1，Tight 是证明便利，写方报文非空来自语言条件 `Lang`，三项都不是看过实现后选定），EA-1 至 EA-4 列为环境前提；域外统计没有做，登记为 OPEN。
- P3，版本：`system.target_relation` 与 C10 改为只引用 v1.0 的结论（`GuarR`、`alpha_not_rect_R`、`alpha_incomplete_R`；有限族不完整按第 2 节表格，引用同一定理）。每个主张登记 `version`：全历史合同（v1.0 前身）、两个版本共用或 v1.0（CS-02 的读方项是全历史合同 `ReadsAll`，归入前身，v1.0 的对应结论是 CS-34 与 CS-24）；清单 `claim_versions` 列出前两类，`check-td.py` 检查每个主张都有版本。
- P4，空真：W 或 R 为空时保证空真成立。清单 `submission_requirements` 规定提交评价时随保证登记组件表示、存在执行、存在完成读取与行为覆盖（GL-3：W 覆盖被比较写方的全部行为，R 覆盖被比较读方的全部行为与配置）；C10 与 `limitations` 同步。
- S1：`WellFormed` 只比较两个语言的同一项，不比较范围项与读方项。两个读方项都为域外而范围为确立时算良构，结果是未决，不影响可靠性；登记为局限。
- S2：`reasons` 对每个语言按 `decideAlpha` 使用的三项调用，即写方项、读方项与范围项，取推导之后的值。
- S3：IO-03、IO-12 的剩余义务补上 `docs/iv-final.md` 第 110 行的 N8k2、N8o5、N8u3。
- S4：CS-18、CS-32 注明 G-IMPL 是所需等级，不是已有等级。
- 「机制事实」的依据改为 `docs/iv-final.md` 与 IO-01 至 IO-17。

**三种多语言情形（LR-II-A 的裁决）。** 以下三件事不同，互不替代：（1）存在一个共同语言，写方合同与读方合同都在这个语言上成立，这是 v1.0 的保证 `GuarR`；（2）同时满足多个独立语言的合同，各自量化的输入范围是 M₁* ∪ M₂*；（3）满足合并语言 M₁ ∪ M₂ 的合同，量化的输入范围是 (M₁ ∪ M₂)*，一般严格更大。LR-II-A 证明（`LRServe.conj_not_mixed`，`docs/lr-v2.md`），即使合并语言仍唯一可译，同一个读方分别完整服务两种语言，也不推出它满足合并语言的合同。TD-α 的多语言规则不变，v1.0 的保证只指情形（1）；固定语言族的共同语言见证不能读作情形（2）或（3）。清单 `limitations` 同步。

**适用说明。** 本冻结版本的评价契约对应 jdc-contract/1.1（清单的 `contract` 与 `contract_note`）。

新增与改写的定理 `Print Assumptions` 全部为 Closed under the global context。
