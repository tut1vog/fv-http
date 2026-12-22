# TD-IV-B：固定语言族上的 TD-α（TD-F21–F27，TD51–TD60）

本轮按 TD-IV-A 评审与 JDC-R1-A 独立审查（以 PR 547、提交 d3e4eb4 为基线）的结论实施：TD-α 作为原生的系统级候选来发展，参数是一个**事先固定**的有限语言族 L_alpha = {GenMsg, RfcMsg}。本轮不增加第三个语言，不冻结 TD-α，不修改 JDC 契约，不进入历史评价，也不申请正式候选准入。

定理在 `theories/TDAlphaMulti.v`，全部不含公理。登记在 `evidence/td/alpha.json`（`claims_status`、`fix_mapping`）与 `evidence/td/concepts.json`。标注：[证明] 有 Rocq 定理；[检查] 由脚本检查；[决策] 是定义上的选择；[论证] 是没有形式化的说理。

## 0. 结论

1. 统一保证 `GuarF F W R`：读方族在范围内，并且 F 中某一个语言 M 同时承载写方合同与读方合同。它是可靠的（`TDAlphaMulti.guarF_sound`）。[证明]
2. 联合判定 `decideF` 给出「保证」，当且仅当某一个语言的逐语言判定给出「保证」（`TDAlphaMulti.decideF_one`）；逐语言结果与联合结果同时报告（`TDAlphaMulti.report_joint`）；证据补全时不撤回（`TDAlphaMulti.decideF_stable`）。写方 GenMsg 配读方 RfcMsg 的证据可经包含关系归约为共同语言，写方 RfcMsg 配读方 GenMsg 不行（`TDAlphaMulti.alpha_evidence`、`TDAlphaMulti.alpha_evidence_cross`）。[证明]
3. 被保证的组合是每个语言一个矩形的并（`TDAlphaMulti.guarF_rect`）。L_alpha 中两个语言都不多余（`TDAlphaMulti.alpha_irredundant`），并集本身不是矩形（`TDAlphaMulti.alpha_not_rect`）。[证明]
4. 任何有限语言族都覆盖不了合成读方上的全部安全组合（`TDAlphaMulti.finite_langs_incomplete`，由 `TDAudit.no_finite_contracts` 得到）；L_alpha 之外有具体的安全例子（`TDAlphaMulti.alpha_incomplete`）。这是 TD-α 的边界，不是缺陷修复的对象。[证明]
5. 共同语言的存在、已获得充分证据、有效判定三者分开：证据推出存在，反之不成立；若能对任意写方集合在逻辑上判定存在与否，则推出弱排中律（`TDAlphaMulti.guarF_dec_wlem`，只证明了这一个方向，不是计算不可判定性定理；TD-IV-C 修订，TD-F28，见 docs/td-iv-c-v1.md 第 1 节）。`decideF` 是可计算函数，但这只是对证据的计算，不是对合同真假的判定。[证明]
6. 系统非空、执行存在、读取完成三层分开；正常服务没有建模（OPEN）。[证明]
7. 解释接口中，合同层只给「否」或「未知」；Q-CROSS 只来自执行记录；两者不会冲突（`TDAlphaMulti.iface_consistent`）。[证明]

没有宣布 TD-α 优于任何现有理论。

## 1. 整改对应（TD-F21 至 TD-F27 与 JDC-R1）

下表按 JDC-R1-A 原文逐条核对。R1-F07（带状态合同的可达性限制与组件复用条件）按安排留到 TD-IV-C。登记在 `evidence/td/alpha.json` 的 `fix_mapping`，由 `make check-td` 检查覆盖 R1-F01 至 R1-F08。

| TD 编号 | JDC 编号 | 内容 | 状态 | 位置 |
| --- | --- | --- | --- | --- |
| TD-F21 | R1-F08 | 候选登记、复杂度、解释接口与条件字段的更新 | 完成 | 第 9 节；`concepts.json`；检查字段中的定义名都存在 |
| TD-F22 | R1-F01、R1-F05 | 分开读取完成、系统非空与正常服务 | 完成 | 第 5 节；td-iv-a-v1.md 第 6 节表头改为「读取完成情况」 |
| TD-F23 | R1-F05 | 解释信息的来源与可恢复性 | 部分 | 第 7 节只分开来源；完整的可恢复性在 TD65 |
| TD-F24 | R1-F05、R1-F07 | 有状态读方的条件归责 | 部分 | 第 7 节给接口；剩余见第 10 节 |
| TD-F25 | R1-F01 | 非空与非退化保证 | 完成 | 第 5 节 |
| TD-F26 | R1-F02 至 R1-F04 | 固定多语言合同与联合判定 | 完成 | 第 2 至 4 节；td-iv-a-v1.md 第 9 节措辞 |
| TD-F27（新增） | R1-F06 | 证明状态、证据等级与实现方向的登记 | 完成 | 第 8 节 |

## 2. 固定语言族、统一保证与联合判定（TD51、TD52、TD54、TD55）

**TD51 定义。** `L_alpha := [GenMsg; RfcMsg]`，

    GuarF F W R := InScope R ∧ ∃ M, In M F ∧ Lang M ∧ WritesAll M W ∧ ReadsAll M R.

L_alpha 中两个语言都满足 `Lang`（`TDAlphaMulti.alpha_lang`）。语言族在评价之前固定，是 TD-α 的参数，不是评价时可以选择的东西。[决策]

**TD52 可靠性。** `TDAlphaMulti.guarF_sound : GuarF F W R → SysSafe W R`，由 `TDAlphaDef.lift` 得到。[证明]

**TD54 联合判定。** 一条证据记录 `entry` 是一个语言 M，加上 `Lang M`、写方合同的证据、读方合同的证据。`decideF es sc` 在读方范围的证据 sc 已确立、并且某条记录的两项都已确立时给出「保证」，否则「未决」。

| 定理 | 结论 |
| --- | --- |
| `TDAlphaMulti.decideF_one` | 联合判定为保证，当且仅当某条记录的逐语言判定 `TDAlphaDef.decide` 为保证 |
| `TDAlphaMulti.decideF_guar` | 联合判定为保证推出对记录中语言族的统一保证 |
| `TDAlphaMulti.decideF_sound` | 联合判定为保证推出系统安全 |

**逐语言结果与联合结果。** `report es sc` 同时给出每条记录的逐语言结果 `TDAlphaDef.decide` 与联合结果 `decideF`；`TDAlphaMulti.report_joint`：联合结果为保证，当且仅当逐语言结果中有一个保证。所以 JDC-R1-A 的四行表成立：

| GenMsg | RfcMsg | 联合 |
| --- | --- | --- |
| 保证 | 保证 | 保证 |
| 保证 | 未决 | 保证 |
| 未决 | 保证 | 保证 |
| 未决 | 未决 | 未决 |

只公布联合结果是不允许的：输出总是这一对。[决策]

**不拼接不同语言的合同。** (∃M, W_M) ∧ (∃N, R_N) 不推出安全：`TDAlphaMulti.alpha_evidence_cross` 给出读方在范围内、写方满足 RfcMsg、读方满足 GenMsg 而系统不安全的例子（来自 `TDAlphaDef.cross_lang_unsafe`）。合法的只有经包含关系的转换，`TDAlphaMulti.alpha_evidence`：

| 写方已有证明 | 读方已有证明 | 共同语言保证 |
| --- | --- | --- |
| GenMsg | GenMsg | 有，GenMsg |
| GenMsg | RfcMsg | 有，读方证据经包含关系降到 GenMsg |
| RfcMsg | RfcMsg | 有，RfcMsg |
| RfcMsg | GenMsg | 仅凭这两项没有 |

前三行都归约为同一语言上的合同证明。[证明]

**TD55 稳定性。** `TDAlphaMulti.decideF_stable`：每条记录的证据被补全（已确立的保持确立），范围证据被补全，保证不撤回。`TDAlphaMulti.decideF_final`：公共的范围证据已是终局（被否定或域外），以后永远未决。无法表示与未知都可以补全，不是终局。单个语言的合同被否定时，其他语言仍可能给出保证（`TDAlphaEntry.one_refuted`）。[证明]（TD-IV-C 修订，TD-F29：原文误把无法表示列为终局。）

## 3. 语言包含下的证据转换（TD53）

设 M ⊆ M'。写方合同对 M 成立推出对 M' 成立；读方合同对 M' 成立推出对 M 成立（`TDAlphaDef.guar_mono`）。所以：

| 转换 | 保持 | 变成「未知」 |
| --- | --- | --- |
| 写方，M 到 M'（`conv_w_up`） | 已确立 | 已否定 |
| 写方，M' 到 M（`conv_w_down`） | 已否定 | 已确立 |
| 读方，M' 到 M（`conv_r_down`） | 已确立 | 已否定 |
| 读方，M 到 M'（`conv_r_up`） | 已否定 | 已确立 |

域外与无法表示原样保留（继承的依据见 docs/td-iv-c-v1.md 第 1 节，TD-F32）。`TDAlphaMulti.conv_states`：转换不产生新的确立，也不产生新的否定。L_alpha 上的实例是 GenMsg ⊆ RfcMsg（`TDAlphaDef.gen_strict`）。[证明]

## 4. 矩形并集、命题 A 与 B、有限族的边界（TD56）

记 `Rect M W R := Lang M ∧ WritesAll M W ∧ ReadsAll M R`。`TDAlphaMulti.guarF_rect`：被保证的组合是读方范围内的 ⋃_{M∈F} 𝓦_M × 𝓡_M。

| 定理 | 结论 |
| --- | --- |
| `TDAlphaMulti.guarF_mono`（命题 A） | F1 ⊆ F2 时，F1 的保证都是 F2 的保证 |
| `TDAlphaMulti.guarF_redundant`（命题 B） | 若 M 的矩形含于其余语言矩形之并，加不加 M 保证集合相同 |
| `TDAlphaMulti.alpha_irredundant` | RfcMsg 与 GenMsg 各有对方覆盖不了的保证，都不能删 |
| `TDAlphaMulti.alpha_not_rect` | 两个保证组合的「交叉角」不安全，所以并集不是矩形 |
| `TDAlphaMulti.finite_langs_incomplete` | 任何有限语言族都覆盖不了合成读方（`InDSL D`）上的全部安全组合 |
| `TDAlphaMulti.alpha_incomplete` | 一个安全且读方在范围内的组合，不被 L_alpha 保证 |

命题 A 是数学性质。它**不**允许在评价之后增加语言：增加语言会改变候选本身，必须作为新的版本重新登记并重新评价。[决策]

`finite_langs_incomplete` 把每个语言的合同看作 `TDAudit` 的一份合同（写方满足 `Writes M`，读方满足 `Reads M`），每份都可靠（`TDContract.contract_sound`），于是 `TDAudit.no_finite_contracts` 直接给出结论。所以 TD-α 的不完整不是 L_alpha 选得不好，而是任何固定有限族的共同边界。[证明]

## 5. 系统非空、执行存在、读取完成（TD57）

| 层 | 定义 | 关系 |
| --- | --- | --- |
| 系统非空 | W 与 R 都非空 | 与「存在执行」等价（`TDAlphaMulti.sys_inhabited`） |
| 存在执行 | 有 `Sys W R e` | 保证且有执行，不推出有读取完成：拒绝一切的读方（`TDAlphaMulti.refuser_degenerate`） |
| 读取完成 | `NonDeg`：某个非空报文序列的解释结局是 `Finished` | 有读取完成的保证例子（`TDAlphaMulti.nondeg_example`） |
| 正常服务 | 读方对语言中的合法流不拒绝 | 没有建模，OPEN |
| 真实行为覆盖 | 组件表示覆盖真实组件的全部行为 | 实现对应义务，OPEN（CS-18） |

`Finished` 只说明读方识别了每条报文，报文终点都一致，不是正常服务。[决策]

另一条研究线的结果（尚未合并，只作说明）：对没有空报文、成员可判定的语言，存在从不拒绝的 Tight 读方，当且仅当语言唯一可译；存在从不拒绝的流式读方，当且仅当语言是前缀码；RfcMsg 有后者。所以非平凡性要问「是否存在不拒绝的读方」，而不是「是否存在满足合同的读方」，后者总被拒绝一切的读方平凡满足。本轮不引用这些定理。[论证]

## 6. 命题 C：存在、证据、判定（TD56 续）

三件事分开登记（`claims_status` 的 CS-09、CS-10、CS-11），证据聚合函数的终止另记为 CS-20：

1. **数学上存在共同语言**：`GuarF L_alpha W R`，一个命题。
2. **已获得某个共同语言的充分证据**：`decideF` 给出保证。它推出 1（`TDAlphaMulti.guarF_evidence`）；反之不成立，证据全为未知时总是未决（`TDAlphaMulti.guarF_unk`）。
3. **有效判定共同语言是否存在**：`TDAlphaMulti.guarF_dec_wlem`：若对每个写方集合 W 都能判定 `GuarF L_alpha W (eq refuser)`，则对任意命题 P 有 ¬P ∨ ¬¬P。这是构造逻辑中的限制，只证明了这一个方向：逆方向、统一判定算法的存在或不存在、有限编码组件类上的可判定性、三项合同义务各自的可判定性都没有证明（TD-IV-C 修订，TD-F28）。

`decideF` 是可计算的，但它计算的是证据的聚合。证据聚合的可计算性不代替合同真假的可判定性。[证明]

## 7. 解释接口的来源（TD59）

接口的回答是 `tri`：否、是、未知。

| 来源 | 能给出 | 不能给出 | 定理 |
| --- | --- | --- | --- |
| 合同层 `from_contract` | 保证时对两个目标都给「否」；否则「未知」 | 「是」 | `TDAlphaMulti.from_contract` |
| 执行记录 `from_record` | 对这一条执行给「是」或「否」；没有记录时「未知」 | 对全部执行的结论 | `TDAlphaMulti.from_record` |

- **Q-END** 有两个来源：执行记录；或在 Tight 读方上解释结局为 `Parted`（`TDAlphaMulti.parted_record`，二者等价）。
- **Q-CROSS** 只来自执行记录；解释结局给不出它（`TDAlphaDef.diverge_not_cross`）。
- **未知** 来自合同层的 `TDAlphaDef.reasons`（哪一项事实没有确立、是什么状态），或没有执行记录。

`TDAlphaMulti.iface_consistent`：联合判定为保证时，系统中任何执行的记录都对两个目标给「否」，合同层与执行层不冲突。

可恢复性（TD-F23 的一部分）：`TDAlphaMulti.same_record` 给出两个 Valid、Tight 的读方，同一写方下执行完全相同，一个的结局是 `Closed 1`，一个是 `Refused 1`。所以拒绝与关闭不能从执行恢复，必须由组件描述给出。四种结局的完整可恢复性研究是 TD65。[证明]

## 8. 证明状态、证据等级与实现方向（TD58）

`evidence/td/alpha.json` 的 `claims_status` 登记 19 条主张，每条有证明状态（PROVED、PARTIAL、OPEN）、证据等级（G-SPEC、G-IMPL、G-OBS、G-SAME、G-ASSUME，或 NONE 表示纯数学陈述）与方向（SPEC_TO_MODEL、IMPL_TO_MODEL、MODEL_ONLY 等）。检查要求 PROVED 与 PARTIAL 的条目引用存在的定理。

| 编号 | 主张 | 状态 | 等级 |
| --- | --- | --- | --- |
| CS-01、CS-02、CS-03、CS-04 | 可靠性、证据转换、联合判定、稳定性 | PROVED | NONE |
| CS-05、CS-06、CS-07、CS-08 | 命题 A、命题 B、矩形之并、有限族不完整 | PROVED | NONE |
| CS-09、CS-10 | 命题 C 的前两条 | PROVED | NONE |
| CS-11 | 对真实组件有效判定共同语言 | OPEN | NONE |
| CS-12 | 第 5 节的分层 | PROVED | NONE |
| CS-13 | 正常服务 | OPEN | NONE |
| CS-14 | 接口来源一致 | PROVED | NONE |
| CS-15 | 四种结局的可恢复性 | PARTIAL | NONE |
| CS-16 | 有状态读方的归责（TD66） | OPEN | NONE |
| CS-17 | 两个语言是 RFC 语法的转写 | PARTIAL | G-SPEC |
| CS-18 | 真实读方满足某个语言的读方合同 | OPEN | G-IMPL |
| CS-19 | Reads 作为假设-保证合同的精化序、合取与相容性 | OPEN | NONE |
| CS-20 | 证据聚合函数总会终止；不是合同成立性的判定 | PROVED | NONE |
| CS-21 | 逐语言结果与联合结果同时报告 | PROVED | NONE |
| CS-22 | 证据组合表 | PROVED | NONE |
| CS-23 | Lang 只要求报文非空，不推出唯一分帧 | PROVED | NONE |

两个轴分开：`TDAlphaDef.evid` 的五种状态说一项事实**有没有**证明；`evidence_level` 说这个证明**在哪个层次**成立（只在合成模型或规范转写上，还是对真实实现）。一项 ESTABLISHED 的事实可以只有 G-SPEC 或 NONE 等级。

## 9. 与 jdc-contract/1.1 对齐与定义草案审查（TD60，TD-F21）

`evidence/td/concepts.json` 的 TD-α 条目按 jdc-contract/1.1 的字段更新：

- C2：执行层四种结局及其可恢复性；C3：固定语言族上的组合；C6：参数是事先固定的 L_alpha；C8：`reasons`、四种结局与条件归责；C10：有限族不完整、有状态读方合同不精确、拒绝不推出读取完成、环境假设 EA-1 至 EA-4。
- system：输入是三项事实在每个语言上的证据；保证是矩形之并；接口一致。
- complexity：观察按结局计；判定是对固定两个语言逐个检查证据，不是对合同真假的判定。
- 新字段 `definition` 指向定义它的报告；推进中的概念必须指向最新报告。
- R1-F08 列出的五处：判定字段加上读方范围；system.consistency 加入 `TDAlphaDef.lift` 与 `TDAlphaDef.guaranteed_no_part` 的适用条件；C8 写入 `reasons` 与四种结局；独立性中 CONDITIONAL 的条目给出 `condition`，OPEN 的条目给出 `obligation`（检查强制）；C6 注明 `Lang` 只要求报文非空（`TDAlphaMulti.lang_not_code`：{a, aa} 满足 Lang，但 aa 有两种分法）。
- 验收规则「非平凡性」改为问是否有读取完成的保证，而不是是否有满足合同的读方。

`scripts/check-td.py` 新增检查：概念字段、system、complexity、conditions 中出现的每个 `模块.名字`（模块在 `theories/` 中）都必须存在，避免字段落后于定义。[检查]

审查结论：TD-α 的多语言定义在字段上与 jdc-contract/1.1 一致；四项未完成的条件见 `conditions`。本轮不修改契约，不申请准入。

## 10. TD-F24 的剩余与 TD-IV-C

TD-F24 本轮只做了接口与来源分开。剩下的是：

- 有状态读方的归责定理（TD66），对应 JDC-R1-F07；
- 它依赖的可达历史合同（TD61、TD62）与读方合同的必要性和精确性（TD63）。

可达历史的草稿已移出本仓库，留作 TD-IV-C 的起点。其他相关的开放问题：`Reads` 是假设-保证合同的一个实例，精化序、合取与相容性没有定义（CS-19）；有一个公开的相关项目用 Verus 做类似的 HTTP 主张，本轮没有逐项比较，不主张新颖性。[论证]

## 11. 局限

- 语言只有两个，都在已形式化的请求片段上；RFC 对应只核对了十项（td-iv-a-v1.md 第 8 节）。
- 有限族的不完整只在合成读方上证明；对真实读方类它是否同样成立没有证明。
- 正常服务没有定义；读取完成只是一个存在性的非退化条件。
- 没有真实组件的合同证明；证据等级 G-IMPL 的条目全是 OPEN。

## 12. 检查

- `theories/TDAlphaMulti.v`：27 条主要定理 `Print Assumptions` 全部为 Closed under the global context。
- `make check-td`：新增 `claims_status`、`fix_mapping` 两张登记表，概念字段中定义名的存在性、`definition` 字段、TD51–TD60 的命名检查；`scripts/test_check_td.py` 新增七个缺陷测试。
- `make check-td-measure`：TD-α 的闭包加上 `TDAlphaMulti`，仍不含目标与判定。
