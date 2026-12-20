# EV 研究协议 v6（EV-VI：最终独立评价）

本协议在任何 EV-VI 结果之前单独提交，提交后按哈希冻结。它不修改 v1–v5，只增加 EV-VI 的规则，并完成 EV-F09、EV-F10、EV-F11。v1–v5 中没有被本协议更正的规则继续有效。

本轮原则上不新增 Rocq 定理。一个评价主张缺少证明时，降低它的评价等级或保留 UNKNOWN，不补证明。EV-VI 结束后 EV v1.0 闭合（第 11 节）。

## 1. 研究问题

| 编号 | 问题 | 任务 |
| --- | --- | --- |
| RQ42 | 最终评价使用哪些数据、版本与研究问题？ | EV51 |
| RQ43 | 每条自然语言主张与对应定理的量词、前提、结论是否一致？ | EV52 |
| RQ44 | 各项贡献的创新等级（N0–N4）在最终复核后是多少？ | EV53 |
| RQ45 | 去掉表达形式带来的偏差后，对照评价的结论是否改变？ | EV54 |
| RQ46 | 修正 Q02、Q07、Q08 后，各问题的增量是什么？ | EV55 |
| RQ47 | 否定性结果分别属于「主张被否定」「证据不足」「超出模型范围」中的哪一类？ | EV56 |
| RQ48 | 内部、外部、构念效度与评价者偏差各有哪些威胁，剩余多少？ | EV57 |
| RQ49 | 第三方能否用固定版本与命令复查全部结论？需要哪些材料？ | EV58 |
| RQ50 | 哪些结论可以对外表述，哪些需要附条件，哪些还不能主张？ | EV59 |
| RQ51 | EV 对最初研究问题的回答是什么？还有哪些未解决的义务，何时重新开启？ | EV60 |

研究类型同 v5：基于现有材料的回顾性评价，由同一代理完成，不是受控实验，不推断研究人员的效率；也不能称为已完成的独立专家验证（第 9 节）。

## 2. EV51：冻结最终评价范围

`evidence/ev/final-6.json` 的 `scope` 登记：

- 协议 v1–v6 的文件与 sha256（必须等于 `freeze.json` 中的登记）；
- 纳入的评价轮次（EV-I-r1 至 EV-V-r5），全部必须已冻结；已冻结的轮次都必须纳入；
- 数据文件清单与各自的用途；
- fv-http 的评价基准提交、Rocq 与 VST 的版本、被评价软件的版本；
- 研究问题 RQ01–RQ51 的来源协议。

范围之外的材料不参与 EV-VI 的判定。

## 3. EV52：主张与定理逐条核对（EV-F09、EV-F10）

`evidence/ev/statements-6.json` 对下列对象逐条核对：

- `theorems.json` 中每条有效（未被取代）的定理登记；
- `contributions.json` 中每项有效的贡献；
- EV-V 轮次评价的全部主张。

每行记录 `target`、`kind`（`theorem`、`contribution`、`claim`）、三个检查项 `quantifier`、`premises`、`conclusion`（各取 `OK` 或 `ISSUE`），以及判定 `verdict`：

| 判定 | 含义 | 要求 |
| --- | --- | --- |
| `ACCURATE` | 三项都与形式陈述一致 | 三项都为 `OK` |
| `IMPRECISE` | 不错，但遗漏前提、量词或用了含混的措辞 | 至少一项 `ISSUE`；给出 `correction`（更正条目）或 `impact`（说明为何不影响任何主张） |
| `MISSTATED` | 自然语言陈述与形式陈述不符 | 至少一项 `ISSUE`；必须给出 `correction` |

已被 `REFUTED` 结果否定的主张，可以用 `refuted_by` 指向该结果代替 `correction`。`correction` 必须是一个已登记、并以 `supersedes` 取代该对象的新条目：定理登记用 `rev` 加 `supersedes`，贡献与主张用新编号加 `supersedes`（EV-F10）。被取代的旧条目保持冻结、不删除。

**解释边界（EV-F09）。** 一个谓词名的自然语言含义不是已证明的性质。主张或回答中用到的关键术语，必须能落到被引用定理或定义的形式内容上：

- 名称（例如 `Hidden`）只说明它的定义，不说明定义没有写到的观察、攻击效果或输出可见性；
- 见证（`witness`）与实例（`instance`）只支持存在性的说法；全称或「在所有历史中」的说法需要 `general` 范围的定理；
- 「可以单独出现」不等于「在所有历史中互斥」；
- 定理的每个前提（包括排中律等逻辑前提与列表长度等技术前提）都必须出现在依赖它的主张里，或者明确说明被省略的前提。

## 4. EV53：创新等级最终复核

`final-6.json` 的 `novelty_review` 对每项有效贡献登记 `n_before`（EV-V 结束时）、`n_after`、理由与 `priority_limits`：

- `n_after` 不得高于 `n_before`。本轮没有新的外部审阅与检索，等级只能保持或降低；
- N4 需要真实的外部审阅证据，本轮没有，所以不得出现 N4；
- N3 必须保留检索范围与优先性限制（`priority_limits` 非空），并写明尚无独立确认；
- 陈述在 EV52 被判为 `MISSTATED` 的贡献，复核对象是它的更正条目。

## 5. EV54、EV55：对照评价的修正（EV-F11）

`evidence/ev/comparison-2.json` 取代 `comparison.json`（后者保持冻结）。问题、组别与材料范围同 v5 第 2、3 节。

**评分维度分开登记，不合计。** 每条回答登记：

| 维度 | 取值 | 含义 |
| --- | --- | --- |
| `form` 表达形式 | `NL`、`MATH`、`MACHINE` | 自然语言、数学陈述、机器检查 |
| `semantic_precision` 语义精确性 | 0、1、2 | 量词、范围、前提与结论是否准确（不是是否形式化） |
| `evidence_sufficiency` 证据充分性 | 0、1、2 | 引用的证据是否足以支持回答中的每个断言 |
| `factual_correctness` 事实正确性 | 0、1、2 | 2 无错误；1 有过度推断；0 有事实错误 |
| `strength` 支持强度 | 同 v5 | 证据的类型 |

- 表达形式不进入其他维度：形式化本身不提高语义精确性。回答遗漏前提或误读定义，即使是机器检查的，语义精确性也不得为 2。
- `factual_correctness` 低于 2 时必须列出 `errors`；`semantic_precision` 低于 2 时必须列出 `gaps`。
- **不要求单调。** 语义精确性、证据充分性与事实正确性在 B0、B1、B2 之间不要求单调；后一组可以更低。只保留材料的嵌套（B2 可以使用 B1 的全部材料）。
- `form` 为 `MACHINE` 时，回答必须引用 fv-http 的定理（B2）或外部形式化成果（`code_repository` 来源）。
- 回答中关键术语登记在 `terms`：`{term, reading, quantifier, basis}`。`basis` 是被引用的定理或 `def:模块.名称` 形式的定义；`quantifier` 取 `all` 或 `exists`；`all` 需要 `general` 范围的定理。`basis` 为空的术语视为未被支持。B2 回答的强度不是 `NONE` 时必须登记术语。
- 每条回答记录 `v5`（对应的 v5 回答编号），以及 `v5_rescored`：v5 的回答文本不作修改、按本节三个维度重新评分（去除表达形式偏差的复核）。本节的各维度评的是 v6 的回答（Q01、Q02、Q07、Q08 的 B2 回答按 EV52 更正）。
- 变化登记在 `rescoring`：`{answer, dimension, v5, v6, direction, reason}`。`strength` 比较 v5 与 v6 的回答；`semantic_precision` 比较 v5 的精确度（四维最小值）与 `v5_rescored`。`direction` 取 `down`、`same`、`up`，允许下降。

**增量（EV55）。** 增量类型在 v5 之外增加 `UNKNOWN`：

- B2 回答有未被支持的术语，或回答依赖的解释没有对应的定理时，该问题的增量必须是 `UNKNOWN`（EV-F09）；
- `UNKNOWN` 必须写 `open_question`；
- 其他类型的最低要求同 v5 第 4 节；
- 每个增量另登记 `knowledge`：B2 相对 B1 新增的知识，用一句话陈述，不写分数。

最终矩阵（`docs/ev-v6.md`）逐维显示，不出现任何合计分数或「x/8」式的总分。

## 6. EV56：否定性结果的分类

`final-6.json` 的 `negatives` 对全部否定性结果分类：

| 类别 | 含义 | 来源 |
| --- | --- | --- |
| `refuted` 主张被否定 | 证据表明主张不成立，或主张被更正为更窄的说法 | `REFUTED` 结果；`comparison*.json` 的否定登记；EV52 的 `MISSTATED` |
| `insufficient_evidence` 证据不足 | 主张可能成立，但现有证据不能支持 | `UNKNOWN` 结果；`UNKNOWN` 增量 |
| `out_of_model_scope` 超出模型范围 | 问题落在模型或证明的范围之外 | `OUT_OF_SCOPE` 结果 |

全部轮次的 `REFUTED`、`UNKNOWN`、`OUT_OF_SCOPE` 结果，`comparison*.json` 的否定登记，`comparison-2.json` 的 `UNKNOWN` 增量，以及 EV52 的 `MISSTATED` 行，都必须各有一行，类别按上表。

## 7. EV57：效度审计

`final-6.json` 的 `validity` 至少各有一行 `internal`、`external`、`construct`、`evaluator_bias`，每行写威胁、影响、已采取的缓解与剩余风险（`residual` 非空）。

## 8. EV58：可复现与外部审阅材料

`final-6.json` 的 `reproducibility` 登记：

- 固定版本：fv-http 提交、Rocq、VST、CompCert、被评价软件与外部材料的提交；
- 检查命令：每条命令写出它检查什么，命令中的脚本必须存在；
- 证据索引：`evidence/ev/` 下的每个文件都要有一行（用途、对应任务、是否冻结）；
- 独立审阅材料：审阅者需要读的文件与需要回答的问题；
- `external_review.status`：只有引用了 `third_party_confirmation` 来源时才能是 `PERFORMED`，否则是 `NOT_PERFORMED`。

## 9. EV59：对外主张清单

`final-6.json` 的 `public_claims` 每行取一类：

| 类别 | 要求 |
| --- | --- |
| `PUBLIC` 可以对外表述 | 依据是 `SUPPORTED` 结果，其主张与引用的贡献都未被取代；文本不含第 3 行列出的表述 |
| `CONDITIONAL` 需要附条件 | 列出条件（`conditions` 非空） |
| `NOT_YET` 暂不能主张 | 写明缺少什么证据 |

`NOT_YET` 必须包括下面三条（`key`）：`original_breakthrough`（已经确认了原创理论突破）、`full_nginx_verification`（已经完整验证了真实 nginx 程序）、`independent_real_finding`（已经获得此前未知且独立确认的现实安全发现）。`PUBLIC` 与 `CONDITIONAL` 的文本不得含有「原创理论突破」「完整验证」「独立确认」「独立专家验证」「首次」。

## 10. EV60：总结与闭合

`final-6.json` 的 `closure` 登记：

- 五个最终问题 FQ1–FQ5 的回答（`YES`、`PARTLY`、`NO`、`UNKNOWN`）与依据（结果、增量或贡献编号）：
  - FQ1 fv-http 能否解释历史现象？
  - FQ2 能否验证已发布防御？
  - FQ3 是否提供原创理论？
  - FQ4 能否为真实软件提供机器检查保证？
  - FQ5 相比传统研究是否增加了知识？
- 未解决的义务（`obligations`）与重新开启的条件（`restart_conditions`），都不得为空；
- `status`：`CLOSED`，版本 `EV v1.0`，以及之后的更新机制（新的外部审阅或证据以新轮次登记，不改已冻结的内容）。

FQ3 不得回答 `YES`，除非存在 N4 贡献；FQ4 不得回答 `YES`，除非存在 R3 为 `ESTABLISHED` 的实现保证记录。

## 11. 检查规则（新增）

27. `final-6.json`、`statements-6.json` 与 `comparison-2.json` 整文件冻结；本协议文件冻结。
28. EV51：范围中的协议哈希与冻结登记一致，轮次全部已冻结且已冻结的轮次全部纳入。
29. EV52：覆盖第 3 节列出的全部对象；判定与检查项一致；`MISSTATED` 有取代旧条目的更正；`IMPRECISE` 有更正或影响说明。
30. EV-F09：术语的依据存在；`all` 需要 `general` 定理；B2 有未被支持的术语时增量为 `UNKNOWN`。
31. EV-F11：评分维度齐全、不合计、不要求单调；`MACHINE` 需要形式引用；低分写明错误或缺口；`rescoring` 覆盖每个改变的维度。
32. EV53：等级不升、不出现 N4、N3 保留优先性限制。
33. EV56：否定性结果全覆盖，类别与来源一致。
34. EV57、EV58：四类效度齐全；证据索引覆盖全部文件；命令中的脚本存在；外部审阅状态与证据一致。
35. EV59、EV60：对外主张的类别要求；三条必须暂缓的主张；五个最终问题与闭合字段。
36. EV-VI 轮次的主张同样不得含 v5 第 1 节的受控实验与效率表述；引用的贡献必须有效；`docs/ev-v6.md` 的汇总块与数据一致。

## 12. 独立性

本轮由同一代理完成，标注者与评价者都不独立。协议先于结果推送，git 历史仍由同一方控制。EV-VI 只能称为「最终自评」或「最终内部评价」，不能称为独立评价或独立专家验证；第三方审阅以新轮次登记（第 10 节的更新机制）。
