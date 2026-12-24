# 统一证明资产登记（AR）：Schema 与分类规则

本文是 AR-I（AR01–AR10）定下的登记体系说明：登记表的格式、每个字段的含义、各分类的判定规则与校验器怎样核对它们。阶段报告（现有资产审计、试点结果、覆盖率与局限）见 [`ar-i.md`](ar-i.md)。

本项目只做形式化证明和模型中的见证。登记表只记录 Rocq 结果在模型中证明了什么、用什么证据核对过；它不把任何模型结论升级为真实软件的保证，也不记录真实环境中的测试。

## 0. 文件

| 文件 | 内容 | 谁写 |
| --- | --- | --- |
| [`registry/schema.json`](../registry/schema.json) | 机器可读 Schema：必填与可选字段、全部枚举及其含义、证据体系、审计脚本的覆盖范围、扩展规则 | 人工；改动需要提升 `ar-schema/N` |
| [`registry/assets.json`](../registry/assets.json) | 登记表（JSON，标准库即可解析） | 人工维护，`scripts/ar-new.py` 生成骨架 |
| [`registry/evidence/ar-local.json`](../registry/evidence/ar-local.json) | 机器证据：`Check`、`Print Assumptions`、`rocqchk` 的结果；每条的依赖与输入指纹；陈述的定义展开图；历次采集的摘要（`history`） | `scripts/ar-collect.py --write` 生成，不手改 |
| [`registry/evidence/ci-runs.json`](../registry/evidence/ci-runs.json) | 从 GitHub API 读回的 CI 作业记录：作业名、提交、结论、所检查的对象及其文件哈希 | `scripts/ar-ci.py add` 生成，`ar-ci.py check` 复核，不手改 |
| [`registry/graph/semantic.json`](../registry/graph/semantic.json) | 依赖图的语义层（AR-II）：外部对象、未证明的假设及其边，每项引用已有文档原文 | 人工；`scripts/ar-graph.py check` 核对 |
| [`registry/evidence/external.json`](../registry/evidence/external.json) | 外部证据登记表（AR-III）：来源、解释、分层主张、证据（引用与内容指纹、适用性、可复现性、生命周期、对主张的关系）、冲突 | 人工；`scripts/ar-evidence.py check` 核对，`pin` 只填指纹 |
| [`registry/graph/trust-base.json`](../registry/graph/trust-base.json) | 每条资产的八个问题的机器答案（AR-II） | `scripts/ar-graph.py write` 生成，不手改 |
| [`registry/conclusions.json`](../registry/conclusions.json) | 四类研究结论（Profile 表达能力、Profile 实现一致性、ES 适用性、SD 安全性质）的登记，不含级别（AR-FINAL） | 人工；`scripts/ar-final.py check` 核对并计算级别 |
| [`registry/interface.json`](../registry/interface.json) | 消费接口 ar/1 的清单：命令与输出键、编号格式、登记文件的 schema（AR-F12） | 人工；同一主版本内只增不减，`ar-final.py compat` 核对 |
| [`registry/id-migrations.json`](../registry/id-migrations.json) | 已登记编号的迁移与历史保留：RETIRED、RENAMED、REBOUND（AR-F16） | 人工，只追加；`ar-final.py check` 与 `compat` 核对 |
| `scripts/ar_rocq.py` | Rocq 源码扫描：分句、Section/Module 跟踪、声明定位、陈述的机械读法 | — |
| `scripts/ar-check.py` | 一致性检查与覆盖率报告（`--report`） | — |
| `scripts/test_ar_check.py` | 正常数据通过、故意破坏的数据被拒绝的回归测试 | — |
| `scripts/ar-collect.py` | 在 `nix develop` 中运行 Rocq 采集机器证据（`--write` / `--check`） | — |
| `scripts/ar-new.py` | 新条目骨架：机械字段从源码读出，其余一律 `UNKNOWN` | — |
| `scripts/ar-audit.py` | AR01 现有索引盘点与重复统计 | — |
| `scripts/ar-ci.py` | CI 作业记录的采集与复核 | — |
| `scripts/ar-graph.py`、`scripts/test_ar_graph.py` | 依赖图、可信基摘要、统计表（`check` / `write` / `explain`）及其回归测试，见 [`ar-ii.md`](ar-ii.md) | — |
| `scripts/ar-evidence.py`、`scripts/test_ar_evidence.py` | 证据登记表的校验、主张状态与独立性计算、盘点与生成表（`check` / `write` / `explain` / `pin`）及其回归测试，见 [`ar-iii.md`](ar-iii.md) | — |
| `scripts/ar-delta.py`、`scripts/test_ar_delta.py` | 全局一致性、变更影响、可信状态比较与 PR 门禁及其回归测试，见 [`ar-iv.md`](ar-iv.md) | — |
| `scripts/ar-final.py`、`scripts/ar-query.py`、`scripts/test_ar_final.py` | 四阶段联合审计与追溯、历史回放、证据边界、结论登记、接口兼容（`ar-final.py`），冻结的消费接口（`ar-query.py`）及其测试，见 [`ar-final.md`](ar-final.md)、[`ar-interface.md`](ar-interface.md)、[`ar-maintenance.md`](ar-maintenance.md) | — |

`make check-ar` 运行各阶段的校验器与五组回归测试；它们只用 Python 标准库，不需要 Rocq。`scripts/pr-check.py` 的 `self-tests` 与 `records` 两组运行同样的命令，`records` 并用 `ar-ci.py check` 向 GitHub API 复核 CI 作业记录；`collect` 组的 `ar-collect.py --check` 用 Rocq 重新采集机器证据，与登记的证据文件比较。本地在输入没有改动时跳过它，每日、手动和发布的 CI 运行始终重新采集（见 [CI §8](ci.md#8-公理检查与证明项审计)）。

## 1. 单一事实来源原则

登记表不复制已有的事实，而是**引用并由校验器核对**：

- **陈述**：`statement.text` 是源码声明句（去注释、压缩空白），校验器每次从源码重新读出并比较；`statement.printed` 是内核持有的陈述，校验器与机器证据比较。源码一改，登记表就过不了检查，必须同步。
- **证明状态**：登记表只声明状态并引用证据；`PASSED`、`CHECKED`、`CLOSED`、`AXIOMS` 必须由机器证据支持（第 4 节）。
- **证据等级**：每个等级只引用其原始体系的记录（`source` + `locator`），校验器到原始文件中核对取值（第 7 节）。登记表不自己评级。
- **冻结清单、审计清单、EV 证据文件**都保持原样；登记表通过 `indexes` 与 `evidence_levels` 指向它们。

## 2. 标识（AR02）

| 字段 | 含义 | 校验 |
| --- | --- | --- |
| `id` | 稳定编号 `AR-<研究线>-<四位数>`；一经分配不再复用，撤销时标 `withdrawn` 并保留 | 格式；前缀等于 `line`；全表唯一 |
| `line` / `also_lines` | 主研究线与相关研究线（`schema.json` 的 `lines`） | 枚举 |
| `kind` | 声明关键字（Theorem、Lemma、Corollary、Definition……） | 与源码一致 |
| `qualified_name` | Rocq 全限定名：dune 库名（`FvHttp`、`FvNgxBridge`、`NginxFV`）+ 文件模块 + 嵌套 Module + 短名；Section 不进入名字 | 与源码推出的名字一致；全表唯一 |
| `source.file` / `line` | 源码位置 | 文件中恰好一个同名声明；行号漂移只警告 |
| `source.library` / `module_path` / `staged` / `build` | 编译库与模块路径；VST 单元（`implementations/nginx/proofs/`）由 `build-unit.sh` 暂存为 `NginxFV` 编译，`staged: true` 且必须写 `build` | 与目录对应 |
| `version.as_of` | 登记快照的提交（全表一个，`assets.json` 的 `as_of`） | 每条相同 |
| `version.statement_sha256` / `printed_sha256` | 源码陈述与内核陈述的 sha256 | 重算 |
| `version.history` | 陈述变化时追加 `{as_of, statement_sha256}`，编号不变 | 结构 |

## 3. 陈述（AR04）

| 字段 | 含义 |
| --- | --- |
| `text` | 完整源码声明句 |
| `form` | `SOURCE`：源码句就是完整陈述；`SOURCE_WITH_SECTION`：在 Section 中，关闭时 Rocq 加上用到的节变量与节假设 |
| `section_context` | `SOURCE_WITH_SECTION` 时，外层 Section 的 Variable/Hypothesis/Context 句（校验器重算） |
| `printed` | 内核陈述（`Check @Q`，全限定、Section 已泛化）；`SOURCE_WITH_SECTION` 时必填 |
| `parse` | `MECHANICAL`：`binders`（全称量词与冒号前的绑定组）、`premises`（顶层 `->` 的前件，穿过顶层 `forall`）、`conclusion` 由 `ar_rocq.split_statement` 读出，校验器重算比较；`UNKNOWN`：机械读法不适用，`binders`、`premises` 为空 |

机械读法遇到顶层的 `exists`、`fun`、`let`、`match` 就停止：其后的 `->` 都在该绑定的作用域内，属于结论。存在量词留在结论中。

## 4. 证明状态（AR05）

四个维度分开登记，彼此不推出：

| 维度 | 取值 | 需要的证据 |
| --- | --- | --- |
| `source` | `QED`、`DEFINED`、`BODY`、`ADMITTED`、`ABORTED`、`UNKNOWN` | 校验器从源码读出证明结束句并比较 |
| `compile` | `PASSED`、`FAILED`、`NOT_RUN`、`UNKNOWN` | `PASSED`/`FAILED` 需要 FRESH 的 `ar-local`（机器证据中有该条目的 `Check` 结果），或 FRESH 的 `CI_VERIFIED` `ci-run`（作业结论 success 只给 PASSED，failure 只给 FAILED） |
| `kernel` | `CHECKED`、`FAILED`、`NOT_RUN`、`UNKNOWN` | `CHECKED` 只认 `ar-local` 中 `rocqchk`（独立检查器）对该模块的成功记录，且要求 `compile = PASSED` |
| `assumptions` | `CLOSED`、`AXIOMS`、`NOT_AUDITED`、`UNKNOWN` | `CLOSED`/`AXIOMS` 需要 FRESH 的 `ar-local`（CI 作业的结论不说明公理，不能支持它们）；`AXIOMS` 的列表必须与 `Print Assumptions` 的输出相同 |

规则：

- **Qed 不等于审计。** `source = QED` 只说明源码。文档、源码或审计脚本（`kind: script`）都不能单独支持 `PASSED`、`CHECKED`、`CLOSED`；脚本证据只作补充，校验器核对该脚本确实覆盖这个文件或这条名字（`schema.json` 的 `audit_scripts`：按文件模式、显式 `Print Assumptions` 行或清单）。
- `compile = PASSED` 时 rocq 在 `Qed` 处已由内核检查了证明项；`kernel = CHECKED` 另外表示 `rocqchk` 从 `.vo` 重新检查了一遍，并给出整体的上下文摘要（公理、type-in-type、不安全不动点、假定正性），记录在机器证据的 `rocqchk.summary`。
- 机器证据里有、而登记表写得更保守（例如 `UNKNOWN`）时，校验器只警告；登记表写得比证据强时报错。
- **CI 证据（AR-F01）。** `ci-run` 引用必须写明 `verification`：`CI_REFERENCED` 只是指针，不支持任何状态；`CI_VERIFIED` 必须带 `job_id`，且 `job`、`commit`、`url`、`conclusion`、`object` 与 `ci-runs.json` 中的记录一致，条目源文件在作业检查的对象之内。校验器不联网，只信记录；记录由 `ar-ci.py check` 在有网络时向 GitHub API 复核。
- **新鲜度（AR-F02）。** 每条本地证据记有它的输入（传递依赖所在的全部仓库源文件与 `flake.lock`）及其合成指纹；CI 记录记有对象中每个文件的哈希。与当前文件一致为 `FRESH`，不一致为 `STALE`，无从比较为 `UNKNOWN`。只有 FRESH 的证据能支持强状态；STALE 时校验器报错，提示重新运行 `ar-collect.py --write` 或记录新的 CI 作业。旧结果保留在 `ar-local.json` 的 `history` 中，是否仍可被当前版本引用由指纹判断。陈述本身改变则直接报错（第 3 节）。

## 5. 可信前提（AR06）

`trust` 是一组条目，每条有 `class`、`form`、`text`，可带 `origin`（引用 `docs/trusted-base.md` 的 TB 分类，校验器核对）。

| class | 含义 |
| --- | --- |
| `LOGICAL_AXIOM` | 逻辑原则：全局公理，或作为前提出现的逻辑原则（如排中律） |
| `MODEL_ASSUMPTION` | 模型内的条件，限定陈述的模型范围，可在 Rocq 中表达 |
| `IMPL_CORRESPONDENCE` | 真实实现、C 代码、配置或工具链与模型的对应，不在 Rocq 证明之内 |
| `EXTERNAL_EVIDENCE` | 由项目外材料支持的判断：RFC 解释、读源码、测试、文献事实 |
| `UNKNOWN` | 未分类 |

| form | 含义 |
| --- | --- |
| `GLOBAL_AXIOM` | `Print Assumptions` 列出的公理；class 必须是 `LOGICAL_AXIOM` |
| `PREMISE` | 陈述的显式前提：`premise` 为前提序号（从 0 起），或 `b<N>` 表示第 N 个绑定组（命名假设，如 `(LEM : forall P : Prop, P \/ ~ P)`） |
| `SECTION_HYPOTHESIS` | Section 的 Hypothesis/Context，关闭后成为前提 |
| `SCOPE` | 不在陈述中、但使用该结论时必须成立的范围条件 |
| `OBLIGATION` | 已在其他文档登记的外部义务（如 O9） |

校验：每个机械读出的前提恰好有一条 `PREMISE` 条目（可以是 `UNKNOWN`）；前提或绑定组的文本是逻辑原则（排中律模式、`Classical`、`LEM`、`DNE`、`LPO`、`Markov`）时必须是 `LOGICAL_AXIOM`；`AXIOMS` 列出的每个公理都要有 `GLOBAL_AXIOM` 条目；Section 有假设时必须登记 `SECTION_HYPOTHESIS`。

**处置（AR-F04）。** 类别为 `IMPL_CORRESPONDENCE` 或 `EXTERNAL_EVIDENCE`、或形式为 `SCOPE` / `OBLIGATION` 的条目必须写 `disposition`：`LINKED`（已关联的可信假设，必须有 `ref` 指向依赖图的假设节点）、`SCOPE_NOTE`（只描述适用范围，不得有 `ref`）、`DISCHARGED`（已由其他证明消除，`discharged_by` 列出登记条目编号；这些条目的证明不够强时，该项仍按未证明假设处理）、`UNRESOLVED`（尚未解决，列入 UNKNOWN）。`ref` 也用于精化关系的必要条件（AR-F03）：一条 `REFINES` 边的条件必须恰好是证明它的条目中 LINKED 对应项所指的假设，见 [`ar-iii.md`](ar-iii.md) 第 1–2 节。

## 6. 可计算性（AR07）与保证范围

| class | 含义 | 机器条件（`checks`） |
| --- | --- | --- |
| `CONSTRUCTIVE_PROOF` | 证明不用公理，结论中的存在与析取在原则上可从证明项算出 | `assumptions-closed`；且没有 `LOGICAL_AXIOM` 条目 |
| `COMPUTED_WITNESS` | 固定具体数据上由求值证明 | `assumptions-closed`；证明中有 `vm_compute`/`native_compute`/`compute`/`cbv`/`decide`/`reflexivity`（`evaluation-tactic`） |
| `EXECUTABLE_DEFINITION` | 可执行的定义 | `assumptions-closed`；声明是 Definition/Fixpoint |
| `ABSTRACT_EXISTENCE` | 见证依赖逻辑原则前提、抽象参数或公理，不能从证明项算出 | `basis` 说明依据（如 `logical-premise`） |
| `UNKNOWN` | 未分类 | — |

`basis` 必须写明分类依据。`checks` 中的 `abstract-parameter`、`logical-premise`、`manual` 是说明性的，不由机器判定。

`guarantee_scope` 区分结论所在的层：`ABSTRACT`（与 HTTP 无关的理论）、`HTTP_MODEL`、`IMPLEMENTATION_MODEL`（实现的手写函数模型或状态机模型）、`SOURCE_CODE_CONDITIONAL`（代码层 VST/Clight 结论，在被调合同、工具链与源码版本对应等假设下成立）、`UNKNOWN`。**没有任何取值表示「真实实现是安全的」。** `IMPLEMENTATION_MODEL` 与 `SOURCE_CODE_CONDITIONAL` 必须至少有一条 `IMPL_CORRESPONDENCE` 条目，把与真实实现之间的缺口写出来；`SOURCE_CODE_CONDITIONAL` 只用于 `implementations/` 下的结果。

## 7. 证据等级（AR08）

`evidence_levels` 中每一项是 `{system, value, source, locator, column?}`。各体系保留原始含义，同名取值互不相通（SD-L 的 L4 与 ASSURE-L 的 L4 是两回事，校验器按体系的 `source` 文件分别核对）。

| system | 原始体系 | 记录在 | 校验方式（resolver） |
| --- | --- | --- | --- |
| `SD-L` | SD46 证据等级 L0–L7 | `docs/smuggling-evidence-levels.md` | `md-table`：`locator` 行（类别编号）、`column` 列中包含该值；列中列有多个结果时，只看提到本结果的那一段 |
| `ASSURE-L` | Assurance Matrix L1–L4、规约层 | `docs/assurance.md` | `md-table`：行首单元格（安全结论）、`等级` 列 |
| `EV-SCOPE` | EV14 范围 general / instance / witness | `evidence/ev/theorems.json` | `ref` 与 `scope` |
| `EV-R` | EV-II 修复保证 R1–R4 | `evidence/ev/remediation.json` | `locator = <item>.<Rk>`，本结果在该层的 `evidence` 中，状态相同 |
| `EV-IA` | EV-V 实现保证分层评级 | `evidence/ev/implementation-2.json` | `locator` 为层 id，本结果在其 `refs` 中，`rating` 相同 |
| `EV-R3` | EV-F06 R3a–R3d | `evidence/ev/implementation-2.json` | 本结果在该维度的 `evidence` 中，状态相同 |
| `LEGACY` | E01 旧证明审计 A–D | `scripts/legacy-proof-manifest.txt` | 第二列 |
| `IMPL-LINK` | IC02 实现闭包映射 used / off / manual | `docs/impl-closure-map.tsv` | `locator` 为行 id，本结果是该行的桥接定理或 VST 定理 |
| `TB` | E06 可信基 Proved / Model / External / Unresolved | `docs/trusted-base.md` | 只用于 `trust[].origin`：`locator = <节号>|<前提单元格开头>`，该节标题须提到本结果 |

一个结果在两个体系中的记录可能不同（例如 `Kettle.cl0_needs_a_deviation` 在 SD-L 中是 L6，在 EV-SCOPE 中是 instance）。登记表两者都保留，不合并、不取最小值。

## 8. 扩展规则（AR03）

- 以 `x-` 开头的键是扩展字段，任何层级都可以加，校验器不解释；其他未定义的键一律拒绝。
- 枚举值只随 `ar-schema/N` 增加，已有值的含义不改、不删。
- 新的证据体系要在 `schema.json` 的 `evidence_systems` 中登记取值、来源与 resolver，并在 `ar-check.py` 中实现 resolver。
- 新增审计脚本要在 `audit_scripts` 中登记它覆盖什么（文件模式、`explicit` 或 `manifest:<文件>`）。

## 9. 新增一条登记

1. `python3 scripts/ar-new.py Module.name --id AR-XX-NNNN --line XX`，把输出加进 `registry/assets.json`。骨架里的状态、分类与范围都是 `UNKNOWN`。
2. 在 `nix develop` 中 `dune build`，然后 `python3 scripts/ar-collect.py --write` 采集机器证据。
3. 只把有证据支持的状态从 `UNKNOWN` 改掉；逐条前提分类；引用已有的证据等级。
4. `make check-ar`。
