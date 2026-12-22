# PC 实现符合性验证方法（PC-IV-A、PC-IV-B、PC-FINAL，PC111–PC140）

这份文档把 nginx（PC41–PC90）和 HAProxy（PC91–PC110）两个案例的做法整理成一套可以重复的流程。下一个 HTTP 实现接入时，按这里列的输入、产物和义务走，由同一组检查器核对。

这套方法不增加新的数学理论：四条义务与充分性定理仍是 `PCEvid`（PC31–PC39），组合仍是 `PCEvid.evidence_par`，函数合同仍是 `PCEvid.evidence_contract`。自动化只核对一致性、生成报告，不提升任何一行的证据等级。

各研究分支的分工：

| 分支 | 回答的问题 |
| --- | --- |
| PC | 真实 HTTP 实现在什么条件下符合给定 Profile |
| P3 | Profile 的语义表达能力是否足够 |
| PES | Profile 与 ES、SD 的语义关系是否成立 |
| MT | 整套理论的表达性、刻画充分性与可判定性 |

PC 的实现证据可以给 MT 提供具体实例，但不能当作「任意 HTTP 实现都能用 Profile 表达」的证明。

## PC111：流程

| 步 | 输入 | 产物 | 义务与证据等级 |
| --- | --- | --- | --- |
| 1. 固定对象 | 上游仓库、标签、提交；构建方式；部署配置 | `implementations/<id>/pc-source/impl.json`、`fingerprints.tsv` | 配置与运行条件登记为前提行（`config`、`runcond` 标签） |
| 2. 连接模型 | Profile 的组件（`PCComp.NStep`、`BStep` 等） | 手写连接模型及其对 Profile 的符合性定理 | 机器证明 |
| 3. 实现侧模型 | 源码的调用结构（按阶段调用、缓冲、删除） | 实现侧步关系、投影、标签、不变式、环境 | 不以连接模型的迁移为前提（PC-F18） |
| 4. 四条义务 | 第 3 步的模型 | `PCEvid.Evidence` 实例，打包为 `PCEvidKit.Case` | 机器证明（`init`、`internal`、`obs`、`envback`） |
| 5. 被调方 | 解析函数、判定函数 | 函数合同（VST 或审查）；分阶段解析用 `PCStaged.StagedContract` | 合同各自登记；组合定理是机器证明 |
| 6. 源码对应 | 固定的源码 | `source-map.tsv`、`istep-basis.tsv`、审计文档 | 人工审查，最多是 review |
| 7. 环境与边界 | 输入域、运行环境、观察选择 | 前提行，单独运行才需要的标为 `alone` | 前提；组合中消去的写在 `discharges` 列 |
| 8. 非空见证 | 第 3 步与组合 | 可达运行，满足环境 | 机器证明 |
| 9. 组合 | 两个案例 | 组合定理、组合见证，写进 `docs/pc-compositions.json` | 机器证明；前提逐项保留或消去 |
| 10. 报告 | 以上全部 | `docs/pc-report.md`、`docs/pc-evidence-graph.json` | 自动生成，可追溯到行、定理、提交 |

C 程序到实现侧模型这条边（第 6 步）在两个案例里都没有机器证明，也不打算做（不做整程序验证）。实现的结论因此都是有条件的。报告把条件逐项列出。

## PC112：实现描述文件

每个实现一个 `implementations/<id>/pc-source/impl.json`，格式 `pc-impl/1`，由 `scripts/check-pc-impl.py` 检查：

| 字段 | 内容 | 检查 |
| --- | --- | --- |
| `id`、`name`、`role`、`version`、`language` | 实现与它在链上的位置 | `id` 等于目录名 |
| `upstream` | 仓库、标签、40 位提交、获取方式、源码树环境变量 | `fingerprints.tsv` 写有同一版本与提交 |
| `build` | 构建方式（文字） | 必填 |
| `config`、`input_domain`、`runtime`、`trust` | 文字，加上承载它的证据行 | 行存在、属于该实现、带对应标签（配置 `config`；输入域 `domain` 或 `writes`；运行环境 `runcond` 或 `domain`；可信性 `trust`，且是经验检查、审查或前提行）；结论依赖这些行 |
| `source_audit` | 源码对应目录、审计文档、连接模型文件、步关系、初态、连接层行、函数体证据从哪里查 | 文件存在；步关系是模型的 Inductive；连接层行不是机器证明 |
| `evidence` | 实现侧模型、连接模型、Profile、证据定理、Profile 符合性定理、见证、计成本的 Rocq 文件、任务数、结论行 | 定理存在；模型是 Inductive；结论是结论行 |

组合写在 `docs/pc-compositions.json`（`pc-compositions/1`）：组成部分、组合结论、Profile、组合定理、见证、做消去的行。凡是带版本号的结论行，都必须有描述文件或组合指向它。

## PC113：源码对应清单

格式不变（`fingerprints.tsv`、`source-map.tsv`、`istep-basis.tsv`，见 [`pc-nginx-audit.md`](pc-nginx-audit.md) PC81–PC82）。`scripts/check-pc-source-map.py` 不再按名字区分实现：模型、步关系、连接层行、源码环境变量、审计文档、函数体证据的来源，都从描述文件读。函数体证据有两种：

- `table`：给定文件里以给定前缀开头的编号（nginx：VST 单元 `M..`、合同链接 `CL..`）；
- `evidence`：证据表里属于该实现的机器行（HAProxy：H8a–H8e）。

## PC114：证据接口

`PCEvidKit.Case` 把一个实现案例打包：

- 状态、事件、初态、步；
- 标签 `c_lab`：`None` 是内部步，`Some None` 是模型隐藏的步，`Some (Some v)` 是可见步；
- 投影 `c_pi`、不变式 `c_inv`、环境 `c_env`；
- 四条义务 `c_ev`。

通用定理是 `case_conforms`、`case_reach`、`case_internal_pi`、`case_profile`，以及换环境的 `case_env_weaken`。它们都只是 `PCEvid` 已有定理的改写。

实例是 `PCCases.ngx_case`（nginx `IStep` 对 `CNStep`，在五个局部合同下）、`PCCases.hap_case` 和 `hap_case_gave`（HAProxy `IStepH` 对 `HBStep`）。`PCCases.hap_case_profile` 用通用定理重新得到 `PCHapImpl.hap_stage_profile`。

## PC115：函数合同与分段解析接口

- 函数合同：`PCEvid.evidence_contract`。被调方包含于模型函数的图，就沿用模型函数证出的证据。nginx 的 `ngx_contract_profile` 和 HAProxy 的 `hap_contract_profile` 都是它的实例。
- 分段解析：`PCStaged.StagedContract`。分段调用 `call`、剩余结果 `res`、阶段条件 `ok`，加三条局部义务：初始阶段的剩余就是整体解析器，消费的调用移动剩余，停止的调用给出剩余。由此 `staged_graph` 给出：任何一串分段调用的结论，都是整体解析器在「已消费 ++ 缓冲区」上的结论。这是增量解析正确性（PC-F19），不需要也不推出前缀稳定性。HAProxy 的 `scall` 是实例（`PCHapStagedInst.hap_staged`）。nginx 的调用方证明（`PCNgxFinal.caller_classify`）早于这个接口，没有改写成它的实例。

## PC116：结构化的消去关系

`docs/pc-evidence.tsv` 加了第 13 列 `discharges`。组合中的行若消去某个单独运行才需要的前提（scope `alone`），就在这一列写出它的编号：P0 和 P4 消去 H13。

检查器只读这一列，不再读义务文字。被消去的行必须存在且 scope 为 `alone`；只有 scope 为 `composed`、且不是结论的行可以做消去。PC-IV-B 收紧了这些规则（只有已证的机器行可以消去，见 PC-F25）。回归测试会删掉 P0、P4 的消去，以及消去一个不存在的行、一个不是 `alone` 的行、由单独运行的行做消去，这些都必须被拒。

## PC117：证据依赖图

`scripts/pc-evidence-graph.py` 生成 `docs/pc-evidence-graph.json`，`--dot` 输出 Graphviz。边分三类：`deps`（逻辑依赖）、`trust`（源码可信性）、`discharges`（消去）。

对每个结论，图里分别记：

- `logical`：只沿 `deps` 到达的行；
- `trust`：经过至少一条 `trust` 边到达的行；
- `by_kind`：所有依赖行按类别分组。

例如 P3 的 `trust` 是 N9、H9，它们不在 `logical` 里。检查脚本运行 `--check`，图与证据表不一致就失败。PC-IV-B 加了 `premises`、`witnesses`、`aux` 三类边，以及每个结论的 `rests_on`、`discharged`（见 PC-F24）。

## PC118：自动生成的报告

`scripts/pc-report.py` 生成 [`pc-report.md`](pc-report.md)，检查脚本运行 `--check`。报告按实现和组合列出：

- 固定的源码（仓库、标签、提交）；
- 构建、配置、输入域、运行环境，以及承载它们的行；
- 结论与计算出的状态，结论依赖的行按类别计数；
- 适用条件（前提行，带出处）；
- 开放义务；
- 人工信任边界（审查与经验检查行，带出处）；
- 机器证明（每行的审计方式与定理名）；
- 源码对应的规模；
- 成本表。

报告只读证据等级，不设定证据等级。回归测试检查：结论依赖的每一行、这些行里每个定理名、每个实现的提交，都出现在报告里。

## PC119：回归

`scripts/test_pc_framework.py` 在两个真实案例上跑，并做 359 项检查与变异。描述文件出现以下任何一种错误都必须被拒：

- 删掉配置行，或配置行不带 `config` 标签；
- 错的提交；
- 结论不是结论行；
- 可信性行是机器行；
- 不存在的定理，或模型不是 Inductive；
- 缺字段；
- 连接层行是机器行；
- 输入域行不在结论的依赖里。

组合出现以下错误也必须被拒：未知的组成部分、结论不是组合结论、做消去的行什么也没消去、定理不存在。删掉组合清单或任一描述文件，都会让某个结论失去描述，同样必须被拒。

此外还有两组测试：报告的可追溯性，以及依赖图中逻辑依赖与可信性分开。原有的 `test_check_pc_evidence.py`（257 项）和 `test_check_pc_source_map.py`（453 项）继续运行。

## PC120：接入规范与成本度量

接入一个新实现（本阶段不做，规范只写到这里）：

1. 写 `impl.json`。固定提交，填 `fingerprints.tsv`。配置、输入域、运行环境各登记为前提行。PC-IV-B 起还要写 `version_series`、`observation`，以及 `evidence` 里的 `required_tags`、`premise_names` 与（若有 VST 一类审计）`audits`。
2. 选连接模型。能复用就复用：后端可以直接用 `PCComp.BStep` 的现成组件定理。
3. 写实现侧模型，证 `Evidence`，打包成 `Case`。分段解析器给出 `StagedContract` 的实例。
4. 写源码对应三张表与审计文档。连接层行登记为 review，C 程序停在环境里登记为 open。
5. 给出非空见证。若要组合，加组合定理、组合见证，以及 `discharges`。
6. 在 `docs/pc-premises.tsv` 登记每个机器定理的显式前提，证据表的 `premises` 列由它决定；结论的 `witnesses` 列写非空见证。
7. 运行 `pc-report.py`、`pc-evidence-graph.py`、`pc-repro.py` 生成报告、依赖图与复现清单，再运行 `scripts/pc-accept.sh --with-proofs`。

成本度量（`pc-report.md` 的成本表，由描述文件计算）：

| 度量 | 定义 |
| --- | --- |
| Rocq 行数、定理数 | `evidence.rocq_files` 列出的文件；定理为 Theorem、Lemma、Corollary |
| 任务数 | `evidence.tasks`：本实现用掉的 PC 任务编号数 |
| 源码对应行 | `source-map.tsv` 的行数 |
| 证据行 | 结论依赖的行，按机器、审查、经验、前提、open 计 |

两个案例的数字：

| 实现 | Rocq 行数 | 定理 | 任务 | 源码对应行 | 机器 / 审查 / 经验 / 前提 / open |
| --- | --- | --- | --- | --- | --- |
| nginx 1.31.10 | 2210 | 81 | 50 | 40 | 21 / 9 / 1 / 9 / 2 |
| HAProxy 3.5.0 | 1237 | 61 | 20 | 38 | 17 / 5 / 1 / 7 / 3 |

HAProxy 的数字包括 PC-F22、PC-F23 后加的组合与见证文件。两个实现的复杂度和已有证明基础不同，所以降幅不能单独归因于框架复用。人工源码审查的成本（40 行对 38 行）几乎没有下降。

## PC-F21–PC-F23

- PC-F21：H8h2 只是通用语义定理（`conforms_stop`、`conforms_diverge`，machine）。「HAProxy 的阶段函数不返回时，这条请求没有任何可观察步」是新的前提 H8h3。一般终止性在研究范围之外。
- PC-F22：组合 `IStep ‖ IStepH` 时，`IEnv` 里的 `qw_ok` 可以消去（`PCNgxHapStage.nh_stage_profile_dis`）。HAProxy 一侧只剩 `IGave`（从未因缓冲区满放弃）。P4 的 `discharges` 列写 H13。
- PC-F23：`PCNgxHapStageRun.nh_stage_witness` 是 `IStep ‖ IStepH` 的一条可达运行：
  - nginx 经两次同步步把两个请求转发给 HAProxy；
  - HAProxy 分两次投递读入，第一条请求的请求体跨两次投递，由分段调用读完，两个请求都提交；
  - 运行结束时两侧环境都成立。

<a id="pc-iv-b"></a>

## PC-IV-B：证据可靠性与复现审计（PC-F24–PC-F26，PC121–PC130）

这一轮不加新实现，也不改 Profile。它检查方法本身：证据表登记的路径是否就是报告展示的路径，消去是否合法，前提是否都登记了，检查器换一个组件是否还能用，结果能否复现。所有检查都在 `scripts/pc-accept.sh` 一个入口里（PC130）。

### 证据表的五类边

`docs/pc-evidence.tsv` 增加三列，共 16 列。五类引用分开记，检查器按类别区别对待：

| 列 | 含义 | 计入结论依赖 | 允许的行 |
| --- | --- | --- | --- |
| `deps` | 逻辑依赖 | 是 | 机器行只能依赖机器行 |
| `trust` | 源码可信性 | 是 | difftest、review、assumption |
| `premises` | 机器定理的显式前提（PC122） | 是，被组合消去的除外 | 除结论外的任何行；只有机器行有这一列 |
| `witnesses` | 非空性证据（PC128） | 否 | 已证的机器行，其 `deps` 落在结论依赖的行里 |
| `aux` | 辅助证据 | 否 | 不在结论依赖里，也不是见证 |

difftest 行只能经 `trust` 到达，不能出现在 `deps` 或 `premises` 里。见证与辅助行不改变任何状态。

### PC-F24：报告与依赖图一致

原来 P3 的依赖里没有 P4，P4w 也不在 P3 的路径上，报告却把 P4 列为组合定理的证据。现在：

- P3 依赖 P4。P4 只登记 `nh_stage_profile_dis`（Env ∧ IGave）。未消去 `qw_ok` 的 `nh_stage_profile` 拆成新行 P4e，作为 P3 的辅助证据。
- H16 也按同样方式拆开：H16 是 IEnv 版本（H11 用），H16g 是只要求 IGave 的版本（P4 与 P3 用）。
- P4w 登记为 P3 的见证，N14w、H16w 分别是 N12、H11 的见证。P2、N8w、N4、H4、G5–G7 是辅助证据。
- 报告、依赖图和检查器用同一个函数 `pcimpl.claim_closure` 计算结论依赖的行。依赖图记 `rests_on`、`premises`、`discharged`、`witnesses`、`aux`。
- `check-pc-impl.py` 核对：组合定理是 P3 逻辑路径上某个组合机器行的定理；组合见证是 P3 某个组合见证行的定理；`discharging_rows` 恰好是 P3 逻辑路径上做消去的行；描述文件的证据定理与 Profile 定理在结论的依赖里，见证定理在结论的见证里。

### PC-F25、PC124：消去的合法性

做消去的行必须满足：

- 是已证的机器行，scope 为 `composed`。人工审查或前提行不能消去任何义务。
- 名下至少有两个实现，且被消去的行属于其中一个实现，scope 为 `alone`。
- 自身的依赖与前提（按传递闭包，并扣除它路径上其他组合行已消去的行）不包含它消去的行。
- 位于某个组合结论的逻辑路径（`deps`、`trust`）上。

组合结论计算依赖时，指向被消去行的前提边不再展开：组合证明了它。组合结论不能再经 `deps` 或 `trust` 直接依赖被消去的行。做消去的行自己的其余前提照常计入结论的依赖，这就是「剩余前提仍被登记」。

去掉 P0、P4 的消去后，P3 会经 H3、H16 的前提重新依赖 H13。回归测试检查了这一点。

### PC-F26：检查器的通用化

检查器不再写实现的名字：

- 实现键、每个实现的必需标签（`evidence.required_tags`）、前提名（`evidence.premise_names`）、版本系列（`version_series`）都由描述文件提供。
- VST 一类审计的位置与格式由描述文件的 `evidence.audits` 提供。`closed`（本仓库的 Print Assumptions 列表）是唯一内置的审计类型。
- 「结论是否关于真实实现」改为看它是否是某个描述文件或组合的结论，不再看实现名里有没有数字。
- 源码对应检查器接受任何描述文件。构造子至少一个即可，原来要求至少 5 个，那只是两个 HTTP 案例的性质。
- 各脚本有 `--root`（数据）与 `--src`（Rocq 源与审计脚本）两个参数，组件可以放在仓库树之外。

### PC121：传递闭包

每一行都必须被某个结论依赖，或是某个结论的见证或辅助行，或从这些行出发可达。没有游离的行。三条结论的依赖规模：

| 结论 | 逻辑路径（deps、trust） | 全部依赖（加前提） | 被消去 |
| --- | --- | --- | --- |
| N12 | 42 | 42 | — |
| H11 | 33 | 33 | — |
| P3 | 77 | 77 | H13 |

加入前提边后，三条结论没有新增依赖行：原来的依赖清单已经覆盖了所有登记的前提。现在这一点由检查器保证，不再靠人工。

### PC122：显式前提

`docs/pc-premises.tsv` 有 87 行，登记每个机器行定理的显式前提：

- `sec:NAME`：定理外围 Section 的 Hypothesis 或 Context；
- `sec:*`：函数合同的全部前置条件（只用于 H8e 的 VST 前置条件，由 H8j、H15 承载）；
- `stmt:NAME`：定理陈述里出现的前提名（如 `Env`、`IGave`、`DomH`、`LocalContracts`）。

每行有一个类别：

| 类别 | 含义 | 承载行 |
| --- | --- | --- |
| `premise` | 前提 | 必须写出 |
| `contract` | 函数合同的前置条件 | 必须写出 |
| `generic` | 通用定理的变量，由实例提供 | 不写，但要说明理由 |
| `concl` | 名字出现在结论里（见证证明了 Env 成立） | 不写，但要说明理由 |

检查是双向的。登记的名字必须真的出现在定理陈述或外围 Section 里；定理外围的每个 Hypothesis，以及陈述里出现的每个前提名，都必须有登记。机器行的 `premises` 列必须等于登记的承载行的并集。

这是读源码文本的检查，不是 Rocq 的类型检查，有两点局限：

- Section 的 Hypothesis 按「外围都算」处理。Rocq 只加入证明真正用到的那些，所以这里是过近似。
- 陈述里的前提只按描述文件给出的名字识别。不在名单里的前提名查不出来，名单本身由人维护。

### PC123：等级隔离

隔离规则：

- 只有机器行有审计方式，且审计方式必须是已知类型。
- 机器行只依赖机器行。
- difftest 只能出现在 `trust` 里。
- 只有机器行有 `premises`，只有结论有 `aux`。
- 消去只由已证的机器行做。
- 结论的状态由依赖闭包计算，任何非机器行都会让它保持有条件。
- 见证与辅助行不计入依赖。

报告按层次列出每个结论的依赖（PC129）。把 review、difftest、assumption 行或有条件的结论改成 proved，都会被检查拒绝。

### PC125：合成组件

`examples/pc-synthetic` 是一个独立的合成组件。它是一个中继：收到的字节逐个搬到输出区，输入为空时整体送出。它不是 HTTP 实现，也不是第三个实现，只用来检验方法能否接入新组件。组件包括：

- Rocq 模型 `theories/PCSynth.v`：`SStep` 对 `RStep` 的 `Evidence`（`synth_evidence`）、符合性（`synth_conforms`）、`PCEvidKit.Case` 实例（`synth_case_conforms`），以及两次内部搬移后观察为一收一发的非空见证（`synth_witness`）。四个定理都 Closed under the global context。
- 合成的 C 源码 `relay.c`，带固定指纹。
- 描述文件、源码对应三张表、证据表（12 行）、前提登记、组合清单（空），以及独立生成的报告、依赖图和复现清单。

`scripts/test_pc_synthetic.py` 检查了四件事：

1. 通用工具原样通过。描述文件、证据表、源码对应（带源码时核对哈希与行号）、依赖图、报告、复现清单都通过。
2. 没有修改通用检查器。测试会确认通用脚本里不出现这个组件的名字。
3. 它的证据类型与两个 HTTP 案例不同：可信性是人工审查，没有 difftest，没有 VST 审计，必需标签是 `domain` 与 `config`。
4. 缺失证据或错误的消去声明都会被识别。删掉输入域行、去掉见证、把结论升为 proved、前提登记丢掉环境、单一实现的行做消去、组合有未知组成部分、描述文件没有必需标签、源码行号错位，都会被拒。

接入时确实暴露了几处需要修改的地方，都已作为通用化改进完成（上面的 PC-F26）：

- 检查器只在仓库根目录找 Rocq 源，需要分开 `--root` 与 `--src`；
- 源码对应检查器在导入时固定读仓库里的实现，并要求至少 5 个构造子；
- `rocq_files` 按数据目录解析。

改完以后，合成组件的接入不需要碰任何检查器。

### PC126：变异回归

变异测试三处合计：

| 测试 | 项数 |
| --- | --- |
| `test_check_pc_evidence.py` | 242 项变异 |
| `test_pc_framework.py` | 478 项检查与变异 |
| `test_pc_synthetic.py` | 25 项 |
| `test_check_pc_source_map.py` | 453 项（原有） |

`test_check_pc_evidence.py` 的数目比上一轮的 257 少。原因是加入前提边后，有些「从结论删去某行」已经不再是错误：该行仍经机器定理的前提被依赖。测试会确认它确实仍在闭包里。

新增的变异覆盖：

- 版本与提交（描述文件的版本或提交与指纹不符，行写了别的版本，版本系列不符）；
- 配置（配置行不存在）；
- 依赖（见上）；
- 定理引用（证据或 Profile 定理改名、组合定理或见证不在路径上）；
- 消去、前提、见证、辅助行、闭包与审计类型。

### PC127：复现

`scripts/pc-repro.py` 生成 `docs/pc-repro.json`，记录以下内容：

- 方法读取的全部数据文件的 sha256；
- 每个实现固定的版本、提交与 `fingerprints.tsv` 的 sha256。设置描述文件的 `src_env` 时，源码对应检查器逐个核对源码文件的哈希；
- 生成的依赖图与报告的 sha256；
- 证明环境：`flake.lock` 的 nixpkgs 版本与 narHash，`flake.nix`、`dune-project` 的 sha256；
- 机器行定理所在 Rocq 文件的 sha256。

`--check` 会重新计算：

- 数据、源码与输出必须一致；
- 工具链与 Rocq 文件的变化只给提示。这些文件属于整个仓库，证明由构建与 Print Assumptions 重新检查；
- 用两个不同的 `PYTHONHASHSEED` 在新进程里重新生成依赖图与报告，必须与提交的文件逐字节相同。

### PC128：观察投影与非空性

每个描述文件有 `observation` 一节：标签函数、投影函数（必须是实现模型模块里的 Definition）、投影行（结论依赖或列为辅助的机器行）、观察选择行（结论依赖的、带 `obs` 标签的前提行）：

| 实现 | 标签 | 投影 | 投影行 | 观察选择 |
| --- | --- | --- | --- | --- |
| nginx | `PCNgxConn.lab` | `PCNgxConn.pi` | N4 | N16、N17 |
| HAProxy | `PCHapImpl.ilab` | `PCHapImpl.ipi` | H4 | H14a、H14b |

非空性规则：

- 每个关于真实实现的结论，对它涉及的每个实现都要有见证；组合结论还要有一个组合见证。
- 见证必须是已证的机器行，不在结论的依赖里，它涉及的实现都属于结论涉及的实现。PC-F27 前的规则还要求见证的 `deps` 落在结论依赖的行里；按证明核对后见证不再引用被见证的定理（H16w、P4w 的 `deps` 为空），这条改为：描述文件与组合登记的见证定理，陈述必须运行对应实现模型的步关系（`check-pc-impl.py` 检查）。

这里的「完整」只指登记完整：投影选了哪些字段、观察选择是否合适，仍是 P3/PES 的问题，检查器不判断。

### PC129：可信基与剩余假设

报告给每个结论加了一节「可信基与剩余假设」，按层次分开列出：

| 层次 | 依据 |
| --- | --- |
| 模型层 | 通用理论与手写模型，机器证明 |
| 实现模型符合性 | 实现侧模型模块里的定理，机器证明 |
| 源码层机器证明 | VST 或 Clight 审计的定理，对象是固定版本源码的 Clight |
| 源码对应 | 人工审查 |
| 经验检查 | difftest，只用于源码可信性 |
| 显式前提 | — |
| 开放义务 | — |

每一节还按审计方式列出机器证明依赖的公理：`closed` 为无公理，VST 单元为 VST 的公理，e2e 为 VST 与 CompCert 的公理。

源码层结论只有在人工审查、经验检查与显式前提都成立时才是源码的结论，否则只是实现侧模型的结论。P3 的分层：

| 层次 | 行数 |
| --- | --- |
| 模型层 | 17 |
| 实现模型符合性 | 12 |
| 源码层机器证明 | 12 |
| 人工审查 | 14 |
| 经验检查 | 2 |
| 前提 | 15 |
| open | 5 |

### PC130：验收入口

```
scripts/pc-accept.sh               # 数据检查、生成文件、回归测试（约 30 秒，只用 Python 标准库）
scripts/pc-accept.sh --with-proofs # 先 dune build，再 scripts/check-assumptions.sh（它最后也运行 pc-accept.sh）
```

`check-assumptions.sh` 原来逐个调用 PC 的 Python 检查，现在只调用 `pc-accept.sh`，CI 走的是同一个入口。

### PC 能提供与不能单独提供的结论（给 MT 的接口）

| PC 可以提供 | PC 不能单独提供 |
| --- | --- |
| 给定 Profile 下的实现符合性（有条件，条件逐行登记） | 任意 HTTP 实现都存在足够的 Profile |
| 有限观察迹包含 | 任意安全观察下的语义等价 |
| 特定条件下的组件替换（`PCComp.subst_both_on`） | 任意上下文中的完全抽象 |
| 指定安全性质的迁移（`PCCore.conforms_safe_pf`） | SD 的普遍充分性与必要性 |
| 两个真实实现与一个合成组件的条件性证据 | 任意实现组合的可判定性 |

PC 的证据可以作为 MT 的实例，但不能当作 MT 普遍命题的证明。正式的理论接口见 [`pc-final.md`](pc-final.md) 的 PC138 一节。

### 没有做的

- PC122 的前提检查读的是源码文本，没有接 Rocq 的类型检查器；Section Hypothesis 是过近似，前提名单由描述文件维护。
- 观察投影是否合适（字段选择、观察选择）不在检查范围内，仍是 P3/PES 的问题。
- 复现清单不记录 Python 版本，也不重新获取上游源码；源码哈希只在设置 `src_env` 时核对。
- 没有新增真实实现，没有提升任何证据等级。N12、H11、P3 仍有条件，开放义务仍是 N13、N8n、H12、H8g、H8h1。

## PC-FINAL：依赖按证明核对与复现等级（PC-F27、PC-F28）

全文见 [`pc-final.md`](pc-final.md)。对方法的改动：

- `scripts/pc-proof-deps.py`（PC-F27）读每个 `closed` 机器行所列定理的证明文本，沿引用的名字做传递闭包，正向核对登记的机器依赖都被用到，反向核对用到的其他机器行都在依赖闭包里。它读的是证明文本，不是证明项：短名同名不区分，`auto` 一类的提示库不跟踪，VST 行不读。依赖图仍是经过核对的人工登记。
- 核对后改正了 H16g（不经过 `evidence_weaken`，新增 H12g，H12m 改为 `alone` 并由 P4 消去）、N8 的拆分（新增 N8y）与若干漏登或多登的依赖。见证规则相应改为按实现核对。
- 新增 `PCFinal.v` 的三条 Profile 3.0 读法（N14p3、P4p3，辅助行，CheckPC15 检查）。
- 复现清单升为 `pc-repro/2`，`levels` 一节分开 R1（数据与生成文件）、R2（固定环境下的证明与公理审计）、R3（上游源码、抽取与工具链，只登记）。报告末尾有同一张表。
- `scripts/pc-report.py` 同时生成 [`pc-statements.md`](pc-statements.md)：每个结论的最终条件性声明，条件按配置、输入域、运行条件、观察语义限制、人工前提、源码可信性、人工审查、开放义务分类。
- `pc-accept.sh` 增加 `pc-proof-deps.py`（主表与合成组件）。
