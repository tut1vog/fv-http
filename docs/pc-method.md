# PC 实现符合性验证方法（PC-IV-A，PC111–PC120）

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

检查器只读这一列，不再读义务文字。被消去的行必须存在且 scope 为 `alone`；只有 scope 为 `composed`、且不是结论的行可以做消去。回归测试会删掉 P0、P4 的消去，以及消去一个不存在的行、一个不是 `alone` 的行、由单独运行的行做消去，这些都必须被拒。

## PC117：证据依赖图

`scripts/pc-evidence-graph.py` 生成 `docs/pc-evidence-graph.json`，`--dot` 输出 Graphviz。边分三类：`deps`（逻辑依赖）、`trust`（源码可信性）、`discharges`（消去）。

对每个结论，图里分别记：

- `logical`：只沿 `deps` 到达的行；
- `trust`：经过至少一条 `trust` 边到达的行；
- `by_kind`：所有依赖行按类别分组。

例如 P3 的 `trust` 是 N9、H9，它们不在 `logical` 里。检查脚本运行 `--check`，图与证据表不一致就失败。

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

1. 写 `impl.json`。固定提交，填 `fingerprints.tsv`。配置、输入域、运行环境各登记为前提行。
2. 选连接模型。能复用就复用：后端可以直接用 `PCComp.BStep` 的现成组件定理。
3. 写实现侧模型，证 `Evidence`，打包成 `Case`。分段解析器给出 `StagedContract` 的实例。
4. 写源码对应三张表与审计文档。连接层行登记为 review，C 程序停在环境里登记为 open。
5. 给出非空见证。若要组合，加组合定理、组合见证，以及 `discharges`。
6. 运行 `scripts/check-assumptions.sh`，再运行 `pc-report.py`、`pc-evidence-graph.py` 生成报告与依赖图。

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
