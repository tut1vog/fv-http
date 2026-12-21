# AR-II：可信前提依赖图（AR11–AR20）与 AR-F01、AR-F02

本阶段不新增定理，不改冻结内容。它回答一个问题：对已登记的 31 条结论，能否由机器给出「这条结论到底依赖什么、其中哪些没有证明、哪些有独立证据、证据对哪个版本成立、哪些还不知道」。答案在 [`registry/graph/trust-base.json`](../registry/graph/trust-base.json)，由 `scripts/ar-graph.py` 从登记表、机器证据、CI 记录与语义层计算；任一条可用 `python3 scripts/ar-graph.py explain AR-IMPL-0002`（或全限定名、短名）查看。

## 0. 结论

1. **31 条结论都能回答八个问题**（第 5 节）。30 条的依赖来自 Rocq 本身（`Print All Dependencies`、证明项与陈述中的名字、定义展开）；VST 单元的依赖记为 UNKNOWN，不是空集。
2. **CI 证据现在与它支持的状态绑定**（AR-F01）。引用分为 `CI_VERIFIED` 与 `CI_REFERENCED`；前者须在 [`registry/evidence/ci-runs.json`](../registry/evidence/ci-runs.json) 中有从 GitHub API 读回的记录，作业名、提交、结论、所检查的对象逐项一致，且对象内容自作业以来未变。状态反转、提交不符、作业不符、引用别的单元的作业都被拒绝。
3. **机器证据有新鲜度**（AR-F02）。每条本地证据记录它所依赖的全部源文件与 `flake.lock` 的指纹；指纹不符为 STALE，无从比较为 UNKNOWN。STALE 的结果保留在历史中，但不能支持当前版本的强状态。统计数字改为生成：登记 31 条、条目所在模块 31 个、`rocqchk` 直接检查 30 个、连同依赖 1330 个（第 7 节的表）。
4. **信任不沿依赖传播**（第 3 节）。依赖 L3 证据的结论不得 L3；CLOSED 的结论仍列出模型与实现对应假设；外部证据只陈列在假设旁边，假设仍是 ASSUMED；关于旧版本的证据标为「不是同一版本」。
5. **试点暴露的事实**（第 6 节）：`spec_sound` 公理封闭，但其陈述展开到 `Exec.spec`、`Allowed`，因此依赖「规约忠实于 RFC 9112」；nginx 请求行的三段精化链中，C 到 `SpecRequestLine.parse` 一段因 VST 单元未做内核检查与公理审计而为 UNKNOWN，其余两段分别为 CONDITIONAL 与 PROVED；Pingora 模型的范围假设所引用的外部事实是关于 0.5.0 之前版本的，不是 0.9.1；10 条结论的陈述展开后没有到达任何语义记录，它们是否对应外部对象没有登记。

## 1. AR-F01：CI 证据与证明状态绑定

AR-I 的 `ci-run` 引用只核对 URL 形状，同一条引用既能支持 PASSED 也能支持 FAILED。现在：

| 项 | 规则 |
|---|---|
| 区分 | `verification` 必填：`CI_VERIFIED` 或 `CI_REFERENCED`。`CI_REFERENCED` 只是指针，永远不支持任何强状态 |
| 记录 | `scripts/ar-ci.py add JOB_ID --object PATH...` 从 GitHub API 读回作业名、工作流、完整提交、状态、结论、完成时间，并在该提交上列出对象路径下的全部文件及其 sha256，写入 `ci-runs.json`；`ar-ci.py check` 重新查询 API 并比较 |
| 绑定 | 引用的 `job`、`commit`、`url`、`conclusion`、`object` 必须与记录一致；`success` 只给 PASSED，`failure` 只给 FAILED，其他结论什么也不给；条目源文件必须在作业检查的对象之内 |
| 离线 | 校验器（`ar-check.py`）不联网：它只信 `ci-runs.json` 中的记录；记录本身由 `ar-ci.py check` 在有网络时复核。离线无法确认的引用（没有记录、或记为 `CI_REFERENCED`）不得单独支持 PASSED / FAILED |
| 新鲜度 | 对象中的文件集合或任一文件内容与作业当时不同，记录为 STALE：它是历史，校验器只给警告并保留它，但它不再支持当前状态 |

本阶段 `AR-IMPL-0004`（VST 单元）的编译状态改由 `CI_VERIFIED` 引用支持。AR-I 时引用的两个作业（`7bcb4c5`、`858f331`）在 #401 给该单元加入新文件后被判为 STALE，换成了当前 main 上该单元的作业（见 `ci-runs.json`）。作业的检查对象取该单元在 `units.tsv` 中列出的文件与构建工具（`ar-ci.py add JOB --nginx-unit UNIT`），只有这些文件改动才使记录 STALE；AR-I 引用的 `nginx-vst` 汇总作业以整个 `proofs/` 为对象，任一单元改动都会使它过时，不再引用。新鲜度同时比较文件集合与内容：对象中增删文件也是 STALE。

负向测试（`scripts/test_ar_check.py`）：同一作业上的状态反转；记录为 failure 而声称 PASSED；引用改写结论；提交不符；作业不符；引用另一单元的作业；对象改写；作业未记录；只有 `CI_REFERENCED`；缺少 `verification`；作业检查的内容已变。

## 2. AR-F02：统计与新鲜度

- **四个数分开。** 登记条数（31）、条目所在的模块（31 个 `.v` 文件）、`rocqchk` 直接检查的模块（30，VST 单元不在其中）、`rocqchk` 连同依赖检查的模块（1330）。AR-I 报告把第三个写成 31，已在 [`ar-i.md`](ar-i.md) 更正；两份报告中的统计表都由 `ar-graph.py write` 生成、`ar-graph.py check` 核对。
- **新鲜度。** `ar-collect.py` 为每条结论记录 `inputs`：它的传递依赖所在的全部仓库源文件，加上 `flake.lock`（工具链），以及这些文件 sha256 的合成指纹。`ar-check.py` 用当前文件重算：一致为 FRESH；不一致为 STALE；没有记录或文件缺失为 UNKNOWN。只有 FRESH 的本地证据与 FRESH 的 `CI_VERIFIED` 作业能支持 PASSED、CHECKED、CLOSED、AXIOMS。
- **历史。** `ar-collect.py --write` 把上一次采集压缩后存入 `history`（最多 5 次）：每条结论的打印陈述哈希、公理状态与输入指纹。当前版本能否引用某次结果，看它的输入指纹是否等于当前指纹；摘要中的 `citable_now` 就是这个判断。

## 3. 依赖图（AR11）

节点：`ASSET`（登记条目）、`CONSTANT`（Rocq 全局名）、`AXIOM`、`PREMISE`（条目的信任项 `<id>#t<i>`）、`ARTIFACT`（外部对象及版本，`X:`）、`ASSUMPTION`（未证明的语义或实现对应假设，`A:`）、`EVIDENCE`（独立证据 `E:`、CI 作业 `E:CI:<job>`、本地运行 `E:AR-LOCAL`）。每个节点与每条边记有来源；语义层的节点与边还须引用已有文档中的原文（`source.path` 中必须出现 `source.key`）。

| 边 | 端点 | 谁能给出 |
|---|---|---|
| `PROOF_DEPENDS_ON` | 资产 → 常量（DIRECT：证明项直接引用）；资产 → 资产（TRANSITIVE：`Print All Dependencies` 到达另一条登记） | 机器证据 |
| `STATEMENT_DEPENDS_ON` | 资产 → 常量（陈述中的名字；定义则为其本体） | 机器证据 |
| `DEFINED_USING` | 常量 → 常量（定义本体、归纳类型的构造子、不透明引理只看类型；模块别名指向内核名） | 机器证据 |
| `USES_AXIOM` | 资产 → 公理（`Print Assumptions`） | 机器证据 |
| `REQUIRES_PREMISE` | 资产 → 显式前提（`PREMISE`、`SECTION_HYPOTHESIS`、`TYPECLASS`） | 登记表 |
| `HAS_CONDITION` | 资产 → 范围条件与外部义务（`SCOPE`、`OBLIGATION`） | 登记表 |
| `MODELS` | 仓库定义 → 外部对象 | 语义层 |
| `REFINES` | 外部对象或定义 → 定义；`proved_by` 必须是一条登记，其陈述必须提到两端；`conditional_on` 是其假设 | 语义层 |
| `ASSUMES_CORRESPONDENCE` | 定义、外部对象或信任项 → 假设 | 语义层、登记表（信任项的 `ref`） |
| `SUPPORTED_BY` | 假设 → 证据；资产 → 证据（登记的状态证据，带 `aspect`） | 证据登记表（AR-III 起；AR-II 时为语义层）、登记表 |
| `VALID_FOR_VERSION` | 假设或证据 → 外部对象；`version` 必须等于该对象的版本 | 语义层、机器证据 |

模块导入不是边：`Require` 关系不进图，证明依赖只来自证明项与 `Print All Dependencies`。

**不传播规则。** 证据等级只出现在拥有它的资产上，摘要的 `evidence_levels.own` 与登记表逐字相同；`REFINES` 的状态由 `proved_by` 资产的证明状态计算（编译 PASSED、内核 CHECKED、公理 CLOSED、证据 FRESH 且无条件为 PROVED，有条件为 CONDITIONAL，否则 UNKNOWN 并写明原因），边本身不能声明；假设节点的状态只能是 ASSUMED，`SUPPORTED_BY` 不改变它；依赖未知的资产在摘要中是 `UNKNOWN` 而不是空列表；证据与假设的版本不同时标为 `same_version: NO` 并列入 UNKNOWN。

## 4. 各类依赖从哪里来（AR12–AR16）

- **AR12 逻辑依赖。** `ar-collect.py` 对每条结论运行 `Print`（全限定）与 `Print All Dependencies`：证明项中出现的名字为直接依赖；`Print All Dependencies` 列出的常量与其中出现的归纳类型为传递依赖（只存计数、模块分布、名字集合的哈希与其中的登记条目）。
- **陈述的含义。** 从全部陈述中的仓库名字出发，逐个 `About` 与 `Print`，记录每个名字的含义提到哪些仓库名字（`definitions`，1724 个名字）。透明定义看本体，归纳类型看构造子，不透明引理只看类型；`Module N := M` 的别名经 `About` 的「syntactically equal to」指向内核名。库名字（Corelib、Stdlib）只计数，不展开。
- **AR13 显式前提。** 沿用 AR-I 的机械读法与逐前提分类；新增 `TYPECLASS` 形式，机械读法识别 `` `{...} `` 与 `` `(...) `` 绑定，校验器要求它们有对应的信任项。
- **AR14 模型语义。** 语义层登记已有文档写明的「某定义是某外部对象的模型」及相应假设：`Spec.Req`、`Spec.Allowed`、`Exec.spec` 对 RFC 9112；`SDSpec.SmugglingFree`、`SDAudit.BoundaryViolation` 对文献中的走私概念；写出类、Apache、Pingora、nginx 请求行的模型。
- **AR15 实现对应。** nginx 请求行的精化链：C 函数 → `SpecRequestLine.parse`（`AR-IMPL-0004`，条件为被调合同、CompCert ABI、源码版本、shim 布局）→ `NgxReqLine.ngx_reqline`（`AR-IMPL-0002`，条件为共享源文件连接）→ `NgxRL`（`AR-IMPL-0001`）。
- **AR16 外部证据。** 证据节点引用 EV 事实、验证记录、差分测试、版本记录与 CI 作业，各自带版本。

## 5. 传递闭包与可信基摘要（AR17–AR18）

`ar-graph.py` 对每条资产计算：

1. **完整陈述**：源码陈述、内核打印陈述、文件与行、`as_of`、陈述哈希。
2. **实际依赖**：证明直接引用的仓库常量与库常量数、陈述直接引用、传递到达的登记资产、传递依赖规模、陈述展开到的仓库名字数，以及这些数据的新鲜度。
3. **逻辑公理**：`Print Assumptions` 的结果；内核检查过的，另列检查环境中加载但本证明未用的公理。
4. **显式前提**：本条自己的前提。证明依赖的前提在证明中已被满足，不继承。
5. **未证明的模型或实现对应假设**：本条信任项（`SCOPE`、`OBLIGATION`、外部证据或实现对应类的前提）及其指向的假设节点；陈述展开后到达的 `MODELS` / `ASSUMES_CORRESPONDENCE` 锚点，及其上的 `REFINES` 的状态与条件。只沿陈述走，不沿证明依赖走：证明用到的引理只贡献逻辑内容。
6. **有独立证据的假设**：每个假设的 `SUPPORTED_BY` 证据、证据种类、是否同一版本。
7. **证据适用版本**：本地运行的 Rocq 版本、提交与新鲜度；CI 作业的提交、结论与新鲜度；每个假设与证据的版本。
8. **仍为 UNKNOWN 的项**：未采集的依赖与公理、未运行的检查、没有语义记录的信任项、没有证据或没有版本的假设、不是同一版本的证据、陈述没有到达任何语义记录。

闭包上的检查：`REFINES` 与资产间 `PROOF_DEPENDS_ON` 不得成环；端点必须存在（常量必须出现在机器证据中）；`DEFINED_USING` 允许互递归，不检查环。

## 6. 试点（AR19）

以 `AR-IMPL-0002`（`BridgeReqLine.reqline_bridge`）为例，`explain` 给出：陈述直接引用 `N.ngx_reqline`（别名，指向 `NgxReqLine.ngx_reqline`）与 `SpecRequestLine.parse`；公理 CLOSED；无显式前提；自身两条实现对应项指向「共享源文件连接」与「shim 布局」；经陈述到达 5 个假设，其中 `A:NGX-CALLEE-CONTRACTS`、`A:COMPCERT-ABI` 等来自 C → `parse` 这段精化的条件，该段为 UNKNOWN（VST 单元内核未检查、公理未审计）；有独立证据的只有共享源文件（差分测试）与源码版本（上游源文件哈希）；shim 布局与 ABI 对应没有任何证据。

其他值得安全审查者注意的：

- `AR-HTTP-0001`（`Main.spec_sound`）公理封闭，但陈述依赖 `A:RFC-FIDELITY`；它的证据（`docs/validation.md`）与假设是同一版本（RFC 9112）。
- `AR-EV-0001`（`ExpectTiming.expect_timing_safe`）的模型范围假设 `A:PINGORA-SCOPE` 关于 Pingora 0.9.1，引用的两条外部事实分别关于 0.5.0 之前与修复提交 `fda3317`：摘要标为「不是同一版本」，不支持 0.9.1。
- 10 条结论的陈述展开后没有到达任何语义记录（多为抽象理论与 SD 内部结论）：图如实列为 UNKNOWN，不推断为「与外部对象无关」。
- 8 条信任项没有对应的假设节点（例如组合定理中的中继假设、ImplSecure 的环境模型 T10）：它们出现在第 5 问中，但第 6、7 问对它们只能回答 UNKNOWN。（AR-F04 已为每条写明处置，见 [`ar-iii.md`](ar-iii.md) 第 2 节。）

每条资产的完整答案见 `trust-base.json`；下表是第 7 节统计表中的逐条汇总。

## 7. 校验、负向测试与统计（AR20）

- `python3 scripts/ar-graph.py check`：图校验（边类型与端点、语义层字段白名单、原文引用、版本一致、`REFINES` 的 `proved_by` 与陈述、环、未解析名字、强状态资产必须有依赖数据），并核对 `trust-base.json` 与两份报告中的统计表与输入一致。CI 的 asset-registry 作业运行它。
- `python3 scripts/test_ar_graph.py`：未改动的图通过；故意破坏的情形各自被拒绝（语义层给出证明依赖或前提、假设标为已证明、在语义节点上写等级、给证据加升级字段、未知边类型、机器证据中不存在的锚点、端点种类错误、没有证明的精化、精化记在不相干的定理上、条件不是假设、精化成环、版本不符、原文不含引用、重复节点、编号前缀错误、信任项引用不存在的假设、内核已检查却没有依赖数据、定义图中的未解析名字、手改 `trust-base.json`、手改统计表）；性质测试检查第 3 节的不传播规则，包括把本地证据或 CI 证据改为 STALE 后摘要与精化状态随之降级、加入新证据后假设仍为 ASSUMED。
- `python3 scripts/test_ar_check.py`：AR-I 的负向测试，加上 AR-F01、AR-F02 与 `TYPECLASS`、`ref` 的情形。

<!-- BEGIN ar-stats (scripts/ar-graph.py write) -->

| 统计 | 值 |
|---|---|
| 登记条目 | 31 |
| 登记条目所在的模块（不同的 .v 文件） | 31 |
| rocqchk 直接检查的模块 | 30 |
| rocqchk 连同依赖检查的模块 | 1330 |
| 登记条目的证明依赖所及模块（Print All Dependencies） | 353 |
| 有本地机器证据的条目 | 30 |
| 没有本地机器证据的条目（not_run） | 1 |
| 本地证据 FRESH / STALE / UNKNOWN | 30 / 0 / 1 |
| CI 作业记录（ci-runs.json） | 3 |
| 依赖已知 / UNKNOWN 的条目 | 30 / 1 |
| 定义展开图中的名字 | 1724 |
| 陈述展开后没有到达任何语义锚点的条目 | 10 |
| 假设节点（全部 ASSUMED） | 14 |
| 有独立证据的假设 | 7 |
| 节点（按种类） | ARTIFACT 13, ASSET 31, ASSUMPTION 14, CONSTANT 1992, EVIDENCE 33, PREMISE 61 |
| 边（按类型） | ASSUMES_CORRESPONDENCE 23, DEFINED_USING 9858, HAS_CONDITION 15, MODELS 10, PROOF_DEPENDS_ON 990, REFINES 3, REQUIRES_PREMISE 46, SCOPE_LIMITED_BY 4, STATEMENT_DEPENDS_ON 352, SUPPORTED_BY 105, VALID_FOR_VERSION 30 |

| 资产 | 依赖 | 证据新鲜度 | 公理 | 显式前提 | 未证明假设（自身 + 经陈述） | 有独立证据 | UNKNOWN 项 |
|---|---|---|---|---|---|---|---|
| AR-HTTP-0001 | KNOWN（43 个仓库直接依赖） | FRESH | CLOSED | 1 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-HTTP-0002 | KNOWN（12 个仓库直接依赖） | FRESH | CLOSED | 2 | A:O9, A:RFC-FIDELITY | A:RFC-FIDELITY | 2 |
| AR-HTTP-0003 | KNOWN（18 个仓库直接依赖） | FRESH | CLOSED | 2 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-HTTP-0004 | KNOWN（8 个仓库直接依赖） | FRESH | CLOSED | 0 | A:EXTRACTION-TCB, A:RFC-FIDELITY | A:RFC-FIDELITY | 2 |
| AR-PROF-0001 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 0 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-PROF-0002 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 3 | A:OBSERVATION-SOURCE | — | 3 |
| AR-SD-0001 | KNOWN（8 个仓库直接依赖） | FRESH | CLOSED | 3 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 1 |
| AR-SD-0002 | KNOWN（3 个仓库直接依赖） | FRESH | CLOSED | 0 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 1 |
| AR-SD-0003 | KNOWN（14 个仓库直接依赖） | FRESH | CLOSED | 0 | A:CATEGORY-REDUCTION, A:RFC-FIDELITY | A:CATEGORY-REDUCTION, A:RFC-FIDELITY | 1 |
| AR-SD-0004 | KNOWN（23 个仓库直接依赖） | FRESH | CLOSED | 0 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-SD-0005 | KNOWN（21 个仓库直接依赖） | FRESH | CLOSED | 1 | A:RFC-FIDELITY | A:RFC-FIDELITY | 0 |
| AR-DA-0001 | KNOWN（10 个仓库直接依赖） | FRESH | CLOSED | 2 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 1 |
| AR-DA-0002 | KNOWN（22 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-ES-0001 | KNOWN（26 个仓库直接依赖） | FRESH | CLOSED | 2 | — | — | 1 |
| AR-ES-0002 | KNOWN（29 个仓库直接依赖） | FRESH | CLOSED | 3 | — | — | 1 |
| AR-INV-0001 | KNOWN（6 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-PF-0001 | KNOWN（11 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-IL-0001 | KNOWN（11 个仓库直接依赖） | FRESH | CLOSED | 2 | — | — | 1 |
| AR-IL-0002 | KNOWN（32 个仓库直接依赖） | FRESH | CLOSED | 3 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 1 |
| AR-IP-0001 | KNOWN（10 个仓库直接依赖） | FRESH | CLOSED | 0 | — | — | 1 |
| AR-IP-0002 | KNOWN（16 个仓库直接依赖） | FRESH | CLOSED | 3 | — | — | 1 |
| AR-PS-0001 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 3 | — | — | 1 |
| AR-PS-0002 | KNOWN（13 个仓库直接依赖） | FRESH | CLOSED | 3 | A:K3-IS-SMUGGLING | A:K3-IS-SMUGGLING | 1 |
| AR-EV-0001 | KNOWN（21 个仓库直接依赖） | FRESH | CLOSED | 2 | A:PINGORA-SCOPE, A:RFC-FIDELITY | A:PINGORA-SCOPE, A:RFC-FIDELITY | 0 |
| AR-COMP-0001 | KNOWN（28 个仓库直接依赖） | FRESH | CLOSED | 1 | A:RFC-FIDELITY, A:WRITER-CLASS | A:RFC-FIDELITY | 1 |
| AR-COMP-0002 | KNOWN（8 个仓库直接依赖） | FRESH | CLOSED | 1 | A:AP-WRITER-CLASS, A:RFC-FIDELITY | A:AP-WRITER-CLASS, A:RFC-FIDELITY | 0 |
| AR-IMPL-0001 | KNOWN（5 个仓库直接依赖） | FRESH | CLOSED | 0 | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SHIM-LAYOUT, A:NGX-SOURCE-VERSION（另有 1 条未建节点） | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SOURCE-VERSION | 5 |
| AR-IMPL-0002 | KNOWN（62 个仓库直接依赖） | FRESH | CLOSED | 0 | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SHIM-LAYOUT, A:COMPCERT-ABI, A:NGX-CALLEE-CONTRACTS, A:NGX-SOURCE-VERSION | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SOURCE-VERSION | 6 |
| AR-IMPL-0003 | KNOWN（30 个仓库直接依赖） | FRESH | CLOSED | 4 | A:COMPCERT-ABI, A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-CALLEE-CONTRACTS, A:NGX-SHIM-LAYOUT, A:NGX-SOURCE-VERSION, A:RFC-FIDELITY, A:WRITER-CLASS（另有 1 条未建节点） | A:NGX-BRIDGE-SHARED-SOURCE, A:NGX-SOURCE-VERSION, A:RFC-FIDELITY | 8 |
| AR-IMPL-0004 | UNKNOWN | UNKNOWN | UNKNOWN | 0 | A:COMPCERT-ABI, A:NGX-CALLEE-CONTRACTS, A:NGX-SHIM-LAYOUT, A:NGX-SOURCE-VERSION | A:NGX-SOURCE-VERSION | 9 |
| AR-COMP-0003 | KNOWN（19 个仓库直接依赖） | FRESH | CLOSED | 5 | A:RFC-FIDELITY, A:WRITER-CLASS（另有 3 条未建节点） | A:RFC-FIDELITY | 4 |

以上数字由 `python3 scripts/ar-graph.py write` 从登记表与机器证据生成，`ar-graph.py check` 核对；不要手改。

<!-- END ar-stats -->

## 8. 职责边界

- Profile 3.0 负责建模能力、表达能力与实现对应；Profile–ES–SD 负责三套理论之间的语义关系及其证明；AR 只登记成果、依赖、证据与可信边界。
- 语义层的每个节点与边都引用已有文档的原文，校验器核对原文存在；它不建立新的语义关系，不修改任何冻结定义。精化边的状态由已登记定理的证明状态计算，图本身不证明任何东西。
- 本阶段没有新增或改动任何 Rocq 源文件。

## 9. 局限

- 只覆盖已登记的 31 条；语义层只登记了这些结论的陈述实际到达的锚点。
- 定义展开在仓库名字处停止于库名字；库中定义（如 `List`）的语义不进图。
- 陈述到达语义锚点只说明「依赖它」，不说明依赖的方式（例如否定出现与肯定出现不分）。
- `TYPECLASS` 只识别语法上的广义绑定；以普通花括号写的实例参数无法从语法上与普通隐式参数区分。
- VST 单元的依赖、公理与陈述含义都是 UNKNOWN；要消除它需要在 VST 工具链中运行同样的采集。
- CI 记录的新鲜度按作业检查对象中的文件判断；对象之外影响构建的文件（例如工具链）不在其中，工具链以作业所用的 flake 为准。

## 10. 交给下一阶段

1. 在 nginx 单元的 CI 作业中运行 `Print Assumptions` 与依赖采集，消除 `AR-IMPL-0004` 的 UNKNOWN。
2. 为 8 条没有假设节点的信任项补语义记录，或确认它们只是范围说明。
3. 决定是否扩大登记规模；扩大前，语义层的维护方式（谁登记、何时复核）需要先定。

## 11. 后续修正（AR-F03、AR-F04、AR-III）

本文第 0–10 节描述 AR-II 合并时的状态。之后的修正见 [`ar-iii.md`](ar-iii.md)：

- **AR-F03**：`REFINES` 的必要条件改由证明它的登记条目的信任项推出，与边上的 `conditional_on` 比对；删掉条件不再能把精化升级为 PROVED（第 1 节）。
- **AR-F04**：8 条没有假设节点的信任项都有了处置（2 条关联、1 条范围说明、1 条已消除但仍保留、4 条未解决），且校验器核对每条信任项在摘要中恰好出现一次（第 2 节）。
- **AR-III**：证据节点与 `SUPPORTED_BY` 等证据边改由外部证据登记表生成，语义层只保留外部对象、假设与 MODELS / REFINES / ASSUMES_CORRESPONDENCE / VALID_FOR_VERSION。迁移中更正了两处：CI 作业对「被调合同成立」是无关证据，「写出器模型在 `qw_ok` 内」只支持模型层主张。第 6 节例子中 `AR-IMPL-0002` 的「有独立证据」现在是共享源文件（EV-IV 审计 IA-E05）与源码版本（上游源文件哈希与差分测试），上面统计表中的数字已随之重新生成（第 8 节）。
