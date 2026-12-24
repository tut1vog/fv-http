# AR 维护流程（AR-F13）

AR v1.0 冻结后（[`ar-final.md`](ar-final.md) 第 12 节），登记靠下面的流程维护。每一步都有一条检查兜底：漏做时 `scripts/pr-check.py` 会报告失败（FAIL）或要求复核（REVIEW），GitHub 上的检查会失败。日常的完整检查是 `make check-ar`。

## 1. 新增资产

1. `python3 scripts/ar-new.py Module.name --id AR-<线>-<四位序号> --line <线>` 生成骨架：身份、源码位置与陈述从源码读出，其余都是 UNKNOWN。
2. 填写信任项：每条前提分类（模型假设、实现对应、外部证据等），实现对应、外部证据、范围与义务类必须写 `disposition`（LINKED、SCOPE_NOTE、DISCHARGED、UNRESOLVED），LINKED 的项指向 `registry/graph/semantic.json` 中的假设节点（ar-check：AR-F04）。
3. 本地有 Rocq 工具链时运行 `python3 scripts/ar-collect.py` 采集编译、`rocqchk` 与 `Print Assumptions`；VST 单元只能引用 CI 作业（第 2 节）。没有机器证据的维度保持 UNKNOWN 或 NOT_RUN。
4. `python3 scripts/ar-graph.py write` 重建 `trust-base.json`（它同时改写的 `ar-i.md`、`ar-ii.md` 统计区域不提交，见第 6 步）；若该资产证明了一条精化边，边的必要条件由它的信任项推出（AR-F03）。
5. 如果它属于四类结论之一，在 `registry/conclusions.json` 中新增或扩充记录；不要写级别（K01）。
6. 运行 `make check-ar`（它先运行 `entry-docs.py generate`，重新生成派生区域与入口数目）。入口片段中的数目是占位符（`{{ar.assets}}` 等，见 [`entry/README.md`](entry/README.md)），不用改；生成的区域不提交，提交前用 `python3 scripts/entry-docs.py reset --base origin/main` 恢复（D01、W01）。

兜底：G01（校验器错误）、J01（假设没有主张）、J04（实现范围资产没有一致性记录）、D01、W01。

## 2. 更新证据

- **CI 作业。** 改动了 nginx 单元检查对象（`units.tsv` 为该单元列出的文件与构建工具）的 PR 合并后，必须接着提交一个 PR，登记 main 上那次成功的 `nginx-unit` 作业（VST 不在 PR 上运行，见 [CI 第 10 节](ci.md)）：`python3 scripts/ar-ci.py add <作业号> --nginx-unit <单元>`；把 `registry/assets.json` 中该资产 compile 证据的 `job_id`、`commit`、`url`、`object` 改指新作业；在 `registry/evidence/external.json` 新增一条编号由 AREV、CI 与作业号连成的记录（VALID，形如 AREV-CI-156577137887），把原记录经 EXPIRED 转为 SUPERSEDED 并写 `superseded_by`；对这条新记录运行 `python3 scripts/ar-evidence.py pin`。入口文档中的证据数由占位符生成，不用改。登记之前 G01（STALE）与 J02 失败，之后的 PR、合入与全量运行因此为红。
- **外部证据。** 新证据写入 `external.json` 后运行 `ar-evidence.py pin <编号>` 填入内容指纹，生成表在合并后由 main 重写（`entry-docs.py generate`），PR 不提交。证据不再成立时只改生命周期并在 `history` 中写原因，不删除记录（C14、I06）。
- **本地机器证据。** 改动 Rocq 源文件后运行 `ar-collect.py` 重新采集；CI 中 `ar-collect.py --check` 核对。

## 3. 复核语义关系

- **信任项的处置。** 由 UNRESOLVED 改为 LINKED 或 DISCHARGED 时，写明依据；PR 报告中为 REVIEW（C04）。
- **条件。** 派生主张的条件只能在有依据时离开：把条件移到 `discharged`，写 `by` 与 `basis`（AR-F07、AR-F15）。`by` 必须是当前 SUPPORTED 的主张：假设节点由它自己的主张消除；自由文本条件要求依据主张在 `establishes` 中写明这条条件，否则只算待复核，条件仍然计入；跨层派生只能由实现层或系统层主张消除。直接删除为 C16 FAIL；新增条件为 C17 REVIEW。
- **冲突解释。** 冲突记录的读法不决定状态；`ar-evidence.py` 警告读法与当前计算不符时（G06），复核解释或更新读法（AR-F05）。
- **结论记录。** 依据的精化边或主张变化时，`ar-final.py conclusions` 显示新的级别；依据被反驳时为 K03 REVIEW。

## 4. 每个研究阶段结束时

1. `python3 scripts/ar-delta.py report --base origin/main` 查看本阶段的可信度变化；FAIL 必须修正，REVIEW 在 PR 描述中说明。
2. 新的核心结论若属于四类之一，登记到 `conclusions.json`。
3. 按项目规则在同一 PR 中更新入口文档片段（`docs/entry/*.md`），`python3 scripts/entry-docs.py check-pr --base origin/main` 通过。

## 5. 版本迁移

- **登记文件。** 改变某个登记文件的结构时提升它的 schema 版本，同时更新 `registry/interface.json` 的 `files`；这属于不兼容变化，需要提升接口主版本并在 [`ar-interface.md`](ar-interface.md) 写迁移（I04、I05）。
- **工具链。** Rocq、VST 或 CompCert 升级后，原有机器证据的输入指纹改变而成为 STALE（AR-F02）；重新采集或登记新作业，旧记录转为 SUPERSEDED。
- **纳入新的机器信息。** 例如让 `ar-ci.py` 从 nginx-unit 作业的产物读取 `audit.out`，作为 `AR-IMPL-0004` 公理维度的 CI 证据（[`ar-final.md`](ar-final.md) 第 6 节）。这是新增能力，不改变已有状态值的含义，不需要新主版本；但相关状态升级会在 PR 报告中出现（C02），须经审查。

## 5a. 编号调整

编号不删除、不复用、不改绑（AR-F16）。确需调整时，在同一 PR 中向 `registry/id-migrations.json` 追加记录：停用为 RETIRED，改名为 RENAMED（写 `to`），对象改变为 REBOUND（写原因）。删去资产中间的一条信任项会使后面的信任项位置前移：为消失的最后一个位置写 RETIRED，为前移的每个位置写 REBOUND，或者把该信任项保留并把处置改为 DISCHARGED。`python3 scripts/ar-final.py compat --base origin/main` 预先检查。

## 6. 检查一览

| 检查 | 命令 | 失败时 |
|---|---|---|
| 登记与证明状态 | `python3 scripts/ar-check.py` | 修正登记或补机器证据 |
| 依赖图 | `python3 scripts/ar-graph.py check` | `ar-graph.py write`（`trust-base.json`；统计区域不提交）或修正语义层 |
| 证据登记 | `python3 scripts/ar-evidence.py check` | 修正证据、关系、生命周期或消除记录 |
| 全局一致性 | `python3 scripts/ar-delta.py check` | 见规则编号（[`ar-iv.md`](ar-iv.md) 第 1 节） |
| 变化门禁 | `python3 scripts/ar-delta.py report --base origin/main --gate` | 见规则编号（[`ar-iv.md`](ar-iv.md)、[`ar-final.md`](ar-final.md) 第 1 节） |
| 联合审计与接口 | `python3 scripts/ar-final.py check`、`compat --base origin/main` | 见 J、K、I、W 规则（[`ar-final.md`](ar-final.md)） |
