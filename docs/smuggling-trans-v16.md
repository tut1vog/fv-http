# 具体多跳实例化（v16，SD131–SD140）

目标：处理 SD-R52–R54，把 H2/H3 前端、HTTP/1.1 中间节点和 HTTP/1.1 后端放进同一个联合执行模型，并从联合执行推出 v15 的多跳前提。v13–v15 的定义全部不变，旧冻结哈希不变。

## 1. 复核问题的处理

| 问题 | 处理 |
| --- | --- |
| SD-R52 `CommitOnce` 不在 `GlobalCoherence` 中 | 属实。v15 的 `chain_e2e` 既不要求也不推出 `CommitOnce`；`shared_once` 的唯一性结论以 `CommitOnce` 为前提。v15 文档相应措辞已更正。v16 把它列为单独的契约，并给出反例 `coherence_not_once`：`GlobalCoherence`、两段 `LifeSafe`、`CommitCover` 都成立，但同一提交出现两次 |
| SD-R53 只有「事件 ⇒ 结构」 | 新契约 `CommitCover H tr n`：结构模型中每一跳的每个提交都有提交事件。反例 `coherence_not_cover`：空轨迹满足 `GlobalCoherence`、`LifeSafe` 和 `CommitOnce`，但不覆盖结构。适用的执行前缀写在定理里：轨迹是 `ktrace o h K`，即联合执行 `h ++ [K]` 的轨迹；各跳都在同一个终态 `K` 上读取 |
| SD-R54 具体协议未接入多跳 | 新的联合执行模型 `KStep`（SD134），H2→H1→H1 与 H3→H1→H1 综合定理（SD138、SD139），两个非空联合实例（SD140） |

## 2. 定理

- **SD131–SD133**（`SDTransStrong.v`）：
  - 定义 `CommitCover`，以及可计算的检查 `onceb`（`onceb_sound`）。
  - 反例 `coherence_not_cover`、`coherence_not_once`。
  - `chain_e2e_strong`：在 `chain_e2e` 的前提上加入 `CommitOnce ∧ CommitCover`，推出每一跳的每个结构提交恰有一个事件，且其拥有者符合 `Own`（`commit_exact`）；推出每个终端提交的来源提交事件唯一。`toy_strong` 证明前提可满足。
- **SD134–SD137**（`SDTransJoint.v`）：
  - `KStep` 有三种步骤：前端步骤且中间节点不提交（`KF`）；前端步骤且中间节点提交 `q`，并在同一步把 `fwd q` 写到第 2 跳（`KW`）；第 2 跳读方步骤（`KB`）。
  - `kfront`、`kinv`：联合执行的前端部分就是前端的执行；第 2 跳的写出等于 `map fwd`（中间节点提交）。
  - `joint_trace`：从联合执行推出两段的 `LifeSafe`、各事件的身份、每个提交都有事件，以及 `CommitOnce`。
  - `h1_bridge`、`h1_owner`：由中间节点的执行推出 `BridgeSafe` 与 `OwnerFaithful`（拥有者关系是恒等，`idown`）。
  - `joint_seg`：第 1→2 段的 `TransSource`、`TransInj`、第 2 跳的 `HopSI`、`Exclusive`、`SemFull`，以及中间节点的 `MidSafe`（关系 `MidR`）。
- **SD138–SD139**（`SDTransJointH.v`）：`h2_joint_e2e`、`h3_joint_e2e`。形式为

  `ReachH KStep K h ∧ 局部契约 ∧ 配置 ⇒ BridgeSafe ∧ OwnerFaithful ∧ MidSafe ∧ GlobalCoherence ∧ CommitOnce ∧ CommitCover ∧ LifeSafe×2 ∧ E2E3`，

  其中 `E2E3` 是 `E2EOrigin ∧ E2EExclusive ∧ SemFull ∧` 每个结构提交恰有一个事件 `∧` 生命周期链（`three_hop` 由 `chain_e2e_strong` 在 n = 1 时得到）。前端历史与两条后端记录都由联合执行存在性地导出。
- **SD140**：`lift` 把前端执行提升为联合执行。`h2_joint_nonvacuous`、`h3_joint_nonvacuous` 取 `H2Run`、`H3Run` 的运行，中间节点为 nginx（`ChainTrace.fwd_of`），第 2 跳为 RFC 后端 `spec_full_mr strict`（`me_sp_faithful_ok`），然后后端读两次。在这两个实例中，三跳各有 2 个提交，所有前提都成立。

## 3. 前提：哪些已推出，哪些仍需外部提供

| 前提 | v15 | v16 |
| --- | --- | --- |
| 第 1 跳的 `BridgeSafe`、`OwnerFaithful` | 假设 | 由中间节点执行推出（`h1_bridge`、`h1_owner`） |
| 第 1 跳的 `MidSafe` | 假设 | 推出（`joint_seg`，关系 `MidR`） |
| `Segs`、`SemSegs` | 假设 | 第 0 段由 v14 推出，第 1 段由 `joint_seg` 推出 |
| `GlobalCoherence`、`CommitOnce`、`CommitCover`、两段 `LifeSafe` | 假设 | 由联合执行推出 |
| 读方契约：两跳各自的 `faithful_tr`、`accept_stable`、`MsgFaithful`，以及写出非空 | 假设 | 仍需外部提供；实例中由 `spec_full_*` 和 `me_sp_*` 给出 |
| 配置：`Hhost`、`Hpart`、`rt_ok` | 假设 | 仍需外部提供；实例中由计算给出 |
| 中间节点行为：一对一、立即转发 `fwd q`，写出满足 `P3` | 无 | 这是模型选择（`KW`）。`P3 (fwd q)` 是写出步骤的条件，实例中由 `fwd_of_ok` 给出 |
| 模型与真实实现一致 | 独立义务 | 不变，见 `smuggling-trusted-base.md` |

## 4. 覆盖矩阵

| 层次 | 状态 | 位置 |
| --- | --- | --- |
| 两跳转换（抽象） | 已证 | v13 |
| H2/H3 → H1 实例 | 已证，非空 | v14、v15 |
| 任意有限多跳（抽象），含事件 ⇔ 结构 | 已证 | v15，v16 `SDTransStrong` |
| H2/H3 → H1 → H1 联合执行 | 已证，非空 | v16 `SDTransJoint`、`SDTransJointH` |
| 多于一个 H1 中间节点的具体链 | 未做 | 只需重复 `KStep` 的构造 |
| 重试、扇出、合并、取消、中间节点拒绝 | 不在范围内 | 需要放宽 `TransInj`，并为 `KW` 增加拒绝路径 |

## 5. v16 冻结根

`SDTransStrong.CommitCover`；`SDTransJoint.KStep`、`kev`、`ktrace`、`MidR`、`RelF`、`idown`；`SDTransJointH.E2E3`。旧哈希不变。

> v17（`smuggling-sem-v17.md`）：`RelF` 是 `fwd` 的函数图，`SemFull … (RelN …)` 不蕴含独立策略（`const_fwd_violates`）；最终读方提交的策略完整性见 v17。
