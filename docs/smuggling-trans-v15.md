# 有限多跳组合（v15，SD121–SD130）

目标：对任意有限长度、严格一对一的转发链，从每段与每个中间跳的局部条件推出端到端的来源、唯一性、语义和生命周期性质。已冻结的定义全部不变，v13 的 `E2EOrigin`、`E2EExclusive`、`SemFull`、`LifeSafe` 原样用于组合后的链。

## 1. 复核问题的处理

| 问题 | 处理 |
| --- | --- |
| SD-R49 `src` 不能直接复合 | 中间跳的提交编号与写方编号是两种身份。桥接关系 `Own H p j` 表示「第 p 个提交由 id 为 j 的写方报文拥有」，只由该跳的结构定义。复合来源先定义为关系 `Path`（`src 0 ∘ Own ∘ src 1 ∘ … ∘ Own ∘ src n`），在证明存在、唯一、单射之后，再导出部分函数 `srcN`（`srcN_path`）。反例 `naive_source_wrong`、`naive_not_sem`：直接复合把提交编号当作写方 id，指错来源，语义也不再成立 |
| SD-R50 执行轨迹单独量化 | `SDTransRun.h2_translation_run`、`h3_translation_run` 只以 `ReachH` 与 `rt_ok` 为前提。后端执行记录由可达性导出（`h2_exec_of_run`、`h3_exec_of_run`），B 跳与记录的选择无关 |
| SD-R51 生命周期组合 | 一条全局轨迹 `gev`。提交事件 `GCommit k p j` 同时带有两种身份。每段的局部轨迹 `local k tr` 是保序投影。中间跳的一次提交在前一段是 `BCommit j`，在后一段是 `ACommit p`，在 `CommitOnce` 成立时只出现一次（`shared_once`）。`chain_e2e` 不要求也不推出 `CommitOnce`（v16 更正） |

## 2. 局部条件（都只涉及一段或一跳）

| 条件 | 内容 | 用于 |
| --- | --- | --- |
| `Segs n` | 每段 `TransSource`、`TransInj` | 来源存在、单射 |
| `Bridges n`（`BridgeSafe`） | 每个中间跳：`HopSI`、`Exclusive`、`WellAnchored` | 提交找得到拥有者（存在）、一个写方只对应一个提交（单射）、拥有者唯一（函数性） |
| `OwnerFaithful n` | 桥接函数就是 `Own`。`owner_fn_faithful`：按锚点查找即可构造 | 函数版 `srcN` |
| `SemSegs n` | 每段 `SemFull` | 语义 |
| `MidSafe k` | 中间跳：写方写入的内容与读方取得的内容满足 `Mid k` | 语义跨跳 |
| `LifeSafe (local k tr)` | 每段的局部生命周期 | 生命周期 |
| `GlobalCoherence` | 每个提交事件的拥有者符合 `Own`（`CommitOwned`），每个开始事件的来源符合 `src`（`StartSourced`）。它不约束事件的个数：既不排除重复，也不要求覆盖结构（v16） | 生命周期与结构对齐 |

这些条件中没有任何一条提到端到端性质。

## 3. 定理（`theories/SDTransMulti.v`）

- **SD123**：`own_exists`（由 `HopSI`）、`own_unique`（由 `WellAnchored`）、`own_excl`（由 `Exclusive`）、`owner_fn_faithful`。
- **SD124**：
  - `path_source`、`path_fun`、`path_inj`：分别给出存在、唯一、单射。
  - `chain_struct`：`srcN n` 满足 v13 的 `TransSource`、`TransInj`。
  - 关系版：`chain_origin_r`、`chain_exclusive_r`。
  - 反例 `bridge_needs_exclusive`：每段都单射，但中间跳不排他时，同一来源到达两个终端写出。
- **SD125–SD126**：组合关系 `RelN n` = `Rel 0 ; Mid 1 ; Rel 1 ; … ; Rel n`。`path_sem` 证明沿每条路径都有相关的内容对；`chain_semfull` 证明 `SemFull (srcN n) (RelN n)`。
- **SD127–SD128**：
  - 投影引理：`local_at_of`、`local_at_to`、`cnt_mono`；以及 `shared_once`。
  - `chain_life`：每个终端提交都有到来源的 `Path`，以及一条逐跳更早的开始与提交链 `Back`。
  - `back_origin`：第 0 跳的来源提交早于终端提交。
- **SD129**：`chain3_e2e`，三跳两段。`toy_chain3` 证明它的前提都可满足：在一个中间跳写方编号与提交顺序相反的模型上，所有前提成立，结论指出终端提交的来源是第 0 跳的第 1 个提交。
- **SD130**：`chain_e2e n`，对任意 n 成立：

  `Segs ∧ Bridges ∧ OwnerFaithful ∧ HopSI(H0) ∧ HopSI(Hn+1) ∧ Exclusive(Hn+1) ∧ SemSegs ∧ MidSafe ∧ LifeSafe(local k) ∧ GlobalCoherence ⇒ E2EOrigin ∧ E2EExclusive ∧ SemFull ∧ 生命周期链`。

  `chain_e2e_0` 说明当 n = 0 时组合来源就是 `src 0`，也就是 v13 的两跳情形。

## 4. 非空实例（SD122，`theories/SDTransRun.v`）

`h2_translation_nonvacuous`、`h3_translation_nonvacuous` 分别取 `H2Run`、`H3Run` 的见证运行，并采用 RFC 后端 `spec_full_mr strict`、报文终点 `me_sp`（`me_sp_faithful`）和非空写出（`qw_bytes_sp_ne`）。在这些运行上，综合定理的全部前提都已证明，A 跳有 2 个提交，B 跳有 2 次写出和 2 条读方报文。

## 5. 覆盖矩阵

| 层次 | 状态 | 位置 |
| --- | --- | --- |
| 单跳结构完整性、来源、排他 | 已证 | v8–v10 |
| 两跳转换（抽象） | 已证 | v13 `SDTrans` |
| H2/H3 → H1 实例（同一次执行，无外部轨迹） | 已证，非空 | v14 `SDTransH23`，v15 `SDTransRun` |
| 任意有限多跳，严格一对一（抽象） | 已证，三跳非空 | v15 `SDTransMulti` |
| 把具体实例接入多跳链（中间跳的 `MidSafe`、全局轨迹） | 未做 | 需要多个组件的联合执行模型 |
| 重试、扇出、合并、取消 | 不在范围内 | 需要放宽 `TransInj` |
| 模型与真实实现的一致性 | 独立证明义务 | `smuggling-trusted-base.md` |

## 6. v15 冻结根

`SDTransMulti.Own`、`BridgeSafe`、`Path`、`srcN`、`RelN`、`MidSafe`、`proj`、`local`、`GlobalCoherence`、`Back`；`SDTransRun.me_sp`。旧哈希不变。

> v16（`smuggling-trans-v16.md`）：`chain_e2e` 不要求也不推出 `CommitOnce`，事件对结构的覆盖由 v16 的 `CommitCover` 补上；具体协议的多跳联合执行见 v16。
