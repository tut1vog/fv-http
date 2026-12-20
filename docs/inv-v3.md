# INV-III：事件对应与观察迁移（INV21–INV30）

INV-II（[`inv-v2.md`](inv-v2.md)）处理状态不变量在多个模型之间的组合。本轮处理两类状态不变量表达不了或表达得不自然的性质：两类事件之间的对应（每个响应属于唯一的请求，一个请求至多一个最终响应），以及事件迹上的性质沿模拟的迁移。目标用例是 ES-V-E（[`execution-semantics-v14.md`](execution-semantics-v14.md)）。

新文件：`theories/INVEvent.v`（只依赖 Stdlib 与 `INVCore`）、`theories/INVRetry.v`（重试模型接入）。`INVCompose.kind` 增加两个类别 `KExec`、`KSem`（INV21）。`INVCore` 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV21 分类修正 | 执行合法（`KExec`）、语义一致（`KSem`）、SD 边界安全（`KBound`）分开。ES-V-D 的 `ULocal`（每条存活连接是合法的连接执行）从 `KBound` 改为 `KExec`；真正的边界安全 `USD`（即 `unify_sd` 的结论）单独登记为 `KBound`，需要报文合同；提交读到的请求与转发请求相关登记为 `KSem` | `INVCompose.kind`、`ESUnify.UClasses`、`ESUnify.unify_classes`、`ESUnify.unify_kinds_apart` |
| INV22 事件对应 | 一个事件对应列表中唯一的事件 `Owned`；每个都对应 `AllOwned`；没有事件被对应两次 `AtMostOnce` | `INVEvent.Owned`、`INVEvent.AllOwned`、`INVEvent.AtMostOnce` |
| INV23 匹配 | 已匹配、待匹配、部分匹配；空的响应列表与任何请求列表部分匹配（有限前缀不要求响应） | `INVEvent.Matched`、`INVEvent.Pending`、`INVEvent.PartialMatch`、`INVEvent.prefix_vacuous` |
| INV24 义务 | 一个义务在有限前缀上是已匹配、已终止或未完成三者之一 | `INVEvent.Terminated`、`INVEvent.Open`、`INVEvent.obligation_cases` |
| INV25 扩展下的稳定 | 已匹配对历史扩展单调；新事件不与旧事件相关时唯一归属与部分匹配保持；否则唯一性可以失去 | `INVEvent.matched_mono`、`INVEvent.owned_mono`、`INVEvent.partial_snoc`、`INVEvent.owned_unstable` |
| INV26 观察模拟 | 每个具体步骤由一段抽象步骤匹配，两边观察相同（不可见步骤观察为空）；每个具体历史有观察迹相同的抽象历史 | `INVEvent.ObsFwdSim`、`INVEvent.obs_trace_sim`、`INVEvent.obsfwdsim_star` |
| INV27 迹性质迁移 | 抽象系统上证明的观察迹性质在具体系统上成立，不对具体系统做任何假设；只保持状态的模拟不迁移迹性质 | `INVEvent.trace_transfer`、`INVEvent.trace_transfer_rel`、`INVEvent.state_sim_not_trace`、`INVEvent.inv_map` |
| INV28 重试模型接入 | `RStep`、`ZStep` 写成迁移系统；历史授权等价于逐步授权；已有的提交唯一性与安全重试证明作为局部义务复用 | `INVRetry.rauth_reach`、`INVRetry.safe_ind`、`INVRetry.safe_logical_amo_inv`、`INVRetry.zinv_ind`、`INVRetry.z_safe_inv` |
| INV29 ES-V-E 上的使用 | 交付是请求上的部分匹配；隐藏响应步骤的观察模拟把请求方向的结论带到新模型 | 第 5 节 |
| INV30 汇总 | 依赖、复用、限制与反例 | 第 6–8 节 |

## 1. INV21：分类修正

INV-II 把 `ESUnify.ULocal` 登记为边界 `KBound`。`ULocal` 说的是每条存活连接的状态由一段合法的 `CompTrace` 执行到达，这是执行合法，不是边界安全：合法执行仍可以违反 SD 边界（读方不满足合同时）。修正：

| 类别 | 含义 | ES-V-D 的成员 |
| --- | --- | --- |
| `KExec` 执行合法 | 状态由合法执行到达 | `ESUnify.ULocal` |
| `KSem` 语义一致 | 提交读到的请求与转发的请求相关（`R`） | `ESUnify.USem` |
| `KBound` 边界安全 | SD 意义下不走私 | `ESUnify.USD`（`ESUnify.unify_sd` 的结论，需要 `MsgFaithful` 与非空写出） |

`ESUnify.unify_classes` 现在需要报文合同作为节假设（因为 `USD` 需要）。`ESUnify.unify_kinds_apart`：三类各有一个成员。[`inv-v2.md`](inv-v2.md) 第 2 节表格中的 `KBound` 一行已按此修正。

## 2. INV22–INV25：事件对应

`INVEvent` 的 `Corr` 节对两类事件 `X`（请求）、`Y`（响应）与关系 `rel` 给出定义。`Owned xs y`：`xs` 中恰有一个 `x` 与 `y` 相关。`AtMostOnce ys`：同一个 `x` 不与 `ys` 中两个不同位置的事件相关。`PartialMatch xs ys := AllOwned xs ys ∧ AtMostOnce ys`：每个响应有唯一的请求，没有请求被回答两次，但允许请求没有响应。

稳定性：`INVEvent.partial_snoc`：追加一个事件，它有唯一归属并且与已有事件不共享请求，则部分匹配保持。`INVEvent.owned_unstable`：关系允许后来的请求也与旧响应相关时，唯一归属在追加请求后失去，所以稳定性的条件是必要的。

## 3. INV26–INV27：观察模拟与迹迁移

`INVEvent.ObsFwdSim`：初态对应；每个具体步骤（在可达抽象状态上）由一段抽象步骤 `StarT` 匹配，两段的观察投影 `proj` 相同。这比 `INVCore.FwdSimStar` 多要求观察相同（`INVEvent.obsfwdsim_star`：它蕴含 `FwdSimStar`）。

`INVEvent.obs_trace_sim`：每个具体历史都有一个抽象历史，两者观察迹相同。`INVEvent.trace_transfer`：抽象系统上每个历史的观察迹满足 `Phi`，则具体系统上也满足；条件只有 `ObsFwdSim`，不假设具体系统的任何不变量。

必要性：`INVEvent.state_sim_not_trace`。两个计数器从 0 走到 2，状态完全相同，一个依次标记 2、1，另一个依次标记 1、2。恒等关系是 `FwdSim`（状态相同），抽象系统上“第一个观察不是 1”成立，具体系统上不成立。状态一致而迹不同（ES19 的现象）说明迹性质必须用保持观察的模拟迁移。

`INVEvent.inv_map`：可达状态的映射保持可达，则不变量沿映射迁移。INV28 用它把具体重试模型的性质归到抽象模型。

## 4. INV28：重试模型接入

| 模型 | 接入 | 复用的证明 | 新写的部分 |
| --- | --- | --- | --- |
| `ESRetry.RStep` | `INVRetry.rrun_reach`、`INVRetry.reach_rrun`：`RRun` 就是从 `rinit` 的 `Reach` | — | 无 |
| `ESRetry.RInv` | `INVRetry.rinv_ind` | `ESRetry.rinv_init`、`ESRetry.rinv_step` | 无 |
| 历史授权 | `INVRetry.RAuthStep`：每步重试被 `SafeRetry` 允许；`INVRetry.rauth_reach`：经 `RAuthStep` 可达 ⇔ 有满足 `Authorized` 的 `RRun` 历史 | `ESRetry.authorized_snoc` | 等价证明 |
| 逻辑至多一次 | `INVRetry.safe_ind`：`RInv ∧ SafeInv` 在 `RAuthStep` 上归纳；`INVRetry.safe_logical_amo_inv` | `ESRetry.safeinv_step`、`ESRetry.attempt_amo_eq`（提交唯一性） | 桥接 `INVRetry.safe_bridge` |
| 提交日志 | `INVRetry.rk_trace`：`rk` 恰是 `RBack` 事件的观察迹，重试是不产生观察的步骤 | — | 无 |
| `ESRetryConc.ZStep` | `INVRetry.zrun_reach`、`INVRetry.zinv_ind`（读方合同下） | `ESRetryConc.zinv_init`、`ESRetryConc.zinv_step` | 无 |
| 具体模型的安全 | `INVRetry.z_abs_reach`：`abs` 把经授权可达的具体状态映到经授权可达的抽象状态；`INVRetry.z_safe_inv`：`ZLogicalAMO` 是 `ZAuthStep` 的不变量 | `ESRetryConc.es_z_auth`、`ESRetryConc.zlogical_iff`、`INVEvent.inv_map` | 无 |

`INVRetry.safe_logical_amo_run` 由框架重新得到 `ESRetry.es_safe_logical_amo`。

## 5. INV29：在 ES-V-E 上的使用

| 结论 | INV 定理 | 说明 |
| --- | --- | --- |
| `ESResp.resp_owned` | `INVEvent.AllOwned` | 每个交付对应唯一的派发请求，且该请求由交付目标客户端发出 |
| `ESResp.resp_amo_final` | `INVEvent.AtMostOnce` | 一个请求至多一个最终响应 |
| `ESResp.resp_partial` | `INVEvent.PartialMatch` | 最终响应是请求上的部分匹配，允许未完成的请求 |
| `ESResp.resp_completed_stable` | INV25 | 已完成的交换在历史扩展下保持完成 |
| `ESResp.resp_proj`、`ESResp.resp_trace` | `INVEvent.ObsFwdSim`、`INVEvent.trace_transfer` | 隐藏响应步骤，请求方向的事件迹性质迁移到新模型 |
| `ImplRRCorr.rr_corr_partial` | `INVEvent.PartialMatch` | ImplRR 的交付是同一种对应 |

## 6. INV30：依赖与复用

| 新结论 | 依赖 |
| --- | --- |
| `INVEvent` 全部 | `INVCore.HReach`、`INVCore.Reach`、`INVCore.FwdSimStar` |
| `INVRetry.safe_logical_amo_inv` | `INVCore.ind_invariant`、`ESRetry` 的一步引理 |
| `INVRetry.z_safe_inv` | `INVRetry.safe_logical_amo_inv`、`INVEvent.inv_map`、`ESRetryConc.es_z_auth` |
| `ESResp.resp_trace` | `INVEvent.trace_transfer`、`ESResp.resp_proj` |
| `ESResp.resp_partial` | `ESResp.resp_owned`、`ESResp.resp_final_unique` |

依赖无环：`INVCore` → `INVEvent` → `INVRetry`、`ESResp`。

## 7. INV30：反例

| 实例 | 说明 |
| --- | --- |
| `INVEvent.owned_unstable` | 新请求与旧响应相关时，唯一归属不稳定 |
| `INVEvent.state_sim_not_trace` | 状态模拟不迁移迹性质 |
| `ESRespWitness.resp_cross_slot` | 单个（槽位，代次）上的交付顺序不推出客户端收到的顺序 |
| `ESRespWitness.resp_multi` | 释放连接不等于完成响应；有限前缀可以有未完成的请求 |

## 8. 可信基与限制

**可信基。** `INVCore`、`INVCompose`、`INVEvent` 只依赖 Stdlib（后两者另依赖 `INVCore`）；`INVRetry` 依赖 ES 的重试模型；全部结论在 `Print Assumptions` 下闭合（`scripts/check-inv.sh`）。INV 文件的节变量与假设中不出现 `Invariant`、`FwdSim`、`Sim` 等词。`INVRetry.zinv_ind`、`INVRetry.z_safe_inv` 依赖读方合同（`faithful_tr`、`accept_stable`）。

**限制。**

1. 只有安全性：对应是有限前缀上的部分匹配，没有“每个请求最终得到响应”的活性与公平性。
2. 观察模拟只有前向形式；没有反向模拟与双模拟。
3. 观察投影需要逐个模型给出；框架不判断两个观察的选择是否合理。
4. ES 模型中仍未接入框架的：中止与关闭（`ESAbort`、`ESClose`）、观察决定（`ESObs`、`ESObsDec`）。
