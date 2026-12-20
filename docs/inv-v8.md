# INV-VIII：多流联合不变量（INV71–INV80）

INV-VII（[`inv-v7.md`](inv-v7.md)）在 HTTP/1.1 的联合轨迹上建立了提交的六状态生命周期。本轮在 ES-VI-A 的抽象多路复用模型（[`execution-semantics-v19.md`](execution-semantics-v19.md)，`theories/ESMux.v`）上建立多流联合不变量 `MInv`，证明它在初态成立、在每类事件下保持、在任意有限交错执行上成立，并接入 ES190。提交的状态复用 INV-VII 的 `INVJoint.jst` 与顺序 `INVJoint.jadv`，没有新建状态顺序。

新文件：`theories/INVMux.v`。INV01–INV70 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV71 定义 | `MInv`：流键唯一；每个提交至多一个流，流的所有者是已有的提交；流键指向已有槽位，代次不超过槽位的代次，在当前代次上 Stream ID 已经分配；旧代次或已关闭连接上的流在终态；存活连接上活跃流不超过 `lim` | `INVMux.MInv` |
| INV72 初态 | 初态满足 `MInv` | `INVMux.minv_init` |
| INV73 开流保持身份唯一 | 开流使用新键（当前代次上下一个奇数 Stream ID）与一个还没有流的提交；每一步保持 `MInv` | `INVMux.start_fresh`、`INVMux.minv_step` |
| INV74 流内事件合法 | 一步只能以合法的 `lstep` 迁移或创建改变一个流的状态；每个提交的状态（`mstat`，取值于 `INVJoint.jst`）按 `jadv` 推进 | `INVMux.step_local`、`INVMux.mstat_adv`、`INVMux.lstep_adv` |
| INV75 流间归属隔离 | 一个流级事件不改变其他提交的状态；每个交付交给发出所有者的客户端，所有者的流在存活连接上、非终态 | `INVMux.local_isolated`、`INVMux.delivery_owner` |
| INV76 乱序完成保持归属 | 最终响应被交付当且仅当其所有者变为完成，与其他流的事件顺序无关；不同流的流级事件、开流与不结束流的事件可以交换，标签不变 | `INVMux.final_iff`、`INVMux.final_count`、`ESMux.local_commute`、`INVMux.start_commute` |
| INV77 关闭的流不可复活 | 终态的流在之后任何执行中没有影响、状态不变；提交的完成与终止保持 | `INVMux.no_revival`、`INVJoint.jadv_terminal` |
| INV78 代际隔离 | 每个影响都在存活连接的当前代次上；旧代次上的流都在终态 | `INVMux.fx_current`、`INVMux.old_terminal` |
| INV79 任意有限交错执行 | `MInv` 是不变量；沿任意有限执行保持，单流投影是合法生命周期运行，提交状态单调，最终响应至多一次 | `INVMux.minv`、`INVMux.minv_run`、`INVMux.run_local`、`INVMux.mstat_run`、`INVMux.final_count` |
| INV80 接入 ES190 | ES190 的第一项就是 `MInv` | `ESMuxMain.es190_mux` |

## 1. 不变量的形状

`MInv` 是一个直接的归纳不变量：六个分量在 `minv_step` 中对七类事件逐一证明，不依赖其他模型的不变量。与 INV-VII 不同（那里 `JInv` 在可达状态上由已有的 `ESResp.VInv`、`ESBytes.BInv` 推出），这里没有可复用的下层不变量，所以是独立的归纳证明。

连接级共享状态显式出现在不变量中：分量 4 约束 Stream ID 计数 `snext`（当前代次上的 Stream ID 都小于 `2 * snext + 1`），分量 6 约束活跃流数。开流的新鲜性（`start_fresh`）由分量 4 推出；关闭与重开后的隔离由分量 5 推出。

提交的状态 `mstat`：未提交为 `JNone`；已提交但没有流为 `JQueued`；有流时，打开与半关闭为 `JWait`，部分为 `JPart`，完成为 `JDone`，重置为 `JTerm`。这与 HTTP/1.1 的 `ESJoint.jstat` 取值于同一个类型，按同一个顺序推进，是 ES-VI-E 的跨协议映射的准备。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `minv_step` | `ESMux.local_shape`、`ESMux.act_on_key`、`ESMux.act_on_sub`、`ESMux.terminal_no_step` |
| `step_local`、`run_local` | `minv_step`、`ESMux.find_upd_same`、`ESMux.find_upd_other` |
| `mstat_adv`、`mstat_run` | `INVJoint.jadv`、`INVJoint.jadv_trans` |
| `final_iff`、`final_count` | `delivery_owner`、`local_isolated`、`owner_unique`、`key_unique` |
| `start_commute` | `start_fresh`、`ESMux.find_app_some` |

## 3. 限制

- 只在抽象多路复用模型上；没有帧、流量控制与 GOAWAY。
- 归属是流表查出的所有者；没有后端生成关系（见 v19 第 1 节）。
- 只有安全性；没有公平性与活性。
