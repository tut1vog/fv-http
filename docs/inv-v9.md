# INV-IX：含终止原因的联合不变量（INV81–INV90）

INV-VIII（[`inv-v8.md`](inv-v8.md)）在 ES-VI-A 的多路复用模型上建立了 `MInv`。本轮在 ES-VI-B 的终止模型（[`execution-semantics-v20.md`](execution-semantics-v20.md)，`theories/ESMuxTerm.v`）上建立联合不变量 `TInv`。它包含核心的 `MInv`、终止原因、GOAWAY 记录与排空状态，在每类事件下保持，并接入 ES200。

新文件：`theories/INVMuxTerm.v`。INV01–INV80 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV81 定义 | `TInv` 有七项：<br>1. 核心满足 `MInv`；<br>2. 连接信息与槽位一一对应；<br>3. 原因表中的键都是已重置的流；<br>4. 每个 GOAWAY 记录指向已有槽位，在当前代次上时连接处于排空，且界不低于当前排空界；<br>5. 每个排空界都有对应的 GOAWAY 记录；<br>6. 界之上的流都在终态；<br>7. 同一（槽位，代次）的界按记录顺序不增 | `INVMuxTerm.TInv`、`INVMuxTerm.tinv_init` |
| INV82 本地重置保持归属 | 流键表与所有者表不变；目标流变为 `SRst`，原因为 `RLocal`；其他流的状态不变；其他提交的状态不变 | `INVMuxTerm.rst_owned` |
| INV83 远端重置保持归属 | 同上，原因为 `RRemote rf` | `INVMuxTerm.rst_owned` |
| INV84 单流重置不误伤 | 重置只改变目标流；GOAWAY 只改变界之上的流 | `INVMuxTerm.rst_owned`、`INVMuxTerm.goaway_owned` |
| INV85 GOAWAY 界单调 | 记录中同一（槽位，代次）的界不增 | `INVMuxTerm.gaway_mono`、`INVMuxTerm.GMono` |
| INV86 排空中身份稳定 | GOAWAY 不改变流键表与所有者表；界内的流状态不变 | `INVMuxTerm.goaway_owned` |
| INV87 完成不丢失 | 证据为 `EDone` 的提交在之后每一步都保持 `EDone` | `INVMuxTerm.done_stays`、`INVMuxTerm.jadv_done` |
| INV88 在途事件不交付 | 在途帧不改变核心、原因与 GOAWAY 记录，不带核心标签，不改变证据 | `ESMuxTerm.late_no_delivery`、`INVMuxTerm.late_evid`、`ESMuxTermMain.late_run` |
| INV89 任意有限交错执行 | `TInv` 是不变量，沿任意有限执行保持 | `INVMuxTerm.tinv_step`、`INVMuxTerm.tinv`、`INVMuxTerm.tinv_run` |
| INV90 接入 ES200 | ES200 的第一项是 `TInv`，第二项是 ES190 在核心上的全部结论 | `ESMuxTermMain.es200` |

## 1. 不变量的形状

`TInv` 是一个直接的归纳不变量，按事件分四种情况证明保持：
- 核心事件：`tinv_core_step`；
- 单步重置与断开：`tinv_rst_step`；
- GOAWAY：`tinv_goaway_step`；
- 在途帧：`tinv_late_step`。

核心部分复用 INV-VIII 的 `minv_step` 与 `minv_run`，没有对核心重新做归纳。

证明中用到的关键事实：
- 一串重置只把非终态的流变为 `SRst`，不创建流，不改变终态的流（`rst_run`）；
- 槽位的代次只在 `MOpen` 时增加（`mstep_slots`）；
- 新流只能由 `MStart` 在存活槽位的当前代次上创建（`created`），而排空中的连接不允许 `MStart`。

所以第 6 项（界之上的流都在终态）在之后的执行中一直成立。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `tinv_core_step` | `INVMux.minv_step`、`mstep_slots`、`created`、`INVMux.no_revival` 的单步形式 |
| `tinv_rst_step`、`tinv_goaway_step` | `rst_run`、`run_resets_keys`、`run_resets_proj`、`ESMuxTerm.run_resets_slots` |
| `rst_owned` | `INVMux.step_local`、`INVMux.local_isolated`、`ESMux.local_shape` |
| `goaway_owned` | `INVMux.run_local`、`run_resets_proj`、`tinv_goaway_step` |
| `done_stays` | `ESMuxTerm.tstep_core`、`INVMux.mstat_run`、`evid_done` |
| `evid_unproc_sound` | `INVMux.sfind_in`、`ti_excl`、`ti_why` |
| `evid_possible_open` | `INVMux.key_unique`、`INVMux.owner_unique`、`refused_rst` |

## 3. 限制

- 证据的可靠性依赖合同 `Honest`；不变量本身不依赖任何合同。
- 只有安全性；没有公平性与活性。
- 只在抽象模型上；在途帧对连接级状态的影响只是一个计数。
