# INV-X：流量控制联合不变量（INV91–INV100）

INV-IX（[`inv-v9.md`](inv-v9.md)）在终止模型上建立了 `TInv`。本轮在 ES-VI-C 的流量控制模型（[`execution-semantics-v21.md`](execution-semantics-v21.md)，`theories/ESFlow.v`）上建立资源不变量 `FInv`，证明它在初态成立、在七类事件下保持、在任意有限执行上成立，并接入 ES210 与 ES200。

新文件：`theories/INVFlow.v`；命名结论在 `theories/ESFlowMain.v`。INV01–INV90 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV91 定义 | `FInv` 有五项：<br>1. 基础状态满足 `TInv`；<br>2. 每个槽位一条流量控制记录；<br>3. 流窗口表的键恰是核心的流键，顺序相同；<br>4. 每个槽位满足 `SlotOK`；<br>5. 所有流窗口不超过 2^31−1。<br>`SlotOK` 包括：关闭的槽位是初始记录；连接与初始窗口的记账；当前连接上每个流的记账；取值范围；在途帧与更新都指向当前连接上的流 | `INVFlow.FInv`、`INVFlow.SlotOK`、`INVFlow.StrEq`、`INVFlow.finv_init` |
| INV92 连接级记账守恒 | 发送方连接窗口 + 在途 DATA + 在途连接 WINDOW_UPDATE = 接收方连接窗口 | `ESFlowMain.conn_accounting` |
| INV93 流级记账守恒 | 接收方流窗口 − 发送方流窗口 = 该流在途 DATA + 该流在途 WINDOW_UPDATE + 在途 SETTINGS 差额 | `ESFlowMain.str_accounting` |
| INV94 DATA 同时满足两级约束 | 发送时不超过发送方的连接窗口与流窗口；接收方连接窗口从不为负 | `ESFlow.send_windows`、`ESFlowMain.rcw_nonneg` |
| INV95 WINDOW_UPDATE 的范围 | 更新量至少为 1；所有窗口不超过 2^31−1；连接窗口与初始窗口在 [0, 2^31−1] | `ESFlowMain.windows_bounded` |
| INV96 SETTINGS 保持差额关系 | 接收方与发送方初始窗口之差等于在途 SETTINGS 差额之和；流级差额关系在 SETTINGS 发送与到达时都保持 | `ESFlowMain.settings_accounting`、`INVFlow.finv_set`、`INVFlow.finv_uarr` |
| INV97 负窗口期间的发送限制 | 发送方流窗口 ≤ 0 时不能发送非空 DATA（必要条件）；流窗口严格为负时任何 DATA 都不可发送 | `ESFlowMain.nonpos_no_data`、`ESFlow.send_negative` |
| INV98 重置后记账与交付独立 | 接收一帧对窗口的影响与它是被交付还是作为在途到达无关；本地重置的流上没有交付，核心不变 | `ESFlowMain.recv_accounting` |
| INV99 任意有限交错执行 | `FInv` 在每类事件下保持，是不变量，沿任意有限执行保持 | `INVFlow.finv_step`、`INVFlow.finv`、`INVFlow.finv_run` |
| INV100 接入 ES210 并投影到 ES200 | ES210 的第一项是 `FInv`；基础部分是 ES-VI-B 的一条执行，ES200 的结论对它成立 | `ESFlowMain.es210`、`ESFlowMain.es210_es200`、`ESFlow.frun_base` |

## 1. 不变量的形状

`FInv` 是直接的归纳不变量，按事件分七种情况证明保持：

| 事件 | 引理 |
| --- | --- |
| ES-VI-B 事件 | `INVFlow.finv_ft` |
| DATA 发送、接收 | `INVFlow.finv_send`、`INVFlow.finv_recv` |
| WINDOW_UPDATE | `INVFlow.finv_updconn`、`INVFlow.finv_updstr` |
| SETTINGS | `INVFlow.finv_set` |
| 更新到达 | `INVFlow.finv_uarr` |

基础部分复用 INV-IX 的 `tinv_step`。

证明中用到的关键事实：
- 只改变一个槽位记录的步骤，只要其他槽位的流窗口项不变，就保持其他槽位的条件（`finv_local`、`slotok_ws`）；
- 基础步骤中只有开连接、断开连接改变槽位的代次或存活状态（`tstep_slot_live`），只有开流增加流键（`tstep_keys`）；
- 开流的新键不在窗口表中，所以没有在途帧或更新指向它，新流的记账等式由初始窗口的记账等式推出；
- 重开连接后，新代次上没有已有的流（`INVMux.MInv` 的 Stream ID 分配）。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `finv_ft` | `INVMuxTerm.tinv_step`、`tstep_slot_live`、`tstep_keys`、`INVMux.MInv` |
| `finv_recv` | `recv_base`、`ESMux.local_shape`、`ESMuxTerm.late_no_delivery` |
| `rcw_nonneg` | `so_conn`、`so_dpos`、`so_upos` |
| `es210_es200` | `ESFlow.frun_base`、`ESMuxTermMain.es200` |

## 3. 限制

- 只有安全性；没有公平性与活性（例如“WINDOW_UPDATE 最终会到达”）。
- 在途更新与 DATA 各自先进先出；没有建模两个方向之间的时间关系。
- 只在抽象模型上；没有 HPACK 与帧解析。
