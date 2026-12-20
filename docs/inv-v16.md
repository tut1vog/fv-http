# INV-XVI：完整执行桥接的模拟不变量（INV151–INV160）

INV-XV（[`inv-v15.md`](inv-v15.md)）建立了 `H2Chain` 字节级执行与 ES 请求接收方之间的对应不变量 `RInv`。本轮在 ES-VI-E1-C（[`execution-semantics-v27.md`](execution-semantics-v27.md)）中把它提升为到 ES240 完整 `ESBi.bstep` 状态的模拟不变量，并连接到 ES250 的交付日志与 IP 的提交。

新文件：`theories/ESBridgeSim.v`、`theories/ESBridgeJoint.v`。INV01–INV150 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV151 模拟不变量 | `Inv`：具体侧 `CInv`（已打开流的列表不重复、恰是非空闲流、都处于 Open 或 half-closed (remote)、`c_open` 等于其长度、打开的字段块属于已打开的流、完整消息的流已半关闭）；ES 核心是一个槽位上 n 个已启动的流；连接记录 `qcof` 与每流记录 `StrR` 由具体状态与 E1-B 接收方状态决定。`SimR` 再合取 `RInv` 与 `DInv` | `ESBridgeSim.CInv`、`ESBridgeSim.StrR`、`ESBridgeSim.Inv`、`ESBridgeJoint.SimR` |
| INV152 初始 | 初始具体连接、E1-B 的初始接收方状态与 `bi0` 运行 `MOpen 0` 后的状态满足 `Inv` 与 `DInv`；`bi0` 满足 ES 的初始条件 | `ESBridgeSim.inv_init`、`ESBridgeSim.dinv_init`、`ESBridgeSim.bi0_init` |
| INV153 重命名唯一 | 重命名 `ren` 在已打开的流上是单射；不同流的键 `ekey` 不同；具体流 3 被重命名为 1 | `ESBridgeSim.ren_inj`、`ESBridgeSim.ekey_inj`、`ESBridgeJoint.es262_rename` |
| INV154 生命周期 | 具体状态机接受一帧后，发送方状态仍是 `spof` 的具体状态；每个打开的流在核心中是 `SOpen`，请求记录的发送方状态、事件历史、消息阶段与具体状态、接收方状态一致 | `ESBridgeSim.kind_post`、`ESBridgeSim.post_inv`、`ESBridgeSim.inv_life` |
| INV155 资源记账 | 连接记录恰带 `W - u`（`u` 是已消耗的 DATA 长度），两侧窗口相等，没有错误；每个请求记录的流窗口两侧相等且不小于 `W - u` | `ESBridgeSim.sim_step`、`ESBridgeSim.inv_win` |
| INV156 交付日志 | `DInv`：交付的每一项是某个已打开流的完整且被接受的消息；每个这样的消息都已交付。交付不撤回 | `ESBridgeSim.DInv`、`ESBridgeSim.post_inv`、`ESBridgeJoint.es267` |
| INV157 `xmap` ↔ 来源见证 | ES250 联合状态的 `xmap` 等于 ES240 的交付日志，键不重复；每一项的首部段与正文就是对应具体流的输入 | `ESBridgeJoint.es267` |
| INV158 后端提交 ↔ 原始请求归属 | IP 的每个提交在其前缀上与 ES 接收方相关；该前缀上消息完整且被接受时，`xmap` 中有同一具体流（重命名后）的同一请求。ES250 的 `XInv` 在同一联合状态上成立 | `ESBridgeJoint.es268`、`ESXHttp.hx_es250` |
| INV159 有限执行保持模拟 | 帧序列上的多步模拟；`H2Chain` 每个可达状态的帧日志的每个前缀上，模拟都成立 | `ESBridgeSim.sim_run`、`ESBridgeSim.sim_bevs`、`ESBridgeJoint.es266`、`ESBridgeJoint.es266_prefix` |
| INV160 接入 ES270 与桥接假设审计 | `BridgeScope` 等价于帧日志与配置上的布尔判定，不含 ES 状态与模拟结论；三个边界实例说明其中的 RST、窗口、并发条件都不能去掉；ES270 合取 IP、E1-B、ES266–ES268 与 ES250 的结论 | `ESBridgeJoint.bscope_iff`、`ESBridgeJoint.bound_rst`、`ESBridgeJoint.bound_win`、`ESBridgeJoint.bound_lim`、`ESBridgeJoint.es270` |

## 1. 证明结构

| 帧（`absf_kind`） | 具体状态机 | ES 事件 | 保持 `Inv` 的理由 |
| --- | --- | --- | --- |
| 新流的 HEADERS | `cr_idle`：`c_open < limit`，新状态 Open 或 half-closed (remote) | `MSubmit`、`MStart`、`BQSend`、`BQRecv` | `step_submit`、`step_start`（`limit ≤ lim`）、`frame_core`、`kind_post` |
| 已打开流的 HEADERS、DATA、CONTINUATION | `cr_live`：HEADERS 与 DATA 要求 Open，CONTINUATION 不变 | `BQSend`、`BQRecv` | `frame_core`、`kind_post`、`spof_other` |
| 其他帧 | `cr_other`：流状态与 `c_open` 不变 | 无 | `spof_eqc` |

`frame_core` 由 `sr_core` 给出发送与接收：发送检查 `cstep`、`sauto`、`qsendable`、窗口、`slive`、`qerr`；接收检查 `qrout`（`qrout_ren`、`qrout_cont`）、迟到帧与窗口。窗口检查由 `rsum ≤ W` 与 INV155 通过。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `sim_bevs` | `sim_run`、`inv_init`、`dinv_init`、`H2State.conn_recv` 的引理 `cr_idle`、`cr_live`、`cr_other` |
| `es266` | `ESBridgeRun.b1_run`、`hreach_cok`、`sim_bevs` |
| `es267` | `es266`、`jst_reach`（`ESXJoint.x_lift2`）、`ESBridgeRun.b1_msg` |
| `es268` | `es266_prefix`、`ESBridgeRun.b1_log`、`DInv` |
| `es270` | `ESBridgeIP.es259`、`SDObsH23.h2_joint_iff`、`es267`、`es268`、`ESXHttp.hx_es250` |

## 3. 限制

- 只有前向模拟，没有反向；
- 只覆盖请求方向的 bstep 事件，`BQUpd`、`BQArr`、`MEnd`、响应与 RST/GOAWAY 不在其中；
- 单连接、单槽位、单代次；
- 只有安全性，没有活性；
- 只在抽象模型上，没有在任何实现上运行。
