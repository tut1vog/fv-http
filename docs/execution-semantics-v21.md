# ES-VI-C：流量控制、共享资源与事件独立性（ES201–ES210）

ES-VI-B（[`execution-semantics-v20.md`](execution-semantics-v20.md)）把在途帧只当作一个计数。本轮加入 RFC 9113 第 5.2 节与第 6.9 节的流量控制：连接级与流级两层窗口、DATA、WINDOW_UPDATE、SETTINGS_INITIAL_WINDOW_SIZE，并回答一个问题：两个流共享有限的连接资源时，在什么条件下改变它们的执行顺序仍然保持执行结果。

本轮不引入 HPACK、完整帧解析、自动重试与公平性。

新文件：
- `theories/ESFlow.v`：ES201–ES206；
- `theories/INVFlow.v`：INV91、INV99，见 [`inv-v10.md`](inv-v10.md)；
- `theories/ESFlowMain.v`：ES207、ES208、ES210，INV92–INV98，INV100；
- `theories/ESFlowWitness.v`：ES205、ES206、ES209 的实例。

ES01–ES200 与 INV01–INV90 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES201 流量控制状态 | 每个连接槽位一条记录：发送方（服务端）的连接窗口 `scw`、接收方（客户端）的连接窗口 `rcw`、两端各自知道的初始流窗口 `sinit` 与 `rinit`、服务端到客户端的在途 DATA 队列 `dq`、客户端到服务端的在途更新队列 `uq`；每个流记录发送方与接收方的流窗口。窗口取值于 `Z`，两端的窗口不假设相等 | `ESFlow.fconn`、`ESFlow.fstate` |
| ES202 DATA 与双层扣减 | 发送 `FSend` 要求 0 ≤ n ≤ 发送方连接窗口且 n ≤ 发送方流窗口，两者都扣减，帧进入在途队列；接收 `FRecv` 取最早的帧，扣减接收方的两层窗口，然后作为 ES-VI-B 的一步交付响应，或在本地重置的流上作为在途到达 | `ESFlow.fstep`、`ESFlow.send_windows` |
| ES203 WINDOW_UPDATE | 客户端在连接或流上把接收窗口增加 u ≥ 1（不超过 2^31−1），更新进入在途队列；`FUArr` 在服务端应用最早的更新 | `ESFlow.fev`、`ESFlow.fstep` |
| ES204 SETTINGS_INITIAL_WINDOW_SIZE | 客户端把初始窗口设为 v（0 ≤ v ≤ 2^31−1）：当前连接上每个流的接收窗口改变 v − 旧值，差额进入在途队列，到达后改变发送方的每个流窗口；新流按各端当时的初始值开始 | `ESFlow.fev`、`ESFlow.ft_wins` |
| ES205 耗尽、负窗口与恢复 | 发送方流窗口 ≤ 0 时不能发送非空 DATA（必要条件），严格为负时任何 DATA 都不可发送；SETTINGS 降低初始窗口可使流窗口为负；WINDOW_UPDATE 恢复 | `ESFlow.send_nonpos`、`ESFlow.send_negative`、`ESFlowMain.nonpos_no_data`、`ESFlowWitness.fw_negative` |
| ES206 重置后的在途 DATA | 本地重置的流上到达的 DATA 照常扣减接收方的连接窗口与流窗口，不交付；窗口变化与是否交付无关 | `ESFlow.recv_late`、`ESFlowMain.recv_accounting`、`ESFlowWitness.fw_late` |
| ES207 三种交换性 | 可执行性 `Enab`（两种顺序都可执行）；状态等价 `StateComm`（两种顺序到达相同的资源与生命周期状态 `SEq`）；观察等价 `ObsComm`（每个流的观察相同 `OEq`）。后两者都蕴含 `Enab`，反之不成立，两者互不蕴含 | `ESFlowMain.Enab`、`ESFlowMain.StateComm`、`ESFlowMain.ObsComm`、`ESFlowMain.state_enab`、`ESFlowMain.obs_enab` |
| ES208 资源充足时的交换 | 同一连接上两个流的 DATA：两种顺序都可执行当且仅当连接窗口覆盖两帧之和；此时资源与生命周期状态相同，在途帧逐流相同，观察相同。不同连接上的两帧总可交换且终态完全相同 | `ESFlowMain.send_send_enab_iff`、`ESFlowMain.send_send_comm`、`ESFlowMain.send_send_slots` |
| ES209 不可交换的实例 | 共享连接窗口的竞争：两帧各自可执行，但任一帧执行后另一帧不可执行；同一流上的两帧状态等价而观察不同；两次 SETTINGS 观察等价而状态不同 | `ESFlowWitness.fw_race`、`ESFlowWitness.fw_state_not_obs`、`ESFlowWitness.fw_obs_not_state` |
| ES210 总定理 | 从初态出发的任意有限执行：<br>1. 终态满足 `FInv`；<br>2. 基础部分是 ES-VI-B 的一条执行，ES200 对它成立；<br>3. 接收方连接窗口非负；<br>4. 连接与初始窗口的记账等式成立；<br>5. 所有窗口不超过 2^31−1 | `ESFlowMain.es210`、`ESFlowMain.es210_es200` |

## 1. 模型

`fstate` 有三个分量：
- 基础状态 `base`，是 ES-VI-B 的 `tst`；
- 逐槽位的流量控制记录 `fcs`；
- 流窗口表 `wins`，每项是（流键，发送方窗口，接收方窗口）。

服务端是 DATA 的发送方（响应体），客户端是接收方，也是 WINDOW_UPDATE 与 SETTINGS 的发送方。两个方向各有一个先进先出的在途队列，对应 TCP 的有序传输。

| 事件 | 含义 | 对基础状态 |
| --- | --- | --- |
| `FT e` | ES-VI-B 的事件（除 `TLate`）；`FT` 携带的响应没有响应体，不受流量控制 | 一步 `tstep` |
| `FSend` | 服务端发送 DATA | 不变 |
| `FRecv` | 客户端收到最早的 DATA | 交付（`MResp`）或在途到达（`TLate`） |
| `FUpdConn`、`FUpdStr` | 客户端发送 WINDOW_UPDATE | 不变 |
| `FSet` | 客户端改变 SETTINGS_INITIAL_WINDOW_SIZE | 不变 |
| `FUArr` | 服务端收到最早的更新 | 不变 |

每一步对基础状态至多是 ES-VI-B 的一步（`ESFlow.fstep_base`），所以任意执行的基础部分是 ES-VI-B 的一条执行（`ESFlow.frun_base`）。资源约束只减少可执行的序列，不改变 ES200 的结论。

建模选择：
- 开流（`MStart`）时两端同时建立流窗口，各用自己当时的初始值；HEADERS 帧本身的在途时间不建模。差额由在途的 SETTINGS 记账，到达后两端一致。
- 服务端可在客户端已本地重置的流上继续发送（它还不知道重置）；服务端发出 RST_STREAM 或 GOAWAY 之前，要求相应流没有它自己的在途 DATA（`ft_ok`），即服务端的 RST_STREAM 或 GOAWAY 在它之前发出的 DATA 之后到达。
- 连接断开或重开时，该槽位的记录回到初始值。
- 超过 2^31−1 的更新在 RFC 中是 FLOW_CONTROL_ERROR，模型中不可执行。

## 2. 记账（ES202–ES206）

在任意可达状态中，对每个连接：

- 发送方连接窗口 + 在途 DATA 总长 + 在途连接 WINDOW_UPDATE 总量 = 接收方连接窗口；
- 发送方初始窗口 + 在途 SETTINGS 差额之和 = 接收方初始窗口；
- 当前连接上的每个流：发送方流窗口 + 该流在途 DATA + 该流在途 WINDOW_UPDATE + 在途 SETTINGS 差额之和 = 接收方流窗口。

两端的窗口不相等，差恰好是在途的部分。由这些等式与非负性得到：接收方的连接窗口从不为负，即 DATA 到达时不会超过接收方的连接窗口（`rcw_nonneg`）。流窗口可以为负（`fw_negative`），这时不能发送非空 DATA（`nonpos_no_data`）；严格为负时连空 DATA 也不可发送（`send_negative`）。

在途 DATA 到达本地重置的流时（ES206），窗口变化与正常交付完全相同（`recv_accounting`）：连接级资源仍被消耗，客户端需要用 WINDOW_UPDATE 归还；应用层没有交付，核心状态不变。

## 3. 三种交换性（ES207–ES209）

对状态 `s` 上的两个事件 `e1`、`e2`：

| 性质 | 定义 |
| --- | --- |
| `Enab` | `e1; e2` 与 `e2; e1` 都可执行 |
| `StateComm` | 两种顺序都可执行，终态满足 `SEq`：基础状态相同，流窗口表相同，每个连接的四个窗口值相同；在途帧的顺序不比较 |
| `ObsComm` | 两种顺序都可执行，每个流的观察相同：流量控制观察（发送、接收、是否交付、窗口更新）与基础标签的流投影 |

蕴含关系：
- `StateComm` ⇒ `Enab`，`ObsComm` ⇒ `Enab`；
- `Enab` ⇏ 后两者，且后两者互不蕴含：
  - `fw_race`：两帧各自可执行，但连接窗口只够一帧，两种顺序都不可执行；
  - `fw_state_not_obs`：同一流上的两帧，终态资源相同，但流看到的顺序不同；
  - `fw_obs_not_state`：两次 SETTINGS 都没有流观察，但终态的初始窗口不同。

充分条件（ES208）：
- 同一连接上不同流的两帧，在各自流窗口足够时，两种顺序都可执行当且仅当 n1 + n2 ≤ 连接窗口（`send_send_enab_iff`）；
- 满足时 `SEq`、逐流在途帧相同（`QEq`）与 `OEq` 同时成立（`send_send_comm`）；
- 不同连接上的两帧不共享窗口，两种顺序到达完全相同的状态（`send_send_slots`）。

ES-VI-A 的 `ESMux.local_commute` 在没有资源约束时成立；本轮说明加入连接级窗口后，“不同流”不再足以保证可交换，需要连接资源充足这一显式前提。

## 4. 与 ES200 的投影（INV100）

`ESFlowMain.es210_es200`：对任意有限执行，存在 ES-VI-B 的一条执行，从初始基础状态到达终态的基础部分，标签是各步基础标签的拼接。于是以下结论直接迁移：
- `TInv`；
- 在途到达不交付；
- 处理证据在 `Honest` 下可靠；
- 完成证据不丢失；
- GOAWAY 界单调。

ES190 的响应归属结论经 ES200 也成立。

## 5. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **两端窗口不同步是常态**（`str_accounting`）。任何假设“发送方与接收方窗口相等”的组件，都会在 DATA 或 SETTINGS 在途时出错；正确的不变量是“差等于在途部分”。
- **重置不归还连接窗口**（`fw_late`、`recv_accounting`）。本地重置后在途的 DATA 仍消耗连接窗口；若实现丢弃这些帧而不计入连接窗口，或不为它们发送 WINDOW_UPDATE，两端的连接窗口会永久偏离，最终连接停滞。
- **负窗口**（`fw_negative`）。降低 SETTINGS_INITIAL_WINDOW_SIZE 可让流窗口为负，此时任何 DATA 都不可发送；用无符号整数表示流窗口的实现会把负值变成巨大的正值。
- **流之间通过连接窗口相互影响**（`fw_race`）。一个流的 DATA 可以使另一个流的 DATA 不可执行；“不同流的事件相互独立”只在连接资源充足时成立（`send_send_enab_iff`）。

## 6. 外部合同与剩余假设

| 假设 | 内容 |
| --- | --- |
| 单向 DATA | 只有服务端发送 DATA；请求体（客户端 DATA）与服务端的 WINDOW_UPDATE 没有建模 |
| 开流原子 | 两端同时建立流窗口，HEADERS 的在途时间不建模 |
| 越界不可执行 | 超过 2^31−1 的更新在模型中不可执行，而不是连接错误 |
| 服务端知识 | 服务端可在客户端本地重置的流上继续发送；服务端的 RST_STREAM 与 GOAWAY 要求其在途 DATA 已送达 |
| 响应由环境给出 | 沿用 ES-VI-A |

## 7. 限制

- 没有 HPACK、帧解析、填充与优先级；没有自动重试与公平性。
- 交换性只对 DATA 与 DATA 给出了一般定理；其他事件对的交换性只有实例。
- 观察等价的定义按流投影；跨流的全局顺序（例如同一客户端看到的交付顺序）不在 `OEq` 中。
- 只有有限前缀上的安全性质。
- 只在模型中证明，没有在任何实现上运行。

## 8. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-D | 帧语义与消息重组 |
| ES-VI-E | HTTP/2 → HTTP/1.1 跨协议映射 |
| ES-VI-F | 跨协议端到端联合证明 |
