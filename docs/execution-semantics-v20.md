# ES-VI-B：流重置、GOAWAY 与处理证据（ES191–ES200）

ES-VI-A（[`execution-semantics-v19.md`](execution-semantics-v19.md)）只有一个不区分方向的重置事件和一个关闭连接事件。本轮按 RFC 9113 补上终止语义：客户端与服务端各自发起的 RST_STREAM、GOAWAY 与 Last-Stream-ID、连接的正常、排空与关闭三种状态、本地重置之后仍在途的帧。本轮还把“请求处于什么执行状态”与“有什么证据说明请求是否被处理”分开。

本轮不引入自动重试。抽象模型仍是 ES-VI-A 的模型：新模型 `tst` 以 `ESMux` 状态为核心，核心只通过 `ESMux.mstep` 改变（一步、一串重置，或者不变），所以 ES190 的全部结论直接用于核心（`ESMuxTerm.tstep_core`、`ESMuxTerm.trun_core`、`ESMuxTerm.treach_core`）。

新文件：
- `theories/ESMuxTerm.v`：ES191–ES196 与 ES198；
- `theories/INVMuxTerm.v`：ES197 的证据分类，以及 INV81–INV88，见 [`inv-v9.md`](inv-v9.md)；
- `theories/ESMuxTermWitness.v`：ES199；
- `theories/ESMuxTermMain.v`：ES200。

ES01–ES190 与 INV01–INV80 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES191 本地与远端重置 | 事件 `TRstLocal k sid`（客户端发 RST_STREAM）和 `TRstRemote k sid rf`（服务端发 RST_STREAM，`rf` 表示错误码为 REFUSED_STREAM）都在核心上执行一次 `MReset`，区别记录在终止原因 `why` 中（`RLocal`、`RRemote rf`）；GOAWAY 引起的重置记为 `RGoaway`，连接断开引起的记为 `RConn`。每个被记录原因的键都是已重置的流 | `ESMuxTerm.rsn`、`ESMuxTerm.tstep`、`ESMuxTerm.why_of`、`INVMuxTerm.ti_why` |
| ES192 方向语义 | 本地重置之后，服务端已经发出的帧仍可能到达（`TLate`）；远端重置之后同一个流不会再有帧被接受；单流重置只改变这个流，流键与所有者表不变，其他流与其他提交的状态不变 | `INVMuxTerm.rst_owned`、`ESMuxTerm.late_local`、`ESMuxTermWitness.tw_no_late_remote` |
| ES193 GOAWAY 与 Last-Stream-ID | `TGoaway k L`：槽位 `k` 上当前连接中 Stream ID 大于 `L` 的活跃流全部重置（核心上的一串 `MReset`），连接进入以 `L` 为界的排空状态，并记录（槽位，代次，`L`）。不超过 `L` 的流状态不变；超过 `L` 的流在此后都在终态 | `ESMuxTerm.goaway_drains`、`INVMuxTerm.goaway_owned`、`INVMuxTerm.ti_excl` |
| ES194 连接状态 | `cstate`：存活且没有 GOAWAY 为正常；存活且收到 GOAWAY 为排空；不存活为关闭。重开连接（`MOpen`）清除排空状态 | `ESMuxTerm.cst`、`ESMuxTerm.cstate`、`ESMuxTerm.goaway_drains` |
| ES195 多个 GOAWAY | 同一连接上后一个 GOAWAY 的界不超过前一个，否则不可执行；记录中同一（槽位，代次）的界随时间不增 | `ESMuxTerm.goaway_bound`、`INVMuxTerm.gaway_mono`、`ESMuxTermWitness.tw_goaway_rejects` |
| ES196 GOAWAY 后的流 | 排空中的连接不能开新流；界内已有的流可以继续完成 | `ESMuxTerm.drain_no_start`、`ESMuxTermWitness.tw_goaway2` |
| ES197 处理证据 | 证据 `evid` 分为未发送 `ENone`、确定未处理 `EUnproc`、可能已处理 `EPossible`、响应完成 `EDone`，与执行状态 `mstat` 分开。`EUnproc` 只来自三种协议证据：请求还没有流、GOAWAY 的界排除了这个流、服务端以 REFUSED_STREAM 重置。`SRst` 本身不推出 `EUnproc`。关于服务端实际行为的结论都经过显式合同 `Honest` | `INVMuxTerm.evid`、`INVMuxTerm.Honest`、`INVMuxTerm.evid_done`、`INVMuxTerm.evid_unproc_state`、`INVMuxTerm.evid_possible_state`、`INVMuxTerm.evid_rst_possible`、`INVMuxTerm.evid_done_sound`、`INVMuxTerm.evid_unproc_sound`、`INVMuxTerm.evid_possible_open`、`INVMuxTerm.unproc_needs_contract`、`INVMuxTerm.excluded_done_no_contract` |
| ES198 在途事件 | 到达、连接级状态更新、应用层交付是三件事。`TLate` 是本地重置后到达的帧：更新连接级计数（代表 HPACK 与流量控制的记账），核心不变，没有交付，也不改变任何证据；它只在本地重置之后可能出现 | `ESMuxTerm.late_no_delivery`、`ESMuxTerm.late_local`、`INVMuxTerm.late_evid` |
| ES199 实例 | 多流重置：本地重置的流收到在途帧，被拒绝的流确定未处理，第三个流不受影响并完成；连续两个 GOAWAY，界从 3 降到 1，界内的流在 GOAWAY 后完成；没有 GOAWAY 的断开只给出可能已处理；GOAWAY 的界低于一个已完成的流时，任何合同都不成立 | `ESMuxTermWitness.tw_resets`、`ESMuxTermWitness.tw_goaway2`、`ESMuxTermWitness.tw_goaway_rejects`、`ESMuxTermWitness.tw_drop`、`ESMuxTermWitness.tw_drop_open`、`ESMuxTermWitness.tw_contradiction`、`ESMuxTermWitness.tw_unproc_needs_contract` |
| ES200 总定理 | 从初态出发的任意有限执行同时满足以下各项：<br>1. 终态满足联合不变量 `TInv`；<br>2. 核心是一条 `ESMux` 执行，ES190 的各项都成立；<br>3. 在途到达不带核心标签；<br>4. 在 `Honest` 下证据可靠；<br>5. 任一前缀上的 `EDone` 保持到终点；<br>6. GOAWAY 界单调；<br>7. 排空中的连接不开新流 | `ESMuxTermMain.es200` |

## 1. 模型

状态 `tst` 有四个分量：
- 核心 `core`，是一个 `ESMux.mst`；
- 逐槽位的连接信息 `cinf`：排空界 `cdrain` 与在途帧计数 `clate`；
- 终止原因表 `why`；
- GOAWAY 记录 `gaways`，每项是（槽位，代次，Last-Stream-ID）。

事件 `tev`：

| 事件 | 含义 | 核心上的动作 |
| --- | --- | --- |
| `TCore e` | 核心的提交、开连接、开流、请求结束、响应；不含重置与关闭 | 一步 `mstep`；开流额外要求连接不在排空中 |
| `TRstLocal`、`TRstRemote` | 本地或远端 RST_STREAM | 一步 `MReset` |
| `TGoaway k L` | 收到 GOAWAY | 对超过 `L` 的活跃流执行一串 `MReset` |
| `TDrop k` | 连接断开（有或没有 GOAWAY） | 一步 `MClose` |
| `TLate k sid` | 本地重置后在途帧到达 | 无 |

标签 `tlbl` 记录事件、核心标签列表 `tcore`（交付在这里）与到达标志 `tlate`。在途帧有到达标志而没有核心标签，所以没有应用层交付。

## 2. 证据与执行状态分开（ES197）

执行状态 `mstat`（INV-VIII 的 `jst`）回答“请求的流走到了哪里”；证据 `evid` 回答“客户端观察到的协议事实能说明服务端做了什么”。两者的对应：

| 证据 | 执行状态 | 依据 |
| --- | --- | --- |
| `EDone` | 恰好 `JDone` | 观察到完整响应（`evid_done`） |
| `EUnproc` | `JQueued`（还没有流）或 `JTerm` | 没有流，或 GOAWAY 界排除，或 REFUSED_STREAM（`evid_unproc_state`） |
| `EPossible` | `JWait`、`JPart` 或 `JTerm` | 其他情况（`evid_possible_state`） |

`JTerm` 同时出现在 `EUnproc` 与 `EPossible` 中：重置本身不说明服务端是否处理过请求。`evid_rst_possible` 与 `tw_resets` 给出 `SRst` 而 `EPossible` 的流（本地重置），`tw_drop` 给出没有 GOAWAY 的断开（`RConn`）。

服务端实际是否处理过某个流，用键上的谓词 `P` 表示，模型不固定它。合同 `Honest P s` 是协议遵守假设，分四条：
- 完成的流满足 `P`；
- GOAWAY 界排除的流不满足 `P`（RFC 9113 第 6.8 节：Last-Stream-ID 之上的流没有被处理）；
- 以 REFUSED_STREAM 重置的流不满足 `P`（第 8.7 节）；
- 满足 `P` 的都是发出过的流。

在合同下：
- `EDone` 推出已处理（`evid_done_sound`）；
- `EUnproc` 推出未处理（`evid_unproc_sound`）；
- `EPossible` 两种都可能：只把完成的流算作已处理的 `P0`，与再加上这个流的 `P1`，都满足合同（`evid_possible_open`）。

没有合同时，`EUnproc` 什么也说明不了（`unproc_needs_contract`）。若 GOAWAY 的界低于一个已经完成的流，不存在满足合同的 `P`（`excluded_done_no_contract`、`tw_contradiction`）：这个观察本身说明对端违反协议。

## 3. 在途事件（ES198）

RFC 9113 第 5.4.2 节允许本地发出 RST_STREAM 之后仍收到对端已经发出的帧，接收方必须处理它们对连接级状态的影响（头部压缩、流量控制）。模型中 `TLate` 只在原因为 `RLocal` 的流上可执行：
- 它增加槽位的 `clate`；
- 不改变核心、原因表、GOAWAY 记录与排空界（`late_no_delivery`）；
- 不改变任何提交的证据（`late_evid`）。

远端重置的流不接受在途帧（`tw_no_late_remote`）。

## 4. ES199 的实例

所有实例的并发上限为 3，只有一个槽位，三个提交在同一连接上开流 1、3、5。

- `tw_resets`：
  - 客户端重置流 1，随后流 1 的一个帧到达，标签只有到达标志；
  - 服务端以 REFUSED_STREAM 重置流 3；
  - 流 5 收到最终响应。
  - 证据依次是 `EPossible`、`EUnproc`、`EDone`；唯一的交付是流 5 的响应，给客户端 9。
- `tw_goaway2`：
  - 第一个 GOAWAY 的界是 3，重置流 5；
  - 第二个 GOAWAY 的界是 1，重置流 3；
  - 流 1 在两次 GOAWAY 之后完成。
  - 连接处于以 1 为界的排空状态，证据依次是 `EDone`、`EUnproc`、`EUnproc`。
- `tw_goaway_rejects`：排空中把界提高到 5 不可执行；排空中给第四个提交开流也不可执行；重复同样的界可以执行。
- `tw_drop`：一个请求发完后连接断开，没有 GOAWAY。流被重置，原因是 `RConn`，证据是 `EPossible`。`tw_drop_open` 说明在合同下“处理过”与“没处理过”都成立。
- `tw_contradiction`：流 3 先完成，之后 GOAWAY 的界为 1。状态可达，`TInv` 成立，但没有任何 `P` 满足合同。

## 5. 与 IP 分支的接口

IP91–IP100（PR #342）处理 H2/H3 → H1 的身份与意图保持。本轮在两个层面保持与它兼容。

身份用两个层面表达：
- 流键（槽位，代次，Stream ID）；
- 提交序号 `g`，与 HTTP/1.1 模型的原始提交身份同形。

ES 分支提供：
- 动态执行；
- 生命周期与终止原因；
- 处理证据。

后续跨协议工作分两部分：
- 在提交序号上复用 IP 的身份与归属结论；
- 在同一序号上读取本轮的 `mstat` 与 `evid`。

本轮没有引入新的身份类型，也没有改变 `INVJoint.jst`。

## 6. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **重置不等于未处理**（`evid_rst_possible`、`tw_drop`）。只有 GOAWAY 的界或 REFUSED_STREAM 才能说明服务端没有处理请求。
  - 一个把“流被重置”或“连接断开”当作“可以安全重发”的组件，可能让非幂等请求被处理两次。
  - 本轮不建模重试；这里只指出证据上的差距。
- **到达不等于交付**（`late_no_delivery`）。本地重置后仍会收到帧，它们必须更新连接级状态，但不能交给应用。
  - 若实现把这样的帧交给已复用的上下文，就会出现身份混淆。
  - 若实现直接丢弃它们，连接级状态就会不同步。
  - 模型中两者分开，并以不变量保证没有交付。
- **GOAWAY 的界只能下降**（`goaway_bound`、`gaway_mono`）。
  - 接受上升的界，等于把已被宣告未处理的请求重新算作可能已处理。
  - 界低于已完成的流，是可检测的协议矛盾（`tw_contradiction`）。
- **证据依赖合同**（`unproc_needs_contract`）。`EUnproc` 只在对端遵守 RFC 9113 第 6.8 节与第 8.7 节时可靠。对端不可信时，没有任何协议观察能确定请求未处理。

## 7. 外部合同与剩余假设

| 假设 | 内容 |
| --- | --- |
| `Honest` | 对端遵守 GOAWAY 与 REFUSED_STREAM 的语义；只用于证据的可靠性，不用于不变量 |
| 响应由环境给出 | 沿用 ES-VI-A：只证明响应属于哪个请求，不证明响应内容与请求的语义对应 |
| 在途帧抽象 | 在途帧只是一个计数，不建模 HPACK 与流量控制窗口的具体变化 |
| 断开即关闭 | `TDrop` 是 `MClose`，不区分 TCP 错误与正常关闭 |

## 8. 限制

- 没有自动重试；证据分类为后续的重试策略提供依据，但本轮没有证明任何重试策略的安全性。
- GOAWAY 只来自服务端；没有客户端发出的 GOAWAY，也没有 GOAWAY 的错误码。
- 仍然没有完整的 HTTP/2 帧语义；与 RFC 9113 的对应停在状态与事件层。
- 只有有限前缀上的安全性质。
- 只在模型中证明，没有在任何实现上运行。

## 9. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-C | 共享状态、流量控制与事件独立性的精确刻画；在途帧对连接级状态的具体影响 |
| ES-VI-D | HTTP/2 帧语义与消息重组 |
| ES-VI-E | HTTP/2 → HTTP/1.1 的身份与语义保持，复用 IP91–IP100 |
| ES-VI-F | 跨协议端到端联合证明；基于证据分类的重试 |
