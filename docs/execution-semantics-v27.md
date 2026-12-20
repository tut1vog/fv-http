# ES-VI-E1-C：ES 与 IP 的完整执行桥接（ES261–ES270）

ES-VI-E1-B（[`execution-semantics-v26.md`](execution-semantics-v26.md)）证明了字节级执行 ⇒ ES 的请求接收方（`ESBridgeRun.rrun`），并在第 6 节把 B1 标为“部分”：缺少到完整 `ESBi.bstep` 的模拟（核心生命周期、并发上限、流量控制窗口、发送方自动机），因此 ES260 组合的是 IP 与 ES240 的请求方向函数，而不是 ES250 的联合执行。本轮在一个明确的共同执行范围内补上这一段：

`H2Chain` 的可达执行 ⇒ ES240 的完整 `ESBi.bstep` 执行 ⇒ ES250 的联合执行（`ESXJoint.XReach`），并把 ES250 的交付日志 `xmap` 与 IP 的提交、来源见证连接起来。

本轮的做法：
- 只证单向模拟（具体 ⇒ ES），不做反向精化；
- 适用范围 `BridgeScope` 只由帧日志与四个配置数决定，不含任何 ES 状态、模拟关系或来源结论（第 1 节的审计）；
- 模拟的每一步都由具体状态机的接受推出 ES 的步骤可行（`kind_post`），不作为前提；
- 两种来源见证（IP 的字节位置 `OriginP`、ES250 的 `xmap` 键）只通过两者都携带的具体流号相连，不假设相等；
- 一般模拟不成立的地方，给出可计算的边界实例（第 5 节），并登记剩余义务（第 6 节）。

新文件：
- `theories/ESBridgeSim.v`：流号重命名、事件翻译、具体状态机引理、模拟关系与单步、多步模拟（ES262–ES266 的核心，INV151–INV156、INV159）；
- `theories/ESBridgeJoint.v`：`BridgeScope`、到 `H2Chain` 执行的应用、ES250 联合状态、`xmap` 与 IP 提交的链接、实例、边界与 ES270（ES261、ES266–ES270，INV157、INV158、INV160）。

ES01–ES260、INV01–INV150 与 IP v1.0 都没有改动。不变量见 [`inv-v16.md`](inv-v16.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES261 BridgeScope | 适用范围是 E1-B 的 `Scope`（每帧被接受、`glue` 能组装）加三项：帧日志里没有 RST_STREAM；未填充 DATA 长度总和不超过 ES 的初始窗口 `W`；具体连接的并发上限不超过 ES 的槽位上限 `lim`。它等价于帧日志上的布尔判定 `bscope_b`，判定只读帧日志与配置数 | `ESBridgeJoint.BridgeScope`、`ESBridgeJoint.bscope_b`、`ESBridgeJoint.bscope_iff` |
| ES262 单射的流号重命名 | 具体流号 `s` 按首次打开的顺序编号，`ren ol s = 2·idx ol s + 1`，即 ES 核心在单槽位、单代次中分配的流号。在已打开的流上是单射。实例：第一个流是 3 的执行，ES 以键 (0, 1, 1) 交付 | `ESBridgeSim.ren`、`ESBridgeSim.ren_inj`、`ESBridgeJoint.es262_rename` |
| ES263 生命周期 | 每个被接受的新流 HEADERS 翻译成 `MSubmit` 与 `MStart`；具体的 `c_open < limit ≤ lim` 保证 ES 的启动可行。每个打开的具体流在 ES 核心中是 `SOpen`，其请求记录的发送方状态由具体状态决定（`spof`：打开的字段块 → `SPBlk`，half-closed (remote) → `SPEnd`，否则 `SP0`） | `ESBridgeSim.cr_idle`、`ESBridgeSim.step_submit`、`ESBridgeSim.step_start`、`ESBridgeSim.spof`、`ESBridgeSim.inv_life` |
| ES264 发送方自动机 ↔ 接收方执行 | 具体状态机接受一帧（HEADERS、CONTINUATION、DATA）时，ES 发送方自动机 `sauto` 的对应步骤可行，且步骤后的发送方状态仍是 `spof` 的具体状态。这是从 `H2State.conn_recv` 推出的，不是假设 | `ESBridgeSim.cr_live`、`ESBridgeSim.cr_other`、`ESBridgeSim.kind_post` |
| ES265 资源充分时的窗口模拟 | 连接与流的发送、接收窗口都从 `W` 开始，每帧扣去 `rlen`；`rsum ≤ W` 时 `qsend` 与 `qrecv` 的窗口检查都通过，连接记录恰带 `W - u` | `ESBridgeSim.sr_core`、`ESBridgeSim.sim_step`、`ESBridgeSim.inv_win` |
| ES266 完整 `ESBi.bstep` 模拟 | 对 `H2Chain` 的每个可达状态，只要在 `BridgeScope` 内，翻译后的事件序列 `bevs` 在 `ESBi.brun` 下从 `bi0` 运行成功，终态与 E1-B 的接收方状态满足 `Inv`，接收方状态与具体 HPACK 状态、流输入满足 `RInv`，交付满足 `DInv`。对帧日志的每个前缀同样成立 | `ESBridgeSim.sim_run`、`ESBridgeSim.sim_bevs`、`ESBridgeJoint.SimR`、`ESBridgeJoint.es266`、`ESBridgeJoint.es266_prefix` |
| ES267 交付日志 ↔ ES250 的 `xmap` | 把 ES240 的交付逐个提交给 ES250 的 HTTP/1.1 侧，得到可达的联合状态 `jst`。它的 `xmap` 就是 ES240 的交付日志 `dels`，键不重复；每一项是某个具体流（重命名后）的完整消息，首部段与正文就是具体输入的；反过来每个被接受的完整消息恰在 `xmap` 中 | `ESBridgeJoint.jst`、`ESBridgeJoint.jst_reach`、`ESBridgeJoint.es267` |
| ES268 `OriginP` ↔ ES250 派发身份链 | IP 的每个提交（`h_log` 的第 i 项，流 `sc`）对应一个帧日志前缀 `k`；ES 接收方在该前缀上与提交的输入相关；只要 ES 在该前缀上对 `sc` 的消息完整且被接受，`xmap` 中就有键为 `ekey (idx ol sc)` 的同一请求。两种来源只通过具体流号 `sc` 相连 | `ESBridgeJoint.es268` |
| ES269 含实际请求提交的完整实例 | IP 的 SD140 实例在 `BridgeScope 100 100 100` 内；ES240 运行成功；ES250 联合状态可达，`xmap` 的键是 `[ekey 1; ekey 0]`，降级后的视图是 GET /b 与 POST /a 正文 "hi" | `ESBridgeJoint.es269` |
| ES270 联合定理 | 在 `ipu_h2` 的 SD140 参数与 `BridgeScope` 下，对同一个可达的 `K`、`h`：IP 与 E1-B 的结论 `ESBridgeIP.Concl` 原样成立；ES266 的完整模拟；ES267 的 `xmap` 刻画；ES268 的逐提交链接；ES250 的 `XInv` 在同一个联合状态上成立 | `ESBridgeJoint.es270` |

边界结果：`ESBridgeJoint.bound_rst`、`ESBridgeJoint.bound_win`、`ESBridgeJoint.bound_lim`（第 5 节）。INV151–INV160 见 [`inv-v16.md`](inv-v16.md)。

## 1. BridgeScope 与审计

```
BridgeScope S := Scope S ∧ no_rst (fs S) = true ∧ rsum (fs S) ≤ W ∧ limit ≤ lim
```

| 条件 | 类别 | 读的是什么 |
| --- | --- | --- |
| 每帧被接受（`forallb snd`） | 输入 | 帧日志的接受标志 |
| `glue` 组装成功 | 输入 | 帧日志（字段块连续） |
| 没有 RST_STREAM | 输入 | 帧日志的帧类型 |
| `rsum ≤ W` | 资源 | 帧日志的 DATA 长度与 ES 配置 `W` |
| `limit ≤ lim` | 配置 | 具体并发上限与 ES 配置 `lim` |

`bscope_iff` 证明 `BridgeScope S` 与 `bscope_b (h_fr S) = true` 等价，`bscope_b` 是只读帧日志与四个数的布尔函数。所以 `BridgeScope` 里没有 ES 状态、没有 `Inv`、没有 `xmap`、没有来源等式，满足“只包含独立定义的输入、配置和资源条件”的要求。ES 一侧能运行、模拟关系成立、交付与提交对应，全部是定理结论。

与 HPACK 解码有关的条件（解码成功、字段块被接受）不在 `BridgeScope` 里：它们由具体执行的可达性给出（每帧被接受意味着具体模型已经解码）。

## 2. 模拟

**翻译。** `bevs fs = MOpen 0 :: trs [] fs`。每帧 `tr1`：
- 新流的请求帧（具体流此前空闲）：`MSubmit`、`MStart`，再接 `BQSend`、`BQRecv`；
- 已打开流的请求帧：`BQSend`、`BQRecv`；
- 其他帧（SETTINGS、PING、WINDOW_UPDATE 等）：不产生事件。

帧的流号经过 `rnf`（重命名）。

**模拟关系 `Inv`（INV151）。** 由三部分组成：
- 具体侧 `CInv`：已打开流的列表 `ol` 不重复，恰是非空闲的流，都处于 Open 或 half-closed (remote)；`c_open = length ol`；打开的字段块属于已打开的流；完整的消息所在的流已半关闭；
- 核心：`bx s = bxs n n`，一个槽位、`n` 个已提交并启动的流，键 `ekey i = (0, 1, 2i+1)`；
- 连接记录 `qcof` 与每流记录 `StrR`：解码状态、打开的字段块（重命名后）、事件历史、消息阶段、发送方状态 `spof`、窗口。

**单步（`sim_step`）。** 按 `absf_kind` 分情况：新流用 `cr_idle` 得到 c_open 增加与新状态，`step_submit`/`step_start` 得到核心步；已有流用 `cr_live`；两种情况都由 `frame_core` 合成发送与接收，`kind_post` 证明发送方自动机的后状态与 `spof` 一致，`post_inv` 维护交付。非请求帧用 `cr_other`。

**多步（`sim_run`、`sim_bevs`）。** 对帧序列归纳。初始状态由 `inv_init`、`dinv_init`、`bi0_init` 给出。

**应用到 `H2Chain`（`es266`）。** `hreach_cok` 把可达状态的帧日志转成具体状态机的成功运行，`ESBridgeRun.b1_run` 给出接收方状态，再应用 `sim_bevs`。前缀版本 `es266_prefix` 用 `cok_split`、`rrun_split` 与 `BridgeScope` 的前缀封闭性。

## 3. 与 ES250 和 IP 的连接

- **`xmap`（ES267）。** `jst s ls` 把 ES240 交付日志 `dels ls` 依次提交给 ES250 的 HTTP/1.1 侧；`jst_reach` 用 `ESXJoint.x_lift2` 证明它是 ES250 的可达联合状态。由 `DInv` 推出：`xmap` 的每一项是某个已打开流的完整消息；每个完整且被接受的消息都在 `xmap` 中；键不重复（`ren_inj`）。
- **IP 提交（ES268）。** IP 的提交日志 `h_log` 的第 i 项由 E1-B 的 `ESBridgeRun.b1_log` 关联到帧日志前缀与接收方状态。只要该前缀上的 ES 消息完整且被接受，DInv 的持久性（交付不撤回）给出它在最终 `xmap` 中的位置。
- **ES250 结论（ES270）。** `ESXHttp.hx_es250` 在同一个联合状态上给出 `XInv`；ES270 把它与 `ESBridgeIP.Concl`（IP 的 `ipu_h2` 加 E1-B）合在同一组见证上。

## 4. 实例

- `es269`：SD140 的执行（两个流，POST /a "hi" 与 GET /b）在 `BridgeScope 100 100 100` 内，`xmap` 的键与视图已计算。交付顺序是 GET /b 先于 POST /a（POST 的流先打开，但 GET 的消息先完整），`xmap` 的键顺序因此是 `[ekey 1; ekey 0]`。
- `es262_rename`：第一个流是 3 的执行在 ES 中以 (0, 1, 1) 交付，重命名不是恒等。

## 5. 边界结果

每个实例都是具体状态机与 E1-B 接收方都接受、而 ES240 的运行失败（`None`）的帧序列。它们说明 `BridgeScope` 中对应的条件不能去掉。

| 定理 | 去掉的条件 | 帧序列 | 原因 |
| --- | --- | --- | --- |
| `bound_rst` | 没有 RST_STREAM | 带 END_STREAM 的 HEADERS、RST_STREAM、DATA（同一流） | 宽松配置下具体连接对已关闭流的 DATA 仍接受，E1-B 的接收方也读入它；ES 的发送方自动机在 END_STREAM 之后拒绝 DATA |
| `bound_win` | `rsum ≤ W` | HEADERS、1 字节 DATA，`W = 0` | ES 的窗口检查失败 |
| `bound_lim` | `limit ≤ lim` | 一个 HEADERS，`lim = 0` | ES 核心不能启动流 |

## 6. 剩余义务

| 义务 | 状态 | 说明 |
| --- | --- | --- |
| B1：字节级执行 ⇒ 完整 `ESBi.bstep` | `BridgeScope` 内已证 | ES266；E1-B 的“部分”在此范围内消除 |
| B2：与 ES250 `xmap` / 派发链的对应 | `BridgeScope` 内已证 | ES267、ES268 |
| 反向精化（ES 执行都有字节级实现） | 未做 | 按要求暂缓 |
| RST_STREAM、GOAWAY 的生命周期 | 边界（`bound_rst`） | 需要把具体的重置映射到 ES 核心的 `MReset` 与迟到帧语义 |
| 响应方向与其余 bstep 事件 | 未做 | `BQUpd`、`BQArr`、WINDOW_UPDATE、`MEnd`、响应帧都不在翻译中；E3 处理响应 |
| 窗口耗尽后的 WINDOW_UPDATE | 未做 | 现在用资源条件 `rsum ≤ W` 排除；窗口按未填充 DATA 长度计算 |
| 多连接、多槽位、多代次 | 未做 | 适用范围只有一条前端连接 |
| 具体提交与 ES 交付的先后 | 不声称 | ES268 只说完整消息最终在 `xmap` 中，不说与提交的时间顺序 |
| 提交时 ES 消息尚不完整的 IP 提交 | 不声称 | ES268 的最后一项以该前缀上的消息完整为前提；提前提交没有 ES 对应 |
| 流式、部分写入、提前响应 | 未做 | E2 |

## 7. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **完整请求与 RST 之后仍接受 DATA**（`bound_rst`）。在宽松配置下，具体连接对一个已带 END_STREAM、随后被重置的流上的 DATA 仍然接受，E1-B 的接收方也把它读入该流的输入；而在 ES 的发送方语义中，END_STREAM 之后不会再有数据。实现若在请求已完整、流已重置之后继续把 DATA 归入原请求，或在重置后复用该流的缓冲，就落在两种语义的分歧上。这是检查流重置与请求体归属的切入点。
- **交付顺序不是打开顺序**（`es269`）。先打开的流可以后交付。按流打开顺序或流号顺序配对请求与后端连接的实现，与 `xmap` 的顺序不一致。
- **提交与交付的先后没有被约束**（第 6 节）。若前端在消息完整之前就向后端提交（提前提交），ES 的完整缓冲模型不给出对应；这类实现落在本轮证明之外。
- **窗口按未填充长度计算**。填充字节计入真实 HTTP/2 的流量控制，但本轮的窗口模拟不计入；依赖填充改变窗口计数的行为不在模型覆盖范围内。

## 8. 限制

- 只有单向模拟，没有反向；
- 适用范围：单前端连接、单后端连接、完整缓冲、有限执行、每帧被接受、字段块连续、没有 RST_STREAM、资源充分（`rsum ≤ W`）、`limit ≤ lim`；
- 只覆盖请求方向的 `MOpen`、`MSubmit`、`MStart`、`BQSend`、`BQRecv`；
- ES270 的实例参数是 SD140（宽松配置、服务器角色、上限 100）；
- 已登记的开放问题（后端响应内容由环境给出；完整双向模型没有一般的可实现性证明）不变；
- 只在模型中证明，没有在任何实现上运行。

## 9. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-E2 | 流式转发、部分写入、提前响应；可在此处理提前提交 |
| ES-VI-E3 | HTTP/1.1 响应 → HTTP/2 流的反向映射，补响应方向的 bstep 事件 |
| ES-VI-F | 双向跨协议端到端；RST/GOAWAY 生命周期的桥接 |
| ES-F | 总结、假设审计、冻结 |
