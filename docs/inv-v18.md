# INV-XVIII：中止、后端提交与连接生命周期的联合不变量（INV171–INV180）

INV-XVII（[`inv-v17.md`](inv-v17.md)）是正常完成路径上的流式不变量。本轮在 ES-VI-E2-B（[`execution-semantics-v29.md`](execution-semantics-v29.md)）的生命周期模型上建立不变量：请求可以被中止或拒绝，连接可以关闭并进入新的一代，后端用自己的读取器提交。不变量说明已写出的每个字节来自哪里、后端的每个提交对应哪个请求、连接的每一代处在什么状态。

新文件：`theories/ESStreamLife.v`、`theories/ESStreamLifeH2.v`。INV01–INV170 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV171 联合不变量 | `LInv`：每条记录满足 `LRI`（首部前全空；已翻译是已接收前缀的部分翻译；已写 ≼ 已翻译；没有连接就没有写入与前端提交；最终请求由最终验证得到；前端提交 ⇒ 未中止且已写 = 完整翻译；未完成时可实现；未完成时已写 ≤ 扣留长度）；连接代的成员恰是分配到它的请求，不重复，除最后一个外都有前端提交；未来的代全空，过去的代已关闭，当前代未关闭；每一代满足 `BTile`（后端提交与前 k 个请求一一对应，区间恰是它们的字节） | `ESStreamLife.LRI`、`ESStreamLife.BTileK`、`ESStreamLife.BTile`、`ESStreamLife.LInv`、`ESStreamLife.linv_init` |
| INV172 增量验证保持可完成性 | `LHead` 与 `LData` 要求 `iv`，`IVSound` 推出可实现；需要的合同是 `IVSound` 一条 | `ESStreamLife.IVSound`、`ESStreamLife.linv_step` |
| INV173 中止后已写字节的来源 | 中止的请求：前端不提交，有首部；要么未写、无连接，要么是所在代的最后一个，代上字节 = 此前请求字节 ++ 它的已写字节；已写字节是完整翻译或合法翻译的真前缀 | `ESStreamLife.abort_shape`、`ESStreamLife.member_output`、`ESStreamLife.unfinished_strict` |
| INV174 中止后不再写入 | 中止或拒绝的记录在此后的任何一步都不变 | `ESStreamLife.abort_frozen` |
| INV175 后端提交 ↔ 前端提交记录（条件性） | 第 n 个后端提交是这一代第 n 个请求；它通过了前端验证、合法、完整写入，后端读出的消息与它对应（`Obs`），区间恰是它的字节。前提：`Mono`、`PrefixC`、`FinC`、`IVSound`、`LimC`、`Faith`、`Stab` 与保守策略。反方向（前端提交 ⇒ 后端已提交）不成立：后端读取是独立事件 | `ESStreamLife.backend_commit_sound`、`ESStreamLife.read_next` |
| INV176 未完成的输出不会被重新归属 | 输出不是完整验证翻译的请求，在它的位置上没有后端提交；中止与拒绝不改变任何一代的字节 | `ESStreamLife.no_reattribution`、`ESStreamLife.kill_stream` |
| INV177 复用条件下边界保持 | 每一代除最后一个外的请求都有前端提交，字节是完整翻译；新请求进入时代上所有请求都已前端提交 | `ESStreamLife.stream_head_done`、`ESStreamLife.reuse_boundary` |
| INV178 关闭与重新打开隔离旧代 | 关闭的代保持关闭，字节不变；未来的代在使用前全空；`LClose` 保持不变量 | `ESStreamLife.closed_frozen`、`ESStreamLife.close_inv` |
| INV179 任意有限交错保持不变量 | 每一步保持 `LInv`；从初始状态出发的每条有限执行满足 `LInv` | `ESStreamLife.linv_step`、`ESStreamLife.linv_run`、`ESStreamLife.linv_reach` |
| INV180 接入 ES290，正常路径回到 ES280 | ES290 合取以上结论；没有中止、拒绝、关闭与后端读取的执行投影为 ES-VI-E2-A 的执行，`Concl280` 对投影成立 | `ESStreamLife.es290`、`ESStreamLife.proj_step`、`ESStreamLife.proj_run`、`ESStreamLife.inv180`、`ESStreamLifeH2.inv180_h2` |

## 1. 证明结构

| 事件 | 改变 | 保持 `LInv` 的理由 |
| --- | --- | --- |
| `LStart` | 新记录 | 不在任何连接上（`new_step`） |
| `LHead`、`LData` | 首部、已接收 | `iv` 守卫与 `IVSound` 给出可实现性 |
| `LConv` | 已翻译 | `Mono` |
| `LAssign` | 进入当前代末尾 | 代未关闭且不忙：代上请求都已前端提交，`BTile` 的 k 不变（`tile_ext`） |
| `LWrite` | 已写延长 | 扣留守卫给出 `LRI` 第八项；已完整写入的请求不会再变（`prefix_antisym`） |
| `LEnd` | 最终请求 | `FinC` |
| `LFCommit` | 前端提交 | 守卫要求已写 = 完整翻译 |
| `LReject`、`LRejEnd`、`LAbort` | `kill` | 未写的请求是代上最后一个，移出后 `BTile` 仍成立；写过的请求只加中止标记（`kill_inv`） |
| `LClose` | 代加一 | 未来的代全空（`close_inv`） |
| `LRead` | 后端提交 | `read_next`：下一次读取只能读到第 k+1 个请求，它必须完整写入（`unfinished_strict` 与 `no_accept_strict` 排除其余情况）；`read_inv` 把 `BTile` 延长到 k+1 |

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `linv_step`、`linv_run`、`es290` | `chk = wh = cl = true`，`Mono`、`PrefixC`、`FinC`、`IVSound`、`LimC`、`Faith`、`Stab` |
| `pp_pr` | `PrefixC`、`FinC` |
| `no_accept_strict` | `Faith`、`Stab` |
| `inv180` | `cl = true`，`Mono`、`PrefixC`、`CompleteC`、`FinC` |
| `es290_h2` | `ESStreamLifeH2.contract2`、`ESStreamLifeH2.fin2_ok`、`ESStreamLifeH2.iv2_sound`、`ESStreamLifeH2.lim2_ok`、`ESStreamLifeH2.faith2`、`ESStreamLifeH2.stab2` |

## 3. 限制

- 只有安全性，没有活性；
- `IVFin` 只定义，没有证明实例满足；
- 一代上一次只有一个未提交的请求，没有流水线；
- 正文是任意字节块，没有与 HTTP/2 帧和流量控制相连；
- 只在抽象模型上，没有在任何实现上运行。
