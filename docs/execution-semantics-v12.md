# 执行语义 ES-V-C：持久连接与跨客户端共享（ES111–ES120）

ES-V-A（v10）的连接池里，请求只是一个全局下标：谁发出的没有建模，分配严格按全局顺序进行。ES-V-B（v11）处理的是物理槽位的跨代复用。本轮转向同一条逻辑连接在生命周期内的持续使用：多个客户端提交请求，调度器按每个客户端的顺序、在客户端之间任意交错地把请求派发到任意空闲的打开连接上，一条持久连接先后承载不同客户端的请求。

新文件是 `theories/ESShare.v`（模型、精化与定理）和 `theories/ESShareWitness.v`（实例）。证明使用本轮同时建立的不变量框架 `INVCore`（[`inv-v1.md`](inv-v1.md)）。SD、DA、ES01–ES110 的定义都没有改动。本轮只看请求方向：没有响应、重试、中止、HTTP/2 多路复用；也没有与 ES-V-B 的资源模型组合。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| ES111 审计 | v10 不建模客户端；全局请求下标同时充当提交顺序和派发顺序；释放后连接可以再次分配（已是持久使用），但分配严格按全局顺序 | 第 1 节 |
| ES112 身份 | 提交下标 g 对应（客户端，请求）；客户端内序号 `cidx`；派发位置 p；提交 `(i, k, q)` → p → g → （客户端，客户端内序号） | `ESShare.xst`、`ESShare.cidx`、`ESShare.Origin` |
| ES113 生命周期 | 存活（占用槽位）、占用（前端正在写）、在途（已分配、未提交）、等待（未占用但有在途请求）；占用 ⇒ 可分配 ⇒ 存活；每个已分配请求要么已在日志中提交，要么在途；读方合同下提交数不超过分配数 | `ESShare.Alive`、`ESShare.Allocated`、`ESShare.InFlight`、`ESShare.Waiting`、`ESShare.share_lifecycle`、`ESShare.share_committed_le` |
| ES114 调度语义 | 提交、打开、派发（任意客户端中最早未派发的请求，派发到任意打开且空闲的连接）、释放、后端步骤、提交、关闭、回收 | `ESShare.XStep` |
| ES115 身份保持与唯一 | 每个提交至多派发一次；派发项都来自提交且请求相同；（连接，序号）唯一确定派发位置；（客户端，客户端内序号）唯一确定提交 | `ESShare.share_ids`、`ESShare.cidx_inj`、`ESShare.share_inv` |
| ES116 投影 | 每条连接的投影是合法的单连接执行 | `ESShare.share_proj` |
| ES117 逐客户端来源与隔离 | 读方合同下每个提交恰有一个来源提交，来源属于唯一的客户端，客户端内序号唯一确定它，读方取到的请求与该客户端自己的请求相关；没有一个来源被两个提交使用 | `ESShare.share_prov`、`ESShare.share_origin_fun`、`ESShare.share_client_unique`、`ESShare.share_amo` |
| ES118 顺序关系 | 派发按每个客户端的提交顺序；一条连接上的请求按派发顺序；同一连接上提交按连接内顺序记入日志；所以同一客户端在同一连接上的两个请求按客户端顺序提交。跨连接时不成立，也没有全局完成顺序 | `ESShare.share_client_order`、`ESShare.pool_logmono`、`ESShareWitness.cross_conn_inversion` |
| ES119 兼容与迁移 | 共享模型经函数 `alpha` 被连接池多步模拟（一次派发对应前端追加和分配两步），所以 ES-V-A 的全部结论在每个可达状态的像上成立；只有一个客户端时派发顺序就是提交顺序，即连接池的全局顺序 | `ESShare.share_fwdsim`、`ESShare.share_pool`、`ESShare.share_pinv`、`ESShare.share_single` |
| ES120 实例 | 一条连接先后承载两个客户端的请求，后提交的客户端先派发、先提交，每个提交的来源是它自己客户端的请求；同一客户端两个请求在两条连接上完成顺序相反 | `ESShareWitness.shared_persistent`、`ESShareWitness.cross_conn_inversion` |

## 1. ES111：连接池对客户端的假设

| 假设 | v10 中 | 本轮 |
| --- | --- | --- |
| 请求的发出者 | 不建模：`p_reqs` 只是请求列表 | 每个提交带客户端身份 |
| 请求身份 | 全局下标 g 同时是到达顺序和派发顺序 | 分开：提交下标 g、客户端内序号、派发位置 p |
| 派发顺序 | `PAssign` 总是取下一个全局请求 | 取任意客户端中最早未派发的请求：每个客户端内 FIFO，客户端之间任意交错 |
| 连接的再次分配 | `PRelease` 之后可以再 `PAssign`：已经是持久使用 | 不变；一条连接上的请求可以来自不同客户端 |
| 释放的含义 | 前端不再等这个请求，与提交、响应无关 | 不变 |
| 归属 | 提交 → 全局请求（`GlobalProvenance`） | 提交 → 派发位置 → 提交 → 客户端请求 → 客户端 |

## 2. ES112–ES114：模型

`ESShare.xst`：提交列表 `x_sub`（每项是客户端与请求）、派发列表 `x_disp`（每项是提交下标与请求）、连接（与 v10 相同的 `ESPool.pconn`，`c_reqs` 中是派发位置）、提交日志。

| 步骤 | 条件 | 效果 |
| --- | --- | --- |
| `XSubmit cl r` | — | 客户端 cl 提交请求 r |
| `XOpen k` | `k < N`，槽位空闲 | 新连接 |
| `XDispatch i g` | 连接 i 打开且空闲；g 已提交、未派发；同一客户端更早的提交都已派发 | g 追加到派发列表，派发位置分配给 i，在 i 上写出 |
| `XRelease`、`XBack`、`XCommit`、`XClose`、`XReclaim` | 与 v10 相同 | 与 v10 相同 |

**身份链。** 提交 `(i, k, q)` 是连接 i 上第 k 个请求，即派发位置 `p = c_reqs[k]`；派发项 `x_disp[p] = (g, r)`；提交项 `x_sub[g] = (cl, r)`；客户端内序号 `ESShare.cidx x_sub g` 是 cl 在 g 之前的提交数。`ESShare.Origin x m g`：第 m 个提交沿这条链到达 g。

**ES113 生命周期。** 在 `ESPool.pconn` 上定义四个谓词：`ESShare.Alive`（占用槽位）、`ESShare.Allocated`（前端正在写）、`ESShare.InFlight c k`（第 k 个请求已分配、尚未提交）、`ESShare.Waiting`（未占用，但还有在途请求：持久连接在两次使用之间的状态）。`ESShare.share_lifecycle`：占用 ⇒ 可分配 ⇒ 存活，且每个已分配的请求要么已在日志中提交，要么在途。`ESShare.share_committed_le`：读方合同下提交数不超过分配数。

## 3. ES119：与连接池的对应

`ESShare.alpha x` 是一个连接池状态：请求列表是派发列表中的请求，下一个请求是派发数，连接与日志相同。`ESShare.share_fwdsim`：这是一个 `INVCore.FwdSimStar`。提交步骤对应零步，派发对应 `PFront` 与 `PAssign` 两步，其余各对应一步。`ESShare.share_pool`：每个可达共享状态的像是可达的连接池状态；`ESShare.share_pinv`：`PInv` 在每个像上成立。所以 v10 的分配单射、隔离、日志准确、全局来源、全局至多一次，在共享模型上都直接成立。

**单客户端退化。** `ESShare.share_single`：只有一个客户端时，派发列表中的提交下标恰好是 `0, 1, …`，即派发顺序就是提交顺序，也就是连接池的全局顺序。

## 4. ES115–ES117：身份与逐客户端来源

**共享不变量 `ESShare.SInv`**（`ESShare.share_inv`），用 `INVCore.rel_invariant` 在 `PInv` 已知的状态上证明：

1. `ESShare.DispSub`：每个派发项来自一个提交，请求相同；
2. `ESShare.DispUnique`：没有提交被派发两次；
3. `ESShare.DownClosed`：派发了一个提交，同一客户端更早的提交都已派发；
4. `ESShare.ClientFIFO`：同一客户端的提交按提交顺序派发；
5. `ESShare.ConnSorted`：一条连接上的请求按派发顺序排列（证明用到 `PInv` 中的隔离：已分配位置都小于派发数）。

**ES115。** `ESShare.share_ids`：派发唯一，派发项有来源，`(i, k) ↦ p` 单射。`ESShare.cidx_inj`：同一客户端、客户端内序号相同的两个提交是同一个。

**ES117。** `ESShare.share_prov`（读方合同下）：第 m 个提交有来源 g，来源唯一（`ESShare.share_origin_fun`），g 是客户端 cl 的提交，`(cl, cidx g)` 唯一确定 g，读方取到的请求与 cl 自己的请求 r 相关：

    ∀ 提交 m,  ∃! g,  Origin(m, g)  ∧  x_sub[g] = (cl, r)  ∧  R q (view (fwd r))

`ESShare.share_client_unique`：一个提交只归属一个客户端。`ESShare.share_amo`：两个提交的来源相同则是同一个提交，不需要读方合同。跨客户端的归属隔离就是这两条的合取：客户端 A 的提交不会带着客户端 B 的请求，也不会有一个请求被两个提交使用。

## 5. ES118：三种顺序

| 顺序 | 结论 | 依据 |
| --- | --- | --- |
| 每个客户端的派发顺序 | 与提交顺序一致 | `ESShare.ClientFIFO` |
| 一条连接上的顺序（局部 FIFO） | 连接上的请求按派发顺序；提交按连接内序号记入日志 | `ESShare.ConnSorted`、`ESShare.pool_logmono` |
| 同一客户端、同一连接上的完成顺序 | 按客户端提交顺序 | `ESShare.share_client_order` |
| 同一客户端、不同连接上的完成顺序 | 不保证：可达实例中后提交的先完成 | `ESShareWitness.cross_conn_inversion` |
| 全局完成顺序 | 不存在：日志顺序可以与提交顺序、派发顺序都不同 | 同上，以及 `ESShareWitness.shared_persistent` |

`ESShare.pool_logmono` 是连接池上的新不变量：同一连接的两个日志项，先记的序号小。它用 `INVCore.rel_invariant` 相对于 `PInv` 证明，然后经 `share_pool` 用在共享模型上。

## 6. ES120：实例与依赖审计

- `ESShareWitness.shared_persistent`：容量 1。客户端 0 提交 `[5]`，客户端 1 提交 `[6]`；打开一条连接；先派发客户端 1 的请求，释放后在同一连接上派发客户端 0 的请求；后端依次读出两个请求。日志 `[(0,0,[6]); (0,1,[5])]`，连接的分配序列是 `[0; 1]`，第 0 个提交的来源是客户端 1 的提交，第 1 个是客户端 0 的。
- `ESShareWitness.cross_conn_inversion`：容量 2。一个客户端提交 `[5]`、`[6]`，分别派发到两条连接；第二条连接先提交。日志 `[(1,0,[6]); (0,0,[5])]`：同一客户端后提交的请求先完成。

| 结论 | 依赖 |
| --- | --- |
| `ESShare.share_fwdsim`、`ESShare.share_pool`、`ESShare.share_pinv`、`ESShare.share_inv`、`ESShare.share_ids`、`ESShare.cidx_inj`、`ESShare.share_origin_fun`、`ESShare.share_client_unique`、`ESShare.share_amo`、`ESShare.share_proj`、`ESShare.share_lifecycle`、`ESShare.pool_logmono`、`ESShare.share_client_order`、`ESShare.share_single` | 无 |
| `ESShare.share_prov`、`ESShare.share_committed_le` | 读方合同 `faithful_tr`、`accept_stable` |

全部结论在 `Print Assumptions` 下闭合（`scripts/check-es.sh`）。

## 7. 限制与待办

1. 只有请求方向。来源是“派发记录”意义上的授权：提交的来源是调度器派发到这个位置的那个客户端请求。没有响应，所以没有讨论响应回到哪个客户端。
2. 调度器是抽象的：任意客户端中最早未派发的请求、任意空闲连接。没有建模按客户端绑定连接、连接亲和、优先级等策略。
3. 本轮没有与 ES-V-B 的资源模型组合：共享模型的连接仍按逻辑连接保存状态。两者都精化到 v10 的连接池，这并不推出组合安全；组合在 ES-V-D 建立（[`execution-semantics-v13.md`](execution-semantics-v13.md)）。
4. 没有重试、中止、HTTP/2 多路复用和连接迁移（ES-VI 及以后）。
5. 全部结论是模型内的证明与见证，没有在任何真实实现或环境中运行。
