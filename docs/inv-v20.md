# INV-XX：跨协议响应路由的联合不变量（INV191–INV200）

INV-XIX（[`inv-v19.md`](inv-v19.md)）是流式请求与响应生命周期的不变量。本轮在 ES-VI-E3-A（[`execution-semantics-v31.md`](execution-semantics-v31.md)）的转发模型上建立不变量：代理把后端连接交出的 HTTP/1.1 响应转发回 HTTP/2 流。不变量说明每个转发项去了哪个流、为什么是这个流、何时投递，并且全部建立在请求方向已有的不变量上（ES250 的 `XInv`、字节层的 `JInv`），没有新增路由合同。

新文件：`theories/ESXRoute.v`、`theories/ESStreamRoute.v`、`theories/ESStreamRouteH2.v`、`theories/ESXRouteWitness.v`。INV01–INV190 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV191 联合归属不变量 | `XRInv`：联合状态可达（ES250）；转发项数不超过交出的响应数；第 n 个转发项的流是第 n 个交出响应的 `route` | `ESXRoute.XRInv`、`ESXRoute.xrinv_init` |
| INV192 唯一请求来源 | 每个交出的响应有唯一的所有者提交 `g1`，后端位置是 `g1` 的派发位置（`JId`） | `ESXRoute.route_chain`、`INVJLife.Owner`、`ESJoint.JId` |
| INV193 反向映射恢复原始 HTTP/2 流 | 路由到的流正是 `xmap` 中 `g1` 的流，流上的请求合法、方法一致；两个响应同流 ⇔ 同客户端 ⇔ 同后端位置 | `ESXRoute.route_chain`、`ESXRoute.route_iff`、`ESXMain.x_chain`、`ESXMain.x_inj` |
| INV194 信息响应保持归属 | 同一流上较早的响应不是最终响应，与之后的响应同位置、同客户端 | `ESXRoute.route_interim` |
| INV195 最终响应至多一次投递 | 同一流上至多一个最终响应被交出，转发记录中至多一项最终响应去这个流 | `ESXRoute.route_final_unique`、`ESXRoute.fwd_final_once` |
| INV196 提前响应不产生错误的请求提交事实 | 流式转发（包括提前响应的转发）不改变请求侧与响应侧状态；提前响应的位置上没有后端提交 | `ESStreamRoute.fwd_keeps`、`ESStreamRoute.early_route`、`ESStreamRoute.SRInv` |
| INV197 已重置的流没有新的应用层投递 | 终止的流在此后任意执行中保持终止，之后转发到它的每一项都未投递；流式模型中被中止的请求同样 | `ESXRoute.term_no_delivery`、`ESStreamRoute.abort_drop` |
| INV198 跨连接与跨代隔离 | 不同后端位置的响应去不同的流；同一连接同一代按序 | `ESXRoute.fwd_isolation` |
| INV199 有限交错保持不变量 | 每一步保持 `XRInv`；每条有限执行满足 `XRInv`；流式路由不变量 `SRInv` 同样 | `ESXRoute.xrinv_step`、`ESXRoute.xrinv_reach`、`ESStreamRoute.srinv_step`、`ESStreamRoute.srinv_reach` |
| INV200 接入 ES310，复用请求方向不变量 | ES310 合取 `XRInv` 与 ES250 的 `XInv`；路由的每个事实都从 `XInv`、`JInv` 推出 | `ESXRoute.Concl310`、`ESXRoute.es310`、`ESXMain.x_inv` |

## 1. 证明结构

| 事件 | 改变 | 保持 `XRInv` 的理由 |
| --- | --- | --- |
| `XRJ e`（ES250 的一步） | `xj` | `xmap` 与交出的响应列表只变长（`xstep_prefix`），已有转发项的 `route` 不变（`route_ext`） |
| `XRFwd` | 追加 `(x, elig x)` | 位置 = 已转发数 < 交出数，`route` 给出 `x` |

| 流式事件 | 改变 | 保持 `SRInv` 的理由 |
| --- | --- | --- |
| `SStart i x` | 请求侧开始 `i`，记下 `(i, x)` | 请求号与流号都未出现过（两个 `NoDup`） |
| `SR e` | 请求或响应侧 | `RInv` 由 `rinv_step`；已有转发项的 `Deliv` 由 `deliv_step` 保持 |
| `SFwd b g` | 追加最终响应项 | 已转发数 < 投递数 |
| `SFwdE b g` | 追加提前响应项 | 已投递提前响应，且这一代尚未转发过 |

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `route_chain`、`route_iff`、`route_final_unique`、`route_interim` | ES250 的全部前提（`ESXMain` 的节变量与假设）；`x_inv` 给出 `JInv` 与 `VInv` |
| `term_no_delivery` | 以上，加 ES240 的 `BInv` 逐层投影到核心流模型的 `MInv` |
| `es310` | 以上 |
| `srinv_step`、`early_route`、`abort_drop` | E2-C 的全部前提（`Mono`、`PrefixC`、`FinC`、`IVSound`、`LimC`、`Faith`、`Stab`，`EfC`），加流号相等可判定 |
| `xr_run`、`es309_stream` | 无（实例） |

## 3. 限制

- 跨协议部分在完整缓冲模型上，没有提前响应；
- 流式部分的流号是前端记录，未与 HTTP/2 帧层相连；
- 没有响应字段翻译与 HTTP/2 分帧（ES-VI-E3-B）；
- 只有安全性，没有活性。
