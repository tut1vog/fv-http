# ES-VI-E3-A：HTTP/1.1 响应到 HTTP/2 原始流的身份与路由（ES301–ES310）

ES-VI-E2（[`execution-semantics-v28.md`](execution-semantics-v28.md) 到 [`execution-semantics-v30.md`](execution-semantics-v30.md)）闭合了流式执行阶段。ES250（[`execution-semantics-v25.md`](execution-semantics-v25.md)）给出了 HTTP/2 → HTTP/1.1 完整缓冲联合执行上的请求方向身份链：HTTP/2 流 → 代理记录 `xmap` → HTTP/1.1 提交 → 派发 → 后端位置（槽位、代次、序号）。本轮把这条链反过来读：后端连接的前端交出的每个 HTTP/1.1 响应，经由代理自己的记录回到它的 HTTP/2 原始流。

本轮的三条原则：
1. **反向映射来自前向执行。** 路由只读代理的记录：响应属于客户端 `d_cl d`（提交序号），`route` 在 `xmap` 里取这个客户端的流。没有假设任何路由函数或路由合同。路由的正确性由 ES250 的 `ESXMain.x_chain`、`ESXMain.x_inj` 与字节层的 `ESJoint.JId`、`INVJLife.Owner` 推出；
2. **正常响应与提前响应分开处理。** 正常响应在完整缓冲的联合模型（ES250）上路由；提前响应只存在于流式模型（ES300），在那里单独路由，不为它补造任何后端提交或前端提交记录；
3. **归属、可投递性、投递三者分开。** 归属（Ownership）：响应属于哪个流，由前向身份链决定，与流的状态无关；可投递性（Eligibility）：此刻流是否还能接受响应，由 HTTP/2 一侧的流状态决定；投递（Delivery）：代理实际做了什么，记录在 `xrt`。响应字段的翻译与 HTTP/2 分帧留给 ES-VI-E3-B。

新文件：
- `theories/ESXRoute.v`：跨协议的转发模型、反向路由与主定理（ES301–ES305、ES307、ES308、ES310，INV191–INV195、INV197–INV200）；
- `theories/ESStreamRoute.v`：流式模型上提前响应与最终响应的路由（ES306，INV196，流式的 INV197）；
- `theories/ESStreamRouteH2.v`：流式路由的 HTTP 实例（ES309 第二部分）；
- `theories/ESXRouteWitness.v`：跨协议多流乱序响应与流重置的实例（ES309 第一部分）。

ES01–ES300、INV01–INV190 的定义没有改动，IP v1.0 没有改动。不变量见 [`inv-v20.md`](inv-v20.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES301 跨协议响应联合状态与事件 | `xrs`：ES250 的联合状态 `xj`，加代理的转发记录 `xrt`（每项是目标流与是否投递）。事件 `xrev`：`XRJ e` 是 ES250 的一步，转发记录不变；`XRFwd` 取下一个尚未转发的 HTTP/1.1 响应，按 `route` 找到流，记下此刻的可投递性 `elig` | `ESXRoute.xrs`、`ESXRoute.xrev`、`ESXRoute.XRStep`、`ESXRoute.XRInit`、`ESXRoute.XRR` |
| ES302 HTTP/1.1 响应位置 ↔ 请求派发位置 | 每个交出的响应 `d`，其后端位置 `(d_k, d_g, d_j)` 恰是它所属提交 `g1` 的派发位置：`JId` 成立，`g1` 是它唯一的 `Owner` | `ESXRoute.route_chain` |
| ES303 反向路由复用 ES250 身份链 | `route J d = Some x`，`x` 正是 `xmap` 里第 `g1` 项的流，流上的请求合法，方法与 HTTP/2 一侧记录的一致；两个响应去同一个流 ⇔ 同一个客户端 ⇔ 同一个后端位置 | `ESXRoute.route`、`ESXRoute.route_chain`、`ESXRoute.route_same_owner`、`ESXRoute.route_iff` |
| ES304 正常最终响应只有唯一原始流 | 同一个流至多有一个最终响应被交出：两个最终响应路由到同一个流，则它们是同一个位置的响应 | `ESXRoute.route_final_unique` |
| ES305 信息响应与最终响应的序列关联 | 同一个流上，较早的响应都不是最终响应，与之后的响应来自同一个后端位置、同一个客户端 | `ESXRoute.route_interim` |
| ES306 提前响应接入反向路由 | 流式模型中前端在开始请求 `i` 时记下它的流 `x`（`SStart`），这是唯一的路由信息。转发的提前响应：位置正是这一代尚未提交的那个位置，这一代已停止，请求写过字节，后端在这个位置没有提交，流 `x` 只属于这个请求；转发不改变请求侧与响应侧的任何事实 | `ESStreamRoute.sstep`、`ESStreamRoute.early_route`、`ESStreamRoute.final_route`、`ESStreamRoute.fwd_keeps` |
| ES307 目标流已重置或关闭 | 转发一步不改变联合状态；记下的投递标志恰是流此刻是否非终止。终止状态在此后任意执行中不变，此后转发到这个流的每一项都不投递。归属不受影响：重置的流仍是响应的唯一所有者 | `ESXRoute.fwd_three`、`ESXRoute.term_no_delivery`、`ESXRoute.xstep_term`、`ESStreamRoute.abort_drop` |
| ES308 多个后端连接交错与独立调度 | 来自不同后端位置（另一个连接、同一槽位的另一代、同一连接上的另一个请求）的响应永远不会去同一个流；同一连接同一代上的响应按该连接的顺序转发；不同连接之间没有顺序约束 | `ESXRoute.fwd_isolation`、`ESResp.resp_order` |
| ES309 实例 | 跨协议：流 1 的 POST 与流 3 的 GET，POST 先派发到槽位 0，GET 到槽位 1，客户端在 POST 交付后重置流 1；后端先交出槽位 1 的响应。转发记录是 `[(k3, true); (k1, false)]`：GET 的响应投递到流 3，POST 的响应路由到流 1，但流 1 已是 `SRst`，不投递。流式：请求 1（流 101）得到提前的 413，投递；之后中止请求 1、关闭第 0 代，请求 3（流 103）在第 1 代得到 200；若提前响应在中止之后才转发，它仍路由到流 101，但不投递 | `ESXRouteWitness.xr_run`、`ESXRouteWitness.xr_run_h1`、`ESStreamRouteH2.es309_stream` |
| ES310 主定理 | 从初始状态出发的每条有限执行：转发不变量 `XRInv`；ES250 的 `XInv`；每个转发项的完整身份链（派发位置、`JId`、后端位置、`xmap` 中的流、请求合法、方法一致）；每个流至多一个最终响应，之前的都是信息响应；不同后端位置去不同的流，同一连接按序；终止的流此后不再投递；转发不改变联合状态 | `ESXRoute.Concl310`、`ESXRoute.es310` |

INV191–INV200 见 [`inv-v20.md`](inv-v20.md)。

## 1. 归属、可投递性与投递

| 性质 | 由什么决定 | 何时可以变化 | 定理 |
| --- | --- | --- | --- |
| 归属：响应属于哪个流 | 前向身份链：`d_cl d` → `xmap` 第 `d_cl d` 项；`xmap` 只追加 | 永不变化：一旦路由成功，此后任意执行中路由相同 | `ESXRoute.route_chain`、`ESXRoute.route_ext`、`ESXRoute.route_iff` |
| 可投递性：流此刻能否接受 | HTTP/2 一侧核心流状态非终止（`elig`） | 由非终止变为终止（重置、关闭）后不再回来 | `ESXRoute.elig`、`ESXRoute.xstep_term`、`ESXRoute.term_no_delivery` |
| 投递：代理做了什么 | 转发时记下的 `elig` | 记下后不变（`xrt` 只追加） | `ESXRoute.fwd_three` |

三者彼此独立：`xr_run` 中流 1 的响应有确定的所有者（流 1），但不可投递，因而未投递；归属并没有因为流被重置而转移给别的流。

## 2. 正常响应与提前响应

| | 正常最终响应 | 提前响应 |
| --- | --- | --- |
| 模型 | 完整缓冲（ES250，`ESXRoute`）与流式（ES300，`ESStreamRoute`） | 只在流式（`ESStreamRoute`） |
| 所属位置 | 后端第 n 个提交的位置 | 这一代尚未提交的那个位置（`length s_bc`） |
| 后端提交 | 有，且消息与前端最终请求对应（`Obs`） | 没有：这个位置上没有提交（`early_route` 第六项） |
| 前端最终验证 | 已验证、合法、完整写入（`final_route`） | 不要求，可以从未验证（`ESStreamRespH2.es299_boundary`） |
| 路由来源 | `ESXRoute`：`xmap`；`ESStreamRoute`：开始时记下的流 | 开始时记下的流 |
| 转发是否改变提交事实 | 不改变 | 不改变（`fwd_keeps`） |
| 目标流不可用时 | 记为未投递（`term_no_delivery`） | 记为未投递（`abort_drop`） |

提前响应的路由不经过任何提交记录：`SFwdE` 只用 `r_er`（提前响应）与这一代未提交位置上的请求号。模型中没有任何一步把提前响应变成最终响应，也没有为它补造提交。

## 3. 证明结构

- 路由正确性（ES302、ES303）：`ESXJoint.x_sub_src` 说第 `g` 个提交属于客户端 `g`；`INVJLife.JInv` 给出交出的每个响应唯一的 `Owner`、所有者的 `JId`；`ESXMain.x_chain` 把派发位置连到 `xmap`；`ESXMain.x_inj` 给出逐环单射，于是 `route_iff`。
- 最终响应唯一（ES304、INV195）：`JInv` 中每个所有者至多一个最终响应，加上所有者由流唯一确定。
- 终止稳定（ES307、INV197）：HTTP/2 一侧的执行投影到核心流模型（`brun_proj`、`xrun_flow`、`frun_base`、`trun_core`），核心流模型中终止状态不复活（`no_revival`），所需的 `MInv` 由 ES240 的不变量逐层投影得到。
- 联合不变量（INV191、INV199）：`XRSJ` 一步只让 `xmap` 与交出的响应列表变长，已路由的项仍路由到同一个流（`xstep_prefix`、`route_ext`）；`XRSF` 只追加下一项。

## 4. 证明状态与剩余义务

| 义务 | 状态 | 说明 |
| --- | --- | --- |
| 反向映射从前向执行推出 | 已证 | 没有路由合同 |
| 最终响应唯一、信息响应先行 | 已证 | `route_final_unique`、`route_interim` |
| 重置或关闭的流不再投递 | 已证 | 跨协议与流式各一 |
| 多后端连接独立 | 已证 | 位置不同 ⇔ 流不同；同连接有序 |
| 提前响应在跨协议完整缓冲模型中 | 不存在 | 完整缓冲模型中后端在提交之后才回答；提前响应只在流式模型中路由 |
| 流式模型与 HTTP/2 帧的连接 | 未做 | 流式模型的“流”是前端记下的标识，未与 ES240 的 HTTP/2 状态相连 |
| 响应字段翻译、HTTP/2 分帧 | 未做 | ES-VI-E3-B |
| 活性（每个响应最终被转发） | 未做 | 只有安全性 |

## 5. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **路由只应依赖代理自己的记录**（`route_chain`、`route_iff`）。模型中响应的目标流完全由“它回答哪个提交”决定，而这由后端位置唯一确定。实现若按别的信息（例如响应内容、到达顺序、连接池中的“当前”请求）选择目标流，就没有这个单射性；检查跨连接或跨代时的配对表如何维护。
- **一个流至多一个最终响应**（`route_final_unique`）。后端在同一个位置上多给一个最终响应（例如 100-continue 之后的两个 2xx），在模型中不会产生第二个最终响应；实现若不检查，就可能把多余的响应送给下一个复用同一配对项的流。
- **重置不转移归属**（`fwd_three`、`xr_run`）。流被重置之后，它的响应仍属于它，只是丢弃。实现若在重置时释放配对项，而后端的响应稍后才到，需要检查这个响应会不会被配给新的流。
- **提前响应没有提交事实**（`early_route`、`fwd_keeps`）。提前响应回答的请求从未被后端提交；实现若在转发提前响应时记“请求已完成”，日志与计费会出现后端从未处理过的请求。
- **不同连接之间没有顺序**（`fwd_isolation`）。顺序只在同一连接同一代内成立；依赖全局 FIFO 的配对在多后端连接下不成立。

## 6. 限制

- 跨协议部分建立在 ES250 的完整缓冲联合模型上：一个后端连接上的响应按派发顺序交出，提前响应不存在；
- 流式部分的“流”是前端在开始请求时记下的标识，可投递性是“未中止”，未与 HTTP/2 帧层的流状态相连；
- 响应只是值：字段翻译（hop-by-hop 字段、状态行到 `:status`）与 HTTP/2 分帧都未建模；
- 转发记录只说明是否投递，不建模丢弃之后对后端连接的处理；
- 只有安全性，没有活性；只在模型中证明，没有在任何实现上运行。

## 7. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-E3-B | 响应字段转换与 HTTP/2 分帧：把路由后的响应写成目标流上的 HEADERS/DATA，与 ES230 的响应合法性相连 |
| ES-VI-F | 双向跨协议端到端（含基于处理证据的重试） |
| ES-F | 总结、假设审计、冻结 |
