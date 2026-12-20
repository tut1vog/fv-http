# ES-V-E：请求与响应的对应（ES131–ES140）

ES-V-D（[`execution-semantics-v13.md`](execution-semantics-v13.md)）把多个客户端的请求经有限槽位送到后端，只到请求方向。本轮在它上面加响应方向：后端写出的响应被前端读出，交给某个客户端。要回答的问题是：交出去的响应属于哪个请求，交给的客户端是不是发出那个请求的客户端。

新文件：`theories/ESResp.v`（ES131–ES139）、`theories/ESRespWitness.v`（ES140）、`implementations/nginx/bridge/ImplRRCorr.v`（ES139 的适配层）。`ESUnify` 的定义与 ES01–ES130 的定义都没有改动；`ESUnify` 只改了注释与 `UClasses` 的分类（INV21，见 [`inv-v3.md`](inv-v3.md)）。通用模型不依赖 nginx。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES131 审计 | ImplRR、ImplSD、ImplRI 中哪些是通用语义、哪些是实现假设、哪些可以复用，见第 1 节 | — |
| ES132 实例与对应 | 请求实例是派发位置 `p`；响应实例是交付记录 `dlv`；`Corresponds d p` 由派发时写下的记录 `v_sent` 给出；请求的客户端 `ReqOrigin` 由派发与提交记录给出；交付目标 `d_cl` 来自队列。三者来自不同的执行记录，不按定义相等 | `ESResp.Corresponds`、`ESResp.ReqOrigin`、`ESResp.DeliveredTo`、`ESResp.Completed`、`ESResp.Unfinished` |
| ES133 等待队列 | 每个槽位一个响应侧 `rside`：服务的代次、等待最终响应的请求队列（连接内序号与客户端）、后端写出的响应、已读位置；槽位开启新代次时重置 | `ESResp.rside`、`ESResp.vst` |
| ES134 迁移 | 全部 `UStep`；后端在存活连接上写响应 `VResp`；前端读下一个响应交给队首客户端 `VRead`，最终响应出队，中间响应不出队。`URelease` 不完成任何响应 | `ESResp.VStep`、`ESResp.resp_release_not_final` |
| ES135 投影 | `v_u` 是隐藏响应步骤的观察保持模拟（`INVEvent.ObsFwdSim`），请求方向的全部结论在新模型上成立 | `ESResp.resp_proj`、`ESResp.resp_unify_reach`、`ESResp.resp_trace`、`ESResp.resp_usafe` |
| ES136 来源一致与唯一关联 | 响应对应的请求就是同一（槽位，代次，序号）上后端提交的来源；该提交读到的请求与交付目标客户端的请求相关；一个请求至多一个最终响应；最终响应之后没有对应同一请求的交付 | `ESResp.resp_src`、`ESResp.resp_commit`、`ESResp.resp_final_unique`、`ESResp.resp_exchange_shape` |
| ES137 交付目标 | `DeliveredTo d c ⇒ ∃! p, Corresponds d p ∧ ReqOrigin p c` | `ESResp.resp_owner` |
| ES138 顺序 | 同一（槽位，代次）上按请求顺序交付，最终响应严格先于下一个请求的任何响应；同一槽位上后代次的提交在前代次之后；不同槽位之间没有顺序 | `ESResp.resp_order`、`ESResp.unify_gen_order`、`ESRespWitness.resp_cross_slot` |
| ES139 与 ImplRR | ImplRR 的交付满足同一对应（唯一归属、至多一次）；它是流水线深度 1、整段交换一次交付的特例 | `ImplRRCorr.rr_corr_owner`、`ImplRRCorr.rr_corr_partial` |
| ES140 非空实例 | 两个客户端、中间响应、释放早于最终响应、未完成的请求；跨槽位交付反序 | `ESRespWitness.resp_multi`、`ESRespWitness.resp_cross_slot` |

## 1. ES131：已有响应模型的审计

| 来源 | 通用语义 | 实现假设 | 可复用的结论 |
| --- | --- | --- | --- |
| ImplRR（`implementations/nginx/bridge/ImplRR.v`） | 每条上游连接有待响应 id 队列、已读位置、后端写出的字节；交付记录客户端、请求 id、连接、交换 | 每条连接同一时间只有一个待响应请求（`RAccept` 要求队列为空）；交付对象是持有租约的客户端；一次交付一整段交换（若干中间响应加一个最终响应）；`xreader` 是 nginx 的交换读取器 | `rr_owner`（交付的客户端是发出该 id 的客户端）、`rr_unique`（不重复交付）、`rr_exchange_shape` |
| ImplSD（`ImplSD.v`） | 响应方向的 K3 | nginx 的读取器与 `RRStep` | `rr_sd_k3_resp`：只说明边界，不说明归属 |
| ImplRI（`ImplRI.v`） | 交换读取器相对 `ExchangeRefinesOn` 的精化 | nginx 的 `ngx_exchange` | `guarded_xsafe`：字节层的交换形状 |
| `Response.Exchange` | 若干中间响应后接一个最终响应 | — | 交换的形状；本轮把响应抽象成 `Rsp`，只保留“是否最终”（`fin`） |

通用模型取的是 ImplRR 的结构（逐连接队列、独立记录的交付目标），去掉 nginx 特有的三点：允许一条连接上有多个等待响应的请求（流水线），交付以单个响应为单位（中间响应与最终响应分开交付），读取器抽象为“读下一个响应”。字节层的分帧（ImplRI、`Response.Exchange`）不重做，`Rsp` 是它的抽象。

## 2. ES132–ES134：模型

状态 `ESResp.vst`：

| 字段 | 内容 | 何时写入 |
| --- | --- | --- |
| `v_u` | ES-V-D 的状态 `ust` | 请求方向的步骤 |
| `v_r k` | 槽位 k 的响应侧 `rside`：`rg` 代次、`rq` 等待队列 `(连接内序号, 客户端)`、`rin` 后端写出的响应、`rpos` 已读位置 | 开启时重置；派发时入队；读到最终响应时出队 |
| `v_sent` | 派发记录 `(槽位, 代次, 连接内序号, 派发位置)` | 派发时 |
| `v_dl` | 交付记录 `dlv`：客户端、槽位、代次、连接内序号、响应、是否最终 | 读响应时 |

迁移 `ESResp.VStep`：`VOpen`、`VDispatch` 与 ES-V-D 的开启、派发相同，另外维护响应侧与派发记录；`VOther` 是其余全部 `UStep`；`VResp k x` 要求槽位 k 有连接；`VRead k` 读 `rin` 的下一个响应，交给 `rq` 的队首客户端，记下队首的连接内序号。

对应关系的三个来源：

- `Corresponds v d p := In (d_k d, d_g d, d_j d, p) (v_sent v)`：交付记录的（槽位，代次，连接内序号）在派发记录中对应的派发位置。
- `ReqOrigin v p cl`：派发位置 p 的提交编号 g，提交 g 的客户端是 cl（`u_disp`、`u_sub`）。
- `d_cl d`：读响应时队首记录的客户端，是派发那一刻写进队列的。

`d_cl` 与 `ReqOrigin` 一致不是定义的结果：它依赖队列只在派发时入队、按 FIFO 出队、开启新代次时重置，这些都在不变量 `ESResp.VInv` 里证明（`ESResp.vinv_step`）。

协议关联、客户端身份与应用权限是三件事：`Corresponds` 是协议关联（同一连接上的位置），`ReqOrigin` 与 `d_cl` 是客户端身份；应用层是否允许该客户端看到该响应不在模型里。

`URelease`（ES-V-D 的 QRelease）释放连接供下一次派发使用，不交付、不改响应队列（`ESResp.resp_release_not_final`）。释放早于最终响应的运行见 `ESRespWitness.resp_multi`。

有限前缀语义：不要求请求得到响应。未完成的请求 `ESResp.Unfinished` 是可达的（`ESRespWitness.resp_multi`），所有结论只约束已经发生的交付。

## 3. ES135：请求方向保持

`ESResp.resp_proj`：取 `v_u` 是 `INVEvent.ObsFwdSim`，观察是请求方向的事件，响应步骤是不可见步骤。由此：

- `ESResp.resp_unify_reach`：可达状态的请求部分是 ES-V-D 的可达状态，所以 `ESUnify.unify_safe`、`ESUnify.unify_ids`、`ESUnify.unify_client_order`、`ESUnify.unify_sd` 都直接适用（`ESResp.resp_usafe`）。
- `ESResp.resp_trace`：ES-V-D 事件迹上的任何性质在新模型的请求事件迹上成立（`INVEvent.trace_transfer`）。

## 4. ES136–ES138：主要结论

**ES137。** `ESResp.resp_owner`：交给客户端 c 的响应 d，恰有一个请求 p 与它对应，且 p 是 c 发出的。存在性来自不变量中“每条交付记录有派发记录且来源一致”，唯一性来自派发记录的键（槽位，代次，序号）不重复（`ESResp.corr_fun`）。

**ES136。** 读方合同下（`faithful_tr`、`accept_stable`）：

- `ESResp.resp_src`：同一（槽位，代次，序号）上的后端提交，来源就是响应对应的请求；
- `ESResp.resp_commit`：交给 c 的响应、对应的后端提交、c 的请求三者一致，后端读到的请求与转发的请求相关（`R`）；
- `ESResp.resp_final_unique`：一个请求至多一个最终响应；`ESResp.resp_exchange_shape`：对应同一请求的交付中，最终响应之后没有别的交付，所以每个请求的交付序列是若干中间响应后接至多一个最终响应，与 `Response.Exchange` 的形状一致。

**ES138。** 三种顺序：

| 顺序 | 结论 | 条件 |
| --- | --- | --- |
| 响应交付顺序 | 同一（槽位，代次）上 `d_j` 不减，最终响应严格先于后续请求的响应（`ESResp.resp_order`） | 同一槽位同一代次 |
| 请求提交顺序 | 同一（槽位，代次）上按连接内序号提交（ES-V-D，`ESRes.res_gen_log`）；同一槽位上后代次的提交在前代次之后（`ESResp.unify_gen_order`） | 同一槽位 |
| 客户端收到的顺序 | 不同槽位之间没有顺序：同一客户端先发的请求可以后收到响应（`ESRespWitness.resp_cross_slot`） | — |

`ESResp.unify_gen_order` 是 ES-V-D 上的定理（只用 `UStep`），补上 v13 第 8 节列出的“同一槽位跨代次的提交顺序未写成定理”。

## 5. ES139：与 ImplRR 的条件对应

`ImplRRCorr.rr_corr_owner`：ImplRR 的每条交付恰对应一个请求 id，该 id 的客户端就是交付目标（来自 `ImplRR.rr_owner`）。`ImplRRCorr.rr_corr_partial`：交付是请求上的 `INVEvent.PartialMatch`（来自 `ImplRR.rr_owner`、`ImplRR.rr_unique`），允许没有交付的请求。

可以迁移的：唯一归属与至多一次。不能迁移的：ImplRR 一条连接上只有一个待响应请求，一次交付整段交换，所以多个等待请求的队列与中间响应、最终响应之间的顺序（`ESResp.resp_order`）在 ImplRR 中没有对应物。适配层放在 `implementations/nginx/bridge/`，通用模型不依赖 nginx。

## 6. ES140：非空实例

| 见证 | 内容 |
| --- | --- |
| `ESRespWitness.resp_multi` | 一个槽位，两个客户端。客户端 0 的请求派发后连接被释放，客户端 1 的请求派发到同一连接；后端写一个中间响应和一个最终响应，都交给客户端 0；客户端 1 的请求仍在队列中，`Unfinished` |
| `ESRespWitness.resp_cross_slot` | 一个客户端的两个请求在两个槽位上，第二个请求的响应先到 |

## 7. 依赖

| 结论 | 复用 | 新证明 |
| --- | --- | --- |
| `ESResp.resp_proj` 及请求方向结论 | `ESUnify` 全部结论、`INVEvent.obsfwdsim_star`、`INVCore.sim_reach_star` | 一步对应 |
| `ESResp.vinv_step` | `ESUnify.UStep` 的情形（`ESResp.uother`） | 响应侧不变量 |
| `ESResp.resp_src`、`ESResp.resp_commit` | `ESRes.res_src`、`ESUnify.unify_safe` | 派发记录与提交日志的对应 |
| `ESResp.unify_gen_order` | `INVCore.ind_invariant` | `ESResp.GenInv` |
| `ESResp.resp_owned`、`ESResp.resp_amo_final`、`ESResp.resp_partial` | `INVEvent` 的对应定义 | 无 |

## 8. 限制

1. 响应抽象为 `Rsp` 与 `fin`，没有字节层分帧；与 `Response.Exchange` 的关系只到形状。
2. 后端写什么响应不受约束：模型不要求后端为每个请求恰好写一个最终响应，只保证前端读到的响应按队列归属。后端多写或少写响应时，归属仍正确，但内容是否“回答了”那个请求不在模型里。
3. 槽位被清除后，响应侧保留旧队列直到重新开启；已在队列中的请求不再得到响应。
4. 没有 HTTP/2 多路复用、重试、响应失败后的恢复，没有应用层权限。
5. 只有安全性；没有“每个请求最终得到响应”的活性。
6. ImplRR 的对应只到唯一归属与至多一次。
