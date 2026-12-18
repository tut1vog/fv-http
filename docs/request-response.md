# 请求与响应关联（RR）

`bridge/theories/ImplRR.v` 在连接池模型 `ImplPool` 上加入响应方向：后端在每个上游连接上写出的响应字节，nginx 读取它们，再把每个响应交给某个客户端。`bridge/theories/ImplRRWit.v` 是两个具体运行。

要回答的问题是：一个客户端收到的响应，是不是对它自己的请求的回答；一个连接上的字节会不会被错配到另一条请求、另一个客户端。

## 模型

在 `ImplPool` 的状态 `pst` 之外，每个上游连接多了响应一侧 `rup`，全局多了投递记录 `r_ev` 与发送时刻记录 `r_mk`：

| 字段 | 内容 |
| --- | --- |
| `r_in` | 后端在该连接上写出的响应字节 |
| `r_pos` | nginx 已读到的位置 |
| `r_pend` | 已发出、还没读到最终响应的请求 id（RR02） |
| `r_dead`、`r_fin` | nginx 不再使用该连接；后端关闭了写端 |
| `r_ans`、`r_cur`、`r_bad` | 后端一侧：它对已读请求的完整回答、正在写的回答中已写出的临时响应、是否写过回答以外的字节 |
| `r_ev` | 投递事件 `EV 客户端 id 连接 响应 连接状态 起点 终点`，按发生顺序 |
| `r_mk` | 每个 id 发出时，它的连接已有多少响应字节 |

请求实例（RR01）的 id 是它在转发记录 `p_log` 中的位置。两条内容相同的请求有不同的 id。

步 `RRStep`：

| 步 | 内容 |
| --- | --- |
| `RPool` | `ImplPool` 中不发请求、不改租用的步（客户端字节、nginx 读客户端、后端读请求等） |
| `RAccept` | 发送请求：连接上没有等待中的请求，nginx 没有停用它，且没有未读的响应字节（RR08）；新 id 进入 `r_pend` |
| `RRelease` | 归还：同样要求没有等待中的请求、没有未读字节、未停用（RR08） |
| `RUpClose` | nginx 关闭连接，`r_dead` |
| `RAnsI`、`RAnsF` | 后端对它读到的下一条请求写一个临时响应，或写最终响应完成回答；回答须满足 `Server.one_ok`、`Server.server_ok`（RFC 9110 对回答的要求） |
| `RJunk` | 后端写任意字节（`r_bad`） |
| `RFin` | 后端关闭写端 |
| `RRead` | nginx 用读者 `xr` 读一次交换（RR03），上下文是它为队首 id 写出的请求：方法、是否提出 Upgrade（RR04）；读到的交换交给持有该连接的客户端（RR07）；`CKeep` 以外的连接状态使连接停用 |

读者 `xr` 是参数。`rr_e2e` 与 `rr_exchange_shape` 取 `Response.spec_exchange rp`（任意响应 profile）：先读若干临时响应，再读一个最终响应，算一次交换（RR05）。

## 结果

全部无公理（`scripts/check-assumptions.sh` 的「RR request and response」一块，26 条）。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| RR01 | `rr_instance` | 对 id `k`，`p_log` 第 `k` 项是 `(i, u, q)`：`q` 是客户端 `i` 的第 `j` 个提交（`j` 是 `k` 之前 `i` 的项数），占 `i` 字节中的第 `j` 个区间（前 `j` 个提交铺满 `[0, b)`，`q` 占 `[b, b')`，其余铺满 `[b', b->pos)`）；它也是连接 `u` 上的第 `m` 条请求。这把评审提出的 `(u, k) → (i, j) → [a_j, a_{j+1})` 写成一条定理 |
| RR02 | `rr_queue` | 连接 `u` 上的 id 序列 = 已投递事件的 id（按顺序）++ 等待中的 id；等待中的至多一个；空闲连接没有等待中的；关闭的连接已停用 |
| RR03、RR04 | `rr_read`、`rr_chain` | 每个事件的响应是 `xr` 在该连接字节的一段上读出的，上下文是 nginx 为该 id 写出的请求；各事件的字节段在连接上首尾相接，从 0 开始；起点等于该 id 发出时连接已有的字节数，所以请求发出前到达的字节不会算作它的响应 |
| RR05 | `rr_exchange_shape` | 用 `spec_exchange` 时，每个事件的响应是若干临时响应加一个最终响应 |
| RR06、RR07 | `rr_owner`、`rr_unique` | 每个事件的 id 是在它被读出的连接上发出的，接收者就是发出该请求的客户端；没有 id 被投递两次 |
| RR08 | `RAccept`、`RRelease` 的前提，`rr_queue`、`rr_dead_frozen` | 归还与复用都要求前一条请求已有最终响应、没有未读字节；停用的连接此后不再发请求、不再读响应 |
| RR09 | `ImplRRWit.rr_sat` | 两个客户端、一个上游连接：客户端 0 的 POST，后端答 100 再答 200；归还后客户端 1 的 GET，后端答 200。客户端 0 收到 100 与 200，客户端 1 收到它自己的 200；`rr_e2e` 的全部前提成立 |
| RR05 反例 | `ImplRRWit.naive_leak` | 同样的客户端与后端，但 nginx 把第一个响应当作整个回答（`naive`）：100 交给客户端 0，连接此时没有未读字节、没有等待中的请求，于是归还并发送客户端 1 的 GET；随后后端为客户端 0 的 POST 写的 200 被当作 GET 的回答交给客户端 1。后端只写了合规的回答（`r_bad = false`） |
| RR10 | `rr_e2e`、`rr_pool` | 见下 |

### RR10：组合定理

`rr_e2e`：在 `pool_secure` 的适用范围内（`HostCfg`、`Bound`、`Scope`、`concat (part b) = b`，后端读请求用 `spec_full_mr prof`），nginx 用 `spec_exchange rp` 读响应，若某连接的后端只写合规回答（`r_bad = false`），则交给客户端 `c` 的每个事件 `e` 满足：

- 存在 `q`，`p_log` 的第 `e_id e` 项是 `(c, e_u e, q)`；`q` 是 `c` 的提交之一，且是 nginx 在 `c` 自己字节的一个连续区间上的判定（`FromWire`）；
- 后端在该连接上读到的第 `j` 条请求 `a`（`j` 是 `e` 在该连接事件中的序号）与 nginx 为 `q` 写出的请求 `req_sim`；
- 后端对 `a` 的回答 `ans` 满足 `server_ok a ans`，且 `e` 中的响应逐个 `rsp_sim` 于 `ans`。

即：客户端收到的，是后端对由该客户端字节构成的那条请求的回答。

`rr_pool`：`ImplRR` 的每个可达状态，其池部分是 `ImplPool` 的可达状态；`ImplPool` 的全部定理（`pool_tiles`、`pool_log`、`pool_secure`、`pool_isolation` 等）因此对它成立。`rr_e2e` 的证明直接用了 `pool_isolation` 与 `pool_secure`。

## 与 CP 的关系

- CP 中 `PRelease` 可在任意时刻发生，这是对请求方向的放宽。RR 把归还收紧为「前一条请求已有最终响应、没有未读字节」，并证明了在此约束下的完整请求—响应—归还生命周期可达（`rr_sat`）。
- CP 的 `pool_isolation` 是请求来源隔离（Request Provenance Isolation）：后端读到的请求可追溯到唯一的客户端与其字节区间。RR 加上了响应方向的归属：响应交给发出对应请求的客户端（`rr_owner`），且在后端合规时内容就是对该请求的回答（`rr_e2e`）。
- 仍未覆盖：观察意义上的非干扰（改变其他客户端的输入不影响本客户端的可观察结果）、跨客户端响应内容保密。

## 范围

| 不在模型内 | 说明 |
| --- | --- |
| nginx 实际的上游响应解析器 | 模型中 nginx 用 `spec_exchange` 读交换。`NgxResp.ngx_resp_dev_1xx` 显示 nginx 的上游解析器把一个带 Content-Length 的 100 当作有内容的响应读；nginx 收到 1xx 后的处理（是否当作最终响应、是否复用连接）不在模型内。`naive_leak` 说明这类处理若把临时响应当作最终响应并复用连接，响应会交错到别的客户端 |
| 把响应写回客户端 | 投递是一个事件，客户端连接上的写出没有建模 |
| 流水线 | 一个连接上同时至多一个等待中的请求（nginx 的上游连接不做流水线） |
| 超时、后端提前响应 | nginx 可在任意时刻关闭连接（`RUpClose`），后端可在任意时刻写任意字节（`RJunk`）；合规性结论只对没有 `RJunk` 的连接 |
| 反向嵌入 | CP08 的 `raw_embeds` 是单向的（单连接模型的每个执行都在池中）；反方向尚未证明 |
