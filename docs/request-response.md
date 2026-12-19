# 请求与响应关联（RR）

`implementations/nginx/bridge/ImplRR.v` 在连接池模型 `ImplPool` 上加入响应方向：后端在每个上游连接上写出的响应字节，nginx 读取它们，再把每个响应交给某个客户端。`implementations/nginx/bridge/ImplRRWit.v` 是两个具体运行。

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
| `RAccept` | 发送请求：连接上没有等待中的请求，nginx 没有停用它，没有未读的响应字节（RR08），后端没有关闭写端（RRC06）；新 id 进入 `r_pend` |
| `RRelease` | 归还：同样要求没有等待中的请求、没有未读字节、未停用、后端未关闭写端（RR08、RRC06） |
| `RUpClose` | nginx 关闭连接，`r_dead` |
| `RAnsI`、`RAnsF` | 后端对它读到的下一条请求写一个临时响应，或写最终响应完成回答；回答须满足 `Server.one_ok`、`Server.server_ok`（RFC 9110 对回答的要求） |
| `RJunk` | 后端写任意字节（`r_bad`） |
| `RFin` | 后端关闭写端 |
| `RRead` | nginx 用读者 `xr` 读一次交换（RR03），上下文是它为队首 id 写出的请求：方法、是否提出 Upgrade（RR04）；读到的交换交给持有该连接的客户端（RR07）；`CKeep` 以外的连接状态使连接停用 |

读者 `xr` 是参数。`rr_exchange_shape` 取 `Response.spec_exchange rp`（任意响应 profile）：先读若干临时响应，再读一个最终响应，算一次交换（RR05）。`rr_e2e` 起初也只对 `spec_exchange rp` 证明，RRC09 起对任何满足读者契约 `ExchangeRefines xr rp` 的 `xr` 成立（见下文「响应方向的闭合（RRC）」）。

## 结果

全部无公理（`scripts/check-assumptions.sh` 的「RR request and response」一块，26 条；RRC 的新增定理见下文，另一块 26 条）。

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

`rr_e2e`：在 `pool_secure` 的适用范围内（`HostCfg`、`Bound`、`Scope`、`concat (part b) = b`，后端读请求用 `spec_full_mr prof`），nginx 用满足 `ExchangeRefines xr rp`（RC 起只需 `ExchangeRefinesOn ResponseDomain xr rp`，见 `response-contract.md`）的读者 `xr` 读响应（`spec_exchange rp` 本身满足，`rr_e2e_rfc`），若某连接的后端只写合规回答（`r_bad = false`），则交给客户端 `c` 的每个事件 `e` 满足：

- 存在 `q`，`p_log` 的第 `e_id e` 项是 `(c, e_u e, q)`；`q` 是 `c` 的提交之一，且是 nginx 在 `c` 自己字节的一个连续区间上的判定（`FromWire`）；
- 后端在该连接上读到的第 `j` 条请求 `a`（`j` 是 `e` 在该连接事件中的序号）与 nginx 为 `q` 写出的请求 `req_sim`；
- 后端对 `a` 的回答 `ans` 满足 `server_ok a ans`，且 `e` 中的响应逐个 `rsp_sim` 于 `ans`。

即：客户端收到的，是后端对由该客户端字节构成的那条请求的回答。

`rr_pool`：`ImplRR` 的每个可达状态，其池部分是 `ImplPool` 的可达状态；`ImplPool` 的全部定理（`pool_tiles`、`pool_log`、`pool_secure`、`pool_isolation` 等）因此对它成立。`rr_e2e` 的证明直接用了 `pool_isolation` 与 `pool_secure`。

## 响应方向的闭合（RRC）

RR 证明了归属与端到端内容，但读者固定为 `spec_exchange`，`rr_e2e` 的下标只隐含在证明里。RRC 把响应方向补成和请求方向（AD2 的来源、消费区间）对称的形状。全部无公理（`scripts/check-assumptions.sh` 的「RRC response closure」一块，26 条）。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| RRC01 | `rr_e2e_indexed` | `rr_e2e` 的结论加上四个下标的显式绑定：`e` 是连接 `u` 上第 `j` 个投递事件（`nth_error (filter (ev_on u) r_ev) j = Some e`）；`e_id e` 是 `u` 上发出的第 `j` 个 id（`nth_error (ids_on p_log u) j`）；`p_log` 中在 `u` 上的第 `j` 项是 `(e_cl e, u, q)`；后端在 `u` 上读到的第 `j` 条请求是 `a`，第 `j` 个回答是 `ans`。`rr_e2e` 现在是它的推论 |
| RRC02 | `line_suffix`、`Fields_suffix`、`Chunked_suffix`、`Body_suffix`、`Resp_suffix`、`Exchange_suffix`、`exchange_suffix` | `spec_exchange rp` 成功时，剩余字节是输入的后缀：`x = q ++ x'`（`XSuffix`）。逐层从行、字段、chunked、消息体、单个响应到交换证明 |
| RRC03 | 同上（`q <> []`） | 成功的交换严格消费：`q` 非空。所以 `r_pos` 每次读都前进，同一段字节不会被读成两个交换 |
| RRC04 | `rr_resp_tiles`、`tile_of_read`、`RespTile`；强形式 `rr_resp_tiles_strong`、`RespTileS`（INT 前置项） | 对满足 `XSuffix` 的读者：连接 `u` 上的事件按顺序铺满 `[0, r_pos)`（`chain`），每个事件占一段非空区间 `[e_s, e_t)`，且读者恰好在这段字节（加上当时的剩余）上读出这些响应 |
| RRC05 | `rr_instance_resp` | 把 RR01 的请求实例与 RRC04 的响应区间合在一条定理里：id 的客户端、它在客户端字节里占的区间（`Tile`/`Tiles`），以及它的响应在连接响应字节中的区间，起点等于该 id 发出时连接已有的字节数（`e_s e = r_mk[e_id e]`） |
| RRC06 | `rrstep_fin`、`rr_fin_frozen`、`pstep_bclosed`、`rr_bclosed_frozen` | 后端关闭写端（`r_fin`）后，该连接的响应字节冻结，且此后不再在其上发送任何请求；后端请求侧关闭（`u_bclosed`）后，它读到的请求冻结 |
| RRC07 | `rr_deliver_bound` | 后端合规时，连接上投递的事件数 ≤ 后端的完整回答数 ≤ 后端读到的请求数；结合 RRC06，关闭后投递数有固定上界，不会凭空多出响应 |
| RRC08 | `ExchangeRefines`、`refines_spec`、`refines_suffix`、`rr_exchange_shape_xr` | 读者契约（见下） |
| RRC09 | `rr_e2e_indexed`、`rr_e2e` 对任意 `xr` | 端到端定理的前提从「`xr = spec_exchange rp`」换成「`ExchangeRefines xr rp`」；`rr_e2e_rfc` 是 `spec_exchange` 的实例 |
| RRC10 | `ImplRRWit.rfc_refines`、`ImplRRWit.naive_not_refines` | 两个见证读者在契约上的位置：`rfc` 满足契约，`rr_sat` 因而是 RRC09 的实例；`naive` 不满足（在 `n13`，后端只写了 100；`naive` 把这些字节当作一次完整的交换读出，`spec_exchange` 则还在等最终响应），`naive_leak` 正是违约的后果 |

### 读者契约

```
ExchangeRefines xr rp :=
  forall eof up m x rs c x',
    xr eof up m x = Ok (rs, c) x' ->
    exists rs', spec_exchange rp eof up m x = Ok (rs', c) x' /\ Forall2 rsp_sim rs rs'
```

读者每次声称读完一次交换时，RFC 读者在同样的输入与上下文上读出同样的边界（`x'`）与连接状态（`c`），响应逐个 `rsp_sim`。契约只约束「成功」的读：读者可以比 RFC 读者更保守（返回 `More`、`Err`，多等字节或直接关闭连接），这只影响活性，不影响安全。`refines_suffix` 说明满足契约的读者自动满足 RRC02、03 的后缀与严格消费，因而 RRC04、05 对它们成立。

这把「nginx 的上游响应解析器是否正确」与「池与关联的组合是否正确」分开：后者已在模型中证明，前者成为一个单独的、可以对具体解析器逐个检查的义务。模型中的响应语义是 RFC 9110/9112（`Response.spec_exchange`），不是 nginx 真实的上游解析器；`NgxResp.ngx_resp_dev_1xx` 已经说明真实 nginx 在 1xx 上与 RFC 读者不同，因此真实 nginx 是否满足契约仍是开放问题。

契约之外另有两层覆盖性质（INT 前置项）：`ExchangeAdequate xr rp D`（在声明的输入域上 RFC 读者成功时 `xr` 也成功）与 `ExchangeComplete`（输入域为全体）。只满足契约的读者可能永不成功（`ImplRRWit.never_vacuous`）；端到端定理只需要契约。见 `docs/integration.md`。

### 连接生命周期的四层

| 层 | 模型中的对象 | 定理 |
| --- | --- | --- |
| 客观状态 | `r_fin`（后端关闭写端）、`u_bclosed`（后端关闭读端） | `rr_fin_frozen`、`rr_bclosed_frozen`：关闭后对应方向的字节冻结 |
| nginx 观察到的状态 | `r_dead`：读到非 `CKeep` 的连接状态，或 nginx 主动关闭（`RUpClose`） | `rr_dead_frozen`：停用后不再发请求、不再读 |
| 复用策略 | `RAccept`、`RRelease` 的前提：`r_pend = []`、`r_pos = length r_in`、`r_dead = false`、`r_fin = false` | `rr_queue`、`rr_fin_frozen` |
| 复用失败的处理 | 读不出交换时 nginx 只能 `RUpClose`；等待中的请求不会得到任何投递 | `rr_deliver_bound`：投递数不超过后端的完整回答数 |

`r_fin = false` 这一前提把「后端已关闭」直接交给复用策略，相当于假设 nginx 在复用前已观察到关闭。`rr_fin_frozen` 是在这个前提下证明的，它本身不能说明延迟观察时会发生什么。延迟观察由单独的模型 `RRLate` 处理（INT 前置项，见 `docs/integration.md`）：它在 `RRStep` 之外允许 `r_fin = true` 时仍然发送请求或归还连接（`LAccept`、`LRelease`）。在这个模型里，`rrlate_fin_no_delivery` 证明：后端关闭且字节已读完的连接上，此后不再有任何投递；`rrlate_accept_unanswered` 证明：晚到的请求得不到任何响应，因此也不会得到别人的响应。这两条只用到读者的后缀性质 `XSuffix`。

### 前提与反例

- `r_bad = false` 始终是端到端定理的显式前提：后端在该连接上只写过对已读请求的合规回答。后端写任意字节（`RJunk`）时，模型不保证内容，只保证归属（`rr_owner`、`rr_unique`）与区间（`rr_resp_tiles`）。
- `naive_leak` 是模型内的反例，说明契约不可去掉；它不是对真实 nginx 的复现。
- 下一步可与 SD 定义分支对接：把「客户端收到的响应」作为 SD 观察的一部分。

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
