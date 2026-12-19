# 连接池模型（CP）

`implementations/nginx/bridge/ImplPool.v` 把 `ImplRaw`（一个客户端连接、一个专属上游连接）扩展到 nginx 的上游连接池：任意多个客户端，任意多个上游连接，一个上游连接先后承载不同客户端的请求。要回答的问题是：后端在一个连接上读到的请求，会不会由两个客户端的字节拼成，或者把一个客户端的请求算到另一个客户端头上。

## 配置

| 项 | 取值 | 作用 |
| --- | --- | --- |
| `upstream { keepalive N; }` | 打开 | nginx 缓存空闲上游连接，下一条请求（可能来自另一客户端）复用它 |
| `proxy_http_version 1.1`、`proxy_set_header Connection ""` | 写出器 `ImplConn.cwrite_k` 的行为：HTTP/1.1，不写 `Connection` 行 | 后端在一条请求之后保持连接 |
| `proxy_request_buffering on` | 写出是整条请求（`commit` 一步写完 `cwrite_k`） | 可能被复用的连接上不会留下半条请求；`CompTrace.abort_reuse_breaks` 说明这一条为什么必要 |

## 模型

状态 `pst`：

| 字段 | 内容 |
| --- | --- |
| `p_nc`、`p_cl i : ccl` | 客户端 `i`：`ImplRaw` 的客户端（`R.rk`：写出的字节、是否关闭写端、网络已送达多少）与 nginx 在这条连接上的状态（缓冲、`b->pos`、已提交请求、是否关闭） |
| `p_nu`、`p_up u : cup` | 上游连接 `u`：nginx 写出的字节 `u_out`，它承载的请求及来源 `u_fq : list (客户端, 请求)`，后端读者状态 `u_be`，租用状态 `u_lease` |
| `p_log` | 转发记录：按 nginx 转发的顺序排列的 `(客户端, 上游连接, 请求)` |

租用状态 `lease`：`LIdle`（在池中）、`LBusy i`（客户端 `i` 正在用）、`LGone`（已关闭，不再使用）。

步 `PStep`：

| 步 | 内容 |
| --- | --- |
| `PConnect`、`PUpOpen` | 新客户端连接、新上游连接（CP01、CP02） |
| `PSend`、`PFin`、`PNet` | 客户端写任意字节、关闭写端、网络送达任意前缀（与 `ImplRaw` 相同） |
| `PRecv`、`PReject`、`PClose` | nginx 读、拒绝、关闭客户端连接 |
| `PAccept` | nginx 在客户端 `i` 的缓冲上判定出请求 `q`，取一个 `LIdle` 的上游连接 `u`（客户端此时没有别的租用，`FreeOf`），写出 `cwrite_k`；`u` 变为 `LBusy i`，转发记录追加 `(i, u, q)`（CP03、CP04） |
| `PAcceptEm` | 同上，但 `empty_path_in_uri`：nginx 重建的 target 不在模型内，写出任意字节 |
| `PRelease` | `LBusy i` 回到 `LIdle`，在任意时刻（见下「范围」） |
| `PUpClose` | 关闭上游连接（`LGone`） |
| `PUDeliver`、`PURead`、`PURej`、`PUClose` | 每个上游连接各自的后端：送达、读出一条请求、拒绝、关闭（CP05） |

## 结果

全部无公理（`scripts/check-assumptions.sh` 的「CP connection pool」一块，25 条）。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| CP01–CP04 | `pi_reach` | 可达状态的不变式 `PI`：每个客户端的缓冲是它字节的前缀、`Tiles`；转发记录里的客户端与连接都存在；记录按客户端过滤等于该客户端的提交，按连接过滤等于该连接承载的请求；`LBusy i` 的连接最后一条请求来自 `i`；一个客户端至多租用一个连接 |
| CP04 | `pool_lease_one`、`pool_busy_last`、`pool_gone_frozen` | 租用唯一；忙连接最后承载的是租用者的请求；关闭的连接此后不再变化（不再被租用、不再写入） |
| CP05 | `pu_reach`、`pool_secure` | 每个上游连接上的字节是其上转发的请求的序列化依次拼接；后端读到的请求逐位置是这些写出的像（`prefix_by req_sim`），后端未关闭时停在某次写出的末尾 |
| CP06 | `pool_tiles` | 每个客户端的提交按序首尾相接地铺满它自己字节的 `[0, b->pos)`，每个提交是 nginx 在其中一个连续区间上的判定；不要求 `Scope` |
| CP03 | `pool_log` | 转发记录的两种投影（见上） |
| CP07 | `pool_isolation` | 请求来源隔离（Request Provenance Isolation）：后端在连接 `u` 上读到的第 `k` 条请求，是记录中 `u` 上第 `k` 条 `(i, u, q)` 的像：`i` 是存在的客户端，`q` 是 `i` 的提交之一，且 `R.FromWire early (cwire (p_cl p i)) q`（`q` 是 nginx 在 `i` 自己字节的一个连续区间上的判定）。所以没有一条后端请求由两个客户端的字节组成，也没有一条被归到没有发送它的客户端 |
| CP08 | `raw_embeds` | `ImplRaw` 的每个可达状态都是连接池的可达状态（一个客户端、一个上游连接，`Emb`）：`ImplRaw` 的每一步对应池的一步或零步，接受一条请求对应 `PAccept` 后紧跟 `PRelease` |
| CP09 | `Witness.pool_sat` | 非空见证：两个客户端（一个带 body 的 POST、一个 GET），一个上游连接先承载客户端 0 的请求，归还后承载客户端 1 的请求，后端两条都读到；`pool_secure`、`pool_isolation` 的全部前提（`HostCfg`、`Bound`、`Scope`）在这个状态上成立 |

`pool_secure`、`pool_isolation` 的前提与 `impl_raw_secure` 相同，只是对每个客户端：`HostCfg hostv`；每个客户端的字节少于 10^64（`Bound`）；每个已提交请求 `RawScope`（`Scope`）；`concat (part b) = b`；后端是 RFC 读者 `spec_full_mr prof`。`pi_reach`、`pool_tiles`、`pool_log`、租用的三条对任意后端读者成立，不要前提。

### CP08：单连接模型是特例

`raw_embeds` 把 `ImplRaw` 的状态 `c` 映到池状态 `p`：`p_nc = p_nu = 1`；客户端 0 的字节与 nginx 状态等于 `c` 的；上游连接 0 的写出字节、后端状态等于 `c` 的，承载的请求（去掉来源）等于 `c` 的已提交请求，租用为 `LIdle`。`ImplRaw` 的接受步一步写出，对应池上 `PAccept`（取连接 0）再 `PRelease`。因此 `ImplRaw` 上的每个执行在池模型里都有，池的定理在 `nc = nu = 1` 时覆盖 `ImplRaw` 的情形。

## 范围

| 不在模型内 | 说明 |
| --- | --- |
| 响应方向 | 本模型中没有建模；归还的时机因此不受响应约束：`PRelease` 可在任意时刻发生，这是放宽（包含 nginx 读完响应才归还的所有执行）。响应方向与收紧的归还条件见 `docs/request-response.md`（RR） |
| 提前转发 | `proxy_request_buffering off`、分块写出：写出是整条请求的一步 |
| `empty_path_in_uri` | `PAcceptEm` 写任意字节；结论通过 `Scope`（`RawScope` 要求非 em）排除这些请求 |
| 后端提前响应、提前关闭后 nginx 的处理 | 后端可随时关闭（`PUClose`、`PURej`），但 nginx 对此的反应（是否不再复用）没有建模；`PUpClose` 可在任意时刻发生 |
| 并发与调度 | 交错是任意的，没有公平性；不讨论活性 |
| 连接上限 | `keepalive N` 的 `N` 不限制模型：上游连接数任意 |

## 依赖审计

`scripts/impl-deps.py` 与 `scripts/impl-deps-term.py` 的根加了 `pool_isolation`（RR 又加了 `rr_e2e`）：源码扫描与证明项扫描都显示 17 条被审计的引理在各条根的依赖里（见 `docs/assurance-closure.md`）。

`pool_isolation` 是请求方向的来源隔离，不是观察意义上的非干扰；响应方向的归属见 `docs/request-response.md`。
