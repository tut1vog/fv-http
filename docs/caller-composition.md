# CC：nginx C 调用方的组合

> **移植说明（2026-12-19）**：文中「fv-nginx 的……」所指的 VST 证明与纯模型已移植到本仓库：证明在 `implementations/nginx/proofs/<fv-nginx 结果 id>/`，纯模型在 `implementations/nginx/model/`（唯一一份，原 `implementations/nginx/model/` 的固定副本与 `MANIFEST.sha256` 已删除）。fv-http 不再依赖 fv-nginx；见 [`docs/nginx-port.md`](nginx-port.md)。

目标：把 IC 阶段留下的 T3（`c_req` 的组合方式就是 nginx 的调用顺序）与 T7（跨缓冲区续读）从人工核对项，变成有明确证据等级的定理。每一条对应关系都标出证据等级，没有机器证明的一律留在可信基中。

本文先给出 CC01 的审计结果（基于 fv-nginx `8615ffd`，nginx 1.31.10），然后写下 CC02–CC10 的做法。

## 证据等级

| 等级 | 含义 |
| --- | --- |
| V | VST 证明（`implementations/nginx/proofs/`，原在 fv-nginx）：C 函数满足合同 |
| L | 调用方证明中使用的被调合同，已用 `funspec_sub` 链接到被调方自己证明过的合同 |
| A | 调用方证明中使用的被调合同是「按调用方重述」的版本，与被调方证明过的合同之间的对应由人工写出（adapter），没有 `funspec_sub` |
| P | 纯函数定理：只用纯模型（fv-nginx `Spec*.v`，fv-http 原样复制在 `implementations/nginx/model/`）或 fv-http 自身的模型 |
| M | 人工对应：两个形式对象之间的关系只在文档中核对 |

## CC01：调用方合同审计

### 请求头读取路径

| 调用方 | fv-nginx 结果 | 合同形式 | 被调方 | 被调合同的链接 | 纯模型内容 | 能否直接组合 |
| --- | --- | --- | --- | --- | --- | --- |
| `ngx_http_read_request_header`（M14） | `-proof`（bundle 1211） | 关系 `RD`：结果码、事件 `EvRecv buf size n out ..`、缓冲区 `q_cts` 在 `[last, last+n)` 写入 `out` | `recv`（`recv_spec`，函数指针） | A（六个 `*-ideal-read-header` 被调理想开放，其中 `ngx_recv_pt`） | 无：字节以 `list val` 出现 | 只能在 VST 层组合；纯层需要先把 `RD` 投影为「把收到的字节接在已有字节后」 |
| `ngx_http_process_request_line`（M13） | `-proof`（bundle 1215） | 关系 `Run`（读、解析、搬移、出错的全部情形）与不变量 `line_inv` | read、`parse_request_line`、`alloc_large_header_buffer`、uri、`validate_host`、`set_virtual_server`、`process_request_headers` 等 | A（「adapters written not `funspec_sub`」；五个 `*-ideal-process-line` 被调理想开放） | `line_inv` 含 `Reach`（`SpecProcessLine.v`，已复制到 fv-http） | 纯层可以直接组合：`Reach` 的保持引理已在 fv-nginx 的纯模型中证明 |
| `ngx_http_alloc_large_header_buffer`（M15） | `-proof`（bundle 1213） | 关系 `AL`：清空（`state = 0`）、`[request_start, pos)` 复制到新缓冲区并把指针字段平移 `a`、DECLINED、ERROR | pool、`hc->free`/`busy` | A | `reach_crlf`、`reach_move`（`SpecProcessLineMove.v`，**未复制**到 fv-http） | 纯层可以组合，需要复制 `SpecProcessLineMove.v` |
| `ngx_http_parse_request_line`（M01） | `-proof-1.31.10` | 纯模型 `parse` | — | — | `SpecRequestLine.parse`，已复制，已在主路径（`reqline_bridge`） | 已组合 |
| `ngx_http_process_request_headers`（M12） | `-proof`（bundle 1214，`-ideal-as-parsed`） | 关系模型 `PrhModel`（每轮：A 阶段读/搬移，B 阶段解析一行并分派），性质 `PrhProps`（`P_known`、`P_invalid_ignored`、`P_max_headers`、`P_done` 等） | alloc、read、`parse_header_line`、`ngx_list_push`、`ngx_hash_find` 等 | A（「alloc adapter written not `funspec_sub`」；`pre-free` 被 `-cex-free-cross-buffer` 打破） | `parse_header_line`（`SpecHeader.v`，已复制，在主路径）；跨读取：fv-http `HeaderReads.hreads_eq` | 解析部分可在纯层组合；`PrhModel` 用 VST 类型（`val`），分派需要先投影 |
| `ngx_http_parse_header_line`（M03） | `-proof-1.31.9` | 纯模型 | — | — | 已复制，已在主路径（`headers_bridge`） | 已组合 |

### 请求体路径

| 调用方 | fv-nginx 结果 | 合同形式 | 被调合同的链接 | 纯模型内容 | 能否直接组合 |
| --- | --- | --- | --- | --- | --- |
| `ngx_http_read_client_request_body` | `-proof`（四种构建配置，bundle 1275） | 关系 `rpre`/`rprops`（pre-request、post-preread、post-buffer 等） | A（「callee contracts restated per shim, not linked by `funspec_sub`」） | 无 | VST 层 |
| `ngx_http_do_read_client_request_body` | `-proof`（`-ideal-bounded`） | 关系（post-recv-bounds：每次 recv 写在当前偏移、至少一字节、在缓冲区内） | A | 无 | VST 层；纯层需要先投影 |
| `ngx_http_request_body_chunked_filter`（M16） | `-proof`（`-ideal-counters-fit`） | 模型 `RbModelChunked`（单个输入缓冲区上的过滤器状态 `ck`，输出为 `(start, last)` 偏移） | A（「the parse_chunked adapter is not mechanised」） | `parse_chunked`（`SpecChunked.v`，已复制，在主路径）；跨读取：fv-http `ParseResume.chunked_calls` | 解析部分可在纯层组合 |
| `ngx_http_request_body_length_filter` | `-proof` | 同上，定长 | A | 无单独纯模型 | 纯层只需取前 n 字节 |

### 已在 fv-http 的跨读取定理（P 级）

| 定理 | 文件 | 说明 |
| --- | --- | --- |
| `parse_calls` | `implementations/nginx/bridge/ParseResume.v` | 请求行解析器跨任意次调用等于一次调用（解析器层） |
| `chunked_calls` | 同上 | chunked 解析器跨任意次调用 |
| `hreads_eq` | `implementations/nginx/bridge/HeaderReads.v` | 头部行循环跨读取等于一个缓冲区上的循环 |
| `recv_any_split` | `implementations/nginx/bridge/ImplConn.v` | 任意 recv 分片 |

### 结论

1. **VST 层已经组合，但被调链接是 A 级。** 三个调用方（`process_request_line`、`process_request_headers`、请求体读取）的 VST 证明都在被调合同下完成，即它们本身就是调用方组合证明。但被调合同是按调用方重述的，没有用 `funspec_sub` 链接到被调方证明过的合同。fv-nginx 的 `docs/progress.md` 把这一点列为债务。所以这条链的每一环都是 V，环与环之间是 A。
2. **交接点的前提没有全部建立。** `process_request_line` 调用 `process_request_headers` 时，后者的 pre-stale（四个头部指针为 NULL）与 pre-free 没有在前者的证明中建立（fv-nginx 债务）。而 `pre-free` 本身被 `-cex-free-cross-buffer` 打破。
3. **纯层可以直接组合的部分。**
   - 请求行：`Reach` 的保持引理（`reach_start`、`reach_again`、`reach_extend`、`reach_crlf`、`reach_move`、`reach_parse`）。
   - 头部行：`hreads_eq`。
   - chunked：`chunked_calls`。

   这些都只用纯模型，可以在 fv-http 中组合成一个调用方状态机，并与 `c_req` 对上。这正是 CC02–CC08 要做的。
4. **纯层与 VST 层之间的对应。** fv-nginx 的关系 `Run`、`AL`、`RD`、`PrhModel` 用 VST 的值类型（`val`、`list val`），不能直接复制到 fv-http（fv-http 不依赖 VST）。纯层调用方状态机与这些关系的对应有两条路：
   - **M 级**：在文档中逐条对照（现状的延续，但对象更具体）。
   - **P 级投影定理**：在 fv-nginx 中证明，例如「`Run` 以 `EvHeaders S` 结束时，`S` 的缓冲区内容是收到字节的拼接，解析状态是 `parse` 从初始状态读整行的结果」。陈述只用纯模型时，可以把陈述复制到 fv-http。

   投影定理需要在 fv-nginx 中构建 VST 证明。本环境没有 VST 工具链（opam 源不可达），所以本阶段先做 M 级对照，投影定理列为下一步。

## CC02–CC10 的做法

| 编号 | 做法 | 预期证据等级 |
| --- | --- | --- |
| CC02 | 在 fv-http 中定义纯层调用方状态机：状态为（已收字节、缓冲区、解析状态、阶段），转换为读取、解析返回 AGAIN、搬移、清空、完成、出错，转换与 fv-nginx `Run`/`AL`/`RD` 的情形一一对应 | P；与 VST 关系的对应为 M |
| CC03 | 缓冲区表示：物理缓冲区（`[start, last)` 与 `pos`）与逻辑字节流（已收字节的拼接，及已消费前缀）的关系 | P |
| CC04 | 搬移（`AL` 的复制与平移、清空）保持表示关系与 `Reach`；复制 `SpecProcessLineMove.v` | P |
| CC05 | 请求行：任意读取分片与搬移下，状态机在 NGX_OK 时的解析结果等于 `parse` 在整行上从初始状态的结果，消费边界相同 | P |
| CC06 | 头部：把 `hreads_eq` 接入状态机，覆盖跨读取与搬移 | P |
| CC07 | 请求体：定长与 chunked 的读取循环，复用 `chunked_calls`；写明 `PrhModel`/`RbModel` 未投影的部分 | P + M |
| CC08 | 完整调用方与 `c_req` 的对应：在列明的前提下，解析结果与消费边界相同 | P |
| CC09 | 接入实现安全定理（以 `recv_any_split` 的位置为入口），审计依赖 | P |
| CC10 | 更新 T3、T7 可信基矩阵：每一环标 V/L/A/P/M | 文档 |

## CC02–CC05：请求行调用方（已完成）

代码原在 `implementations/nginx/bridge/CallerLine.v`（CPJ 阶段移到 fv-nginx 的 `SpecLineCaller.v`，再按哈希复制回 `implementations/nginx/model/`，见文末 CPJ 节），只依赖纯模型 `SpecRequestLine.v`、`SpecProcessLine.v` 与本阶段新复制的 `SpecProcessLineMove.v`（与 fv-nginx `ngx_http_process_request_line-proof` 中的副本逐字节相同，记在 `implementations/nginx/model/MANIFEST.sha256`）。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| CC02 | `cfg`、`LStep`、`LStar` | 状态：客户端字节流 `c_w`，缓冲区在流中的起点 `c_d`，行在缓冲区中的起点 `c_p0` 与 `request_start`（`c_x`），`b->pos`，解析状态。四种转换：读取（`LRead`），解析返回 AGAIN（`LAgain`），满缓冲区且状态为 0 时清空（`LClear`），行内满缓冲区时把 `[request_start, pos)` 搬到新缓冲区并平移指针（`LMove`） |
| CC03 | `cbuf`、`Blank`、`Inv` | 缓冲区是流从 `c_d` 起的后缀；缓冲区上满足 fv-nginx 的 `Reach`；流上从请求起点到行起点之间只有解析器跳过的字节（`Blank`） |
| CC04 | `inv_step`、`inv_star`、`blank_extend`、`run_stream` | 每种转换保持 `Inv`。清空与搬移用 fv-nginx 的 `reach_crlf`、`reach_move`，把缓冲区坐标换到流坐标用 `run_shift` |
| CC05 | `line_buffer`、`line_stream`、`line_caller` | 从请求起点 `o` 出发，经过任意读取分片、AGAIN、清空、搬移，返回非 AGAIN 的那一次调用，与整条流上从 `o` 一次调用（`parse w o fresh`，即 `c_req` 的做法）给出相同的返回码、相同的版本，`b->pos` 落在流的同一字节（相差缓冲区起点 `c_d`） |
| — | `star_stream` | 流只会被追加：它就是按顺序收到的字节 |

与 fv-nginx VST 关系的对应（M 级，逐条核对）：

| `LStep` | fv-nginx `Run`/`AL`/`RD` 的情形 | 条件 |
| --- | --- | --- |
| `LRead` | `RD` 的 `post_read`（`0 < n`，字节写在 `[last, last+n)`） | 读取只在 `pos = last` 时发生；模型允许任何时刻追加，更一般 |
| `LAgain` | `run_more`、`run_alloc_*` 的前半（`r_rc = NGX_AGAIN`，`pos_after = last`） | — |
| `LClear` | `run_alloc_ok`，`AL` 的 `p_state = 0` 分支（`pos = last = 0`） | `q_pos = x_cap`，即缓冲区满 |
| `LMove` | `run_alloc_ok`，`AL` 的复制与 `relocP`（平移 `a = request_start`） | 同上；`AL` 的指针平移即 `shift a` |
| 结束 | `run_ok`、`run_err` | 返回非 AGAIN |

没有覆盖：DECLINED（414）与 ERROR（500）只结束运行，不进入解析结果；`RD` 的 `post_closed`、超时同样如此。容量上限不建模（模型的缓冲区无界）。

## CC06：头部调用方（已完成）

代码在 `implementations/nginx/bridge/CallerHeader.v`，只依赖已复制的纯模型 `SpecHeader.v`（模块 `C`），以及 `ParseResume.v`、`HeaderReads.v` 里已有的续读引理（`PR.run_app`、`PR.parse_prefix`、`HR.run_bnd`、`HR.run_done_ge`、`HR.slice_prefix`）。它把 IC05 的 `hreads_bridge`（一块不搬移的缓冲区上多次读取）推广到 nginx 调用方会做的清空与搬移。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| CC06 | `hcfg`、`HStep`、`HStar` | 状态：字节流 `h_w`，缓冲区起点 `h_d`，当前行起点 `h_p0`，`b->pos`，解析状态，已完成的行数与已收下的字段。五种转换：读取（`HRead`），AGAIN（`HAgain`），满缓冲区且在行间时清空（`HClear`），行内满缓冲区时按 `header_name_start` 搬移（`HMove`），一行结束（`HLine`，`b->pos = k+1`，收下 `field`） |
| CC06 | `HInv`、`hline_eq` | 缓冲区是流的后缀；缓冲区上从行起点到 `b->pos` 的解析停在当前状态；行起点即 `header_name_start`；`Loop`：已完成的行就是流上 `hcaller` 已走过的行。在此不变式下，缓冲区上的这一次调用等于流上从行起点用新状态调用，结果平移 `h_d`（`hline_eq`） |
| CC06 | `hinv_step`、`hinv_star`、`hinv_init` | 五种转换都保持 `HInv` |
| CC06 | `header_caller` | 返回 `HEADER_DONE` 时，收下的字段与之后的字节，正是流上 `BH.hcaller` 的结果（`HCDone`），与之前的读取分片、AGAIN、清空、搬移无关 |

全部定理 `Print Assumptions` 闭合，列入 `scripts/check-assumptions.sh` 的 CC 段（与 CallerLine 合计 38 条）。

与 fv-nginx `process_request_headers` 模型（`PrhModel` 的 `pa`/`pb`）的对应（M 级，逐条核对）：

| `HStep` | `PrhModel` 的情形 | 条件或差别 |
| --- | --- | --- |
| `HRead` | `PA_read`（`EvRead n s`，字节追加在 `b_last`） | 模型允许任何时刻追加，更一般 |
| `HAgain` | `PB_again` | — |
| `HClear` | `PA_alloc_*` 中 `alloc_large_header_buffer` 的状态 0 分支 | 缓冲区满 |
| `HMove` | 同上的复制分支，平移量 `line_start = hns` | 模型平移解析状态里的偏移（`shiftm`） |
| `HLine` | `PB_skip`、`PB_stored`（`parsed`：`b->pos = k+1`） | C 把状态置回 `sw_start` 但保留 `m1` 的其余字段，模型换成 `fresh`；两者在下一行上给出相同结果尚未证明，记为 M 级前提 |
| 结束 | `PB_done`（`HEADER_DONE`） | — |

前提：`underscores_in_headers off`、`ignore_invalid_headers` 不参与（`au = up = false`，与 IC05 相同）；`PB_inval`、`PB_too_many`、`PB_push_fail`、`PB_low_fail`、关闭与超时只结束运行，不在本定理范围；容量不建模。一行是否收下按无效标志（`inv = 0`），与 `hcaller` 一致。

## CC07：请求体调用方（已完成）

代码在 `implementations/nginx/bridge/CallerBody.v`，只依赖已复制的 `SpecChunked.v` 与 `ParseResume.krun_app`。

| 定理 | 内容 |
| --- | --- |
| `kcfg`、`KStep`、`KStar` | chunked：状态为字节流、缓冲区起点、`b->pos`、保存的状态与 `ctx->size`、已取出的数据。五种转换：读取（`KRead`），`parse_chunked` 返回 AGAIN（`KAgain`）或 OK（`KData`），取出当前 chunk 的任意一段数据并减少 `ctx->size`（`KTake`），缓冲区用完后从头复用（`KReset`） |
| `KRef`、`kref_caller`、`kref_count` | 参考调用方 `BridgeChunked.caller`（`c_read_body` 用的那个）写成关系；燃料不少于 chunk 数时两者相同，chunk 数不超过流长 |
| `kinv_step`、`kinv_star` | 每种转换保持 `KInv`：在流的任何延伸上，从调用方当前位置往后 `KRef` 给出的结果，接在已取出的数据之后，就是从正文开头给出的结果 |
| `body_caller`、`body_caller_bc` | 某次调用返回 NGX_DONE 时，已取出的数据与正文之后的字节，等于流上 `BridgeChunked.caller (S (length s))` 的结果 |
| `LStep`、`length_caller` | 定长：读取、按 `rb->rest` 取数据、复用缓冲区；`rb->rest` 到 0 时取出的数据就是流的前 `n` 字节，正文结束在 `n` |

前提：字节在 0..255（`bytes_ok`），流长不超过 `NGX_MAX_OFF_T_VALUE - 9`（`finish` 的溢出检查不触发）。调用方允许在 OK 之后分几次取数据，比 C 更一般。

与 fv-nginx `ngx_http_request_body_chunked_filter` 模型（`RbModelChunked`）的对应为 M 级：`KAgain`/`KData` 对应过滤器循环里一次 `parse_chunked` 的 AGAIN/OK 分支，`KTake` 对应把 `min(size, last - pos)` 字节挂到输出链并减少 `ctx->size`，`KReset` 对应 `rb->buf` 用完后重置 `pos = last = start`。过滤器的 `ctx->length`、输出链与 `rb->rest` 的记账不在模型里。

## CC08、CC09：与 `c_req` 的对应、接入实现安全定理（已完成）

代码在 `implementations/nginx/bridge/CallerCompose.v`。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| CC08 | `rl_parse_ext`、`line_c_req` | 请求行调用方的返回码、版本、`b->pos`（加缓冲区起点），以及保存在 `*r` 中的指针（平移后），等于 `RL.parse W 0 fresh`，`W` 是调用方读到的字节的任意延伸。新增 `CallerLine.line_state`、`line_caller_state` 给出指针部分 |
| CC08 | `hcaller_fuel`、`header_c_req` | 头部调用方的结果等于 `c_req` 用的 `hcaller (S (S (length s1))) s1 0`（燃料足够且多余燃料不改变结果） |
| CC08 | `body_c_req_chunked`、`body_c_req_length` | 两种请求体调用方的结果等于 `c_read_body` 的两个分支 |
| CC08 | `callers_c_req` | 三者接在同一条流上：请求行结束处之后是头部调用方的流，头部结束处之后是请求体调用方的流，`c_req` 的三次调用返回各调用方的结果 |
| CC09 | `callers_accept` | `c_req` 接受一个 HTTP/1.x 请求时，请求的头部行就是头部调用方收下的字段，版本相同，正文与剩余字节是 `c_read_body` 在头部之后的字节上的结果；chunked 时就是 chunked 调用方取出的数据与剩余字节 |
| CC09 | `callers_model` | 经 `c_req_enc`，同样的结论对主定理所用的 nginx 模型 `ngx_full_mr_close` 成立 |

依赖审计：`line_caller`、`header_caller`、`body_caller_bc`、`callers_c_req`、`callers_model` 记入 `scripts/impl-deps.py` 的 UNUSED。它们不进入主定理的证明项：主定理在 `c_req` 上判定，这些定理说明 `c_req` 的三次调用就是 C 调用方循环在纯层上算出的结果。所有新定理列入 `scripts/check-assumptions.sh` 的 CC 段（共 73 条，全部闭合）。`docs/impl-closure-map.tsv` 的 M10 改为 off（`CallerLine.line_caller`）。

`c_req` 中其余部分（Host 检查、`t_handle` 分派、`spec_process_request_header`、关闭判定）本来就是这三次调用结果的函数，证据等级不变（见 `docs/impl-closure.md` IC03）。

## CC10：可信基矩阵

更新后的 T3、T7 与逐环证据等级见 `docs/impl-closure.md` 的「CC：调用方组合之后的 T3、T7」。要点如下。

- **已由机器检查（P）**：纯层调用方状态机到 `c_req` 的三次调用。覆盖读取分片、AGAIN、缓冲区清空与搬移，以及 chunk 数据分段取出。
- **仍是人工对应（M），保留在可信基中**：fv-nginx 的关系合同（`Run`/`AL`/`RD`、`PrhModel`、`RbModelChunked`）到这些状态机的对应。上面各节的对照表逐条列出了差别。
- **VST 层内部（A）**：被调方合同按调用方重述，没有用 `funspec_sub` 连接。

## CPJ01–CPJ05：请求行从 VST 合同投影到调用方（已完成）

fv-nginx 提交 `988ec2c`（PR 4），结果 `ngx_http_process_request_line-proof` 第 2 版。

**CPJ01：版本与依赖。** fv-nginx 原在 `8615ffd`，现固定在 `988ec2c`。工具链是 Rocq 9.1.1、VST 2.17、CompCert 3.18（clightgen 配置为 arm64-macosx）。本阶段在 x86_64-linux 上从各自的发布标签构建了这套工具链，原结果不改一字就能重编通过（约 5 分钟）。需要投影的关系与状态如下：

- `Run` 的七个构造子；
- `RD` 的五个后置条件（pending、read、again、closed、result）；
- `parse_pre` 与 `parse_upd`；
- `AL` 的 crlf 与 move 两支；
- 不变量 `line_inv`：缓冲区、`pos`/`last`、`[start, last)` 中的字节、`pf_rep` 表示的解析器字段、`Reach`。

**审计发现。** 原来的 `Run` 在解析一步里把模型状态 `m0` 写成存在量，只要求 `parse_pre S1 s m0 o`。`pf_rep` 对 `PKeep` 的字段取 `o` 中的旧值，所以同一组 VST 字段可以代表不同的模型状态，`m0` 不由 `S1` 唯一确定。由此，纯层调用方的 `c_m` 在相邻两步之间不一定连续。不能在投影里假定它连续，那等于把人工对应包装成公理。

**CPJ02：表示关系，从合同里得到，不是人工指定。** 改法是加强合同，让 `Run` 带上模型状态，各处取值如下：

- 解析时用的就是循环带着的 `m`；
- NGX_AGAIN 之后是 `r_st`；
- 分配返回 NGX_OK 之后是 `al_st m'`：清空时不变，搬移时 `shift`；
- `al_ok` 说 `*r` 里的 `request_start` 就是 `s_rs m'`。

读返回 NGX_AGAIN 时，留下的请求仍代表同一个 `m`。VST 证明从循环不变量得到这些，没有新假设：

- `parse_again_inv` 给出 `m' = r_st …`；
- `alloc_crlf_inv`、`alloc_move_inv` 给出显式见证；
- `al_ok_of` 由 `reach_ptrs` 与 `run_rs_set` 得到。

表示关系 `LRepS c S s` 只说以下几件事，每一条都由合同自己的关系推出（`line_inv_rep`、`rd_proj`、`again_proj`、`al_proj`）：

- `b->pos` 等于 `c_pos`；
- `[start, last)` 中的字节 `s` 就是 `cbuf c`；
- 解析状态是 `Run` 的下标；
- 另有边界：`pos ≤ last ≤ cap ≤ PTRDIFF_MAX`、`ready` 是标志、`c_d` 在流内。

| 编号 | 定理（`Verif_process_line_proj.v`） | 内容 |
| --- | --- | --- |
| CPJ03 | `rd_proj`、`rd_again`、`rd_stop_nohdr` | 读到字节：缓冲区里还有字节时什么也不做，否则 `LRead` 新字节。新字节由 `post_read` 保持前缀和 `Vubyte` 单射得到。读返回 NGX_AGAIN：缓冲区不变。读返回 NGX_AGAIN/ERROR 时事件里没有交给头部处理 |
| CPJ04 | `again_proj`、`al_proj` | NGX_AGAIN 是 `LAgain`（`b->pos` 到缓冲区末尾，状态是 `r_st`）。`AL` 清空是 `LClear`；`AL` 搬移是 `LMove`：`AL` 给出的偏移 `a'` 与模型的 `request_start` `a` 由 `offset_inj` 相等，`relocP` 后的缓冲区是 `bytes (sublist a len s)` |
| CPJ05 | `run_proj` | 每个 `Run` 都由 `LStep` 有限步模拟（`LStar c c'`），事件分成前缀（无交接）与出口 `Last c' Et fin`。出口有四种：处理函数返回（请求保留，仍代表 `c_m c'`）、NGX_OK 后接 `Ok`、解析错误、满缓冲区（414 或无内存） |
| CPJ05 | `run_headers` | 事件把 `Sh` 交给 `ngx_http_process_request_headers` 时，行在某个调用方状态以 NGX_OK 结束，版本 ≥ 1000；`Sh` 的缓冲区与 `b->pos` 就是该状态的 |
| CPJ05 | `run_headers_stream` | 从新请求出发（`line_inv S0 s0 p0 PNull fresh o`，`pos = p0`），结合 `SpecLineCaller.line_caller`：返回码、版本、位置与在整条流上调用一次解析器相同 |

`SpecLineCaller.v` 是 CC02–CC05 的纯层（`cfg`、`LStep`、`Inv`、`line_caller` 等）原样移到 fv-nginx，加上 `lstar_trans`。移植前 fv-http 按 `MANIFEST.sha256` 固定它，移植后两边用 `implementations/nginx/model/` 的同一份源文件；`CallerLine.v` 只保留 `line_caller`、`line_caller_state` 两个包装（`scripts/impl-deps.py` 与对应表用这两个名字），`CallerHeader`、`CallerBody`、`CallerCompose` 的 `CL` 改为指向 `NginxFV.SpecLineCaller`。`Print Assumptions`：fv-nginx 的 `run_headers_stream` 只依赖 `prop_ext` 与 `functional_extensionality_dep`（VST 自带）；fv-http 的 CC 段增加到 76 条，全部闭合。

对照表 M13 改为 off：VST 语句是 `Verif_process_line_proj.run_headers_stream`，模型文件是 `SpecLineCaller.v`，桥接定理是 `CallerLine.line_caller`。仍然留下的前提见 `docs/impl-closure.md` 的 CPJ 节：第一次调用的状态、跨调用、被调方合同（A）、`Ok` 之后的头部状态、出错路径。头部见下一节；请求体见 CPJ08 一节。

## CPJ06–CPJ07：头部行循环从 VST 合同投影到调用方（已完成）

fv-nginx 提交 `b823bef`（PR 5），结果 `ngx_http_process_request_headers-proof` 第 6 版；合同不变，投影直接读 `prh_post` 给出的 `chain`。

**审计。** `PrhModel` 的状态 `rs` 直接带着模型状态 `s_m`（没有请求行那样的 `PKeep` 问题），所以不必改合同。差别在两处：一行结束后 `parsed` 用 `set_st SStart m1`，保留上一行的其余字段，而纯层用 `C.fresh`；收下一行时 `stored_state` 在名字和值的末尾写 NUL，缓冲区在行首之前与流不同。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| CPJ06 | `SpecHeaderCaller.run_obs`、`parse_obs`、`obs_start` | `obs` 按状态只保留本行写过的字段；`obs` 相同则调用结果在 `obsD`/`obsH`/`obsI` 下相同；sw_start 的状态与 `fresh` 的 `obs` 相同。`run_trk`：本行字段在 `[行首, pos)` 内，完成的行五个字段齐全且不超过 LF 的位置 |
| CPJ07 | `PrhProj.rel_read`、`rel_alloc` | 读取是零步或一步 `HRead`；分配返回 NGX_OK 是 `HClear`（sw_start）或 `HMove`（按 `header_name_start` 搬移，`shift` 与 `shiftm` 相同） |
| CPJ07 | `PrhProj.rel_pb` | NGX_AGAIN 是 `HAgain`；跳过的行与收下的行是 `HLine`（`ignore_invalid_headers on` 时跳过的行 `field` 为空，收下的行 `field` 就是缓冲区里的名字和值）；头部结束、非法行、其余出错各自分类 |
| CPJ07 | `PrhProj.chain_proj`、`calls_proj` | 一次调用、以及接连几次调用的全部迭代都由 `HStep` 有限步模拟，`h_fs` 增加的正是 nginx 收下的名字与值 |
| CPJ07 | `PrhProj.run_headers_caller`、`run_headers_sinv` | 从第一次调用（sw_start，头部从 `b->pos` 开始）到结束请求的那次：一条从 `HC w 0 o o C.fresh 0 []` 出发的 `HStar` 运行；在头部结束出口，纯层在同一 LF 返回 `OHDone`，接上 `CallerHeader.header_caller` 得到 `hcaller` 的结果 |

fv-http 的 `CallerHeader.v` 不再定义 `hcfg`、`HStep`、`HStar`、`field`、`shiftm`、`NS` 及 `step_ns` 等四个引理，改为 `Require Import SpecHeaderCaller`；`CallerCompose` 用 `HSC` 指向它。CC 段 `Print Assumptions` 增加到 104 条，全部闭合；fv-nginx 新定理只依赖 `functional_extensionality_dep`（VST 自带）。对照表新增 M18（off）。剩余前提见 `docs/impl-closure.md` 的头部 CPJ 节。

## CPJ08：请求体过滤器从 VST 合同投影到调用方（已完成）

fv-nginx 提交 `6cc6359`（PR 6），结果 `ngx_http_request_body_chunked_filter-proof` 第 2 版；合同不变，投影直接读后置条件里的 `kfinal` 与 `ostep`。

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| CPJ08 | `RbProj.krel_data`、`krel_take`、`krel_inplace` | chunked 过滤器一轮：解析出一段数据是 `KData`；把数据接到输出链是 `KTake`；数据原地合并（`memmove` 到上一个输出缓冲末尾）不改变输出链的字节 |
| CPJ08 | `RbProj.kloop_proj`、`kfinal_proj` | 一次调用的全部轮次由 `KStep` 有限步模拟（`KStar`）；出口 `KOut`：AGAIN 时调用方状态仍满足 `KRel` 且 `b->pos` 在末尾，DONE 时调用方的 `kcall` 返回 `ODone kb _`，`b->pos = kb + 1`；调用方已取的数据就是输出链的字节 |
| CPJ08 | `RbProj.ostep_proj` | 定长过滤器处理一个输入缓冲：`LStarB` 取走 nginx 交给输出链的字节，`b->pos`、`rb->rest` 与 nginx 相同 |
| CPJ08 | `CallerCompose.BodyRun`、`body_c_req` | 统一的请求体关系：无正文（非 chunked 且 `n < 0`）、定长（`LStarB` 到 `l_rest = 0`）、chunked（`KStar` 到 `ODone`）；三种都推出 `c_read_body (r ++ z) o = BDone out (skipn e (r ++ z))`。chunked 一种另需后续字节 `z` 满足 `BodyLater` |

fv-http 的 `CallerBody.v` 不再定义 `kcfg`、`KStep`、`KStar`、`lcfg`、`LStep`、`LStarB`，改为 `Require Import SpecBodyCaller`；`CallerCompose` 用 `BSC` 指向它。CC 段 `Print Assumptions` 增加到 115 条，全部闭合；fv-nginx 的 `kfinal_proj`、`ostep_proj` 不依赖任何公理。对照表 M16 改为 off，新增 M19（定长过滤器，off）。剩余前提见 `docs/impl-closure.md` 的请求体 CPJ 节。

## CPJ09：组合定理

`CallerCompose.callers_run_c_req`：请求行调用方运行到 NGX_OK（`LStar`）、头部调用方运行到头部结束（`HStar`）、请求体调用方运行到结束（`BodyRun`），各读客户端字节流剩下部分的前缀；再加上 Host 检查通过、`t_handle` 接受头部行、`process_request_header` 返回 NGX_OK 这些写明的前提，`c_req` 接受的请求就是三个调用方的结果，剩下的字节从请求体之后开始。`callers_run_model` 是它在 nginx 模型上的形式。三段运行都是 fv-nginx 投影定理的结论。前提的证据等级与 CPJ 之后的可信基矩阵见 `docs/impl-closure.md` 的 CPJ09、CPJ10 节。CC 段 `Print Assumptions` 117 条，全部闭合。

## CH：调用方之间的交接

`CallerHandoff.unified_c_req` 把 CPJ09 的三段运行接起来：头部调用方从请求行调用方最后一个缓冲区、请求行结束处、sw_start 开始（`head_start`），请求体调用方从头部调用方缓冲区上结束头部的 LF 之后开始（`BodyAt`），客户端字节流定义为三段依次读到的字节（`stream`），于是 CPJ09 的三条前缀前提和三个独立起点不再需要。交接两端由 VST 定理给出：`Verif_process_line_hand.run_headers_state`、`PrhHand.headers_entry`、`PrhHand.headers_exit`；请求体跨缓冲区与跨调用由 `RbHand.lplan_proj`、`RbHand.kcalls_proj` 给出。剩下的人工项（两个单元 shim 之间的字段对应、`create_request` 等函数的初始化、`do_read` 的续读）与更新后的 T3、T7、T10 见 `docs/impl-closure.md` 的 CH 节。CH 段 `Print Assumptions` 16 条，全部闭合。
