# 实现精化：nginx HTTP/1.1 路径（IR01–IR08）

> **移植说明（2026-12-19）**：文中「fv-nginx 的……」所指的 VST 证明与纯模型已移植到本仓库：证明在 `implementations/nginx/proofs/<fv-nginx 结果 id>/`，纯模型在 `implementations/nginx/model/`（唯一一份，原 `implementations/nginx/model/` 的固定副本与 `MANIFEST.sha256` 已删除）。fv-http 不再依赖 fv-nginx；见 [`docs/nginx-port.md`](nginx-port.md)。

冻结基线 `dee615d` 之后的第一个实现精化案例。对象是 nginx 1.31.10 作中间代理时的 HTTP/1.1 路径：从客户端连接读请求、判定、转发到上游、关闭。目标是回答「模型能在多大程度上代表实际程序的执行」，方向是

    α(Traces(I)) ⊆ Traces(M)

即实现的每条执行经抽象映射 α 后都是模型 `ChainTrace.JReach` 的执行，于是模型上已证的 `ChainSecure.h1_chain_secure` 对实现成立。

文件都在 `implementations/nginx/bridge/`（使用 `implementations/nginx/model/` 的纯模型），全部不含公理，由 `scripts/check-assumptions.sh` 的「nginx implementation refinement」一块逐条 `Print Assumptions`（17 条）。

| 文件 | 内容 |
| --- | --- |
| `ImplDecide.v` | IR01、IR03（单请求）：由 C 侧函数组合出的请求判定 `c_req`，与模型读者相等 |
| `ImplConn.v` | IR02–IR06：实现层连接状态机、抽象 α、单步模拟、分片读取、关闭、写出字节 |
| `ImplSecure.v` | IR07：`ChainSecure1` 传递到实现，以及非空见证 |

## IR01 实现函数与模型的映射

`ImplDecide.c_req` 在 C 的表示（`list Z`，字节值）上按 nginx 的调用顺序组合出一次请求判定，每一步要么是 fv-nginx VST 证明过的 C 函数模型，要么明确标为可信（`t_*`）：

| nginx 1.31.10 中的步骤 | `c_req` 里用的 | 证据 | 与 fv-http 模型的对应 |
| --- | --- | --- | --- |
| `ngx_http_parse_request_line` | `SpecRequestLine.parse`：返回码、`r->request_end` 后的位置、`r->http_version`、`r->method`、`request_start..method_end`、`host_start..host_end` | VST（fv-nginx） | `BridgeReqLine.reqline_bridge` ↔ `NgxReqLine.ngx_reqline`、`NgxReq.rl_host` |
| `ngx_http_validate_host` | `SpecHost.host_model` | VST | `BridgeHost.validate_host_bridge` ↔ `NgxReq.validate_host` |
| `ngx_http_process_request_headers` 循环（`ngx_http_parse_header_line`） | `BridgeHeaders.hcaller` | VST（单个调用），循环由桥接定义 | `headers_bridge` ↔ `NgxHeaders.ngx_headers` |
| `ngx_http_process_host`、`_connection`、`_unique_header_line` 等头部处理函数 | `t_handle` = `NgxReq.handle_all` | 单次调用与列表组合已证（IV-II-B1、IV-II-B3，[`iv-v3.md`](iv-v3.md)、[`iv-v5.md`](iv-v5.md)）；User-Agent 与 Proxy-Connection 两个处理函数的合同、运行时散列表与循环的对应仍可信 | 同一函数 |
| `ngx_http_process_request_header` | `SpecPrhHeader.spec_process_request_header` | VST | `BridgePrh.prh_bridge`、`ngx_req_prh` ↔ `NgxReq.ngx_req` 的检查链 |
| 请求体：`ngx_http_parse_chunked` 或 `content_length_n` 字节 | `BridgeChunked.caller`；定长按 `content_length_n` 切 | VST（单个调用），调用方由桥接定义 | `chunked_bridge` ↔ `NgxChunked.ngx_chunked` |
| 原始 target 字节（origin 为 `uri_start..uri_end`，absolute 从 `schema_start` 起） | `t_target`，取自 `NgxReqLine.ngx_reqline` | 已证（IV-II-B2，[`iv-v4.md`](iv-v4.md)）：解析函数留下的指针标出它；指针在使用前不变由人工核对 | 同一函数 |
| 保持连接 / 关闭（`r->keepalive`） | `t_close` = `BridgePrh.keep_of` 的否定 | 判定代码 `ngx_http_handler` 已证（IV-II-A，[`iv-v2.md`](iv-v2.md)）；字段传递部分人工 | 同一函数 |
| `ngx_http_proxy_create_request`（默认配置）及请求体链 | `ImplConn.cwrite` = `SpecProxyRequest.request … ++ body` | VST | `create_request_bridge` ↔ `Pair.ngx_fwd`，`qw_bytes_sp` |
| `h->lowcase_key` | `ImplConn.t_lowcase` = `lower` | **可信**（由头部解析器填写，不在 `headers_bridge` 里） | — |

**`ImplDecide.c_req_enc`**：对任意字节串 `x`，`c_req early (zs x) = cenc (ngx_full_mr_close lim early x)`，`lim = NGX_MAX_OFF_T_VALUE / 16`。即 C 侧组合出的判定就是模型读者的判定按 C 表示编码。它是六条桥接定理的组合。**`c_req_refines`** 是同一件事的抽象方向：`aout (c_req (zs x)) = ngx_full_mr_close lim early x`。

## IR02 具体状态与抽象关系

`ImplConn.cst` 按 C 代码保存状态的样子分三部分：

- 客户端与内核（`kst`）：客户端已写出的请求、被中止写出的尾部、到达 nginx socket 的字节数 `k_net`（内核接收队列，模型里没有）；
- nginx（`nst`）：`c->buffer` 的 `b->start..b->last`（`n_in`，`recv()` 读到的全部 C 字节值）与 `b->pos`（`n_pos`）、已提交的请求（`ImplDecide.creq`）、是否关闭了客户端连接、已转发的请求与写到上游的字节 `n_out`；
- 后端（`ust`）：从 `n_out` 的字节读，读者 `mr2` 任意。

抽象 `alpha : cst -> jst` 把它映到模型的联合状态：hop 1 的已送达数是 `|n_in|`、读位置是 `n_pos`、已提交是 `map areq n_reqs`；hop 2 的写序列是 `map fw n_fq`（`fw q = fwd_of hostv true part (areq q)`）。`CInv` 是抽象依赖的具体事实：缓冲区是客户端字节的已送达前缀、`n_in ≤ k_net ≤ |wire|`、`n_out` 是 `qw_bytes_sp` 写序列的拼接（C 表示）。

## IR03 单步模拟

**`ImplConn.csim`**：每个具体步保持 `CInv`，并且要么对模型不可见（`CNet`：字节进入 socket），要么恰好是一个 `ChainTrace.JStep`：

| 具体步 | 模型步 |
| --- | --- |
| `CWrite`、`CAbort`（客户端） | `JFront EWrite` / `EAbort` |
| `CNet`（内核收到） | 无（stutter） |
| `CRecv`（`recv()` 任意长度） | `JFront EDeliver` |
| `CAccept`（`c_req` 接受：提交、按 `cwrite` 写上游、按 close 标志关闭） | `JFwd` |
| `CReject`（`c_req` 拒绝） | `JMidRead`（`SReadRej`） |
| `CClose`（超时、lingering close 等） | `JMidClose` |
| `CUDeliver`、`CURead`、`CURej`、`CUClose`（后端） | `JBack` |

**`creach_jreach`**：每个可达具体状态满足 `CInv`，且其抽象在模型中可达（`JReach D.lim early hostv true part mr2`），前提见下面的 `Fwdable`。

## IR04 分片与增量读取

- **`recv_any_split`**：不论 `recv()` 怎样切分，缓冲区都是客户端字节流的前缀 `zs (firstn d wire)`；
- **`cbuf_avail`**：nginx 解析的 `b->pos..b->last` 正是模型的 `avail`（已送达未消费的字节）；`mr1_cbuf`：模型读者在其上的判定就是 C 判定的抽象；
- **`ImplDecide.c_req_stable`**：在已到字节上接受的请求，在更长的缓冲区上同样接受，后续字节原样留下。这是 `accept_stable` 的实现层版本，也是增量读取与「一次读完」等价的原因。

nginx 实际上在每次读到新字节后从上次的解析状态继续（`r->state`），而 `c_req` 每次从缓冲区开头重新判定。对请求行，fv-nginx 的 `SpecProcessLine.reach_parse` 证明了二者相同；**对头部行和 chunked，续读等价没有证明**，是可信基的一项（见 IR08）。

## IR05 错误与关闭

- **`reject_closes`**：`c_req` 拒绝时 nginx 关闭客户端连接，不提交、不写上游；
- `CAccept` 的 close 标志为真（HTTP/1.0 无 keep-alive、`Connection: close`、提前关闭策略 `early`）时同一步关闭；
- **`cstar_closed_frozen`**：一旦关闭，此后任意多步（客户端、网络、后端怎样动作都可以）nginx 不再提交、不再转发、不再写上游字节。这是 `SecObs.trace_closed_frozen` 在实现状态上的对应。

## IR06 序列化输出

**`cwrite_bridge`**：对 C 判定产生的请求（`Enc`：字段都是字节值），`cwrite q = zs (qw_bytes_sp (fw q))`。前提：`hostv` 非空，请求体长度小于 10^64（`ngx_sprintf "%O"` 的十进制写法与 `H1Ser.dec` 一致的范围）。`csim` 由此维持 `n_out` 是模型写序列的 `qw_bytes_sp` 拼接：**上游实际收到的字节就是模型 hop 2 的线上字节**。

## IR07 安全性质传递

**`ImplSecure.impl_chain_secure`**：后端是任一 profile `q` 的 RFC 读者（`spec_full_mr q`）时，对每个可达且满足 `AllFwdable` 的实现状态 `c`，`ChainSecure1 hostv O orgsB orgsF (alpha c)` 成立，并且 `bs (n_out c)` 等于模型写序列的拼接。读回实现自身字段的三条推论：

- `impl_no_smuggle`：后端第 i 个请求与客户端第 i 次写出按 `R_chain req_sim hostv` 对应；
- `impl_boundary`：后端未关闭时，读位置恰在 nginx 写出的前 `|got|` 个请求字节之末；
- `impl_lifecycle`：后端提交数 ≤ nginx 转发数 ≤ nginx 提交数。

**`impl_sat`**：一条具体执行满足全部前提且非平凡：客户端写一个 POST，内核送达，nginx 一次 `recv()`，`c_req` 在 C 侧求值接受，`cwrite` 写出，后端（`strict` profile）读到一个请求。判定和写出器都是用 `vm_compute` 在 C 侧模型上算出的。

## IR08 实现可信基审计

结论 `impl_chain_secure` 关于 nginx 程序成立，需要下面每一项。已证的项由 Rocq 内核保证；其余各项写明证据。

| 编号 | 项 | 状态 | 说明 |
| --- | --- | --- | --- |
| T1 | 请求行、Host 校验、头部行、`process_request_header`、chunked、`create_request` 这六个 C 函数计算 `implementations/nginx/model/` 的 `Spec*` 模型 | VST，另一工具链（Rocq 9.1.1） | 证明在 `implementations/nginx/proofs/`，与桥接定理共用 `implementations/nginx/model/` 的同一份源文件；VST 一侧的可信基包括 `Verif_hash_find.base_aligned8`（一个 `Parameter`）、`ngx_hash_find`/`ngx_http_script_*`/`ngx_create_temp_buf` 等以规格代替的被调函数、CompCert 的 Clight 语义（见 `docs/nginx-bridge.md`） |
| T2 | `Spec*` 模型与 fv-http 函数模型的对应 | 已证 | 六条桥接定理 |
| T3 | `c_req` 的组合方式就是 nginx 的调用顺序 | **人工核对**（IR2 评估后保留） | `ngx_http_wait_request_handler` → `process_request_line` → `process_request_headers` → `process_request_header` → 读请求体；`BridgeHeaders.hcaller`、`BridgeChunked.caller`、`HeaderLowcase.hcaller_lk` 是调用方的建模，不是 VST 证明的 C 代码。这些调用方函数（事件循环、内存池、连接对象）在 fv-nginx 里没有 VST 规格，接上需要先在那边证明。IC（`docs/impl-closure.md` IC03）：逐段对照 nginx 1.31.10 控制流，头部行循环跨读取已证（`HeaderReads.hreads_eq`），其余调用方仍人工 |
| T4 | target 字节 `t_target` | **转发部分已接上**（IR2） | `ReqLineUri.reqline_uri`：C 的 `uri_start .. uri_end` 与 `empty_path_in_uri` 由 VST 模型算出，等于模型 target 的 `uri_of`、`em_of`；`ImplConn.cwrite` 现在写的是这段 C 字节（`ImplTarget.c_uri_bridge`）。读到的完整 target 仍取自 fv-http 模型，只用于抽象与提前关闭策略。核对时发现 absolute-form 请求 nginx 只转发 path（见下文 IR2） |
| T5 | 头部处理函数 `t_handle`（`NgxReq.handle_all`）与保持连接 `t_close` | **人工核对**（IR2 评估后保留） | fv-nginx 有 `process_connection`、`process_unique_header_line` 的 VST 结果，但合同讲 `r->headers_in` 里的指针与标志，没有纯函数模型可以比较，所以没有接。要接上，需要在 fv-nginx 侧给这两个函数各写一个 `Spec*` 纯函数并证明合同蕴含它，再在这里桥接到 `NgxReq.handle_all`。IC04 起：`ngx_http_process_connection` 已接（fv-nginx `SpecConnType`、`ConnTypePure.conn_type_pure`，fv-http `BridgeConn.conn_bridge`），`ImplDecide.t_handle` 的 Connection 分支直接取 C 模型并进入主定理；分派、unique 处理函数仍人工 |
| T6 | `lowcase_key` 是名字的小写（`t_lowcase`） | **已接上**（IR2），`ngx_strlow` 按定义取用 | `HeaderLowcase.parse_lowkey`：调用方的两个分支（`key.len == lowcase_index` 时拷贝 `lowcase_header`，否则 `ngx_strlow`）在每个 `invalid_header` 为 0 的行上给出相同字节，`lowcase_header`、`lowcase_index` 取自 VST 模型；`hcaller_lowcase`：请求头部上每个保留字段的 key 就是 `t_lowcase` 名字。AD2-04 起主定理直接用它：`CAccept`/`RAccept` 写出的是 `cwrite_k`，每个字段的 key 取自 C 模型算出的 `HeaderLowcase.c_keys`，`c_keys_bridge` 再把它化回 `t_lowcase`（`ImplConn.cwrite_k_bridge`） |
| T7 | 跨缓冲区续读：nginx 从保存的解析状态继续，`c_req` 每次从头判定 | 请求行已证（`SpecProcessLine.reach_parse`，fv-nginx）；**头部行与 chunked 的任意有限次续读已证**（IR2 单次，AD2-05 推广，`ParseResume`）；调用方的跨读循环与缓冲区搬移未证 | `parse_two_calls`：头部行在 `NGX_AGAIN` 后从 `r` 里保存的状态续读，结果与一次读完相同（续读调用没写的指针沿用第一次的）；`parse_calls`：字节分成任意多段到达、每段后续读一次，结果与一次读完相同。`chunked_two_calls`、`chunked_calls`：chunked 同理；原来的前提 `adjust q1 sz1 = q1` 已由不变式 `KInv` 消去（`chunked_saved_adjust`：从 `sw_chunk_start` 起，保存的状态上 `adjust` 不生效）。`ngx_http_alloc_large_header_buffer` 把半行挪到新缓冲区时按同一偏移改写所有保存的指针，这一步和两层调用方的循环仍是人工核对。这些引理论证的是「`c_req` 一次从头判定」这一建模选择，不在主定理的证明依赖链上（见 `docs/assurance.md` 的依赖审计）。IC05：头部行循环跨任意次读取等于一次读完（`HeaderReads.hreads_eq`），仍不在主定理证明项中 |
| T8 | 转发前提 `Fwdable`：nginx 转发的每个请求满足 `ngx_fwd_ok`，请求体短于 10^64 字节，target 是 origin-form（IR2 加入） | **已拆分、部分消解**（AD，`docs/input-domains.md`），未完全消除 | method 条件由 nginx 判定推出（`c_req_method_token`），长度界换成连接长度界（`conn_body_le`）；剩下部署前提 `HostCfg` 与两项适用范围：`TargetFieldsOk`（有 nginx 接受而不满足的见证）和 origin-form（`ImplTarget.is_origin`，nginx 改写 absolute-form，见 IR2）。`impl_chain_secure_scoped` 是换成这组前提的版本；任意字节客户端的 hop 2 结论见 `ImplRaw.impl_raw_secure` |
| T9 | 配置：默认 `proxy_pass`（无 URI、无变量）、`proxy_request_buffering on`、`proxy_http_version 1.1`、`underscores_in_headers off`、`ignore_invalid_headers on`、`allow_connect` 关、默认虚拟主机 | **部署前提** | 与 `docs/nginx-bridge.md` 相同 |
| T10 | 连接与事件：一个客户端连接对一个上游连接，存储转发（请求读完再写），写出按序完整到达，socket 语义是字节流 | **环境模型** | `CStep` 里内核与后端的步就是这些假设；上游连接复用（`keepalive`）、多客户端在 `ImplPool` 中建模（CP，`docs/connection-pool.md`），单连接模型是其特例（`raw_embeds`）；响应方向与归还时机在 `ImplRR` 中建模（RR，`docs/request-response.md`），nginx 读上游响应用 `spec_exchange`；`proxy_request_buffering off` 的提前转发、调度公平性不在模型内（评审 M3） |
| T11 | 实现上限：缓冲区大小、`large_client_header_buffers`、`client_max_body_size`、超时 | **不在模型** | 这些只会让 nginx 更早拒绝或关闭，对应 `CReject`/`CClose`，所以不破坏模拟；但它们的值不在定理里。IC07：`ImplLimits.lim_impl_raw_secure` 把这一点证成定理：任意上限值下结论成立，转发的请求都在上限内 |
| T12 | 后端读者 | 模型 | `impl_chain_secure` 取 RFC 读者 `spec_full_mr q`；nginx、HAProxy 作后端另见 `ReqFwdSp` |

**整体评价。** 这条链里，nginx 读请求的核心语法判定（请求行、Host、头部行、`process_request_header`、chunked）和写出器都接到了 VST 证明；连接层的状态机（缓冲区、读写位置、提交、关闭）在 Rocq 里对模型做了全称的前向模拟。IR2 之后，T4（转发的 target）、T6（`lowcase_key`）已接到 C 模型，并在 AD2 中直接进入主定理的写出步；T7 补上了头部行与 chunked 的续读（AD2 推广到任意有限次）；剩下的是 T5（头部处理函数）、T3（调用方的组合与跨读循环）和缓冲区搬移，都需要 fv-nginx 侧先有纯函数规格。T8 已在 AD 中拆分、部分消解（`docs/input-domains.md`），未完全消除：剩下的 `TargetFieldsOk` 需要在模型里把 `JStop` 换成「照样转发」，并证明非良构转发请求的后端行为，这是模型层面的工作而非实现层面。

## IR2：转发的 target（T4）

nginx 用 `proxy_pass`（不带 URI）转发时写的是 `r->unparsed_uri`：`ngx_http_process_request_uri` 把它设为 `r->uri_start .. r->uri_end`，并且只在 `empty_path_in_uri` 未置位时才用它（`valid_unparsed_uri`）。这两个指针和这个标志原来不在 `reqline_bridge` 的关系里，IR01–IR08 用的是 fv-http 模型的 target（T4）。

| 文件 | 内容 |
| --- | --- |
| `ReqLineUri.v` | 在 `ReqLineStep.R` 旁加一条关系 `U`（`uri_start`、`uri_end`、`schema_end`、`empty_path_in_uri`），逐状态、逐字节证明它跟着两边的步走（`ustep_ok`），得到 `reqline_uri`：非 CONNECT 的请求行被接受时，C 的 `uri_start .. uri_end` 是 `uri_of t`，`empty_path_in_uri` 是 `em_of t`。`uri_of`：origin-form 原样；absolute-form 只留 path 和 query，两者都没有时为 `/`（`uri_of_abs`） |
| `ImplTarget.v` | `c_uri`、`c_em`（从 C 模型读出），`c_uri_bridge`（nginx 提交的每个请求上二者等于 `uri_of`、`em_of`），`fwq`（换成转发 target 的请求），`fwq_origin`，见证 `c_req_abs_target` |

**发现。** `c_req_abs_target`：nginx 接受 `GET http://a/p HTTP/1.1`，转发的 target 是 `/p`。fv-http 的 `Pair.ngx_fwd` 原样转发收到的 target，与 nginx 不一致；`NgxUri.ngx_target_verbatim` 的说明（「不带 URI 时后端收到的 target 与收到的逐字节相同」）只对 origin-form 成立。现有定理的处理：

- `ImplConn` 的写出改为 C 的转发 target；`Fwdable` 多一项 origin-form（`ImplTarget.is_origin`），所以 `impl_chain_secure` 与 `ImplScope.impl_chain_secure_scoped` 只覆盖 origin-form 请求。absolute-form 请求在联合模型里 hop 1 的「后端读到的就是客户端发的请求」本来就不成立（target 被改写），这是模型层面的缺口，留给改 `Pair.ngx_fwd` 的工作；
- `ImplRaw.impl_raw_secure`（任意字节客户端的 hop 2）改为按 nginx 实际转发的请求（`fwq`）陈述，absolute-form 也覆盖；`empty_path_in_uri` 的请求（absolute-form、无 path、有 query）nginx 从 `r->uri` 与 `r->args` 重建 target，没有建模（`RAcceptEm`：写任意字节），作为适用范围排除（`RawScope`）。

## IR2：`lowcase_key`（T6）与续读（T7）

| 文件 | 内容 |
| --- | --- |
| `HeaderLowcase.v` | 一次 `ngx_http_parse_header_line` 调用的不变式 `HInv`：名字读到第 `n` 个字节时 `lowcase_index = n mod 32`，`n < 32` 时 `lowcase_header[0..n)` 是名字过 `lowcase` 表的结果，`invalid_header` 为 0 时名字只含字母、数字、`-`（`step_inv`、`run_inv`）。于是 `parse_lowkey`：`key.len == lowcase_index` 只在名字短于 32 字节时成立，此时拷贝出的字节与 `ngx_strlow` 相同。`hcaller_lk` 把调用方填 `lowcase_key` 的规则加进 `BridgeHeaders.hcaller`，`hcaller_lk_eq`、`hcaller_lowcase`：每个保留字段的 key 是 `lower` 名字，即 `ImplConn.t_lowcase` |
| `ParseResume.v` | `parse_two_calls`：`ngx_http_parse_header_line` 在 `s1` 上返回 `NGX_AGAIN` 后，从 `r` 里保存的状态（`resume`）在 `s1 ++ s2` 上续读，第二次调用没写的指针沿用第一次的（`omerge`），结果与一次读完相同；`resume_ok`：从新一行开始的调用保存的状态总能续读。`chunked_two_calls`：`ngx_http_parse_chunked` 同理 |

## 构建与检查

`nix develop -c dune build implementations/nginx/bridge` 编译这三份文件（`ImplSecure.v` 的见证用 `vm_compute` 在 C 侧模型上求值，约数十秒）。`scripts/check-assumptions.sh` 检查它们不依赖公理。
