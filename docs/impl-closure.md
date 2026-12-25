# IC：nginx 实现闭合（固定版本、固定配置、固定协议路径）

本阶段的问题是：对固定版本、固定配置、固定协议路径的 nginx，从真实 C 代码到最终安全性质的人工假设，有多少可以换成机器检查的证明。每一项按四个维度评估：

- **假设消解**：消掉了哪一条人工假设；
- **证明连接**：新定理是否进入主定理的证明项（`scripts/impl-deps.py` 源码扫描，`scripts/impl-deps-term.py` 证明项检查）；
- **适用范围**：是否增加了输入或配置上的新限制；
- **实现对应**：能否追到固定版本下的具体 C 函数与 VST 合同（`docs/impl-closure-map.tsv`，`scripts/check-impl-closure.py` 检查）。

本项目只做形式化证明和模型里的见证，不在真实 nginx 上复现任何行为。

> **移植说明（2026-12-19）**：下文称为「fv-nginx 的结果」的 VST 证明已全部移植到本仓库的 `implementations/nginx/proofs/<结果 id>/`（单元名与 fv-nginx 的结果 id 相同），纯模型在 `implementations/nginx/model/`，只有一份；fv-http 不再构建、导入或引用 fv-nginx。下文按阶段记录的「fv-nginx 证明了……」是这些证明的来源历史。移植范围、逐文件来源与前后对照审计见 [`docs/nginx-port.md`](nginx-port.md)。

## IC01：固定的范围

| 项 | 固定值 |
| --- | --- |
| nginx | 1.31.10，源码包 sha256 `a9b690957fca84abdae8a9b52d66b1bb459282d7f01fe4b94b498ed8e977bdb3`（fv-nginx 各结果 `result.json` 的 `targets` 记录同一值；`ngx_http_parse.c` 在 1.31.9 与 1.31.10 之间未变，故 `parse_header_line` 用 1.31.9 的结果，其 `targets` 也含 1.31.10） |
| fv-nginx | 提交 `6cc635916df8eae72890f47bc3473f4461d06565`，即移植来源（`implementations/nginx/units.tsv`；含 IC 阶段新增的 `SpecConnType.v`、`ConnTypePure.v`，CPJ 阶段 `ngx_http_process_request_line-proof` 第 2 版的 `SpecLineCaller.v`、`Verif_process_line_proj.v`，以及 `ngx_http_process_request_headers-proof` 第 6 版的 `SpecHeaderCaller.v`、`PrhProj.v`，`ngx_http_request_body_chunked_filter-proof` 第 2 版的 `SpecBodyCaller.v`、`RbProj.v`） |
| fv-nginx 工具链 | Rocq 9.1.1、VST 2.17、CompCert 3.18 的 `clightgen`（原结果在 arm64-macosx 上生成 Clight，LP64、`char` 有符号；本阶段在 x86_64-linux 上用同一版本重建了 `ngx_http_process_connection-proof`，两种目标上 `char` 都有符号、`long` 都是 64 位；CPJ 阶段在 x86_64-linux 上从各自的发布标签构建同一版本的工具链（CompCert 仍配置为 arm64-macosx），重建并扩展了 `ngx_http_process_request_line-proof`） |
| fv-http 工具链 | Rocq 9.3（`flake.nix` 固定的 nixpkgs），`dune build`，编译 `implementations/nginx/model/` 的纯模型与 `bridge/`；VST 证明用 `nix develop .#nginx`（Rocq 9.1.1、VST 2.17、CompCert 3.18 arm64-macosx），CI 任务 `nginx-vst` |
| 配置（T9） | 只配 `proxy_pass`（无 URI、无变量）；`proxy_request_buffering on`；`proxy_http_version 1.1`；`underscores_in_headers off`；`ignore_invalid_headers on`；`allow_connect` 关；默认虚拟主机；上游连接池（`keepalive`）按 `ImplPool` 建模；无缓存、无 SSL、无子请求 |
| 协议路径 | 客户端 HTTP/1.x → nginx 默认缓冲代理 → 上游 HTTP/1.1；HTTP/2、HTTP/3、`proxy_request_buffering off`、WebSocket 升级后的隧道不在范围内 |

`check-impl-closure.py` 只用本仓库核对：本文记录的 fv-nginx 提交就是 `units.tsv` 的导入来源；nginx 源码哈希；对应表里每个纯模型在 `implementations/nginx/model/`；每个证明单元的 `targets`、VST 语句名，以及单元构建时用的正是 `model/` 里那份模型。逐文件与 fv-nginx 字节相同由 `scripts/nginx-port/check-port.py` 核对。

## IC02：对应清单

`docs/impl-closure-map.tsv` 每行一条：C 函数 → 证明单元（fv-nginx 结果 id）与 VST 语句 → `implementations/nginx/model/` 里的纯模型 → fv-http 桥接定理 → fv-http 模型 → 与主定理的关系（`used`：进入全部主定理的证明项；`off`：已证、不在主路径；`manual`：没有机器检查的连接）。

| 编号 | C 函数 | VST 语句（fv-nginx） | 桥接定理 | 关系 |
| --- | --- | --- | --- | --- |
| M01 | `ngx_http_parse_request_line` | `Verif_request_line.body_…` | `BridgeReqLine.reqline_bridge` | used |
| M02 | `ngx_http_validate_host` | `Verif_host.body_…` | `BridgeHost.validate_host_bridge` | used |
| M03 | `ngx_http_parse_header_line` | `Verif_header.body_…` | `BridgeHeaders.headers_bridge` | used |
| M04 | `ngx_http_process_request_header` | `Verif_prh_header.body_…` | `BridgePrh.prh_bridge` | used |
| M05 | `ngx_http_parse_chunked` | `Verif_chunked.body_…` | `BridgeChunked.chunked_bridge` | used |
| M06 | `ngx_http_proxy_create_request` | `Verif_pcr_main.body_pcr` | `BridgeProxyRequest.create_request_bridge` | used |
| M07 | `ngx_http_process_connection` | `Verif_conn.body_…` + `ConnTypePure.conn_type_pure` | `BridgeConn.conn_bridge` | **used（本阶段新增）** |
| M08 | `ngx_http_parse_status_line` | `Verif_status_line.body_…` | `BridgeStatusLine.status_bridge` | **off（本阶段新增）** |
| M09 | `ngx_http_parse_header_line`，跨读取 | 同 M03 | `HeaderReads.hreads_eq` | **off（本阶段新增）** |
| M10 | `ngx_http_parse_request_line`，跨读取 | `SpecRequestLine.parse_concat` | `CallerLine.line_caller` | **off（CC 阶段）** |
| M11 | `ngx_http_process_unique_header_line` | `Verif_unique.body_…` | `IVNgxHand.unique_refines` | **off（IV-II-B1）**：经 `HandLink` 进入连接级证据 |
| M12 | `ngx_http_process_request_headers`（分派、`max_headers`、缓冲区） | `PrhProps.P_known` 等 | — | manual |
| M13 | `ngx_http_process_request_line`（交给头部处理） | `Verif_process_line_proj.run_headers_stream`（由 `body_…` 的合同 `Run` 证得） | `CallerLine.line_caller` | **off（CPJ 阶段）** |
| M14 | `ngx_http_read_request_header` | `Verif_read_header.body_…` | — | manual |
| M15 | `ngx_http_alloc_large_header_buffer` | `Verif_alloc_large.body_alloc_large` | — | manual |
| M16 | `ngx_http_request_body_chunked_filter` | `RbProj.kfinal_proj`（由 `Verif_rb_chunked.body_chunked` 的合同证得） | `CallerBody.body_caller_bc` | **off（CPJ 阶段）** |
| M17 | `ngx_http_proxy_process_header`（上游头部行与处理函数） | — | — | manual |
| M18 | `ngx_http_process_request_headers`（行循环：读取、AGAIN、清空与搬移、收下的名字与值） | `PrhProj.run_headers_sinv`（由 `body_…` 的合同 `chain` 证得） | `CallerHeader.header_caller` | **off（CPJ 阶段）** |
| M19 | `ngx_http_request_body_length_filter` | `RbProj.ostep_proj`（由 `Verif_rb_length.body_length` 的合同里每个输入缓冲的一步证得） | `CallerBody.length_caller` | **off（CPJ 阶段）** |
| M20 | `ngx_http_handler`（保持连接的判定） | `KaRun.ka_run_model`（Clight 小步语义上的证明，不是 VST 合同） | `IVNgxClose.closek_contract` | **off（IV-II-A）**：经 `KeepLink` 进入连接级证据 |
| M21 | `ngx_http_process_host` | `Verif_process_host.body_…` | `IVNgxHost.handler_refines` | **off（IV-II-B3）**：经 `HostLink` 进入连接级证据 |
| M22 | `ngx_http_process_user_agent` | `Verif_ua.body_…` | `IVNgxHand.other_same` | **off（IV-II-B4）**：经 `PrhLink` 进入连接级证据 |
| M23 | `ngx_http_process_proxy_connection` | `Verif_proxy.body_…` | `IVNgxHand.other_same` | **off（IV-II-B4）**：经 `PrhLink` 进入连接级证据 |
| M24 | `ngx_http_create_request`、`ngx_http_alloc_request`（新请求的字段） | `CreateRun.init_model`（Clight 小步语义上的证明，不是 VST 合同） | 无；`NgxInit.init_fresh` 在 `implementations/lifecycle/` 中 | **manual（IV-VI-D2）**：按记录 `SpecRequestInit.new_request` 对接调用者语义的初始字段，不在主定理的证明项中 |
| M25 | `ngx_http_set_keepalive`（有剩余字节时，缓冲区交给下一个请求） | `Handoff.hand_model`（Clight 小步语义上的证明，不是 VST 合同） | 无；`NgxHand.hand_reuse` 在 `implementations/lifecycle/` 中 | **manual（IV-VI-D3）**：按记录 `SpecHandoff.handoff` 对接 `NgxInit.ReuseInit`，不在主定理的证明项中 |
| M26 | `ngx_http_discard_request_body`（正文在 `header_in` 中时，正文之后的字节） | `BodyModel.kept_model`（Clight 小步语义上的证明，不是 VST 合同） | 无；`NgxBody.body_left`、`NgxExit.two_exit` 在 `implementations/lifecycle/` 中 | **manual（IV-VI-D4、IV-VI-D5）**：按记录 `SpecBodyEnd.kept` 对接 `NgxHand.Left`，不在主定理的证明项中 |
| M27 | `ngx_http_copy_pipelined_header`（正文在独立缓冲区中时，正文之后的字节） | `BodyModel.copied_model`（同上） | 无；`NgxBody.body_left` 在 `implementations/lifecycle/` 中 | **manual（IV-VI-D4）**：按记录 `SpecBodyEnd.copied` 对接 `NgxHand.Left`，不在主定理的证明项中 |
| M28 | `ngx_http_set_keepalive`（返回后下一请求所在的整个缓冲区） | `NextBuf.buf_model`（同上） | 无；`Verif_process_line_new.line_inv_next` 在请求行单元中 | **manual（IV-VI-D5）**：按记录 `SpecNextBuf.nextbuf` 对接请求行循环的不变式，不在主定理的证明项中 |

## IC03：调用方组合与实际控制流

`ImplDecide.c_req` 是主定理里 nginx 读一条请求的判定：在已收到的全部字节上，依次调用请求行、Host、头部行循环、头部处理函数、`process_request_header`、读体。逐段对照 nginx 1.31.10 的控制流：

| nginx 控制流 | `c_req` 中的对应 | 证据 | 状态 |
| --- | --- | --- | --- |
| `ngx_http_wait_request_handler` 读第一段字节，`ngx_http_process_request_line` 循环：`ngx_http_read_request_header` → `ngx_http_parse_request_line` → 遇 `NGX_AGAIN` 再读或 `alloc_large_header_buffer` | 一次 `SpecRequestLine.parse s 0 fresh` | 解析器：VST（M01）；它留下的指针标出原始 target，由 IV-II-B2 证明（`IVNgxTarget.target_contract`、`caller_contract`，[`iv-v4.md`](iv-v4.md)）。跨读取：fv-nginx `SpecRequestLine.parse_concat`、`SpecProcessLine.reach_parse`（纯模型上的定理，未接到 `c_req`）。循环本身：fv-nginx 有 `process_request_line` 的 VST 合同（M13，事件序列形式），IC 阶段没有接到 fv-http（CPJ 阶段已接上，见 CPJ 节） | 解析器已接；调用方人工 |
| 请求行之后：`ngx_http_process_request_uri`、`ngx_http_validate_host`（请求行里的 host） | `c_host_ok` | VST（M02） | 已接 |
| HTTP/0.9（版本 < 1000）直接交给 `ngx_http_process_request` | `ver <? 1000` 分支 | fv-nginx `Verif_process_line_props.P_next` | 对照一致（人工） |
| `ngx_http_process_request_headers` 循环：每行 `ngx_http_parse_header_line`，`invalid_header` 的行在 `ignore_invalid_headers on` 下丢弃，其余按 `lowcase_key` 查 `headers_in_hash` 分派处理函数 | `BridgeHeaders.hcaller`，再 `t_handle` | 解析：VST（M03）；跨读取：`HeaderReads.hreads_eq`（本阶段，M09）；`lowcase_key`：`HeaderLowcase`（T6）；分派与 `max_headers`：fv-nginx `PrhProps.P_known`、`P_invalid_ignored`、`P_max_headers`（未接）；查表与静态表一致：`SpecHeadersIn.dispatch_static`（IV-II-B1） | 解析已接；查表已证，表的建立与循环的对应人工 |
| 处理函数：`ngx_http_process_host`、`process_unique_header_line`（11 个名字）、`process_connection`、`process_user_agent`、其他只存储 | `NgxReq.handle` | Host：`validate_host`（M02）；Connection：**`BridgeConn`（本阶段，M07）**；unique：fv-nginx 有 VST 合同（M11），合同说的是 `r->headers_in` 里的槽位是否为空，fv-http 的 `seen` 与它之间的对应由 IV-II-B1 证明（`IVNgxHand.unique_refines`，[`iv-v3.md`](iv-v3.md)） | Connection、Host、unique 已接（`process_host` 整个函数由 IV-II-B3 证明，M21，[`iv-v5.md`](iv-v5.md)；`process_user_agent` 与 `process_proxy_connection` 由 IV-II-B4 证明，M22、M23，[`iv-v6.md`](iv-v6.md)） |
| `ngx_http_process_request_header` | `P.spec_process_request_header` | VST（M04） | 已接 |
| `ngx_http_handler` 的保持连接判定（`connection_type`、HTTP 版本） | `t_close` | `BridgePrh.keep_of` 读的是 `n_ctype`，后者现在由 C 模型算出（M07） | 输入已接；判定公式由 IV-II-A 证明（M20，[`iv-v2.md`](iv-v2.md)） |
| `ngx_http_read_client_request_body` 与请求体过滤器（`proxy_request_buffering on`：读完再转发） | `c_read_body`：chunked 走 `BridgeChunked.caller`，定长取前 n 字节 | `parse_chunked`：VST（M05）；过滤器循环：`request_body_chunked_filter` 的 VST 合同投影到 `KStar`（M16，CPJ08），`request_body_length_filter` 每个输入缓冲投影到 `LStarB`（M19，CPJ08）；跨读取：`ParseResume.chunked_calls`（解析器层） | 解析器已接；单次过滤器调用已投影（off）；跨调用的读取与缓冲区管理人工 |
| `ngx_http_proxy_create_request` | `ImplConn.cwrite_k` | VST（M06），`lowcase_key`（T6），target（T4） | 已接 |

结论：判定链上每个**解析函数**都接到了 VST；**调用方**（读循环、分派、过滤器循环、缓冲区搬移）在 fv-nginx 里大多有 VST 合同，但都是事件序列或指针形式，没有纯函数模型可比，所以 fv-http 侧仍按「一次在全部字节上判定」建模，这一组合方式是人工核对项（T3）。本阶段把其中头部行循环的跨读取等价证了出来（IC05），并把 Connection 处理函数接进了判定（IC04）。

## IC04：头部处理函数与连接关闭判定

- fv-nginx（本阶段新增）：`SpecConnType.v`（只用 Stdlib）给出纯函数 `conn_type v`；`ConnTypePure.conn_type_pure` 证明 VST 合同里的 `HdrModel.conn_type vb ct` 恰好是它（`Verif_conn.body_ngx_http_process_connection` 证明 C 函数把 `r->headers_in.connection_type` 置为 `HdrModel.conn_type`）。
- fv-http：`BridgeConn.conn_bridge`：值不含 NUL、后面跟着调用方写的 NUL（`h->value.data[h->value.len] = '\0'`）时，`NgxReq.handle` 在 Connection 行上算出的连接类型与 C 相同，常量也一致（1、2）。`ngx_headers_nonul`：请求方向头部行模型给出的值从不含 NUL，所以前提总成立。
- 证明连接：`ImplDecide.t_handle` 现在是 `BridgeConn.c_handle_all`，Connection 分支直接取 C 模型；`c_req_enc` 经 `c_handle_all_eq` 把它化回 `NgxReq.handle_all`。`conn_bridge`、`c_handle_all_eq`、`ngx_headers_nonul` 进入全部九条主定理的证明项（`impl-deps.py` 的 USED）。
- 适用范围：无新限制。
- 剩下：`headers_in_hash` 的分派（哪个名字调哪个处理函数）、unique 处理函数与 `seen` 的对应、`ngx_http_handler` 里由 `connection_type` 与版本得出保持连接的公式。

## IC05、IC06：跨缓冲区搬移与解析状态保持

- `HeaderReads.line`：一行跨多次读取：每次 `NGX_AGAIN` 后把下一段追加到同一缓冲区，从 `r` 里保存的状态（`ParseResume.resume`）续读，指针按 `omerge` 合并。`hreads`：行接行的循环，字段从行结束时的缓冲区里切出。
- `hreads_eq`：任意切分下，`hreads` 等于一次读完的 `BridgeHeaders.hcaller`；`hreads_bridge`：再由 `headers_bridge` 等于 `NgxHeaders.ngx_headers`。证明里需要的「指针不越过当前字节」（`step_bnd`、`run_bnd`）是对 `SpecHeader.step` 的直接验证。
- 证明连接（IC06）：**没有进入主定理**。主定理的实现模型 `ImplConn`/`ImplRaw` 只保存已收到的全部字节，每次在整个缓冲区上重新判定；要让续读进入证明项，需要一个保存解析状态的实现模型，并对它证前向模拟（像 `ImplBi` 那样）。`hreads_eq` 在 `impl-deps.py` 里记为 UNUSED，理由写在那里。
- 剩下：`ngx_http_alloc_large_header_buffer`（把半行搬到大缓冲区并按同一偏移改写全部保存的指针；fv-nginx 有 VST 合同和 `relocate_*` 性质）、请求行与请求体过滤器的调用方循环。

## IC07：实现上限

| 上限 | nginx 的行为（1.31.10） | fv-nginx 证据 | 模型里的对应 |
| --- | --- | --- | --- |
| `client_header_buffer_size`、`large_client_header_buffers` | 请求行太长 414，头部行太长 494，关闭 | `Verif_process_line_props.P_too_long`、`PrhProps.P_too_large` | `ImplLimits.over` → `LOver`（= `RClose`） |
| `max_headers` | 494 | `PrhProps.P_max_headers` | `within` 的字段数条件；超出则不提交 |
| `client_max_body_size` | 413 | `ngx_http_read_client_request_body-proof` | `within` 的内容长度条件 |
| `client_header_timeout`、`client_body_timeout` | 408，关闭 | `PrhProps.P_timeout`、`Verif_process_line_props.P_timeout` | `LTimeout`（= `RClose`，任何时刻） |
| `keepalive_requests`、`keepalive_timeout`、lingering close | 回应后关闭 | — | 模型参数 `early`（已在 `c_req` 中）与 `RClose` |
| chunk-size 上限 `NGX_MAX_OFF_T_VALUE` | 400 | `SpecChunked` | 在模型里（`ImplDecide.lim`） |

`ImplLimits` 把「上限只会让 nginx 更早拒绝或关闭」写成定理：带上限的步 `LStep`（只提交 `within` 的请求；`over` 或超时就关闭）都是 `ImplRaw` 的步（`lstep_raw`），所以 `impl_raw_secure` 对任意上限值成立（`lim_impl_raw_secure`），并且转发的每个请求都在上限内（`lim_within`）。上限的值不影响安全结论。没有覆盖：改变接受内容的上限（这条路径上没有发现），以及响应方向的上限（`proxy_buffer_size`、`proxy_read_timeout`），那一侧的读者是参数 `xr`。

## IC08：上游响应处理的合同与证据

主定理里 nginx 读上游响应用参数 `xr`。IC 阶段的部署前提是全称合同 `d_reader : ExchangeRefines xr rp`：读者读出的每个交换，RFC 读者在 profile `rp` 下读出同样的交换并停在同一字节。RC 阶段已把它收窄为 `ExchangeRefinesOn ResponseDomain xr rp`（见 `docs/response-contract.md`）。

| 证据 | 定理 | 说明 |
| --- | --- | --- |
| 状态行解析接到 C | `BridgeStatusLine.status_bridge`、`status_bridge_rc` | 从 `sw_start`、`status->code`、`count` 清零开始（`ngx_http_proxy_process_status_line` 对新响应的调用），一次整段调用：fv-http 接受当且仅当 C 返回 `NGX_OK`，版本、状态码、行尾相同；错误与 `NGX_ERROR`、等待与 `NGX_AGAIN` 一一对应。分段到达由 fv-nginx 的 `parse_concat` 处理 |
| C 状态行与 RFC 一致 | `ImplNgxResp.c_status_agree` | C 返回 `NGX_OK` 时，在 RFC 读作状态行的行上给出 RFC 的版本、状态码与行尾（经 `NgxRespAgree.ngx_sl_agree`） |
| 单响应模型的偏离（已证） | `NgxResp.ngx_resp_dev_09`、`_sp_code`、`_bad_name`、`_iis` | nginx 的单响应模型 `NgxResp.ngx_resp` 在四个见证上读出响应（HTTP/0.9 回退、状态码中的空格、非 token 字段名、重复状态行），而任何 RFC profile 都读不出响应 |
| 全称合同的条件性反驳 | `ImplNgxResp.no_resp_not_refines`、`ngx_not_refines_09`、`_sp_code`、`_bad_name`、`_iis` | 形状是 `accepts_r (ngx_resp ...) /\ (xr ... = Ok ... -> ~ ExchangeRefines xr rp)`：**如果**完整交换读者 `xr` 在见证上返回 `Ok`，它就不满足全称合同。没有定理把单响应模型 `ngx_resp` 与完整交换读者 `xr` 连起来，所以「nginx 真实读者不满足全称合同」是**条件性结论**，条件是「真实读者在见证上的行为与 `ngx_resp` 一致」，这一点未证。RI 阶段补上了这一联系：完整交换读者 `ImplRI.ngx_exchange` 由 `ngx_resp` 定义（`ngx_exchange_resp`），并无条件证明它连受限合同也不满足（`ImplRI.ngx_not_refines_on`，见 `docs/response-implementation.md`） |
| 收窄后不受影响（RC） | `ImplRC.ngx_witnesses_outside`、`ImplRC.ngx_witnesses_on` | 四个见证都不在 `ResponseDomain` 内；在四个见证上都读出东西的读者仍可满足 `ExchangeRefinesOn ResponseDomain`。上面的条件性反驳只针对全称合同 |
| 框架一致（已有） | `NgxRespAgree.ngx_resp_agree` | 两边都读出最终响应时，状态、内容、停止位置相同 |

合同的准确形状：模型里这四类输入只来自写了非响应字节的后端（`BJunk`/`RJunk`，置 `r_bad`），而双向结论 `VResp` 只在 `r_bad = false` 时成立。所以主定理真正需要的是限制在良构后端字节流上的合同。RC 阶段已完成这一收窄（`docs/response-contract.md`）。nginx 读者在 `ResponseDomain` 上的精化由 RI 阶段完成：nginx 读者有三处偏离（1xx 两处、Connection 子串一处），去掉它们的受限读者 `ngx_guarded` 满足受限合同并代入端到端定理（`ImplRI.guarded_xsafe`，见 `docs/response-implementation.md`）。状态行一项已经有 C 级证据；上游头部行（`urun`）与处理函数（`uhandle`）仍是人工转写（M17）。

## IC09：完整写出与全局请求身份

`ImplExact`：

- `XObs`：`BObs` 加 `x_ids`，连接上转发的请求的全局 id，按序；模型里取 `ids_on (p_log p) u`。
- `XSafe o`：`BSafe` ∧ `OutExact`（连接上写出的全部字节，包括后端没读到的，就是转发请求的序列化）∧ `IdsExact`（连接上第 j 个交出的响应带的是第 j 个 id：`nth_error (v_ev o) j = Some e → nth_error (x_ids o) j = Some (e_id e)`）∧ `NoDup x_ids`。
- `rr_model_xsafe`：模型每个可达状态、每条打开的连接都满足 `XSafe`（`OutExact` 来自池不变式 `pu_reach`，`IdsExact` 来自 `rr_queue`）。
- `xr_transfer`、`bi_impl_secure_exact`：传递定理与 `ImplBi` 实例；`ImplBi` 里请求的 id 就是位置，`x_ids = seq 0 n`（`ids_on_log0`）。

这回答了评审的两条 P1：`BSafe` 缺 `OutputExact`，`BObs` 没有全局 id。`BObs` 本身没有改（其他线程用到它），扩展放在 `XObs`。

**`ImplBi` 的独立性（P2）。** `ImplBi` 的状态表示独立于 `ImplRR`：没有池、日志、客户端编号，id 只是位置。但它不是一个独立实现：请求方向的步就是 `ImplRaw.RStep`，共用 `ImplDecide.c_req`（解码器）、`ImplConn.cwrite_k`（转发写出器）、后端读者与响应读者 `xr`。所以 `bi_impl_secure` 说明的是「换一种状态表示，结论仍成立」，不是「另一个实现也安全」。

## IC10：实现级 Assurance Matrix

逐项列出主定理链上的人工假设，标出本阶段的变化。四个维度：消解（本阶段消掉了什么）、连接（是否进入主定理证明项）、范围（是否新增限制）、对应（M 编号）。

| 项 | 内容 | IC 之前 | IC 之后 | 连接 | 范围 | 对应 |
| --- | --- | --- | --- | --- | --- | --- |
| T1 | 解析函数与写出器的 C 代码计算 `Spec*` | VST（外部） | 不变；新增 `process_connection`、`parse_status_line` 两项接到 fv-http | — | — | M01–M08 |
| T2 | `Spec*` 与 fv-http 模型对应 | 六条桥接 | **八条**：加 `conn_bridge`、`status_bridge` | `conn_bridge` 进入；`status_bridge` 不进入 | 无 | M07、M08 |
| T3 | `c_req` 的组合方式就是 nginx 的调用顺序 | 人工 | 人工；控制流逐段对照见 IC03，头部循环跨读取已证 | — | — | M10–M16 |
| T5 | 头部处理函数与保持连接 | 人工 | **Connection 处理函数已接并进入主定理**；unique、查表与保持连接公式由 IV-II 证明，不在主定理路径上；建表、循环仍人工 | 进入 | 无 | M07、M11、M12 |
| T6 | `lowcase_key` | 已接 | 不变 | 进入 | — | — |
| T7 | 跨缓冲区续读 | 解析器层已证，不在主路径 | **头部行循环跨读取已证**（`hreads_eq`）；仍不在主路径；缓冲区搬移、请求行与请求体调用方循环人工 | 不进入 | 无 | M09、M10、M15、M16 |
| T8 | 转发前提 | 已拆分 | 不变 | — | — | — |
| T9 | 配置 | 部署前提 | 固定并写明（IC01） | — | — | — |
| T10 | 连接与事件 | 环境模型 | 不变 | — | — | — |
| T11 | 实现上限 | 不在模型 | **已证明不影响结论**：任意上限值下 `impl_raw_secure` 成立，转发的请求都在上限内（`lim_impl_raw_secure`）；上限的具体值仍不在定理里，响应方向上限未覆盖 | 新定理是主定理的推论，不改主定理 | 无 | IC07 表 |
| T12 | 后端读者 | 模型 | 不变 | — | — | — |
| `d_reader` | 上游响应读者 `ExchangeRefines xr rp` | 部署前提，未分析 | **条件性反驳**：若完整交换读者在 `NgxResp` 的见证上返回 `Ok`，则不满足全称合同（单响应模型与 `xr` 的联系未证）；状态行已有 C 级证据。RC 阶段已收窄为 `ExchangeRefinesOn ResponseDomain`（`docs/response-contract.md`） | 不进入 | 指出需要收窄（RC 已完成） | M08、M17 |
| P1（EA3） | `BSafe` 缺完整写出、缺全局 id | 未覆盖 | **已覆盖**：`XSafe`，模型与 `ImplBi` 实例 | 新定理 `bi_impl_secure_exact`（与 `bi_impl_secure` 同样经 `ea3_transfer`） | 无 | — |
| P2（EA3） | `ImplBi` 的独立性 | 未说明 | 写明：只是状态表示独立 | — | — | — |

仍是人工假设的项（本阶段结束时）：T3（调用方组合，含读循环、分派、过滤器循环、缓冲区搬移）、T5 的分派与 unique 部分、T7 的缓冲区搬移与调用方循环、T9 配置、T10 环境、T12 后端读者、`d_reader`（RC 已收窄为 `ResponseDomain` 上的合同，nginx 读者在其上的精化未证）、fv-nginx 自身的可信基（`base_aligned8`、以规格代替的被调函数、CompCert Clight 语义、`clightgen`）。

## CC：调用方组合之后的 T3、T7

CC 阶段（`docs/caller-composition.md`）给请求方向的三个调用方循环各写了一个纯层状态机，并证明它们算出的正是 `c_req` 的三次调用。下表按链上每一环标出证据等级：V 为 VST 证明，A 为 VST 合同之间靠人工适配器连接，P 为 fv-http 中的纯函数证明（`Print Assumptions` 闭合），M 为人工对应。

| 环 | 内容 | 证据 | 位置 |
| --- | --- | --- | --- |
| 1 | 解析函数的 C 代码计算 `Spec*` | V | M01、M03、M05 |
| 2 | 调用方 C 函数满足各自的关系合同（`Run`/`RD`/`AL`、`PrhModel`、`RbModelChunked`） | V，被调方合同按调用方重述：A | M13–M16 |
| 3 | 关系合同 → fv-http 纯层调用方状态机（`LStep`、`HStep`、`KStep`/`LStep`） | **M**（逐条对照表） | `docs/caller-composition.md` |
| 4 | 纯层状态机 → `c_req` 的三次调用 | **P**：`line_caller`、`header_caller`、`body_caller_bc`、`length_caller`，合在一条流上为 `callers_c_req` | `CallerLine`、`CallerHeader`、`CallerBody`、`CallerCompose` |
| 5 | `c_req` → nginx 模型 | P，在主路径（`c_req_enc`） | `ImplDecide` |
| 6 | 调用方的结果就是模型接受的请求的字段与正文 | P，不在主路径（`callers_model`） | `CallerCompose` |

更新后的两行：

| 项 | IC 之后 | CC 之后 | 仍在可信基里的部分 |
| --- | --- | --- | --- |
| T3 | 人工；控制流逐段对照见 IC03 | 第 4 环已证：任意读取分片、AGAIN、缓冲区清空与搬移、分段取 chunk 数据之下，三个调用方循环的结果就是 `c_req` 在整条流上的三次调用（P） | 第 3 环（M）；第 2 环的适配器（A）；结束路径之外的分支（DECLINED、ERROR、`PB_inval`、`max_headers`、超时、关闭）；分派与 unique（T5）；HTTP/0.9 交接 |
| T7 | 头部行循环跨读取已证（`hreads_eq`）；搬移与调用方循环人工 | 搬移（`alloc_large_header_buffer` 的清空与平移，按 `SpecProcessLineMove` 的 `shift`）、请求行循环与请求体循环都在纯层证明（P），M10 改为 off | `AL` 合同的 `relocP` 与 `shift` 的对应（M15，M）；过滤器循环与 `RbModelChunked` 的对应（M16，M）；一行结束后 C 保留 `m1` 其余字段而模型用 `fresh`（M）；`ctx->length`、输出链、`rb->rest` 不建模；容量不建模 |

第 3 环是这条链上仍然依靠人工核对的一环，按要求保留在可信基中。要把它换成机器检查，需要在 fv-nginx 里证明投影定理：`Run`/`PrhModel`/`RbModelChunked` 的每一步都是对应 `LStep`/`HStep`/`KStep` 的一步。这需要 VST 工具链，CC 阶段没有做；请求行一段在 CPJ 阶段完成（下一节）。

## CPJ：请求行从 VST 合同到 `c_req`

CPJ 阶段（`docs/caller-composition.md` 的 CPJ 节）把请求行一段的第 3 环换成了机器检查。fv-nginx 提交 `988ec2c` 中的 `ngx_http_process_request_line-proof` 第 2 版做了三件事：

- 让合同关系 `Run` 带上解析器字段所代表的模型状态；
- 把 fv-http 的纯层调用方移到 fv-nginx（`SpecLineCaller.v`）；
- 在同一个 Rocq 工程里证明 `Run` 由 `LStep` 有限步模拟。

VST 证明与 `CallerLine` 引用 `implementations/nginx/model/` 的同一份 `SpecLineCaller.v`（移植前按哈希固定副本），所以 VST 结论里的 `LStar` 就是 `line_c_req` 前提里的 `LStar`。

| 环（请求行） | 内容 | CC 之后 | CPJ 之后 | 位置 |
| --- | --- | --- | --- | --- |
| 2 | `process_request_line` 满足 `Run`（`Run` 现带模型状态 `m`：解析用 `m`，`NGX_AGAIN` 后是 `r_st`，分配返回 NGX_OK 后是 `al_st`，`al_ok` 说 `request_start` 就是模型的） | V；被调方合同按调用方重述：A | 同左（`Run` 加强后重证，无新假设） | fv-nginx `Verif_process_line*.v` |
| 3a | `RD` 读取 → `LRead` | M | **V**（`rd_proj`、`rd_again`、`rd_stop_nohdr`） | `Verif_process_line_proj.v` |
| 3b | 解析返回 NGX_AGAIN → `LAgain` | M | **V**（`again_proj`） | 同上 |
| 3c | `AL` 清空/搬移 → `LClear`/`LMove`（`relocP` 与 `shift`） | M（M15） | **V**（`al_proj`：`request_start` 是模型的，`offset_inj` 给出同一个偏移） | 同上 |
| 3d | 整个循环 → `LStar`，出口分四类（处理函数返回、NGX_OK 后 `Ok`、解析错误、缓冲区满） | M | **V**（`run_proj`） | 同上 |
| 3e | 交给头部处理的 `Sh` 的缓冲区和 `b->pos` 就是调用方状态的，版本 ≥ 1.0 | M | **V**（`run_headers`、`run_headers_stream`） | 同上 |
| 3→4 | VST 结论与桥接前提用同一份定义 | — | 同一份源文件，由两个工具链分别编译（移植前按 `MANIFEST.sha256` 核对副本） | `implementations/nginx/model/SpecLineCaller.v` |
| 4 | `LStar` → `c_req` 的请求行一段 | P | P（`line_c_req`，`CallerLine.line_caller` 包装 `SpecLineCaller.line_caller`） | `CallerCompose` |

请求行一段仍然留着的前提（都明确写在定理里，不是新公理）：

- **第一次调用的状态**：`run_headers_stream` 要求第一次调用时 `line_inv S0 s0 p0 PNull fresh o` 且 `q_pos = p0`。这是 `ngx_http_wait_request_handler`（或 keepalive/流水线路径）交给本函数的状态，没有证明，属于 M。`line_c_req` 用的是 `p0 = 0`（缓冲区从请求开始）；流水线请求的 `p0 > 0` 没有接到 `c_req`。
- **跨调用**：读返回 NGX_AGAIN 时处理函数返回，`Run` 保证留下的请求仍然代表同一个 `m`（`run_stop` 的前提）。下一次调用合同对任意 `m` 成立，调用方取这个 `m` 即可；事件循环把处理函数再调一次，这一点不在 VST 证明里。
- **被调方合同**：`RD`、`AL`、解析器、URI、host 的合同按本单元的结构体重述，不是 `funspec_sub`（A，fv-nginx 结果的 debts 1–3）。
- **`Ok` 之后**：`run_headers` 只说明 `EvHeaders Sh` 交出时的缓冲区与位置；`Sh` 的其余字段（头部解析器状态、`pre-stale`、`pre-free`）没有接到头部调用方（CPJ06/CPJ07）。
- **出错路径**：`Last` 的 `last_err`、`last_full` 只说明在哪个调用方状态出错；400/414/505 的响应内容由 `Verif_process_line_props` 给出，没有接到 `c_req` 的 `CRej`。

## CPJ：头部行循环从 VST 合同到 `hcaller`（CPJ06、CPJ07）

fv-nginx 提交 `b823bef`（PR 5），`ngx_http_process_request_headers-proof` 第 6 版。合同本身没改：`prh_post`（tmo = 0）给出每次调用的迭代 `chain G S0 true its fin`，投影直接读这个关系。

- `SpecHeaderCaller.v`（纯，只依赖 `SpecHeader`）：fv-http 的 `HStep` 状态机移到 fv-nginx，现在随移植回到 `implementations/nginx/model/`，`CallerHeader.header_caller` 的前提 `HStar` 就是 VST 结论里的 `HStar`。
- **CPJ06，保留字段与 `fresh`。** 一行结束后 nginx 只把 `r->state` 置回 sw_start，`header_hash`、`lowcase_index`、`lowcase_header`、四个指针、`invalid_header` 都留着上一行的值；纯层每行从 `C.fresh` 开始。`obs` 按状态只保留本行已写过的字段（`lowcase_header` 一律不保留，没有一步读它）。`run_obs`/`parse_obs`：`obs` 相同的两个状态，调用结果在 `obsD`（完成的行：除 `lowcase_header` 外全部字段）、`obsH`（头部结束：`invalid_header`、`header_name_start`、`header_end`）、`obsI`（非法行：`header_name_start`、`header_end`）下相同。`obs_start`：sw_start 的状态都与 `fresh` 有相同的 `obs`。所以保留字段对后续结果没有可观察的影响；不被观察的只有完成行的 `lowcase_header`，以及头部结束时的 `hash`、`lowcase_index`、`header_name_end`、`header_start`（nginx 留旧值，`PB_done` 不读）。
- **CPJ07，表示关系从合同状态读出。** `HRel S c`：缓冲区从行首起的字节就是流上的字节（行首之前可以不同：nginx 在收下的名字和值后面写了 NUL），`b->pos = h_pos`，解析状态与调用方状态 `obs` 相同，另有边界。每一条都由 `alloc_ok`、`read_ok`、`parsed`/`stored_state`/`h_step` 推出。

| 环（头部） | 内容 | CPJ 之前 | CPJ 之后 | 位置 |
| --- | --- | --- | --- | --- |
| 2 | `process_request_headers` 满足 `chain`（每轮 A 阶段分配/读取，B 阶段解析一行） | V；被调方合同按调用方重述：A | 同左（不变） | fv-nginx `Verif_prh*.v` |
| 3a | `read_ok` → `HRead`（缓冲区里还有字节时零步，读返回 NGX_AGAIN 时零步） | M | **V**（`rel_read`） | `PrhProj.v` |
| 3b | `alloc_ok` 清空/搬移 → `HClear`/`HMove`（`shift` 与 `shiftm` 相同，搬移起点就是 `header_name_start`） | M（M15） | **V**（`rel_alloc`） | 同上 |
| 3c | 解析结果 → `HAgain`、`HLine`；跳过的行与收下的行的名字、值 | M（含「保留 `m1` 其余字段」一项） | **V**（`rel_pb`，用 CPJ06 的 `parse_obs`） | 同上 |
| 3d | 整次调用、跨调用 → `HStar`，收下的名字与值就是 `h_fs` | M | **V**（`chain_proj`、`calls_proj`） | 同上 |
| 3e | 从第一次调用到结束请求的那次：出口分四类 | M | **V**（`run_headers_caller`、`run_headers_sinv`） | 同上 |
| 3→4 | fv-nginx 结论与 fv-http 前提用同一份定义 | — | 文件逐字节一致（`MANIFEST.sha256`） | `implementations/nginx/model/SpecHeaderCaller.v` |
| 4 | `HStar` → `hcaller` | P | P（`header_caller`） | `CallerHeader` |

头部一段仍然留着的前提（都写在定理里）：

- **配置**：`cfp`，每轮的配置都是 `underscores_in_headers off`、`ignore_invalid_headers on`。fv-http 的解析器按这两项建模；Host 处理函数可能换到别的 server 配置，`chain` 没有记下这些配置的 `cf_ok`，所以前提写在每一轮上。
- **第一次调用的状态**：`r->state` 为 sw_start，头部从 `b->pos` 开始，流就是缓冲区当时的字节。它来自请求行一段的 `Ok` 之后，没有和 `run_headers` 的 `Sh` 连起来（请求行留下的前提「`Ok` 之后」仍在）。
- **跨调用**：`Calls` 要求下一次调用从上一次留下的 `RAlive Sx` 开始，即两次调用之间没有别的代码改 `*r`（事件循环不在 VST 证明里）。
- **出口**：头部结束时纯层在同一个 LF 返回 `OHDone`，正好是 `header_caller` 的前提；非法行双方都返回 `OInval`；`max_headers`、内存不足、处理函数结束请求、分配失败或拒绝、读错误只说明在哪里结束，没有接到 `c_req` 的 `CRej`。
- **分派**：每行交给哪个处理函数、`max_headers` 计数仍是 M12（人工）。
- **被调方合同**（A）：alloc、read、处理函数的合同按本单元重述。

## CPJ：请求体过滤器从 VST 合同到 `c_read_body`（CPJ08）

fv-nginx 提交 `6cc6359`（PR 6），`ngx_http_request_body_chunked_filter-proof` 第 2 版。合同不变：`body_chunked` 的后置条件给出 `kfinal cmbs (mkck s pos q sz …)`，`body_length` 的后置条件给出每个输入缓冲的 `ostep`；投影直接读这两个模型。

- `SpecBodyCaller.v`（纯，只依赖 `SpecChunked`）：fv-http 的 `KStep`（chunked）与 `LStep`（定长）状态机移到 fv-nginx，现在随移植回到 `implementations/nginx/model/`。
- **chunked，表示关系。** `KRel out0 st c`：`b->pos`、解析状态、`size` 与调用方状态相同，缓冲区从 `b->pos` 起的字节相同，调用方已取的数据是 `out0` 加上 nginx 输出链里各缓冲区的字节（`OI`：输出缓冲区都在最后一个的末尾之前，最后一个以 `bl` 结尾）。原地 `memmove`（chunk 数据向低处合并）由 `move_low`、`move_last`、`move_high` 证明不改变输出链的字节。
- **定长，表示关系。** `LRel x rest c`：`b->pos`、`rb->rest` 与调用方状态相同，缓冲区从 `b->pos` 起的字节相同。

| 环（请求体） | 内容 | CPJ 之前 | CPJ 之后 | 位置 |
| --- | --- | --- | --- | --- |
| 2 | `request_body_chunked_filter`、`request_body_length_filter` 满足 `RbModelChunked`/`RbSpecLength` | V；被调方合同按调用方重述：A | 同左（不变） | fv-nginx `Verif_rb_*.v` |
| 3a | chunked 一次调用：解析一段 → `KData`/`KTake`，解析器返回 AGAIN、DONE、错误 → 出口 | M（M16） | **V**（`kloop_proj`、`kfinal_proj`：`KStar`，出口 `KOut`：AGAIN 时 `b->pos` 在缓冲区末尾，DONE 时 `kcall = ODone kb _` 且 `b->pos = kb + 1`） | `RbProj.v` |
| 3b | 定长一个输入缓冲：取 `min(rest, last - pos)` 字节 → `LTake` | M | **V**（`ostep_proj`） | 同上 |
| 3→4 | fv-nginx 结论与 fv-http 前提用同一份定义 | — | 文件逐字节一致（`MANIFEST.sha256`） | `implementations/nginx/model/SpecBodyCaller.v` |
| 4 | `KStar`/`LStarB` → `c_read_body` | P | P（`body_caller_bc`、`length_caller`；统一为 `CallerCompose.BodyRun` 与 `body_c_req`：无正文、定长、chunked 三种） | `CallerBody`、`CallerCompose` |

请求体一段仍然留着的前提（都写在定理里）：

- **跨调用的读取与缓冲区**：`ngx_http_read_client_request_body`/`do_read` 在两次过滤器调用之间读入新字节、回收缓冲区（`KRead`、`KReset`、`LRead`、`LReset`），没有 VST 合同，属于 M。投影只覆盖一次过滤器调用。
- **一次调用的输入链**：chunked 合同限于输入链只有一个缓冲（`body_chunked` 的前置条件）；定长投影是一个输入缓冲一步，整条输入链的组合按 `lplanr` 逐个缓冲套用 `ostep_proj`，没有写成一条定理。
- **第一次调用的状态**：`rb->rest = -1`、解析状态为初始、`b->pos` 在头部末尾（`kfinal_proj` 的 `mkck s pos q sz … None []`）；它来自头部处理之后，没有和 `run_headers_sinv` 的出口连起来。
- **无正文**：`c_read_body` 的 `n < 0` 分支（`BodyRun` 的 `BRNone`）只是 `c_read_body` 自身的一支，nginx 一侧 `r->headers_in.content_length_n < 0` 且非 chunked 时不调用过滤器，这一点是人工对照。
- **出口**：错误码（400、413、内存不足）只说明在哪里结束，没有接到 `c_req` 的 `CRej`；`chunked` 的 `max_client_body_size` 由 `cmbs` 参数给出，fv-http 不建模。
- **被调方合同**（A）：`parse_chunked`、`ngx_alloc_chain_link`、`ngx_calloc_buf` 的合同按本单元重述。

## CPJ09：从三个调用方运行到 `c_req` 的组合定理

`CallerCompose.callers_run_c_req`（P，`Print Assumptions` 闭合）：客户端发送 `W`；请求行调用方从新请求运行到 NGX_OK（`LStar`），头部调用方运行到头部结束（`HStar` 到 `OHDone`），请求体调用方运行到请求体结束（`BodyRun`：无正文、定长、chunked），每一段读的都是 `W` 剩下部分的前缀。则

`c_req early W = CAcc (CReq m t ver (h_fs c2) out) (skipn e3 s2) close`

即 `c_req` 接受的请求的方法与目标取自请求行，版本是请求行调用方的，头部行是头部调用方收下的，正文是请求体调用方取的，剩下的字节从请求体之后开始。`callers_run_model` 经 `c_req_enc` 把同一结论搬到主定理用的 nginx 模型 `ngx_full_mr_close` 上。三段运行分别是 fv-nginx 投影定理的结论：`Verif_process_line_proj.run_headers_stream`、`PrhProj.run_headers_sinv`、`RbProj.kfinal_proj`/`ostep_proj`，所以定理的「调用方运行」前提都由 VST 合同推出（V），不再靠人工对照。

定理中不是调用方运行的前提，原样写出：

| 前提 | 内容 | 证据 |
| --- | --- | --- |
| `firstn (length …) W = …`（三处） | 每个调用方读到的字节是客户端字节流剩下部分的前缀 | M：事件循环与 `recv` 按序读同一个连接（T10） |
| `ver ≥ 1000`，`s_rs = PAt a`，`s_me = PAt e` | HTTP/1.x，请求行有方法与目标 | 由解析器结果给出（V，M01）；HTTP/0.9 交接人工 |
| `c_host_ok W … = true` | Host 检查通过 | V（M02） |
| `t_handle (map bpair (h_fs c2)) = Some st` | 头部处理函数接受这些行 | Connection：V（M07）；unique、查表与 `process_host`：V（M11、M21，IV-II）；建表与循环：M（M12） |
| `out_ret o = NGX_OK`，`BodyRun o …` | `process_request_header` 通过，请求体关系对它返回的 `o` 成立 | V（M04）；`BodyRun` 由 CPJ08 的投影给出 |
| `BodyLater` | chunked 时后续字节在合同的范围内 | 字节范围：P；`MAXOFF` 上限：容量不建模（T11） |
| 段与段之间的交接 | 请求行 `Ok` 出口的 `Sh` 就是头部第一次调用的状态；头部结束出口就是请求体第一次调用的状态 | M（见下表） |

`callers_run_c_req`、`callers_run_model` 不在主定理的证明项中（`impl-deps.py` 的 UNUSED）：主定理在 `c_req` 上判定，这两条说明 `c_req` 的判定就是 nginx 三个调用方的运行结果。

## CPJ10：CPJ 之后的可信基矩阵

证据等级：V 为 VST 证明（含 fv-nginx 中由合同推出的投影定理），A 为 VST 合同之间靠人工适配器连接（被调方合同按调用方重述，没有 `funspec_sub`），P 为纯函数证明，M 为人工对应。

**第 3 环（关系合同 → 纯层调用方状态机），逐段：**

| 段 | CC 之后 | CPJ 之后 | 定理 |
| --- | --- | --- | --- |
| 请求行 | M | **V** | `Verif_process_line_proj.run_proj`、`run_headers_stream`（M13 off） |
| 头部 | M | **V** | `PrhProj.chain_proj`、`calls_proj`、`run_headers_sinv`（M18 off） |
| 请求体，chunked（一次调用） | M | **V** | `RbProj.kloop_proj`、`kfinal_proj`（M16 off） |
| 请求体，定长（一个输入缓冲） | M | **V** | `RbProj.ostep_proj`（M19 off） |
| 三段合到 `c_req` | P（第 4 环），第 3 环 M | **P**，前提全部是 V 的结论或写明的前提 | `CallerCompose.callers_run_c_req` |

**已经消掉的人工假设：**

| 原假设 | 等级变化 | 由 |
| --- | --- | --- |
| `Run` 的每一步是 `LStep` 的一步（请求行，M13） | M → V | `run_proj` |
| `AL` 合同的 `relocP` 与 `shift` 的对应（请求行与头部的搬移，CC 表中 M15 一项） | M → V | `al_proj`、`rel_alloc`（`offset_inj` 给出同一偏移） |
| `PrhModel` 的每一步是 `HStep` 的一步（头部） | M → V | `rel_read`、`rel_pb`、`chain_proj` |
| 一行结束后 C 保留 `m1` 其余字段，模型用 `fresh` | M → V | CPJ06：`run_obs`、`parse_obs`、`obs_start` |
| 收下的名字与值就是 `h_fs`（C 在其后写 NUL） | M → V | `HRel` 只约束行首之后的字节，`field_line` |
| 过滤器循环与 `RbModelChunked` 的对应（M16） | M → V（一次调用） | `kfinal_proj`（原地 `memmove` 由 `move_low`/`move_last`/`move_high` 证明） |
| 定长过滤器与 `LStep` 的对应 | M → V（一个输入缓冲） | `ostep_proj` |
| 三种请求体分别对照 `c_read_body` | P（chunked、定长两条） → P（一条统一关系，含无正文） | `BodyRun`、`body_c_req` |

**仍然留下的（都写在定理前提里，不是新公理）：**

| 项 | 等级 | 说明 |
| --- | --- | --- |
| 被调方合同按调用方重述 | A | `RD`、`AL`、解析器、URI、host（请求行）；alloc、read、处理函数（头部）；`parse_chunked`、链节点与缓冲区分配（请求体）。fv-nginx 各结果的 debts |
| 第一次调用的状态 | M | 请求行：`line_inv S0 s0 p0 PNull fresh o`（`wait_request_handler` 交来的状态，`p0 = 0`，流水线请求的 `p0 > 0` 未接）；头部：sw_start，从 `b->pos` 开始；请求体：初始解析状态、`rb->rest = -1` |
| 段与段之间的交接 | M | 请求行 `Ok` 出口的 `Sh` 与头部第一次调用；头部结束出口与请求体第一次调用。两边都已是 V 的结论，连接它们需要 `ngx_http_process_request`/`read_client_request_body` 的合同 |
| 跨调用 | M | 两次处理函数调用之间没有别的代码改 `*r`（事件循环不在 VST 证明里）；请求体两次过滤器调用之间 `do_read` 的读取与缓冲区回收（`KRead`、`KReset`、`LRead`、`LReset`） |
| 过滤器输入链 | M | chunked 合同限于一个输入缓冲；定长过滤器整条输入链的组合没有写成一条定理 |
| 无正文 | M | 非 chunked 且 `content_length_n < 0` 时 nginx 不调用过滤器，与 `BRNone` 对照 |
| 分派与 unique | V（unique、查表，IV-II-B1）；M（建表、循环） | M11、M12（`t_handle` 的前提） |
| 出错与非接受出口 | M | DECLINED、ERROR、`PB_inval`、`max_headers`、400/413/414/505、内存不足、超时、关闭：投影说明在哪个调用方状态结束，没有接到 `c_req` 的 `CRej`/`CMore` |
| HTTP/0.9 交接 | M | `ver < 1000` 分支 |
| 配置 | 部署前提 | `cfp`：`underscores_in_headers off`、`ignore_invalid_headers on`（T9），写在每一轮上 |
| 字节流 | M | 每段读的是连接上剩下字节的前缀（T10） |
| 容量 | 不建模 | `MAXOFF`、缓冲区大小、`client_max_body_size`（`cmbs`）（T11） |
| fv-nginx 自身 | 工具链 | `base_aligned8`、CompCert Clight 语义、`clightgen` |

更新后的 T3、T7：

| 项 | CC 之后 | CPJ 之后 | 仍在可信基里的部分 |
| --- | --- | --- | --- |
| T3 | 第 4 环 P，第 3 环 M | 第 3 环三段都是 V，组合为 `callers_run_c_req`（P） | 上表的 A 与 M 项：被调方合同重述、第一次调用与段间交接、跨调用、分派与 unique、出错出口、HTTP/0.9 |
| T7 | 搬移与调用方循环在纯层（P），关系合同与纯层的对应 M | 对应也已机器检查（V）：请求行与头部的搬移、一行结束后的保留字段、过滤器一次调用 | 请求体跨调用的读取与缓冲区管理；`ctx->length` 不建模；容量不建模 |

## CH：调用方交接与跨调用组合

CPJ09 的 `callers_run_c_req` 把三段调用方运行各自从自己的起点开始，再用三条「读到的是剩下字节的前缀」前提拼到一起，段与段之间的交接全是人工对照（CPJ10 表中「第一次调用的状态」「段与段之间的交接」「跨调用」「过滤器输入链」）。CH 把交接写成定理：头部调用方从请求行调用方最后一个缓冲区、请求行结束的位置、sw_start 开始；请求体调用方从头部调用方最后一个缓冲区、结束头部的 LF 之后开始；客户端字节流就**定义**为三段依次读到的字节。

### CH01：迁移之后的依赖

纯层证明都在 `implementations/nginx/bridge/`（理论 `FvNgxBridge`），模型只有 `implementations/nginx/model/` 一份，VST 证明在 `implementations/nginx/proofs/<单元>/`，构建不需要外部 fv-nginx。CH 新增文件（路径相对 `implementations/nginx/`）：

| 文件 | 层 | 内容 |
| --- | --- | --- |
| `proofs/ngx_http_process_request_line/Verif_process_line_hand.v` | V | 请求行出口状态（CH04）、第一次调用的不变式（CH03） |
| `proofs/ngx_http_process_request_headers/PrhHand.v` | V | 头部入口与出口（CH04、CH05） |
| `proofs/ngx_http_process_request_headers/PrhProj.v`（改） | V | 头部结束出口带上 `HRel`（出口状态与纯层配置的对应） |
| `proofs/ngx_http_request_body_chunked_filter/RbHand.v` | V | 缓冲区之间的续读 `BCont`、定长整条输入链（CH07）、chunked 跨调用（CH08） |
| `bridge/CallerHandoff.v` | P | 从偏移开始的调用方（CH06）、交接后的统一运行（CH02、CH09） |

各单元不能互相 `Require`（各自的 shim 结构体不同），所以跨单元的交接在纯层拼接；每个单元导出的是模型语言里的端点。

### CH02：统一的调用方交接关系

`CallerHandoff.head_start c1 k1`：请求行调用方 `Ok` 出口的缓冲区 `cbuf c1`，`b->pos = k1`（解析器返回的结束位置），头部解析状态 `fresh`，没有已收的行。`BodyAt o (hbuf c2) (kh+1) r3 out e3`：请求体调用方从头部调用方的缓冲区 `hbuf c2`、`b->pos = kh+1` 开始；按 `process_request_header` 的输出 `o` 分三种：无正文（不读）、定长（`LC w 0 o n []`，`rb->rest` 为 `content_length_n`）、chunked（`KC w 0 o CStart 0 []`，第一次调用分配 `*rb->chunked`，状态 sw_chunk_start）。

### CH03：请求行的初始状态

`Verif_process_line_hand.line_inv_init`（V）：`wait_request_handler`/`create_request` 交来的状态满足的字段条件（缓冲区、`r->state = 0`、各计数为 0、标志与 `l_srv` 的形状）推出 `line_inv S s p0 PNull fresh o`，即 `run_proj` 的前提。第一个请求 `p0 = 0`；流水线中后续请求 `p0 > 0` 时 `line_inv` 同样成立，但 `c_req` 在偏移 0 上判定，后续请求的移位见下面「仍然留下的」。

### CH04：请求行 → 头部

- `Verif_process_line_hand.run_headers_state`（V）：`Run` 中出现 `EvHeaders Sh`（请求行处理函数调用 `ngx_http_process_request_headers`）时，`Sh` 的 `r->state` 是 0。`run_headers_stream_state` 是从 `line_inv` 出发的版本。
- `PrhHand.headers_entry`（V）：`r->state` 为 0 的头部第一次调用、`sinv` 与配置成立时，整段调用序列落在 `headers_outcome` 中。
- 纯层：`head_start` 就是头部调用方在 `HStar` 上的起点；`hcaller_skipn` 说明从偏移开始的头部调用方与在整条流上从该偏移开始的一样（CH06）。

### CH05：头部 → 请求体

- `PrhProj` 的 `headers_outcome` 第一项现在带上出口的 `HRel S2 c`。
- `PrhHand.headers_exit`（V）：头部结束时 `b->pos = k+1`，缓冲区字节不变，`h_pos c ≤ k < blen (hbuf c)`，并且 `b->pos` 之后的字节就是纯层 `hbuf c` 在 `k+1` 之后的字节。这正是 `BodyAt … (kh+1)` 的起点。

### CH06：统一的逻辑字节流

`CallerHandoff.stream c1 c2 r3 z = firstn (c_d c1) (c_w c1) ++ firstn (h_d c2) (h_w c2) ++ r3 ++ z`：客户端发送的字节就是请求行调用方读到的（扣掉交给头部的部分）、头部调用方读到的（扣掉交给请求体的部分）、请求体调用方读到的，再加上之后的字节 `z`。CPJ09 的三条「前缀」前提因此不再是前提：`lstar_grow`、`hstar_grow`、`kstar_grow`、`lstarb_grow` 说明每段的窗口只增长，`hcaller_skipn`、`kref_skipn`、`chunked_at`、`length_at` 说明从偏移开始的调用方就是 `c_req` 在流的该偏移上的调用。

### CH07：定长过滤器的整条输入链

`RbHand.lplan_proj`（V）：输入链 `L` 中各缓冲区按 `lchain` 相接（`BCont`：后一个缓冲区要么是前一个的延续，要么是读完之后的新缓冲区），过滤器在整条链上的输出是 `lbytes rest L`，`rb->rest` 是 `lplan` 的最后一项，对应纯层 `LStarB` 的一段运行。CPJ 只有一个输入缓冲的 `ostep_proj`。

### CH08：chunked 过滤器跨调用

`RbHand.kcalls_proj`（V）：`KCalls` 是一串过滤器调用，中间各次返回 `NGX_AGAIN`，最后一次返回 `NGX_DONE`；相邻两次之间缓冲区按 `BCont` 相接，chunked 解析状态 `q`、`size` 由上一次交给下一次。这样的一串调用对应纯层 `KStar` 到 `ODone` 的一段运行，输出是各次输出的连接。CPJ 只有一次调用的 `kfinal_proj`。

### CH09：统一的成功运行定理

`CallerHandoff.unified_c_req`（P，`Print Assumptions` 闭合）：

- 请求行调用方从新请求运行到 `NGX_OK`（`LStar` 从 `Cfg w1 0 0 PNull 0 fresh`），版本 ≥ 1000；
- 头部调用方从 `head_start c1 k1` 运行到头部结束（`HStar`，`OHDone kh m1`）；
- 请求体调用方从 `hbuf c2` 的 `kh+1` 开始运行完（`BodyAt`）；
- 以及显式的环境与判定前提：方法与目标位置、Host 检查、头部处理函数 `t_handle`、`process_request_header` 返回 `NGX_OK`、chunked 时 `BodyLater`。

则在 `W := stream c1 c2 r3 z` 上 `c_req early W = CAcc (CReq … ver (h_fs c2) out) (skipn e3 (r3 ++ z)) close`。`unified_model` 经 `c_req_enc` 搬到 `ngx_full_mr_close` 上，前提为 `zs x = stream …`。

与 `callers_run_c_req` 相比少了三条前缀前提和三个独立起点；没有引入新的 `Record` 把交接假设打包，交接本身是 `head_start`、`BodyAt` 的定义加上 CH04、CH05 的 VST 定理。`unified_c_req`、`unified_model` 不在主定理的证明项中（`impl-deps.py` 的 UNUSED）。

### CH10：CH 之后的可信基

**已经消掉的人工假设：**

| 原假设（CPJ10 表） | 等级变化 | 由 |
| --- | --- | --- |
| 三段各读客户端剩下字节的前缀（三条 `firstn` 前提） | M → 定义 | `stream`；`*_grow`、`hcaller_skipn`、`chunked_at`、`length_at`（P） |
| 头部第一次调用从 sw_start 开始，从请求行结束处开始 | M → V + P | `run_headers_state`、`headers_entry`、`head_start` |
| 请求体第一次调用从结束头部的 LF 之后开始 | M → V + P | `headers_exit`（`HRel` 出口）、`BodyAt` |
| 请求行第一次调用的状态（`line_inv`） | M → V（从字段条件） | `line_inv_init` |
| 定长过滤器整条输入链 | M → V | `lplan_proj` |
| chunked 两次过滤器调用之间 `q`、`size` 的传递 | M → V | `kcalls_proj` |

**仍然留下的（都写在定理前提或交接定义的边上，不是新公理）：**

| 项 | 等级 | 说明 |
| --- | --- | --- |
| 两个单元 shim 之间的字段对应 | M | 请求行出口 `Sh` 的 `q_pos`、`q_last`、`cts`、`p_state` 与头部单元 `S0` 的 `b_pos`、`b_bs`、`r->state` 指同一块 C 内存；头部出口的 `header_in` 与过滤器的输入缓冲（`process_request`、`read_client_request_body` 没有合同）。两边端点都是 V，但两个单元的 `ngx_http_request_t` shim 字段顺序不同（CL02），不是字段改名：连接需要统一布局后的证明，见 CL 节 |
| 头部入口除状态与缓冲区以外的前提 | M | `sinv` 其余部分、`stale_ok`、`free_ok`、`hinv`、`cf_ok`：`create_request` 建立，未从其合同推出（CL） |
| `line_inv_init` 的字段条件 | M → V（请求结构体的解析器字段）、M（其余） | IV-VI-D2：`ngx_http_create_request` 返回的请求，解析器字段都是初值（M24，`CreateRun.create_request_init`），`Verif_process_line_new.line_inv_new` 由此推出 `line_inv`；两个单元在 `SpecRequestInit.new_request` 上按记录对接。缓冲区、连接与事件的条件由 `wait_request_handler` 建立，仍没有合同（CL），见 [`iv-vi-d2.md`](iv-vi-d2.md) |
| 缓冲区之间与调用之间的读取 | M | `BCont`：`do_read`/`recv` 只往缓冲区末尾追加或换新缓冲区（T10） |
| 请求体第一次调用 | M | chunked 的 `q = CStart`、`size = 0`，定长的 `rb->rest = content_length_n`（`read_client_request_body` 的初始化，CL） |
| 流水线中的后续请求 | M | `p0 > 0` 时 `line_inv` 成立，但没有接到 `c_req` 在偏移 0 上的判定（需要整体移位）。IV-VI-D1 在调用者语义 `CStep` 上证明了这个移位（`NgxEntry.entry_refines`），见 [`iv-vi-d1.md`](iv-vi-d1.md)；到达该状态中，`ngx_http_set_keepalive` 的缓冲区交接是 V（M25，[`iv-vi-d3.md`](iv-vi-d3.md)），两类正文路径上正文结束后的剩余字节也是 V（M26、M27，[`iv-vi-d4.md`](iv-vi-d4.md)），其余仍是 M |
| 字节流 | 定义 + M | `c_req` 的输入定义为调用方读到的字节；「这就是客户端在连接上发送的字节」仍是 T10 |
| 被调方合同重述、分派与 unique、出错出口、HTTP/0.9、配置、容量、fv-nginx 工具链 | 不变 | 同 CPJ10 |

更新后的 T3、T7、T10：

| 项 | CPJ 之后 | CH 之后 | 仍在可信基里的部分 |
| --- | --- | --- | --- |
| T3 | 第 3 环三段都是 V，组合为 `callers_run_c_req`（P），起点与段间交接 M | 起点与段间交接为 V（端点）+ P（拼接），组合为 `unified_c_req`（P） | 两个 shim 之间的字段对应、`create_request`/`process_request`/`read_client_request_body` 的初始化（CL）；被调方合同重述（A）；分派与 unique；出错出口；HTTP/0.9；流水线移位 |
| T7 | 请求体跨调用的读取与缓冲区管理 M | 定长整条输入链、chunked 跨调用的状态传递为 V | `BCont` 本身（`do_read` 没有合同）；`ctx->length` 不建模；容量不建模 |
| T10 | 每段读的是连接上剩下字节的前缀（M） | 三段之间的前缀关系消掉，字节流由调用方读到的字节定义 | 调用方读到的字节就是连接上客户端发送的字节；`recv` 按序、不丢不重；超时与关闭 |

## CL：VST 合同之间的链接

CPJ、CH 之后，调用方单元假设的被调方合同仍按调用方的结构体重述，靠书面论证与被调方已证的合同对应（等级 A）。CL 处理其中被调方在本仓库内有证明单元的 8 条调用边（`implementations/nginx/contract-links.tsv`），目标是 `funspec_sub` 或同等强度的机器证明。

### CL01：调用边清单

| 编号 | 调用方 | 被调方 | 调用方假设的合同 | 被调方已证合同 | 结果 |
| --- | --- | --- | --- | --- | --- |
| CL03 | 请求行处理 | `parse_request_line` | `Verif_process_line_defs.parse_spec`（在 `REQ`、`rec`、`CONF` 上重述） | `Verif_request_line_defs.ngx_http_parse_request_line_spec` | **L2**（UL 试点）：`LinkReqLine.parse_link`、`body_parse_as_caller`、`body_parse_caller_env` |
| CL04 | 头部处理 | `parse_header_line` | `Gprog` 中就是 `Verif_header.ngx_http_parse_header_line_spec` | 同一条 | **L2**（UL）：`LinkHeader.parse_header_line_linked`、`body_parse_header_line_caller_env` |
| CL05 | chunked 过滤器 | `parse_chunked` | `RbDefs.parse_chunked_spec`（宽 `ngx_buf_t`） | `Verif_chunked.ngx_http_parse_chunked_spec` | **L1**：`LinkChunked.parse_chunked_link`、`body_parse_chunked_as_caller` |
| CL06 | 请求行处理 | `validate_host` | `Verif_process_line_defs.vh_spec`（主机名字节在 `REQ` 的缓冲区里） | `Verif_host.ngx_http_validate_host_spec` | **L2**：`LinkHost.validate_host_link`、`body_validate_host_caller_env` |
| CL07a | 请求行处理 | `read_request_header` | `Verif_process_line_defs.read_spec`（在 `REQ`、`rec`、`CONF` 上重述） | `SpecReadHeader` 的合同（自己的 `req_at`、`rec`） | **L2**（UL06）：`LinkReadHeader.body_read_as_caller`、`body_read_shared_env` |
| CL07b | 头部处理 | `read_request_header` | `PrhDefs.ngx_http_read_request_header_spec`（在 `req_mem`、`conn_rep`、`frame_rep` 上重述，CL2-06/07 扩充） | 同上 | **L2**（CL2-07）：`LinkReadHeaderB.body_read_as_header_caller`、`body_read_header_shared_env`、`body_process_headers_shared_env` |
| CL08a | 请求行处理 | `alloc_large_header_buffer` | `alloc_spec`（`AL`；CL2-04 扩充 `REQ` 后在 `ACONF` 上重述） | alloc 单元的合同 | **L2**（CL2-05）：`LinkAlloc.alloc_link`、`body_alloc_as_caller`、`body_alloc_shared_env` |
| CL08b | 头部处理 | `alloc_large_header_buffer` | 在 `req_mem` 上重述 | 同上 | 同一布局（UL07），合同未连接（A） |

### CL02：两个单元的结构体与内存表示

`tools/compare-shims.py` 逐条边比较调用方与被调方 shim 中同名结构体（C 源文件 `clight/<单元>/`）。它用正则表达式取 C 源中的字段名、类型与顺序做比较，是 CI 的一致性检查，不计算 CompCert 的 `sizeof`、`alignof`、`field_offset` 或 `composite_env`，不是布局（不）兼容的形式证明：

- **相同或前缀**：被调方的字段就是调用方结构体的前几个字段，名字、类型、顺序都一样，所以偏移相同。CL06（`ngx_str_t` 相同）属于这一类（UL 之前还有 CL04：`ngx_http_request_t` 前 10 个字段，`ngx_buf_t` 前 2 个；CL05：`ngx_buf_t` 前 2 个）。这时两个复合类型环境里的 `field_at`、`data_at` 可以机器证明相等（`LinkChunked.fa_pos`、`fa_last`、`ctx_x`，`LinkHost.str_x`、`arr_x`），其余字段作为 frame。
- **同一份定义**：CL03、CL04、CL05、CL07a、CL07b、CL08a/b 在 UL 之后，两边的 C 都包含 `clight/_shared/ngx_http_shim.h`（最终布局），所有共有结构体相同（`ngx_http_request_t` 47 个字段）。脚本读取 `#include "x.h"` 时到 `clight/_shared/` 查找。
- **不同**：目前没有（UL 之前 CL07a、CL07b、CL08a/b 属于这一类）。原来被调方用到的字段在调用方结构体里位置不同（UL 之前 CL03 也是：被调方 `parse_request_line` 的 `ngx_http_request_t` 从 `method` 开始，调用方的从 `connection`、`pool`、`header_in`、`headers_in` 开始）；alloc 单元的 `ngx_buf_t` 有 21 个字段，调用方只有 4 个。两个单元描述的不是同一块内存的同一种布局，被调方的 Clight 函数体也是按它自己的偏移编译的。所以这些边上，现有的两份结构体定义有差异，还没有可用于直接链接的布局兼容性证明；按现有定义，被调方证明的是另一种布局下的函数体。要链接，需要先把被调方证明重做在调用方的布局上（或两边改用同一份 shim：nginx 真实字段顺序下各自用到字段的并集）。这与 CH 的段间交接（请求行单元与头部单元的 `ngx_http_request_t` 也不同）是同一个问题。

`compare-shims.py --check` 在 CI 中运行：L1 及以上的边不能有布局不同的结构体，且其定理必须在调用方或被调方单元 `result.json` 的 `statements` 里（由 `tools/audit.py` 审计）；A 级的边在 `a_reason` 列写明原因：`layout` 的边必须确实有布局不同的结构体，`contract` 的边所有共有结构体都相同、只是合同还没有连接（目前是 CL08b）。

### CL04、CL05、CL06：已链接的三条边

- **CL05（parse_chunked）**：`parse_chunked_link` 是 `funspec_sub (snd Verif_chunked.ngx_http_parse_chunked_spec) (snd RbDefs.parse_chunked_spec)`。前置条件：调用方的缓冲区（UL08 之后是最终布局的 21 个字段）拆成 `pos`、`last` 两个字段与其余 19 个字段（`rest`，`split_caller`）；两个字段在两个环境里是同一块内存（`fc_nil` 由调用方的 `field_compatible` 推出被调方的）。后置条件：`b->pos` 更新、`rest` 不变，拼回调用方的 `buf_val (set_pos cb …)`。返回值、`ctx`、字节数组一致。`body_parse_chunked_as_caller` 由 `semax_body_funspec_sub` 得到被调方 C 函数体满足调用方假设的合同。UL08 之后两边包含同一份 `ngx_http_shim.h`，被调方的复合类型环境包含于调用方的（`LinkChunked.cs_sub_chunked`），`body_parse_chunked_caller_env` 在调用方环境中给出函数体（L2）。
- **CL06（validate_host）**：调用方的主机名字节是 `REQ` 所持缓冲区的 `[hs, he)`。`req_split` 证明 `REQ` 等于这段字节乘以其余部分（`around`：`REQ` 的其他字段与缓冲区前后两段），这段字节交给被调方，`around` 作为 frame；`str_x`、`us_x` 换环境，`ret_x` 等说明两边结果函数一致（`NGX_ERR`、`NGX_ERROR` 都是 -1）。被调方的复合类型环境只有 `ngx_str_t`，是调用方环境的子环境（`cs_sub`），于是 `body_validate_host_caller_env` 在**调用方的环境**里给出函数体满足调用方合同。
- **CL04（parse_header_line）**：头部处理单元的 `Gprog` 中 parse_header_line 的条目就是被调方已证的合同本身（文件 `Verif_header.v` 两个单元共用），调用点的视图转换在调用方 VST 证明里（`PrhLemmas.parse_link`，UL 之后加上 `PrhCross.req_at_cross`、`fx_pos`、`fx_last`）。`parse_header_line_linked`：`Gprog` 中的条目等于该合同，且同一份合同有函数体证明。UL 之后两边包含同一份 `ngx_http_shim.h`，被调方的复合类型环境包含于调用方的（`LinkHeader.cs_sub_header`），`body_parse_header_line_caller_env` 在调用方环境中给出函数体（L2）。

三条边的定理都只依赖 VST 的标准公理（与各单元审计的白名单相同）。

### CL09：链接结果的组合

对已链接的边（CL 的三条，加上 UL 试点的 CL03），调用方证明里作为假设的那条合同，现在都有一份函数体证明直接满足它（CL05、CL06 由 `semax_body_funspec_sub`，CL04 本来就是同一条），原来的书面适配论证不再需要。还没有做的是程序级链接：把调用方与被调方两个单元的 Clight 程序合成一个程序并用 `semax_prog`（或 VST 的 VSU）组合。这一步需要两边的复合类型环境相容：CL06、CL03、CL04、CL05（后三条在 UL 之后）已证子环境关系（UL08 之前 CL05 的被调方 `ngx_buf_t` 只是调用方的前缀，`cspecs_sub` 不成立）。

### CL10：A → L 转换与剩下的前提

L 分三级（链接等级，与 [`assurance.md`](assurance.md) 的 L1–L4 是两套编号）：**L1** 被调方函数体满足调用方要求的合同；**L2** 这一结论在调用方的复合类型环境（`CompSpecs`）中成立，或在包含调用方环境的共享环境 `ShimEnv`（UL09）中成立且调用方的函数体证明也搬到了那里；**L3** 调用方与被调方完成程序级链接（`semax_prog` 或 VSU）。目前 CL03、CL04、CL05、CL06、CL07a、CL07b、CL08a 为 L2，没有 L3。

| 调用边 | CL 之前 | CL 之后 | 剩下的前提 |
| --- | --- | --- | --- |
| CL04 parse_header_line | A（记为被调合同假设） | L2（UL） | 程序级链接；统一 shim 与真实 nginx 布局的对应（UL04，可信基） |
| CL05 parse_chunked | A（`funspec_sub` 未机械化，fv-nginx 债务） | L2（UL08；CL 时为 L1） | 程序级链接；统一 shim 与真实 nginx 布局的对应（UL04，可信基） |
| CL06 validate_host | A（书面论证，债务 3） | L2 | 程序级链接；被调方自己的被调（`ngx_pnalloc`）仍是它的假设 |
| CL03 parse_request_line | A | L2（UL） | 程序级链接；统一 shim 与真实 nginx 布局的对应（UL04，可信基） |
| CL07a read_request_header | A | L2（UL06） | 程序级链接；`Gl` 中被调方的被调合同、`CONF` 的初始化（L3 义务清单）。被调方的字符串常量已改为具名数组（UL06 修正） |
| CL07b read_request_header | A | L2（CL2-07） | 程序级链接；`Gl` 中被调方的被调合同（finalize、close 在调用方见证处交回 `TERM`），连接建立时给出 `RF`（`c->recv` 的 `func_ptr'`）与 `RX`（事件标志、日志级别、`ngx_rrh_fmt_closed`、各服务器的 `client_header_timeout`）；处理函数类型理想、`process_request_header` 的合同对新的 `conn_rep` 的保持（L3 义务清单） |
| CL08a alloc_large_header_buffer | A | L2（CL2-05） | 程序级链接；`ACONF` 中的配置条件（`core_module` 的服务器配置、`large_client_header_buffers`、`num` 小于 `PTRDIFF_MAX`）与 CL07a 的 `RCONF` 由同一份 `CONF` 给出；被调方自己的被调（`ngx_palloc`、`ngx_create_temp_buf`、`ngx_alloc_chain_link`、`ngx_pfree`）仍是它的假设（L3 义务清单） |
| CL08b alloc_large_header_buffer | A | A（原因：合同，见「CL08 的证明义务」） | 布局已统一（UL07）；`request_length` 跨缓冲区的预算未建立 |

T3 中「被调方合同按调用方重述（A）」一项：8 条边中 7 条消掉（CL 3 条，UL 2 条，CL2 2 条），1 条留下，留下的原因由 `compare-shims.py` 给出，不是书面判断。

**迁移快照与迁移后的演进分开记录。** `implementations/nginx/port-baseline.tsv` 保留移植时每个文件的 fv-nginx 路径与 sha256，不随后续修改变化；`implementations/nginx/units.tsv` 记录当前文件的 sha256，第三列为 `-` 的行是 fv-http 新增的文件（CH 的 `*Hand.v`、CL 的 `Link*.v`，以及为链接而在调用方单元里重复登记的被调方文件）。`check-port.py` 逐个列出与移植快照不同或新增的文件，所以 `units.tsv` 里的哈希不应读作 fv-nginx 原文件的哈希；原始哈希只看 `port-baseline.tsv`。

## UL：统一布局（CL03 纵向试点）

CL 留下的 5 条边都卡在同一处：两个单元各自写了一份精简的 nginx 结构体（shim），字段集合、顺序不同，被调方的函数体是按自己的偏移证明的。UL 先在一条边上把整条路径走通：统一请求行路径的结构体 → 在统一布局下重新验证 `parse_request_line` → 完成 CL03 → 在调用方的类型环境中得到函数体证明。试点可行之后再迁移其余单元；本阶段不增加新的 nginx 函数验证范围。

| 编号 | 内容 | 状态 | 位置 |
| --- | --- | --- | --- |
| UL01 | 14 个单元的结构体布局矩阵：每个结构体在每个单元中的字段、各单元是否同一定义、与 nginx 1.31.10 声明的关系 | 完成 | `implementations/nginx/tools/layout-audit.py`、`implementations/nginx/layout-matrix.tsv` |
| UL02 | 一份权威结构体定义 | 最终布局 `clight/_shared/ngx_http_shim.h`；请求行处理、`parse_request_line`、`read_request_header`、头部处理、`parse_header_line`、`alloc_large_header_buffer`、`parse_chunked`、请求体 chunked 过滤器八个单元已迁移，其余未迁移 | 同左 |
| UL03 | CompCert 层的布局核查（偏移、大小、对齐、类型） | `LinkReqLine.reqline_layout` 在两个单元的环境中计算出 `ngx_http_request_t` 760 字节、8 字节对齐、47 个字段的偏移，`ngx_buf_t` 120 字节；`LinkReqLine.cs_sub` 证明解析器的整个复合类型环境包含于调用方的 | `LinkReqLine.v` |
| UL04 | 统一 shim 与真实 nginx 的对应 | 记为可信基项（见下） | 本节、[`limitations.md`](limitations.md) |
| UL05 | `parse_request_line` 迁移（CL03） | 完成，L2 | `Verif_request_line_defs.v`、`LinkReqLine.v` |
| UL06 | `read_request_header`（CL07a/b） | CL07a 完成，L2；CL07b 完成，L2（CL2-07） | `LinkReadHeader.v`、`proofs/_shared/LinkGen.v` |
| UL07 | `alloc_large_header_buffer`（CL08a/b） | alloc 单元迁到最终布局，合同逐字段（revision 2）；当时 CL08a/b 合同未连接（CL08a 在 CL2-05 连接） | `Verif_alloc_large_defs.req_rep`、`cfg_at` |
| UL08 | CL04、CL05 提升到 L2 | 完成：CL04（随头部处理与 `parse_header_line` 迁移）；CL05（`parse_chunked` 与 chunked 过滤器单元迁到最终布局） | `LinkHeader.v`、`LinkChunked.v` |
| UL09 | 统一的 `CompSpecs` | `ShimEnv.CompSpecs`：共享头文件全部 21 个结构体的复合类型环境；已证包含请求行处理、`read_request_header`、头部处理三个单元的环境（`LinkReadHeader.cs_sub_caller`、`cs_sub_callee`，`LinkReadHeaderB.cs_sub_caller`）；CL2-05、CL2-09 加上 alloc、`parse_request_line`、`validate_host`、`parse_header_line`、`parse_chunked`、chunked 过滤器（各 `Link*.cs_sub_*`） | `clight/_shared/ngx_http_shim_env.c`、`proofs/_shared/ShimEnv.v` |
| UL10 | 自动化布局与链接审计 | `contract-links.tsv` 的 `level` 列为 A、L1、L2、L3；`compare-shims.py --check` 要求 L1 及以上的定理已审计、L2/L3 的定理是调用方环境（`caller_env` 列）中的 `semax_body`、A 级的边在 `a_reason` 列写明原因（布局差异，或布局相同而合同未连接）；`layout-audit.py` 读取共享头文件，并标出每个单元每个结构体的定义来源（自己的 C 或共享头文件）与对最终布局的关系；CI 把布局矩阵与 `layout-matrix.tsv` 比对 | `.github/workflows/ci.yml` |

### UL02、UL05：统一布局下的解析器

共享头文件取调用方原有的定义（`ngx_http_request_t` 30 个字段、`ngx_buf_t` 4 个字段、`ngx_connection_t` 6 个字段等）：解析器原来的 21 个字段在 nginx 中的相对顺序与调用方一致，是这 30 个字段的子集，所以并集就是调用方的定义。两边 C 文件只把类型与结构体声明换成 `#include`，函数体不变。

解析器的合同改为逐字段：前后置条件持有它读写的 21 个字段（`req_at`，每个字段一条 `field_at`）与 `b->pos`、`b->last`，不再持有整个结构体。其余 9 个字段、`b->start`、`b->end` 与填充都不归它，由调用方作为 frame 保留。这样合同不依赖结构体的总体布局，证明各状态的引理（`Verif_request_line_a.v` … `_m3.v`）原本就是逐字段的，改动只在合同、帧引理（`rest_at`、`MFRAME`）与主证明的开头结尾。审计结果与迁移前相同（`tools/audit.py`：ok）。

### CL03：链接

调用方的 `parse_spec` 补上了被调方需要而原来缺的部分：`WITH gv`、`GLOBALS (gv)` 与 `usual` 表（`usual_at gv`，nginx 中是 `static uint32_t usual[]`，非 `const`，所以份额是 `Ews`）。`usual` 是程序的全局变量，调用方主合同的 `GLOB gv` 也加上了它。调用方单元在这一改动下重新编译、审计通过。

- `parse_link`（L1）：对任意 `rec`、`CONF`，`funspec_sub (snd ngx_http_parse_request_line_spec) (snd (parse_spec rec CONF))`。见证取调用方的 `r`、`b`、缓冲区、模型状态，被调方只保留不写的字段取自调用方的 `o`（`fx_of`）；frame 是 `rec tr`、`CONF` 与 `around`（`REQ` 中解析器不持有的部分）。`buf_split` 把调用方的 4 字段缓冲区拆成字段，`cts_pre`、`cts_post` 在调用方的 `[st, st+cap)` 与解析器的可读字节加其后的 `memory_block` 之间转换；`field_at`、`data_at` 由 `change_composite_env`（`make_cs_preserve`）换到调用方环境。
- `body_parse_as_caller`（L1）：`semax_body_funspec_sub` 给出解析器的 C 函数体满足调用方假设的合同。
- `cs_sub`、`body_parse_caller_env`（L2）：解析器的复合类型环境包含于调用方的，`semax_body_cenv_sub` 给出同一结论在调用方环境中成立。

这些定理只依赖 VST 的标准公理，登记在解析器单元的 `result.json` 中（该单元为此额外编译调用方的 `Verif_process_line_defs.v` 与 C 文件）。

### UL04：统一 shim 与真实 nginx

共享头文件是精简的 shim，不是 nginx 的头文件。它与真实 nginx 的对应是可信基项，不是定理，固定条件是：nginx 1.31.10（`tools/nginx-src.sh` 校验源码包的 sha256）；Clight 由 CompCert 3.18 的 `clightgen` 按 arm64-macosx 配置生成。已知的对应关系与差异：

- 最终布局的 21 个结构体的字段都是 nginx 结构体的字段，且相对顺序与 nginx 一致（`layout-matrix.tsv`：`nginx order`；`ngx_connection_t` 的顺序在最终布局中改为 nginx 的）。
- shim 省略了大量字段，所以它的偏移、大小（`reqline_layout`）不是 nginx 的；函数体证明按字段名访问，结论对 shim 的布局成立。把结论推到真实 nginx，依赖「被证明的函数只访问这些字段，且字段类型与 nginx 一致」这一书面对应。
- 字段类型逐一取自 nginx 声明，未做机器比较（`layout-audit.py` 只比较字段名与顺序）。

### 最终布局（批量迁移之前确定）

为避免每迁移一个函数就扩一次结构体、反复改已完成的证明，先定下 8 条调用边上 8 个单元所需字段的并集：`clight/_shared/ngx_http_shim.h`。每个结构体取这些单元用到的字段的并集，按 nginx 1.31.10 的字段顺序排列（`layout-audit.py` 核对：21 个结构体都是 nginx 结构体字段的保序子序列，`ngx_connection_t` 的顺序也已按 nginx 排）；每个字段的声明取自某个单元的 shim，没有两个单元给同一字段不同类型。只有一个单元用的结构体（`ngx_http_connection_t`、`ngx_http_request_body_t`、核心模块的配置、`ngx_http_header_t`）也放进来，包含它的单元不再声明自己的结构体。

| 结构体 | 字段数（最终） | 各单元原有的字段数（不同取值） | CompCert 大小/对齐 |
| --- | ---: | --- | --- |
| `ngx_http_request_t` | 47 | 3、7、10、21、30 | 760 / 8 |
| `ngx_http_headers_in_t` | 44 | 2、42 | 376 / 8 |
| `ngx_buf_t` | 21 | 2、4、8、21 | 120 / 8 |
| `ngx_connection_t` | 7 | 1、3、4、6 | 48 / 8 |
| `ngx_event_t` | 5 | 2、5 | 32 / 8 |
| `ngx_http_core_srv_conf_t` | 5 | 1、3 | 48 / 8 |

大小与偏移由 `clightgen` 3.18 生成的 Clight 在 VST 的 `compspecs` 中计算。迁移按下列原则进行，使结构体再变大时证明不必再改：

- 合同按字段持有内存（`field_at`），只持有函数读写的字段；整块 `data_at` 只留给数组与不再扩展的小结构体。试点的解析器合同已是这种形式。
- 调用方与被调方在同一份头文件、同一组复合类型定义上证明，链接走 `cspecs_sub`（L2）。

迁移进度看 `layout-matrix.tsv` 的 `defined_in` 与 `final_shim` 两列。请求行处理、`parse_request_line`、`read_request_header`、头部处理、`parse_header_line` 五个单元已包含最终布局（试点的 `ngx_http_reqline_shim.h` 已删除），在最终布局上重新编译、审计通过，CL03、CL04 回归通过。合同改为逐字段时要注意结构体内的填充：`ngx_event_t` 在 `timer_set` 与 `handler` 之间有 4 字节填充，整块 `data_at` 拆成字段时多出一个 `spacer`。

### L3 义务清单

程序级链接（L3）之前要逐项给出的证明义务，目前都没有做：

| 义务 | 来源 | 已有的部分 |
| --- | --- | --- |
| 把调用方与被调方的 Clight 程序合成一个程序（`semax_prog` 或 VSU），各单元的 `Vprog`、`Gprog` 合并 | 所有已链接的边：`body_*_caller_env` 中 `Vprog`、`Gprog` 仍是被调方的 | CL03、CL04、CL05、CL06 的复合类型环境已统一到调用方（`cspecs_sub`） |
| 全局变量 `usual`：程序初始化提供 `data_at Ews (tarray tuint 8) usual_vals (gv _usual)`，即初始化数据就是 `usual_tbl` | CL03 的 `parse_spec`、调用方 `GLOB` | `Verif_request_line_defs.usual_init`（初始化数据等于 `usual_tbl`）；`LinkReqLine.usual_ident`（两个单元的标识符相同） |
| 链接后全局标识符一致：各单元 clightgen 给同名全局的 `ident` 相同，且没有两个单元定义同一全局 | 所有用 `gv` 的合同（`usual`、字符串常量、`ngx_http_core_module`、`ngx_http_client_errors`） | clightgen 的 `ident` 由名字计算（`$"name"`），同名即同标识符；CL2-02：8 条边的两个程序都由 CompCert 的 `link` 接受（同名全局定义相容、无对方私有符号、结构体相同），请求行、头部两组整体可链接（`LinkProg*.v`） |
| 外部函数（`ngx_pnalloc`、`ngx_palloc`、`c->recv` 等）的合同由各自的实现满足，或作为程序的外部假设登记 | 各单元 `Gprog` 中未证的被调合同（`callee-contracts.tsv`） | 41 条无证明、18 条在 fv-nginx 中有证明 |
| 函数指针（`func_ptr' recv_spec`）在链接后指向满足该合同的函数 | 请求行处理、`read_request_header` | CL07a：调用方的 `recv_spec` 已改成被调方证明所用的形式，`LinkReadHeader.recv_link` 证明它在实例化后的 `rec` 下包含被调方的 |
| `CONF sc gv` 在程序开始时成立；CL07a 用的实例 `RCONF` 含 `ngx_http_core_module` 的模块下标、`r->srv_conf` 指向的配置数组与 `client_header_timeout`、格式串，以及「被调方的两个具名字符串数组 `ngx_rrh_fmt_closed`、`ngx_rrh_action` 就是调用方 `RD` 中的 `rd_msg`、`rd_act`」 | CL07a | 无 |
| 被调方的被调合同（`Gl`：`ngx_add_timer`、`ngx_handle_read_event`、finalize、close、日志）对每次调用都成立，即由实现满足它们在所有调用方见证上的交 | CL07a | 无 |

### UL06：CL07a（read_request_header）

这条边比 CL03 多两个问题：两个单元各有自己的事件类型（被调方的事件带 `c`、`rev`、`F`、`q`，调用方的事件带调用方的整个状态 `S`），以及调用方的合同缺少被调方需要的资源。

调用方合同的补充（调用方单元重新编译、审计通过）：

- `REQ` 增加 `r->srv_conf` 字段（`fx` 增加 `f_sc`）；`CONF` 从一个固定的 `mpred` 改为 `CONF sc gv`，按 `r->srv_conf` 与全局量索引，`read_spec` 增加 `WITH gv`、`GLOBALS (gv)`。被调方读 `r->srv_conf`、模块下标、配置数组与字符串常量，原合同没有给出这些资源。
- `recv_spec` 改成被调方证明所用的形式：处理函数只持有 `c->read`、`c->recv`、`c->log`、`c->error`、`rev->ready`、`rev->timer_set`、日志和它填写的缓冲区。调用方证明只传递这个函数指针，不调用它，所以这一改动只改了定义。

链接（`LinkReadHeader.v`）：

- 被调方的 `rec` 在它的证明里是任意的。对调用方的每次调用（见证 `F`、`S`、`tr`），取 `R F S tr`：调用方的轨迹 `tr` 加上被调方事件经 `tev` 翻译后的事件；再加上每次 recv 的结果范围与标志位（`wf_ev`，被调方合同不导出、调用方 `RD` 的两条补充需要）；在 finalize 或 close 取走请求之前，还持有 `REQ` 中被调方不持有的部分（`REST`）。
- `rd_of`：被调方的五条后置条件经 `tev` 正是调用方的 `RD`；轨迹以 finalize 或 close 结束，当且仅当结果是 NGX_ERROR。所以出错时 `REST` 已被取走，成功时可以拼回 `REQ`（`req_pre`、`req_post`）。
- 被调方的被调合同依赖 `rec`，而 `rec` 随调用变化，所以单一的 `Gprog` 不够。`Gl` 取它们对所有调用方见证的交（VST 的 `general_intersection`）。`LinkGen.semax_body_witnesswise` 把「每个见证下，函数体在该见证的上下文中满足被调方合同，且被调方合同包含调用方合同在该见证处的限制」组合成「函数体在 `Gl` 下满足调用方合同」。上下文的包含由 `LinkGen.subVG_pw` 逐条给出。
- L2：调用方的环境不含被调方用到的 `ngx_module_t`、`ngx_bufs_t`、`ngx_http_core_srv_conf_t`，因为 clightgen 只保留单元用到的结构体。于是共同环境取共享头文件的完整环境 `ShimEnv`（UL09）。两个单元的环境都包含于它，被调方函数体（`body_read_shared_env`）与调用方函数体（`body_process_line_shared_env`）都在其中成立。

这些定理只依赖 VST 的标准公理，登记在调用方单元的 `result.json` 中。调用方单元为此额外编译被调方的合同、函数体证明与 C 文件。

### UL06（续）：头部处理单元与 `parse_header_line` 迁移，CL04 到 L2

两个 C 文件的结构体声明换成 `#include "ngx_http_shim.h"`，函数体不变。最终布局的结构体比两个单元原有的大，所以合同改为只持有函数读写的字段（两个单元重新编译、审计通过）：

- `parse_header_line` 的合同（`Verif_header.req_at`）持有 `*r` 的 10 个字段与 `b->pos`、`b->last`，每个一条 `field_at`；原来是整个 10 字段的 `ngx_http_request_t` 与 2 字段的 `ngx_buf_t`。函数体证明的循环不变式与断言随之改写，步骤不变。
- 头部处理单元：`buf_rep` 持有 `ngx_buf_t` 的 `pos`、`last`、`start`、`end`（最终布局 21 个字段，原来正好这 4 个）；`*r` 的 10 个解析器字段（`PrhCross.pfx_fields`）不再带原布局中 `invalid_header` 之后的填充；`ev_rep` 持有 `rev->data`、`rev->timedout`（最终布局 5 个字段，原合同持有整个 2 字段事件）；`srv1` 持有核心服务器配置的 `max_headers`、`ignore_invalid_headers`、`underscores_in_headers`（最终布局 5 个字段）。`conn_rep` 仍持有整个 `ngx_connection_t`（finalize、close 等被调合同取走整个连接），其中 `data`、`log`、`timedout` 由 `G` 给出，其余 4 个字段取任意值。
- 调用点：被调方合同中的字段与调用方单元中的同名字段是同一块内存（`PrhCross.req_at_cross`、`fx_pos`、`fx_last`，两边的复合类型定义相同时由 `field_at_change_composite` 得到）。
- 头部处理函数（`ngx_http_process_unique_header_line`、`ngx_http_process_connection`）两个单元不是 8 条边的一部分，仍用 UL 之前的 shim（它们自己的 C 副本）；共用的 `Verif_header.v`、`PrhCross.v` 在两种布局下都编译（`PrhCross` 的跨单元引理先试同一定义，再试前缀）。

CL07b 的两个单元是同一份布局，合同在 CL2-06/07 中连接，见下节。

### CL07b 的证明义务（CL2-06/07 已消除，L2）

按 CL07a 的做法（调用方合同在每个见证处实例化被调方的 `rec`，再用 `semax_body_witnesswise`）链接，需要调用方在读调用处给出被调方前置条件，并把被调方后置条件变回调用方的。逐条对照头部处理单元（`PrhDefs`）：

1. **连接字段**：被调方要 `c->read = rev`、`c->recv` 指向满足 `recv_spec` 的函数（`func_ptr'`）、`c->error` 为 0 或 1。调用方的 `conn_rep G` 把 `read`、`recv`、`pool`、`error` 放在存在量里；读调用之前，`alloc_large_header_buffer`、头部处理函数（`ngx_http_header_handler_pt` 类型理想）和 `process_request_header` 的合同都以 `conn_rep G` 交回连接，可以改写这些字段。所以只改读合同不够：要么 `conn_rep` 固定这几个字段，同时这三个被调合同（其中处理函数的是共享的类型理想，`Adapt_unique` 等适配证明依赖它）承诺保持它们；要么把它们作为新的单元间义务登记。
2. **调用方整体合同没有的资源**：`rev->ready`、`rev->timer_set`（`ev_rep` 只有 `data`、`timedout`），日志结构（`log_level`、`action`），核心服务器配置的 `client_header_timeout`（`srv1` 只有另外三个字段），以及被调方的格式串 `ngx_rrh_fmt_closed`。模块下标在 `frame_rep` 中，可以传入。这些要加入头部处理函数自己的前置条件（例如作为 `rp` 的一个新的抽象参数，同 `RS`、`RL`），即改动它的理想合同。
3. **事件**：调用方记录 `ghost_var gsh1 (l ++ [EvRead n nb]) g`；被调方的 `rec` 每次被调都追加事件。半份额无法单独更新，链接时的 ghost 更新需要另一半，可以按日志调用的先例让读合同也取、还 `RW P g`（日志适配器对 `RW g = EX l, ghost_var gsh2 l g` 证明），并在 `R` 中用 `read_ok` 概括被调方轨迹。
4. **出错路径**：被调方在 NGX_ERROR 时把请求交给 finalize 或 close，什么也不交回；调用方要求 `data_at Tsh tconn cv c`（之后 `ngx_http_run_posted_requests(c)` 还要用）。这只能由 `Gl` 中 finalize、close 在调用方见证处的合同给出（与头部处理单元自己的 finalize、close 合同一致：交回整个连接），是 L3 义务。

1 与 2 改的是头部处理函数的理想合同和共享的处理函数类型理想，不只是本边的读合同。CL2-06/07 按下面的方式加强（没有弱化）头部处理单元的合同，链接到 L2（`theories/LinkReadHeaderB.v`、`theories/RdRes.v`，单元 revision 9）：

1. `conn_rep P G` 不再让 `read`、`pool`、`error` 自由：`conn_ok` 固定 `read = rev`、`pool` 为指针、`error` 为 0 或 1，`recv` 由新的抽象参数 `RF P rv` 持有（`Pc` 中是被调方 `recv_spec` 的 `func_ptr'`）。所有以 `conn_rep` 交回连接的被调合同因此都承诺保持这些字段；finalize、close 的合同取走 `RF`（随连接一起交还）。处理函数类型理想与 `process_request_header` 的合同按新的 `conn_rep` 陈述，其实现单元（各自的 `PrhDefs` 副本）的对应是 L3 义务。
2. `rp` 加入抽象参数 `RX`，放在 `frame_rep` 中，随帧传给读调用与 alloc 调用；`Pc` 中 `RX` 是 `RXr G * XA G`：`rev->ready`、`rev->timer_set`、日志级别与 `action`（`evf`、`logf`，存在量）、`ngx_rrh_fmt_closed`、每个已配置服务器的 `client_header_timeout`（`tmo1`），`XA` 留给 CL08b。读合同的前置条件增加 `cf_ok`、`g_ok` 与缓冲区尾部长度。
3. 读合同取、还 `RW P g`，后置条件以基本更新（`|==>`）给出 `ghost_var gsh1 (l ++ [EvRead n nb]) g * RW P g`（VST 的 `funspec_sub` 后置条件一侧没有 `bupd`）。`Pc` 中 `RW = EX l, ghost_var gsh2 l g`，链接时用 `ghost_var_update'` 更新整份记录。调用方证明在调用后用 `viewshift_SEP` 消去 `|==>`。被调方的 `rec` 在每个调用方见证处实例化为 `R w`：终止事件（finalize、close）之前是请求其余部分 `REST`，之后是连接字段、事件标志与日志 `TERM`；`RdRes.rd_res` 把被调方后置条件的五个子句归结为调用方的 `read_ok`。
4. 出错路径：被调方后置条件在 NGX_ERROR 时只剩 `TERM`，由此交回 `data_at Tsh tconn cv c`；`TERM` 本身来自 `Gl` 中 finalize、close 在调用方见证处的合同，仍是 L3 义务。

`body_read_header_shared_env` 在 `ShimEnv` 中给出被调方函数体满足调用方合同，`body_process_headers_shared_env` 把头部处理函数体的证明搬到同一环境（L2）。全局部分沿用 `SatHeader.glob_wit_header`，`ngx_rrh_fmt_closed` 没有覆盖（`sat-matrix.tsv`）。

### UL06（修正）：字符串常量与 CL07a 的前置条件

clightgen 按字面量在文件中的位置命名为 `___stringlit_<n>`，`ident` 由名字计算，所以不同单元的 `___stringlit_1` 是同一个 `ident`。CL07a 中，调用方的 `GLOB` 在 `gv ___stringlit_1` 上持有请求行处理自己的错误消息，`RCONF` 在同一名字上持有被调方的格式串 "client prematurely closed connection"；读调用时两者都在帧里，分离合取在同一地址上放了两个不同的字符串，实例化后的前置条件不可满足，PR 315 的 L2 结论因此是空真的。原 L3 清单把它记成「链接时改名」，低估了它：它在 L2 已经让结论失去内容。CL07b 也会遇到同样的问题（头部处理单元在 `___stringlit_1` 上持有 "HTTP"）。

修正与头部处理单元的注 5 相同：被调方 C 副本中的两个字面量改为用同样字符串初始化的数组 `ngx_rrh_fmt_closed`、`ngx_rrh_action`（副本注 6）；合同改为 `cstring shs msg_closed (gv _ngx_rrh_fmt_closed)`，证明步骤不变（`read_request_header` 单元 revision 3）。`LinkReadHeader.rd_names_apart` 证明这两个名字不是调用方 8 个字面量中的任何一个。difftest 的文本比对把两个名字映射回原字面量后再与 tarball 比较（只改了脚本，未运行）。

审计其余已链接或待链接的被调方：`parse_request_line`、`validate_host`、`parse_chunked`、`alloc_large_header_buffer` 的 C 副本中没有字符串字面量（引号只出现在注释里）；`parse_header_line` 的 "HTTP"（`___stringlit_1`）在 CL04 中由调用方以同一内容、同一名字持有（头部处理单元注 5、注 6），不冲突。

### UL07：alloc 单元迁到最终布局

C 副本的结构体声明换成 `#include "ngx_http_shim.h"`，函数体不变。`ngx_buf_t`、`ngx_chain_t`、`ngx_bufs_t`、`ngx_module_t`、`ngx_http_connection_t` 与原来相同；`ngx_connection_t`、`ngx_http_core_srv_conf_t`、`ngx_http_request_t` 字段更多，合同改为只持有函数用到的字段：`req_rep`（`*r` 的 22 个字段，每个一条 `field_at`，原来是整个 21 字段结构体），`cfg_at` 中的 `c->pool` 与 `cscf->large_client_header_buffers`。证明原本就经 `req_split` 逐字段进行，步骤不变（单元重新编译、14 条陈述审计通过）。两条边的布局差异由此消除，`contract-links.tsv` 中 CL08a/b 的原因改为「合同」。

### CL08 的证明义务（CL08a 已由 CL2-04/05 完成，CL08b 保留 A）

alloc 的合同没有抽象记录（不像 `read_request_header` 的 `rec`），所以被调方要的资源只能来自调用方的读合同的前置条件。对照请求行单元（`Verif_process_line_defs.alloc_spec`：`rec tr * REQ F Sx * CONF (f_sc F) gv`）：

1. `REQ` 不持有 `r->http_connection`、头部解析器的 4 个指针字段（`header_name_start` 至 `header_end`）、`r->header_in` 除 `pos`、`last`、`start`、`end` 外的 17 个字段，也不持有 `*hc`（`busy`、`nbusy`、`free`）与空闲链。`CONF` 只按 `r->srv_conf` 与全局量索引，不能指称 `hc` 或当前缓冲区，所以这些只能加入 `REQ`（CL07a 加入 `r->srv_conf` 的做法），请求行单元的全部证明与 CL03、CL06、CL07a 的链接随之重验。
2. 分配记录 `ghost_var gsh1 l g` 与 `c->pool`、模块下标、`large_client_header_buffers` 可以放进 `CONF` 的实例（同 `RCONF`）。
3. 搬移后旧缓冲区（结构体与字节）与新链节交给了 `hc->busy`；`AL` 的后置条件只给新缓冲区，所以 `REQ` 或 `CONF` 要持有 busy 链的表示（或以存在量吸收），这要在合同里说清。
4. 后置条件的对应：`final` 的 crlf、too-long、limit、memory、copy/relocate 各情形对应 `AL` 的分支，`reloc_fields` 对应 `relocP`（`mine` 字段 0、5–15 与 `ptr_fields` 的 12 个字段），容量上界来自 `fre_ok` 与 `cfg_ok`。这部分是纯命题推理，没有障碍。

头部处理单元（CL08b）的 `req_mem` 同样不持有 `r->http_connection`、`*hc` 与缓冲区其余字段，`conn_rep` 持有整个连接（`c->pool` 可得）。CL2-06/07 之后，CL07b 第 1 条的问题已解决，alloc 合同也已取、还连接、`frame_rep` 与 `RW`，记录在后置条件中以 `|==>` 更新，`RR` 按 `G` 与缓冲区指针索引（可以持有 `*hc` 与缓冲区其余字段）；被调方内存的具体实例化是 CL2-08 的工作。CL08a 按上面 1–4 在 CL2-04/05 连接到 L2（见下）；CL08b 仍为 A。

**CL08b 的阻塞点（CL2-08 分析，保留 A）**：头部处理单元的 alloc 合同在 NGX_OK 时承诺 `alloc_ok S S'`，其中含 `s_rl S + b_cap B' <= Int64.max_signed`（新缓冲区的字节计入 `r->request_length` 不溢出，调用方的 `rlok` 靠它）。被调方的函数体不读写 `request_length`，它的合同（`final`）推不出这一条，所以不能由被调方证明满足（即单元 `result.json` 的债务 (1)）。这个上界在 nginx 中是真的，但来自跨缓冲区的累计：每次搬移都要求 `hc->nbusy < num`，于是一个请求的头部字节总数不超过初始缓冲区加 `num * size`（加上 `hc->free` 中缓冲区的长度）。在单次调用的视角里无法得出，因为一次调用可以多次搬移。要连接 CL08b，调用方需要一个随 `hc->nbusy` 递减的预算：例如 `rp` 增加按 `RR` 状态下标 `k` 给出剩余容量的参数，`rlok` 改为 `s_rl S + (b_cap - cs S) + 预算(k) <= Int64.max_signed`，alloc 合同的前后置条件维持它（`Pc` 中 `k` 是 `nbusy`）。这样所有阶段证明中的 `rlok` 都要重验。按决定，CL08b 暂保留 A，先推进其他边。

### UL08：CL05 到 L2

`parse_chunked` 与请求体 chunked 过滤器单元（过滤器单元含 chunked、length、discard 等四个函数）的 C 副本都把结构体声明换成 `#include "ngx_http_shim.h"`，函数体不变。

- 被调方：合同原本用两字段的 `ngx_buf_t` 的 `data_at`，改为 `b->pos`、`b->last` 两条 `field_at`（显式 `CompSpecs`），证明步骤不变（revision 9）。
- 过滤器单元：`ngx_buf_t` 从 8 个字段变成最终布局的 21 个，`buf_val` 与各处缓冲区元组随之展开（新字段在过滤器新建的缓冲区上为零）；`ngx_http_request_t` 字段更多，请求改为只持有函数用到的 8 个字段（`rq_at`，原来是整个结构体的 `data_at`）。证明的改动是机械的（`Intros` 展开 `rq_at`、调用后消去帧），合同的内容不变（revision 3）。
- 链接：`split_caller` 把 21 个字段拆成被调方的两个与其余 19 个；`cs_sub_chunked` 证明被调方的复合类型环境包含于过滤器单元的，`body_parse_chunked_caller_env` 在调用方环境中给出函数体（L2）。

### 之后

CL08a 按上面 1–4 扩充 `REQ` 后链接（CL2-04/05 已完成）；CL07b 按其义务改头部处理函数的合同（CL2-06/07 已完成）。见下一阶段 CL2。

## CL2：合同闭合与非空真性

UL 之后 8 条边中 5 条是 L2，其余 3 条的布局障碍已消除，剩下的是合同资源。UL06 的修正说明：`Print Assumptions` 闭合、`semax_body` 成立、没有额外公理，这些加在一起仍不能排除空真的链接结论（实例化后的前置条件不可满足）。所以本阶段先不做 L3，先补合同与非空真性的检查。

| 编号 | 内容 | 状态 | 位置 |
| --- | --- | --- | --- |
| CL2-01 | 审计 5 条 L2 链接的实例化前置条件与资源一致性 | 完成：每条边的资源分为全局量、外部全局量、经指针交给的对象、抽象谓词四类（见下表） | `implementations/nginx/sat-matrix.tsv` |
| CL2-02 | 全局标识符、字符串、结构体的自动一致性检查 | 完成：8 条边都由 CompCert 的 `link` 机器检查；找出并修正头部处理单元引用 `parse_header_line` 私有符号的问题 | `proofs/_shared/LinkProg.v`、`LinkProgReqLine.v`、`LinkProgHeader.v`、`LinkProgChunked.v`，`contract-links.tsv` 的 `prog_link` 列 |
| CL2-03 | 已链接合同的可满足性见证，写明未覆盖的部分 | 全局部分完成：CL03、CL06、CL07a、CL04、CL07b 的全局资源由链接后程序的初始全局量推出（CL07b 的 `ngx_rrh_fmt_closed` 除外）（CL05 的被调方不持有全局量）；外部全局量、经指针交给的对象、抽象谓词未覆盖 | `GlobWit.v`、`SatReqLine.v`、`SatHeader.v`，`sat-matrix.tsv`，`compare-shims.py --check` |
| CL2-04、CL2-05 | 扩充请求行单元的资源表示，完成 CL08a 的 L2 链接 | 完成：`REQ` 增加 `brest_at`、`aux_at`，CL08a 为 L2（见下） | `Verif_process_line_defs.v`、`LinkAlloc.v` |
| CL2-06、CL2-07 | 扩充头部处理单元的资源表示与保持条件，完成 CL07b | 完成：CL07b 为 L2（见「CL07b 的证明义务」） | `LinkReadHeaderB.v`、`RdRes.v`、`PrhDefs.v` |
| CL2-08 | 完成 CL08b | 合同已扩充（`RR` 的索引、`RX`、记录的 `|==>` 更新）；链接需要随 `hc->nbusy` 递减的 `request_length` 预算，暂保留 A（见「CL08b 的阻塞点」） | |
| CL2-09 | 相关单元提升到 `ShimEnv`，回归已有链接 | 完成：7 条 L2 边的被调方函数体与 3 个调用方函数体都在 `ShimEnv` 中，CI 检查（见下） | `contract-links.tsv` 的 `shared_callee`、`shared_caller` 列 |
| CL2-10 | 合同矩阵、可满足性矩阵、可信基审计 | 完成：67 条被调合同按主定理路径分类，主定理不经过任何 CL 边，依赖的 18 条合同全是假设；CL08b 登记为合同假设；可信基 7 项（见下） | `contract-matrix.tsv`、`tools/contract-matrix.py`、`sat-matrix.tsv` |

### CL2-04、CL2-05：扩充请求行单元的 `REQ`，CL08a 到 L2

按「CL08 的证明义务」1–4 做，原合同没有削弱：被调方 alloc 单元的合同（`Verif_alloc_large_defs.alloc_large_spec`，revision 2）一字未改，调用方的 `alloc_spec` 的分支 `AL` 也未改，只是 `REQ` 持有的资源变多，`CONF` 取了一个具体实例。

- **`REQ` 的扩充（CL2-04）**：`Verif_process_line_defs.REQ` 从 37 个合取项增加到 39 个。`brest_at hb` 持有 `r->header_in` 除 `pos`、`last`、`start`、`end` 外的 17 个字段（存在量 `R`，长度 17）；`aux_at F` 持有 `c->pool`、`r->http_connection`、头部解析器的 4 个指针字段、`*hc`（`busy`、`nbusy`、`free`），以及三段堆：`links bl busy`（busy 链的链节）、`free_list fl`（空闲链：每个元素是链节、缓冲区结构体与字节，`fe_ok` 给出长度与非空）、`old_blocks J`（搬移后交给 busy 链的旧缓冲区，存在量吸收）。不变式 `nbusy + |free| < PTRDIFF_MAX` 保证被调方的 `hc->nbusy++` 不溢出。请求行单元的全部证明，CL03、CL06、CL07a 的链接（`LinkReqLine`、`LinkHost`、`LinkReadHeader`）与 `SatReqLine` 在新的 `REQ` 上重验通过：新增的两项在这些调用中都是帧。
- **`CONF` 的实例 `ACONF shc K`**：持有 `r->srv_conf` 数组、`ngx_http_core_module` 的模块下标、核心服务器配置的 `large_client_header_buffers`（`num`、`size`）、ghost 分配记录 `ghost_var gsh1 l g`，外加抽象谓词 `K`（留给 CL07a 的 `RCONF` 等其他部分），配置条件为 `num < PTRDIFF_MAX`、`0 <= size`。`CONF` 只按 `r->srv_conf` 与全局量索引，这些都满足。
- **链接（CL2-05）**：`LinkAlloc.alloc_link` 是 `funspec_sub (snd A.alloc_large_spec) (snd (D.alloc_spec rec (ACONF shc K)))`。前置条件：`REQ` 拆出被调方要的 `req_rep`、`cfg_at`、`free_list` 与 busy 链，其余作为 frame。后置条件逐情形对应：crlf、too-long、limit 三个错误分支，`[false]`（`hc->free` 为空且 `nbusy` 达到上限），`[true; false]`（分配缓冲区成功、分配链节失败：新缓冲区留在被调方的内存记录中，用存在量吸收），`[true; true]`（新缓冲区），以及取空闲链的两种（不搬字节、搬字节）。搬移后旧缓冲区与新链节进入 `old_blocks`、`links`，`reloc_fields` 对应 `relocP`，新 `REQ` 重建为同一个谓词。
- **环境**：被调方的复合类型环境包含于共享环境（`cs_sub_callee`），调用方的也是（`cs_sub_caller`）；`body_alloc_shared_env` 在 `ShimEnv.CompSpecs` 中给出被调方函数体满足调用方合同（L2，同 CL07a 的做法；被调方环境直接包含于调用方环境的 `cspecs_sub` 没有证出，所以用共享环境）。
- 三条定理只依赖 VST 的标准公理，登记在 alloc 单元的 `result.json`（revision 3）。

**没有覆盖的**：`ngx_http_core_module`（外部全局量）；`ACONF` 中的服务器配置与 CL07a 的 `RCONF` 要由同一份 `CONF` 给出（两者持有的字段不重叠，可以合成，但合成实例的定义与读调用合同的重验是 L3 的义务）；ghost 记录 `K`、`old_blocks` 的初始实例（请求开始时为空，可平凡满足）；被调方自己的被调合同（`ngx_palloc`、`ngx_create_temp_buf`、`ngx_alloc_chain_link`、`ngx_pfree`）。`sat-matrix.tsv` 的 CL08a 行：被调方持有的全局量为无（`ACONF` 不含已初始化的全局变量），`global_witness` 为 `-`。

### CL2-09：所有 L2 边放进同一个复合类型环境

L2 的定义允许两种环境：调用方自己的 `CompSpecs`，或包含它的 `ShimEnv`。CL2-09 之前，CL03、CL04、CL05、CL06 的结论在调用方环境中，CL07a、CL07b、CL08a 的在 `ShimEnv` 中。程序级链接（L3）需要所有函数体证明在同一个环境里，所以本步把前四条也放进 `ShimEnv`：

- 被调方函数体满足调用方合同：`LinkReqLine.body_parse_shared_env`（CL03）、`LinkHeader.body_parse_header_line_shared_env`（CL04）、`LinkChunked.body_parse_chunked_shared_env`（CL05）、`LinkHost.body_validate_host_shared_env`（CL06）。
- 调用方自己的函数体：请求行处理、头部处理已有（`LinkReadHeader.body_process_line_shared_env`、`LinkReadHeaderB.body_process_headers_shared_env`），新增 chunked 过滤器的 `LinkChunked.body_chunked_filter_shared_env`。
- 每条都由 `cspecs_sub X.CompSpecs ShimEnv.CompSpecs`（`ShimEnv.shim_sub` 计算）与 `semax_body_cenv_sub` 得到，证明步骤与合同都不变。`parse_request_line` 与 chunked 过滤器两个单元的构建加入 `ShimEnv.v` 与 `ngx_http_shim_env.c`。
- `contract-links.tsv` 新增 `shared_callee`、`shared_caller` 两列，`compare-shims.py --check` 要求每条 L2/L3 边的这两条定理都是已审计的 `semax_body`，且环境是 `ShimEnv.CompSpecs`。

结果：7 条 L2 边的被调方函数体（6 个函数）与 3 个调用方函数体（请求行处理、头部处理、chunked 过滤器）都在 `ShimEnv` 中成立。仍不是 L3：各单元的 `Vprog`、`Gprog` 还没有合并，被调方的被调合同仍是假设。

### CL2-10：合同矩阵、可满足性矩阵与可信基审计

**合同矩阵**（`implementations/nginx/contract-matrix.tsv`，由 `tools/contract-matrix.py` 从 `callee-contracts.tsv`、`contract-links.tsv`、`e2e/units.txt` 与 `scripts/impl-deps.py` 生成；`compare-shims.py --check` 在 CI 中重新生成并比对）。67 条被调合同每条一行，列出：哪个单元假设它，哪里有证明（`in_port`、`fv-nginx`、无），对应的调用边与等级，以及它在不在主定理的路径上。

「路径」按证明项判断。端到端定理 `Link.nginx_c_no_smuggle`（VL，[`vst-link.md`](vst-link.md)）在同一内核中引用 `e2e/units.txt` 的 7 个单元的 `semax_body`，这 7 个单元记为 `main`；脚本同时要求它们恰好是桥接引理在 `impl-deps.py` 的 USED 中（主定理的证明项确实经过）的单元。其余记为 `reading`。一个单元的 `semax_body` 说 C 函数体计算它的模型，前提是该单元 `Gprog` 中的被调合同，所以这些合同是端到端定理在 C 层面的假设。

| 类别 | 被调合同 | 已链接（L2） | 等级 A | 有证明但未链接 | 没有证明 |
| --- | --- | --- | --- | --- | --- |
| `main`：桥接进主定理的 7 个单元（`parse_request_line`、`parse_header_line`、`parse_chunked`、`validate_host`、`process_request_header`、`proxy_create_request`、`process_connection`） | 18 | 0 | 0 | 6（都只在 fv-nginx） | 12 |
| `reading`：调用方单元与它们的被调方（CC、CPJ、CH 的读法） | 49 | 7 | 1（CL08b） | 12（都只在 fv-nginx） | 29 |

由此得到一个范围上的结论：**主定理与端到端定理的证明项都不经过任何 CL 调用边**。CL 的 8 条边都在调用方单元（请求行处理、头部处理、chunked 过滤器）里，支撑的是 `callers_run_c_req`、`unified_c_req` 这类读法；按 `impl-deps.py`，这些是 UNUSED，主定理按 `c_req` 一次调用来判定，VL 也只引用 7 个被调用的函数。端到端定理在 C 层面依赖的是 `main` 一类的 18 条合同，目前全部是假设：

- 有 fv-nginx 证明、尚未移植的 6 条：`ngx_strlow`（`validate_host`）、`ngx_http_process_header_line`、`ngx_strcasestrn`（`process_connection`）、`ngx_http_set_virtual_server`、`ngx_log_error_core`、`ngx_strncasecmp`（`process_request_header`）。
- 没有证明的 12 条：`ngx_pnalloc`（`validate_host`）；`ngx_atoof`、`ngx_atotm`、`ngx_http_finalize_request`（`process_request_header`）；`proxy_create_request` 的 8 条（`ngx_palloc`、`ngx_alloc_chain_link`、`ngx_create_temp_buf`、`ngx_hash_find`、`ngx_http_get_indexed_variable`、`ngx_http_script_check_length`、`ngx_http_script_flush_no_cacheable_variables`、`ngx_strncasecmp`）。

所以按主定理的依赖排序，移植并链接上面 6 条比把 CL08b 推到 L2 更直接。CL08b 保留 A，作为合同假设登记在 `sat-matrix.tsv`（`global_witness` 为 `-`，`globals_covered` 以 `assumption` 开头，`compare-shims.py --check` 检查这一形式）与 `limitations.md`。

**可满足性矩阵**（`sat-matrix.tsv`）：7 条 L2 边各一行，全局部分有机器见证（CL03、CL06、CL07a 由 `SatReqLine.glob_wit_reqline`，CL04、CL07b 由 `SatHeader.glob_wit_header`），CL05、CL08a 的被调方不持有已初始化的全局量；CL08b 一行登记为假设。未覆盖的部分逐行写在 `not_covered` 列，归为下面的可信基项。

**可信基审计**（7 条 L2 边共同的、链接结论之外仍然假设的部分）：

1. 统一 shim `ngx_http_shim.h` 与真实 nginx 1.31.10 结构体布局的对应（UL04；字段名与顺序由 `layout-audit.py` 核对，类型未机器比较）。
2. 外部全局量：`ngx_http_core_module`（所有单元只声明 `extern`），chunked 过滤器的 `ngx_http_top_request_body_filter`（配置阶段赋值）。
3. 经指针交给的对象：请求、连接、缓冲区、内存池、配置数组，由调用方的调用者提供（CH 的交接链或程序入口）。
4. 抽象谓词的非平凡实例：`rec`、`K`、`RT`/`RL`/`RS`、`RW`、`RF`、`RX`、ghost 记录；`ACONF` 与 `RCONF` 要由同一份 `CONF` 给出。
5. 被调方自己的被调合同（`Gl`、`ngx_palloc` 等），在合同矩阵里是 `reading` 行中未链接的那些。
6. 程序级链接（L3）未做：各单元的 `Vprog`、`Gprog` 没有合并成一个 `semax_prog`；CL2-09 之后所有函数体证明已在同一个 `ShimEnv` 中，两两程序可由 CompCert `link` 合成（CL2-02）。
7. 工具链：CompCert 3.18 的 clightgen（arm64-macosx 配置）与 VST 2.17、Rocq 9.1.1，`Verif_hash_find.base_aligned8`（`Parameter`，经 `process_request_header` 的 `ngx_http_set_virtual_server` 合同而来，fv-nginx 一侧）。

### CL2-02：程序链接检查

CompCert 的 Clight 程序链接（`Ctypes.Linker_program`）在下列情况下返回 `None`：同名全局在两个程序里定义不相容（两个变量的初始数据不同、两个函数体、变量对函数），一方的外部声明与另一方的定义签名不同，一方引用另一方的私有符号（`static` 或字符串字面量），或同名结构体、联合体的成员不同。所以 `link p1 p2 = Some _` 机器检查了两个单元在共有的全局标识符与复合类型上一致。

- `LinkProg.link_program_parts`：Clight 程序的链接归结为定义表与复合类型定义两部分，`vm_compute` 很快算完（直接计算整个 Clight 程序会算出复合环境的证明项，内存不够）；`link_all_ok` 把多个程序依次链接。只用到 CompCert 自己的 `Axioms.proof_irr`。
- 每条边一条 `prog_link_CLxx`（`contract-links.tsv` 新增 `prog_link` 列；`compare-shims.py --check` 要求 L1 及以上的边有这条引理，且它是已审计的 `exists p, link ... = Some p` 陈述）。CL08b 仍是 A，两边程序也已可链接。
- `prog_link_reqline`：请求行处理与 `parse_request_line`、`validate_host`、`read_request_header`、`alloc_large_header_buffer` 五个程序可以连成一个；`prog_link_header`：头部处理与 `parse_header_line`、`read_request_header`、`alloc_large_header_buffer` 四个程序可以连成一个。
- 回归：`ul06_clash_detected` 证明 UL06 修正之前的 `read_request_header` 副本（`clight/ngx_http_process_request_line-proof/rrh_ul06_regress.c`，不做验证）与调用方程序的链接结果是 `None`：这个检查能发现 PR 315 中那种冲突。

**新发现（已修正）**：头部处理单元的 C 副本原来把 `parse_header_line` 单元中函数内的 `static` 表 `lowcase` 和 "HTTP" 字面量 `__stringlit_1` 声明为 `extern`，并加了两个不会被调用的函数返回它们（副本注 6），使它们也成为本单元的全局量，合同才能指称它们。这两个符号在被调方程序里是私有的，`link` 拒绝这一对程序。两边的定义内容相同（类型与初始数据一致），所以 CL04 的 L2 结论不是空真的，但两个程序不能链接。现在删去这两个声明与函数，合同（`PrhDefs`、`PrhFmt`）改用被调方单元的标识符指称这两个对象（数值上是同一个 `ident`），`PrhCross.Vprog` 按被调方的类型把它们加进本单元的全局变量表（它们是链接后程序的全局量；不加时 VST 的蕴含策略在持有它们的帧上失败），证明步骤不变；差分测试的包装文件不再定义这两个对象（只改文本，未运行）。另外三个单元（`process_connection`、`process_unique_header_line`、`process_request_header`）的头部处理 C 副本仍有这两个声明，它们不在 CL 的调用边上。

`link` 成功只说明标识符与类型层面一致，不说明合同可满足：CL2-01、CL2-03 处理后者。

### CL2-01、CL2-03：实例化前置条件的资源与全局部分的可满足性

UL06 的空真来自全局部分：调用点处的前置条件（调用方的帧加被调方的前置条件）在同一个全局标识符上持有两段不同的字节。所以先把每条 L2 边在调用点处的资源分成四类，再对第一类给出机器见证：

1. **全局量**：合同在 `gv i` 上持有的、由某个已验证单元定义并初始化的全局变量（字符串、表、格式串、指针数组）。
2. **外部全局量**：所有已验证单元都只声明 `extern` 的全局量（`ngx_http_core_module`），以及要等配置阶段才赋值的全局量（chunked 过滤器的 `ngx_http_top_request_body_filter`）。
3. **经指针交给的对象**：请求、连接、缓冲区、内存池、配置数组等，调用方从自己的调用者拿到指针。
4. **抽象谓词**：`rec`、`K`、`RT`/`RL`/`RS`、`RW`、ghost 记录，链接时按每次调用实例化。

| 边 | 全局量（已有见证） | 未覆盖 |
| --- | --- | --- |
| CL03 | `usual`（`parse_spec` 的 `usual_at`）；帧中的 `GLOB` | `CONF`（CL03 中为抽象，CL07a 的实例见下）、`REQ` 与缓冲区、`rec`、`func_ptr' recv_spec` |
| CL06 | 帧中的 `GLOB`（被调方不持有全局量） | 主机名字节（`REQ` 的缓冲区）、`ngx_pnalloc` 的内存池 |
| CL07a | `GLOB`；`RCONF` 中的格式串 `ngx_rrh_fmt_closed` | `ngx_http_core_module`（外部）；`r->srv_conf` 的数组与核心服务器配置、`REQ`、`func_ptr' recv_spec`、`R` 实例化的 `rec`、`K` |
| CL07b | 同 CL04（`frame_rep` 随读调用传入） | `ngx_rrh_fmt_closed`（`Pc` 的 `RX` 中，是链接后程序的全局量，`glob_wit_header` 未包含）；`ngx_http_core_module`（外部）；请求、缓冲区、连接；事件标志、日志级别、`client_header_timeout`；`func_ptr' recv_spec`（`RF`）；`R w` 实例化的 `rec`；`RR`、`RT`、`RL`、`RS`、`XA`、ghost 记录 |
| CL04 | 解析器的 `lowcase` 表与 "HTTP"；帧中的 6 个日志格式串 | `ngx_http_core_module`（外部）；请求字段、缓冲区、连接、`main_conf` 数组；`RT`、`RL`、`RS`、`hh_rep`、`RW`、ghost 记录 |
| CL08a | 无：`ACONF` 与被调方前置条件都不持有已初始化的全局变量 | `ngx_http_core_module`（外部）；`r->srv_conf` 的核心服务器配置（与 CL07a 的 `RCONF` 合成）、`REQ` 中的 busy/空闲链与旧缓冲区、ghost 记录 `K`；被调方的被调合同 |
| CL05 | 无：`parse_chunked` 的前置条件不持有全局量 | 帧中的 `ngx_http_core_module` 与 `ngx_http_top_request_body_filter` 在副本中零初始化，合同要求过滤器指针是一个函数（读配置时赋值，属于程序初始化，L3）；缓冲区、chunked 上下文与字节 |

见证（CL2-03）的形式：`globvars2pred gv vars` 是 VST 的程序规则（`semax_prog`）交给 `main` 的资源，即链接后程序（CL2-02）全部全局变量的初始值。见证是一条从它出发、经 `Sskip` 到达「全局部分 `* TT`」的 `semax`：

- `SatReqLine.group_vars_eq`：请求行组 5 个程序链接后的全局变量就是 `linked_vars`（`vm_compute`）。
- `glob_wit_reqline`：这些初始值推出 `GLOB gv`（`usual` 表、错误消息指针数组、8 条消息）与 CL07a 的格式串。
- `SatHeader.glob_wit_header`：头部组 4 个程序的初始值推出 `lowcase` 表、"HTTP" 与 6 个日志格式串。

证明用 VST 自己的 `process_globals` 把初始数据展开成 `data_at`，再与合同中的谓词逐项对应（`GlobWit.str_cstring`、`four_ptrs`、`data_at_val_eq`）。所以合同中的字符串、表格与 C 初始化逐字节一致，每个全局量只被持有一次。UL06 修正之前，格式串与第一条消息在同一个标识符上内容不同，这样的见证不存在。见证只依赖 VST 的标准公理。

`implementations/nginx/sat-matrix.tsv` 是可满足性矩阵。`compare-shims.py --check` 要求每条 L2/L3 边在矩阵中有一行，其 `global_witness` 是所在单元已审计的 `globvars2pred … Sskip` 陈述；被调方不持有全局量时可以写 `-`，`globals_covered` 须以 `none` 开头。这条检查与公理审计一样在 CI 中运行。

还没有覆盖的部分：

- 外部全局量要等定义它们的模块（或程序初始化）进入验证范围。
- 经指针交给的对象，在单元层面由调用方的调用者提供，见证要到 CH 的交接链或程序入口才能给出。
- 抽象谓词按实例化给出，可以取平凡实例，但非平凡实例（如 CL07a 的 `R`）的可满足性依赖调用方的状态。

这三类都是 L3 之前的义务。

## 检查

- `implementations/nginx/tools/compare-shims.py --check`：CL 的 8 条调用边，结构体布局与已链接定理的审计登记，每条边的程序链接引理（`prog_link` 列，CL2-02），L2 边的全局可满足性见证（`sat-matrix.tsv`，CL2-03），以及 L2 边在共享环境 `ShimEnv` 中的两条函数体定理（`shared_callee`、`shared_caller` 列，CL2-09）。
- `implementations/nginx/tools/layout-audit.py`：UL01 的布局矩阵，CI 中与 `implementations/nginx/layout-matrix.tsv` 比对。
- `scripts/check-assumptions.sh` 的 CH 块：`CallerHandoff` 的 16 条定理都是 `Closed under the global context`；VST 层的 CH 定理（`Verif_process_line_hand`、`PrhHand`、`RbHand`）在各单元的 `result.json` 的 `statements` 里，由 `tools/audit.py` 审计。
- `scripts/check-assumptions.sh` 的 IC 块：本阶段 38 条定理都是 `Closed under the global context`。
- `scripts/impl-deps.py`、`impl-deps-term.py`：`conn_bridge`、`c_handle_all_eq`、`ngx_headers_nonul` 在全部主定理证明项中；`hreads_eq`、`status_bridge` 不在。
- `scripts/check-impl-closure.py`：IC01 的固定值与 IC02 的对应表。
