# MC：主路径合同闭合

CL2-10 的合同矩阵（`implementations/nginx/contract-matrix.tsv`）说明：主定理与 VL 的端到端定理 `Link.nginx_c_no_smuggle` 都不经过任何 CL 调用边。它们在 C 层面依赖的，是 `e2e/units.txt` 中 7 个单元的 `semax_body` 所假设的 18 条被调合同，CL2 结束时没有一条被链接。MC 的进度指标就是**主定理实际依赖、还没有解除的合同数**。本阶段不改安全定义，也不改主定理。

一条合同算**闭合**，要求：在假设它的单元里，`Gprog` 中的这个条目有一份函数体证明，证明针对的正是这份合同，并且在该单元自己的复合类型环境中成立。这样的条目登记在 `implementations/nginx/main-links.tsv`。表中每一行的定理必须是该单元已审计的 `semax_body` 陈述，由 `tools/contract-matrix.py` 检查，`compare-shims.py --check` 在 CI 中运行它。

## MC01：18 条主路径合同

下表的「直接调用」是 C 函数体中出现的调用（宏展开前）。「fv-nginx 证明」取自 `callee-contracts.tsv` 的 `proved_by`；「闭包」是沿 fv-nginx 各结果的 `uses` 传递展开后，还剩下的、没有任何证明的合同（检查所用的 fv-nginx 检出为 7605ab8；6 个结果的工具链与本仓库相同：Rocq 9.1.1、VST 2.17、CompCert 3.18 arm64-macosx，目标都是 nginx 1.31.10）。

| 单元 | 被调合同 | 直接调用 | fv-nginx 证明 | 闭包（展开后剩下的未证合同） | MC 状态 |
| --- | --- | --- | --- | --- | --- |
| `validate_host` | `ngx_strlow-ideal` | 是 | `ngx_strlow-proof` | 无 | **闭合**（MC03） |
| `validate_host` | `ngx_pnalloc-ideal` | 是 | 无 | — | 假设 |
| `process_connection` | `ngx_http_process_header_line-ideal` | 是 | `ngx_http_process_header_line-proof` | 无 | **闭合**（MC06） |
| `process_connection` | `ngx_strcasestrn-ideal` | 是 | `ngx_strcasestrn-proof` | 无（经 `ngx_strncasecmp-proof`，叶子） | 待做（MC04） |
| `process_request_header` | `ngx_strncasecmp-ideal-process-header` | 是 | `ngx_strncasecmp-proof-process-header` | 无 | 待做（MC05） |
| `process_request_header` | `ngx_http_set_virtual_server-ideal-process-header` | 是 | `…-proof-process-header` | 通用合同 `ngx_http_set_virtual_server-ideal` 展开到 20 个结果，剩下 37 条未证合同，其中 OpenSSL 12 条、PCRE2 7 条，另有 `ngx_palloc`、`strncmp`、`memset`、日志等 | 审计（MC07） |
| `process_request_header` | `ngx_log_error_core-ideal-any-level` | 经 `ngx_log_error0`、`ngx_log_error_v` | `…-proof-any-level` | 通用合同 `ngx_log_error_core-ideal-general-nomin`（无证明） | 审计（MC08） |
| `process_request_header` | `ngx_atoof`、`ngx_atotm`、`ngx_http_finalize_request` | 是 | 无 | — | 假设 |
| `proxy_create_request` | 8 条（`ngx_palloc`、`ngx_alloc_chain_link`、`ngx_create_temp_buf`、`ngx_hash_find`、`ngx_http_get_indexed_variable`、`ngx_http_script_check_length`、`ngx_http_script_flush_no_cacheable_variables`、`ngx_strncasecmp`） | 是（部分经宏） | 无 | — | 假设 |

`parse_request_line`、`parse_header_line`、`parse_chunked` 不假设被调合同：`ngx_str3_cmp` 等是宏，展开成内联比较。

## MC02：最小迁移闭包

按闭包分成三类：

1. **迁移后完全闭合**：`ngx_strlow`、`ngx_http_process_header_line`、`ngx_strncasecmp`（`process_request_header` 的形式）、`ngx_strcasestrn`（连同它调用的 `ngx_strncasecmp-proof`）。这些 fv-nginx 结果的 `uses` 为空，或者只到一个 `uses` 为空的结果。
2. **只能约化到另一条假设**：`ngx_log_error_core-ideal-any-level` 在 fv-nginx 中由通用合同 `…-general-nomin` 推出（`Adapt_log_any_*`），而通用合同本身没有证明。迁移这一步只是把一条假设换成另一条更一般的假设；后者也被其他单元的日志调用共享，可以作为统一的日志合同假设。
3. **闭包过大**：`ngx_http_set_virtual_server` 的通用合同依赖 SNI、HTTP/3、正则、哈希查找，展开后有 OpenSSL、PCRE2 的外部合同。迁移整个闭包会把这些外部库的假设带进主路径，不会让假设变少。所以只考虑迁移 `process_request_header` 调用点的那一步适配（`Verif_prh_site.site_sub`），并如实登记剩下的通用合同。

文件按「独立仓库」原则迁移：只复制需要的证明文件，放进假设该合同的单元，并在 `units.tsv` 中登记；不读取 fv-nginx 检出，也不引入它的构建。

## 已闭合

- **MC03 `ngx_strlow`**（`validate_host`）：`Verif_host.v` 本来就证明了 `ngx_strlow` 的函数体满足 `ngx_strlow_spec`，也就是 `ngx_http_validate_host` 的 `Gprog` 中的那一条；两者在同一个 Clight 程序、同一个环境中。`LinkStrlow.strlow_linked` 陈述了这一点：`Gprog = [ngx_pnalloc_spec; ngx_strlow_spec]`，`ngx_strlow` 自己的 `Gprog` 只有它自己的合同，并且有函数体证明。fv-nginx 证明的是更一般的合同（源与目标可以是同一块缓冲区，`Verif_strlow_inplace`），调用方只用分开缓冲区的形式，所以不需要迁移。
- **MC06 `ngx_http_process_header_line`**（`process_connection`）：从 fv-nginx 原样迁移 `Verif_hl.v`。它的 C 副本与 import 的每个文件，都与本单元的逐字节相同。`LinkHl.hl_linked` 陈述：这份合同在 `Gprog Rq` 中，并且函数体在同一个 `Vprog`、`Gprog Rq` 与环境下满足它。这个函数不调用任何函数。

`contract-matrix.tsv` 中这两行的状态为 `linked`，链接等级记为 `MC`。主路径上未闭合的合同从 18 条降到 16 条。
