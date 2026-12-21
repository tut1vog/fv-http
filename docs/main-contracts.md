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
| `process_connection` | `ngx_strcasestrn-ideal` | 是 | `ngx_strcasestrn-proof` | 无（经 `ngx_strncasecmp-proof`，叶子） | **闭合**（MC04） |
| `process_request_header` | `ngx_strncasecmp-ideal-process-header` | 是 | `ngx_strncasecmp-proof-process-header` | 无 | **闭合**（MC05） |
| `process_request_header` | `ngx_http_set_virtual_server-ideal-process-header` | 是 | `…-proof-process-header` | 通用合同 `ngx_http_set_virtual_server-ideal` 展开到 20 个结果，剩下 37 条未证合同，其中 OpenSSL 12 条、PCRE2 7 条，另有 `ngx_palloc`、`strncmp`、`memset`、日志等 | 保留假设（MC07） |
| `process_request_header` | `ngx_log_error_core-ideal-any-level` | 经 `ngx_log_error0`、`ngx_log_error_v` | `…-proof-any-level` | 通用合同 `ngx_log_error_core-ideal-general-nomin`（无证明） | 保留假设（MC08） |
| `process_request_header` | `ngx_atoof`、`ngx_atotm`、`ngx_http_finalize_request` | 是 | 无 | — | 假设 |
| `proxy_create_request` | `ngx_strncasecmp-ideal-proxy-request` | 是 | 无（但函数体与 MC05 是同一份 C） | 无 | **闭合**（MC05，新写适配） |
| `proxy_create_request` | 7 条（`ngx_palloc`、`ngx_alloc_chain_link`、`ngx_create_temp_buf`、`ngx_hash_find`、`ngx_http_get_indexed_variable`、`ngx_http_script_check_length`、`ngx_http_script_flush_no_cacheable_variables`） | 是（部分经宏） | 无 | — | 假设 |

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

- **MC04 `ngx_strcasestrn`**（`process_connection`）：从 fv-nginx `ngx_strcasestrn-proof` 原样迁移 `StrnDefs.v`、`Verif_strcasestrn.v`（C 副本 `ngx_string_strn.c` 本单元已有），它的唯一被调 `ngx_strncasecmp` 用 MC05 迁移的函数体证明。两份证明各自的合同对复合类型环境多态（`{cs : compspecs}`），`LinkStrcasestrn` 用 `data_at_change_composite` 把它们搬到调用方环境：`body_strcasestrn_caller_env` 是 `ngx_strcasestrn` 的函数体在 `HdrDefs.CompSpecs` 下满足 `HdrDefs.ngx_strcasestrn_spec`（调用方 `Gprog` 中的那一条），`body_strncasecmp_strn_env` 是 `ngx_strncasecmp` 的函数体满足 `ngx_strcasestrn` 假设的那一条；`prog_link_strcasestrn` 说三个 Clight 程序由 CompCert 的 `link` 接受。
- **MC05 `ngx_strncasecmp`**：主路径上有两个调用方，合同不同，见下节。两处的函数体证明是同一份（fv-nginx `ngx_strncasecmp-proof-process-header` 原样迁移的 `Verif_strncasecmp.body_ngx_strncasecmp`，文件放在 `process_request_header` 单元，`process_connection` 与 `proxy_create_request` 共用）。`LinkStrncasecmp.body_strncasecmp_caller_env`、`LinkStrncasecmpPcr.body_strncasecmp_pcr_env` 分别在两个调用方的环境中陈述函数体满足各自的合同，并都有 `link` 见证。

### MC05：不同调用方的合同差异

`ngx_strncasecmp` 在主路径与其依赖中出现三种合同：

| 合同 | 使用者 | 形式 | 与通用合同的关系 |
| --- | --- | --- | --- |
| `SpecStrn.strncasecmp_fs`（`…-ideal-strcasestrn`） | `ngx_strcasestrn` 的函数体证明 | 任意 `n`，两侧各可读 `n` 字节或到 NUL；结果为 0 当且仅当 `ncase n l1 l2` | 函数体证明直接针对它 |
| `PrhDefs.ngx_strncasecmp_spec`（`…-ideal-process-header`） | `process_request_header` | `n = 7`，第二个参数是字面量 `"chunked"`；结果为 0 当且仅当 7 字节按 A–Z 大小写不敏感地等于 `chunked`，另给出返回值落在 `long` 范围内 | fv-nginx 的 `StrncasecmpAdaptPrh.strncasecmp_prh_sub`（`funspec_sub`），原样迁移 |
| `Verif_pcr_defs.ngx_strncasecmp_spec`（`…-ideal-proxy-request`） | `proxy_create_request` | `n = 4`，第二个参数是字面量 `"HEAD"`；字节以 `list Z`（`bytes_at`、`bytes_ok`）表示，结果为 0 当且仅当 `map lower` 相等 | 本仓库新写 `StrncasecmpAdaptPcr.strncasecmp_pcr_sub`：两者只在表示上不同（`Z` 与 `byte` 的列表，`lower` 就是 `lc`），没有弱化调用方合同 |

两种调用方形式都是通用合同的特例：字面量里没有 NUL，所以「到公共 NUL 为止」的分支不会出现，`ncase` 就是逐字节比较。三份合同都不涉及全局状态或堆的其他部分，没有剩余义务。

`contract-matrix.tsv` 中这五行的状态为 `linked`，链接等级记为 `MC`。主路径上未闭合的合同从 18 条降到 13 条。

## 保留为假设

- **MC07 `ngx_http_set_virtual_server`**（`process_request_header`）：fv-nginx 的 `…-proof-process-header` 只证明了「通用合同 `ngx_http_set_virtual_server-ideal` 推出调用方形式」（`Verif_prh_site.site_sub`）；通用合同的函数体证明 `ngx_http_set_virtual_server-proof` 又直接假设 7 条合同（`strncmp`、`ngx_http_close_request`、`ngx_http_connection_t` 的 SNI 形式、`ngx_http_finalize_request`、`ngx_http_find_virtual_server`、`ngx_http_regex_exec`、日志），传递展开后是 20 个结果、37 条未证合同，其中 12 条来自 OpenSSL、7 条来自 PCRE2。只迁移适配一步，主路径上的这条假设会换成更一般的通用合同，数目不变；连同函数体一起迁移，则一条假设换成 7 条直接假设。两种做法都不减少主定理的假设，所以不迁移。剩余义务：调用点形式的合同本身（`PrhDefs` 中 `ngx_http_set_virtual_server` 的合同），要么由通用合同的函数体证明连同其 37 条外部合同解除，要么为这条路径单独证明一个只覆盖本调用点所需情形的函数体合同，并说明它与通用合同的关系。
- **MC08 `ngx_log_error_core`**（`process_request_header`，经 `ngx_log_error0`、`ngx_log_error_v`）：fv-nginx 的 `…-proof-any-level`（`Adapt_log_any_*`）从通用合同 `ngx_log_error_core-ideal-general-nomin` 推出调用方形式；fv-nginx 中 15 个日志结果都以这条通用合同为前提，没有任何结果证明它（`ngx_log_error_core` 本身是变参函数，经 `ngx_vslprintf` 格式化并写日志文件）。迁移只是把一条假设换成另一条更一般的，所以不迁移。剩余义务：日志调用只读格式串、只改 `LG` 拥有的日志资源、正常返回。

## MC09：进入 VL 的同内核构建

`implementations/nginx/e2e/MainLinks.v` 在端到端定理的构建中（`tools/build-e2e.sh`，七个单元各挂在 `NginxFV.<Tag>` 下，同一个 Rocq 内核）陈述 5 条闭合：

- `MainLinks.main_links`：`LinkStrlow.strlow_linked`、`LinkHl.hl_linked`、`LinkStrcasestrn` 的两条函数体定理、`LinkStrncasecmp.body_strncasecmp_caller_env`、`LinkStrncasecmpPcr.body_strncasecmp_pcr_env`，以及每条对应的 `In … Gprog`（`*_in_gprog`）。陈述由 `type of` 读出，不复写合同。所以内核检查的是：函数体证明针对的 funspec，就是 `Link.code_contracts` 中那条 `semax_body` 所用 `Gprog` 的条目，而不只是同名。
- `MainLinks.nginx_c_no_smuggle_mc`：`Link.nginx_c_no_smuggle` 与 `MainLinks` 的合取。`e2e/Audit.v` 对它做 `Print Assumptions`，`check-e2e.py --audit` 要求三条端到端定理的公理都在 `e2e/axioms.txt` 中。

这仍是合取，不是程序级链接：主定理的证明项引用的仍是各单元带 `Gprog` 假设的 `semax_body`，VST 的 `semax_func` 没有在合并后的程序上实例化（与 CL2 的 L3 相同）。MC 解除的是「这条合同有没有一份函数体证明」，不是「合并后的程序满足所有合同」。

## MC-F01、MC-F02：链接与调用方的对应，自动检查

- **MC-F01**（内核）：每条闭合另有一条 `*_matches_caller` 定理（`main-links.tsv` 的 `matches` 列）。它用 `type of` 从调用方自己的 `semax_body` 定理（`Link.code_contracts` 引用的那一条）读出 `Gprog` `G` 与复合类型环境 `c`，然后陈述三件事：合同在 `G` 中；被证明的函数体是被调方 Clight 程序中合同标识符所绑定的定义（`In (fst spec, Gfun (Internal f)) (prog_defs p)`）；函数体证明在 `c` 中成立。环境与 `Gprog` 不是手写的，换错了调用方或环境，定理就不成立。`ngx_strcasestrn` 内部对 `ngx_strncasecmp` 的调用另有一条，调用方是放进本单元环境后的 `ngx_strcasestrn` 函数体定理。
- **MC-F02**（脚本）：`tools/contract-matrix.py` 要求 `e2e/MainLinks.v` 引用的 `NginxFV.<Tag>.Link*.*` 名字集合，恰好等于 `main-links.tsv` 各行 `theorem` 与 `matches` 的集合，并要求 `matches` 的审计陈述提到 `In`、`prog_defs`、`semax_body`、被调函数 `f_<fn>`、合同 `<fn>_spec` 以及调用方的函数体定理名。新增一行而不进入同内核定理，或 `MainLinks.v` 多引用一条未登记的，CI 都会失败。

## MC10：主路径合同状态

| 指标 | CL2 结束 | MC 之后 |
| --- | --- | --- |
| 主定理实际依赖的被调合同 | 18 | 18 |
| 其中有函数体证明并在调用方环境中链接 | 0 | 5（`main-links.tsv`，在同内核构建中陈述） |
| 未解除 | 18 | 13 |
| 未解除中 fv-nginx 有证明（但闭包不能解除） | 6 | 2（`ngx_http_set_virtual_server`、`ngx_log_error_core`） |
| 未解除中没有任何证明 | 12 | 11 |

未解除的 13 条：`validate_host` 的 `ngx_pnalloc`；`process_request_header` 的 `ngx_http_set_virtual_server`、`ngx_log_error_core`（两个日志替身各用它的一个前置条件形式）、`ngx_atoof`、`ngx_atotm`、`ngx_http_finalize_request`；`proxy_create_request` 的 7 条（内存分配 3 条、`ngx_hash_find`、变量与脚本 3 条）。新增可信基项：无。迁移的文件都是函数体证明或 `funspec_sub`，没有新公理；`ngx_strncasecmp.c` 是 nginx 函数的原样副本（与 fv-nginx 同一字节），并由三个单元各自用本单元的 clightgen 编译（`proxy_create_request` 单元为 x86_64-linux）。

C 执行语义到安全结论之间尚未机器检查的环节不变：VST 的可靠性定理没有在合并后的 Clight 程序上实例化，调用顺序仍按人工阅读 nginx 的调用方代码（IA-E08），见 [`vst-link.md`](vst-link.md) 第 5 节。

