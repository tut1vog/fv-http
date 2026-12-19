# nginx：fv-http 的函数模型就是 C 代码算的东西

> **移植说明（2026-12-19）**：文中「fv-nginx 的……」所指的 VST 证明与纯模型已移植到本仓库：证明在 `implementations/nginx/proofs/<fv-nginx 结果 id>/`，纯模型在 `implementations/nginx/model/`（唯一一份，原 `implementations/nginx/model/` 的固定副本与 `MANIFEST.sha256` 已删除）。fv-http 不再依赖 fv-nginx；见 [`docs/nginx-port.md`](nginx-port.md)。

fv-http 的 nginx 定理（`ngx_refines`、`ngx_headers_refines`、`ngx_reqline_refines`、`ngx_req_agree` 和各条 `*_needed`）都是关于手写的函数模型的：`theories/NgxChunked.v`、`NgxHeaders.v`、`NgxReqLine.v`、`NgxReq.v` 按 nginx 1.31.10 的源码逐字节转写。这些模型与 C 代码之间原来只有人工核对。

`implementations/nginx/proofs/` 的 VST 证明（原在 [fv-nginx](https://github.com/tut1vog/fv-nginx)，2026-12 移植到本仓库）说明同一批 C 函数计算另一组 Rocq 模型（`implementations/nginx/model/Spec*.v`）。`bridge/` 把两边接起来：证明 fv-http 的模型与 fv-nginx 的模型在所有输入上给出相同的结果。两段证明合起来，fv-http 的 nginx 定理就是关于编译出来的 C 代码的。

## 证了什么

| 定理（`implementations/nginx/bridge/`） | fv-http 一侧 | fv-nginx 一侧（VST 证明） | 内容 |
| --- | --- | --- | --- |
| `BridgeReqLine.reqline_bridge` | `NgxReqLine.ngx_reqline`、`NgxReq.rl_host` | `SpecRequestLine.parse`（`Verif_request_line.body_ngx_http_parse_request_line`） | 从新请求开始、偏移 0 处解析一整行：结果（接受 / 拒绝 / 要更多字节）、消耗的字节数、方法字节（`request_start .. method_end`）、版本号，以及 `ngx_http_process_request_line` 交给 `ngx_http_validate_host` 的主机（`host_start .. host_end`）都相同 |
| `BridgeChunked.chunked_bridge` | `NgxChunked.ngx_chunked lim` | `SpecChunked.chunked`（`Verif_chunked.body_ngx_http_parse_chunked`） | 请求体调用方（`keep_trailers = 0`，`NGX_OK` 时取 `ctx->size` 个数据字节、把 `ctx->size` 置 0 再调用）在整个输入上：body、剩余字节、错误、要更多字节都相同；`lim = NGX_MAX_OFF_T_VALUE / 16` |
| `BridgeHeaders.headers_bridge` | `NgxHeaders.ngx_headers` | `SpecHeader.parse`（`Verif_header.body_ngx_http_parse_header_line`） | `ngx_http_process_request_headers` 的循环（`underscores_in_headers off`、`ignore_invalid_headers on`，无 upstream）：字段名与值的字节（`header_name_start .. header_name_end`、`header_start .. header_end`）、丢掉 `invalid_header` 的行、剩余字节、错误都相同 |
| `BridgeHost.validate_host_bridge` | `NgxReq.validate_host` | `SpecHost.host_model`（`Verif_host.body_ngx_http_validate_host`） | 任意字节串：fv-http 接受当且仅当 C 返回 `NGX_OK` |
| `BridgePrh.prh_bridge`、`BridgePrh.ngx_req_prh` | `NgxReq.ngx_req` 在 `handle_all` 与读体之间的检查链（`BridgePrh.fv_prh`） | `SpecPrhHeader.spec_process_request_header`（`Verif_prh_header.body_ngx_http_process_request_header`） | `ngx_http_process_request_header`：对请求行给出的方法与版本、头部处理函数留下的 Host / Content-Length / Transfer-Encoding，fv-http 拒绝当且仅当 C 返回 `NGX_ERROR`；接受时 fv-http 读体的方式（chunked、定长、无体）就是 C 留在 `r->headers_in` 里的 `chunked` 与 `content_length_n`。`ngx_req_prh` 说明 `ngx_req` 正是按这条检查链决定的 |
| `BridgeProxyRequest.create_request_bridge` | `Pair.ngx_fwd hostv true part m t fs ch body`（写出器） | `SpecProxyRequest.request`（`Verif_pcr_main.body_pcr`，fv-nginx 的 `ngx_http_proxy_create_request-proof`） | 默认配置（只配 `proxy_pass`，`proxy_request_buffering on`）：C 写进它分配的缓冲区的字节，接上它链在后面的客户端请求体，就是 `ngx_fwd` 那条请求的字节，只是每个字段行写成「name: value」（`qw_bytes_sp`）；`create_request_bridge_qw` 把它写成 fv-http 自己的形式：`qw_bytes` 作用在同一条请求、每个字段值前多一个 SP 上 |
| `BridgeConn.conn_bridge`、`handle_conn_bridge`（IC04） | `NgxReq.handle` 的 Connection 分支 | `SpecConnType.conn_type`（fv-nginx `ConnTypePure.conn_type_pure` 证明它就是 `Verif_conn.body_ngx_http_process_connection` 合同里的 `HdrModel.conn_type`） | 值不含 NUL、后跟调用方写的 NUL 时，连接类型相同；`ImplDecide.t_handle` 直接用 C 模型（见 `docs/impl-closure.md`） |
| `BridgeStatusLine.status_bridge`（IC08） | `NgxResp.srun` | `SpecStatusLine.parse`（`Verif_status_line.body_ngx_http_parse_status_line`） | 上游状态行，一次整段调用：接受当且仅当 `NGX_OK`，版本、状态码、行尾相同 |

八组定理都不依赖任何公理（`Print Assumptions` 为 `Closed under the global context`）。

`reqline_bridge` 这次多给出一项：C 留下的方法码 `r->method` 是方法字节的 `ReqLineStep.mval`。`prh_bridge` 用的方法码就是它，版本是 `1000 + minor`（`BridgePrh.reqline_major`：HTTP/0.9 之外主版本号只能是 1），所以两条定理接得上。`prh_bridge` 的前提是 fv-http 建模的默认配置（`allow_connect` 关），以及 `ngx_http_set_virtual_server` 被调用时成功（只在请求行和 Host 都没给出主机时调用，默认配置下取默认 server；fv-http 不建虚拟主机）。

`SpecPrhHeader.v` 用 CompCert 的机器整数（`Integers.Byte`、`Int64.max_signed`），所以 `common/compcert/` 原样带上 CompCert 3.18 的 `lib/Coqlib.v`、`lib/Zbits.v`、`lib/Integers.v`（LGPL-2.1 或更高版本，另有 INRIA 非商业许可，见文件头；哈希在 `common/compcert/MANIFEST.sha256`），逻辑路径与 fv-nginx 的 VST 证明里相同（`compcert.lib`）。`Integers.v` 引用的 `Archi` 只用到 `ptr64`，`common/compcert/Archi.v` 是只含这一项的替身（取 x86_64 的值），`Byte` 与 `Int64` 不依赖它。

fv-nginx 一侧这条合同有一处要注意：它的审计结果（`build-status.tsv`）记着依赖一个未证明的 `Parameter`，`Verif_hash_find.base_aligned8`（来自它调用的 `ngx_http_set_virtual_server` 所用的 `ngx_hash_find` 证明，说散列表基址按 8 字节对齐）。这是 fv-nginx 的可信基，不是桥接引入的；桥接定理本身没有公理。

纯模型在 `implementations/nginx/model/`，VST 证明与桥接定理共用这一份源文件（移植前是按 `MANIFEST.sha256` 核对的副本，该清单已删除，逐文件来源见 `implementations/nginx/units.tsv`）；它们来自 fv-nginx 的 `results/ngx_http_parse_request_line-proof-1.31.10`、`ngx_http_parse_chunked-proof`、`ngx_http_parse_header_line-proof-1.31.9`、`ngx_http_validate_host-proof`、`ngx_http_process_request_header-proof`、`ngx_http_proxy_create_request-proof`，以及 IC 阶段的 `ngx_http_process_connection-proof`（`SpecConnType.v`，fv-nginx 提交 8615ffd）、`ngx_http_parse_status_line-proof-1.31.10`（`SpecStatusLine.v`），以及 CPJ 阶段的 `ngx_http_process_request_line-proof` 第 2 版（`SpecLineCaller.v`，fv-nginx 提交 988ec2c）、`ngx_http_process_request_headers-proof` 第 6 版（`SpecHeaderCaller.v`，fv-nginx 提交 b823bef）和 `ngx_http_request_body_chunked_filter-proof` 第 2 版（`SpecBodyCaller.v`，fv-nginx 提交 6cc6359）（这几个结果的 `targets` 都含 1.31.10；`ngx_http_parse.c` 在 1.31.9 与 1.31.10 之间没有变化）。移植后这些文件只在本仓库维护。

请求行分几次读到、或被挪到更大的缓冲区时，fv-nginx 的 `SpecProcessLine.reach_parse` 说明结果与一次读完整行相同，所以 `reqline_bridge` 也覆盖调用方。chunked 和头部行的调用方按「一个缓冲区装下全部输入」建模；跨缓冲区续读没有证明。

## 写出器：`ngx_http_proxy_create_request`

前五组接的是 nginx 作后端时读请求的一侧。`create_request_bridge` 接的是 nginx 作前端时写请求的一侧，也就是每条 `pair_ngx_*` 定理里的 `Pair.ngx_fwd`。

fv-nginx 的 `ngx_http_proxy_create_request-proof` 证明：在默认配置走的那条路径上（没有 `proxy_method`、`proxy_pass` 不带 URI 也不带变量、target 原样保留、没有 `proxy_set_body`、`proxy_pass_request_headers on`、`proxy_http_version 1.1`），函数返回 `NGX_OK` 时，`u->request_bufs` 的第一个缓冲区里恰好是 `SpecProxyRequest.request` 给出的字节，缓冲区大小正好等于长度计算那一遍算出的 `len`，后面依次链着客户端请求体的缓冲区，最后一个缓冲区置了 `flush`；分配失败时返回 `NGX_ERROR`。`request` 对头部脚本、脚本读到的变量值和散列表隐藏的名字都是参数；`default_entries`、`default_hidden`、`proxy_vf` 是 nginx 从 `ngx_http_proxy_headers` 编出来的默认值。

桥接定理在这些默认值上把两边接起来：

- 请求行 `m SP t SP HTTP/1.1 CRLF`、`Host`（取 `$proxy_host`，即 fv-http 的 `hostv`）、`Content-Length`（`$proxy_internal_body_length`，十进制）、客户端字段去掉 `ngx_req_hidden` 里的九个名字、空行、内容，逐字节相同。十进制数两边的写法不同（fv-nginx 是 `ngx_sprintf "%O"` 的尾递归，fv-http 是 `H1Ser.dec`），`dec_corr` 证明长度小于 10^64 时相同；
- `$proxy_internal_chunked` 在 `proxy_request_buffering on` 时为空，`Transfer-Encoding` 这一项被跳过；`ngx_fwd` 在 `buffering = true` 时也走 Content-Length 分支，与请求是不是 chunked 无关；
- 被隐藏的判断：C 用 `h->lowcase_key` 查散列表，fv-http 用 `lower (fst f)` 查 `ngx_req_hidden`，`existsb_zs` 说明两者相同。

定理的前提和 fv-nginx 一侧带来的假设：

- `hostv` 不为空。C 在 `host` 为空时不写 `Host` 行；`ngx_fwd_ok` 要求 `hostv` 满足 `host_value`，`proxy_pass` 给出的主机不会为空；
- `$proxy_internal_body_length` 是读到的内容长度。fv-nginx 证明了函数在这条路径上（请求体已经读完：`r->reading_body`、`r->discard_body` 都为 0，没有 `proxy_set_body`）把 `ctx->internal_body_length` 置为 `r->headers_in.content_length_n`；这个值等于读到的内容长度，是读请求体的代码（`ngx_http_request_body.c`，chunked 请求读完后改写 `content_length_n`）保证的，不在这次证明里，作为前提；
- `ctx->internal_chunked` 为 0。`ctx` 由 `ngx_pcalloc` 清零分配，这条路径上本函数不置它；只有 `proxy_request_buffering off` 时（`reading_body` 为 1 的分支）才会置 1；
- 客户端字段的 `lowcase_key` 是名字的小写。这由头部行解析器填写（那一侧由 `headers_bridge` 接到 C），这里作为前提；
- fv-nginx 证明里散列表查找 `ngx_hash_find` 用的是规格（按小写名查 `default_hidden`），没有接到 `ngx_hash_find` 的 VST 证明；`ngx_http_script_*` 的几个代码函数、`ngx_create_temp_buf`、`ngx_alloc_chain_link` 同样是规格；
- 每个字段行，C 写「name: value」（冒号后一个 SP），fv-http 的 `qser` 写「name:value」。这是两边真正的差别：字节不相等，相差的是每个字段值前的一个 SP。字段行的读者把它当 OWS 去掉（RFC 9112 §5，fv-http 里 RFC 读者的这一步是 `DowngradeAgree.flush_strict_field_sp`），所以后端读出的字段与 `ngx_fwd` 的相同。`theories/ReqFwdSp.v` 把这一点对三类后端都证了：`qser_sp_roundtrip`（严格读者读回同一请求），`faithful_sp_ngx`、`faithful_sp_hap`、`faithful_sp_spec`（nginx、HAProxy 实现模型和每个 RFC profile 读出同样的方法、target 和内容并停在同一字节），配对定理 `pair_ngx_ngx_sp`、`pair_ngx_hap_sp`、`pair_ngx_rfc_sp` 说的就是 nginx 真正写出的字节流 `qstream_sp`。

## 找到并改掉的两处模型错误

做桥接前先用抽取出来的两组模型跑了差分测试（`implementations/nginx/bridge-difftest/`，随机生成请求行、主机、头部行、chunked 输入，各数十万次），找到两处 fv-http 模型与 C 不一致；改掉之后差分测试不再有分歧，上面的定理也是在改过的模型上证的。

1. **请求行里的主机少了端口**（`NgxReq.rl_host`）。原模型把 absolute-form 和 CONNECT 的主机截到 `:` 为止再交给 `validate_host`。C 代码里 `sw_host_end` 遇到 `:` 不设 `host_end`，要到 `sw_port` 读完数字才设，所以 `ngx_http_validate_host` 拿到的是带端口的 `host:port`，会检查端口不超过 65535。例子：`GET http://h:99999/ HTTP/1.1`、`CONNECT h:99999 HTTP/1.1`，nginx 回 400，原模型接受。原模型比 nginx 宽，所以已有的分帧一致定理仍然成立（它们说的是两边都接受时的情况）；改过之后模型与 nginx 完全一致。
2. **chunk-size 行读到一半时的大小检查**（`NgxChunked.ngx_run`）。C 在循环之后（`data:`）还有一道检查：`ctx->size > NGX_MAX_OFF_T_VALUE - 9` 就返回错误，原模型漏了。这个值只可能在 chunk-size 还没读完时出现（读完的 chunk-size 每个字节前都检查过不超过 `NGX_MAX_OFF_T_VALUE / 16`），所以只影响「缓冲区在一个超长的 chunk-size 中间结束」：nginx 马上报错，原模型说要更多字节。接受的集合不变，`ngx_refines` 不受影响；模型加了 `size_cap`。

## 核对过、没有发现问题的可疑点

按协调要求重点核对了 profile 里容易读错源码的取值。下面这些在 1.31.10 源码上核对过，结论与 fv-http 现有模型一致：

- **HTTP/0.9**（`ngx_http09_needed`）、**方法前的裸 CR/LF**（`ngx_leading_crlf_needed`）、多位次版本号、target 里的 `#`：这些都是请求行模型的行为，现在由 `reqline_bridge` 连到 C 代码，不再只靠阅读。
- **多行 Connection**：`ngx_http_process_connection` 每行先用 `ngx_strcasestrn` 找 `close`，找不到再找 `keep-alive`，后一行覆盖前一行；`NgxReq` 的模型一致，两条由此而来的偏差（`Connection: close` 后接 `keep-alive` 仍保持连接、`x-keep-alive` 按子串命中）与 fv-nginx 的 `ngx_http_process_connection-proof` 及两个反例 `-cex-close-overridden`、`-cex-substring` 说的一样。（这一段没有形式地接上，是对照核对。）
- **`ngx_http_process_request_header`**：HTTP/1.1 起要求 Host；Content-Length 走 `ngx_atoof`；Transfer-Encoding 只在 HTTP/1.1 起处理，只认不分大小写的 `chunked`，其他值 501；CL 与 TE 同时出现 400；CONNECT 405（`allow_connect` 关）；TRACE 405。现在由 `prh_bridge` 接到 C 代码（见上表）。
- **只出现一次的头部**：`ngx_http_process_unique_header_line` 的 11 个名字与模型一致（人工核对）。
- **1xx 响应**（代理方向）：`ngx_http_proxy_process_status_line` 和 103 的处理与 `NgxResp` 的说明一致（人工核对，没有接到 VST）。

## 还没有接上的部分

- （IC04 起 `ngx_http_process_connection` 已接上，见上表。）unique header 检查和 1xx 处理：fv-nginx 有前一项的 VST 结果（`ngx_http_process_unique_header_line-proof`），但它的合同直接讲 `r->headers_in` 里的槽位，没有像 `SpecPrhHeader` 那样的纯函数模型可以比较，这次没有接。`NgxReq.handle_all` 的分派与 unique 部分仍是人工核对（再加上 `validation/nginx-h2h3/` 在 HTTP/2、HTTP/3 上对同一批处理函数的实测）。
- chunked 与头部行跨缓冲区续读（见上）。
- 实现上限（缓冲区大小、`max_headers`、`client_max_body_size`）照旧不在模型里。

## 构建

`nix develop -c dune build` 会一起编译 `bridge/`（`implementations/nginx/bridge/ReqLineStep.v` 最慢，约两分钟；内存紧张时加 `-j1`）。差分测试：`nix develop -c dune exec implementations/nginx/bridge-difftest/diff.exe -- SEED N`。
