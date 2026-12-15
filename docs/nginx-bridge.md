# nginx：fv-http 的函数模型就是 C 代码算的东西

fv-http 的 nginx 定理（`ngx_refines`、`ngx_headers_refines`、`ngx_reqline_refines`、`ngx_req_agree` 和各条 `*_needed`）都是关于手写的函数模型的：`theories/NgxChunked.v`、`NgxHeaders.v`、`NgxReqLine.v`、`NgxReq.v` 按 nginx 1.31.10 的源码逐字节转写。这些模型与 C 代码之间原来只有人工核对。

[fv-nginx](https://github.com/tut1vog/fv-nginx) 用 VST 证明了同一批 C 函数计算另一组 Rocq 模型（`Spec*.v`）。`bridge/` 把两边接起来：证明 fv-http 的模型与 fv-nginx 的模型在所有输入上给出相同的结果。两段证明合起来，fv-http 的 nginx 定理就是关于编译出来的 C 代码的。

## 证了什么

| 定理（`bridge/theories/`） | fv-http 一侧 | fv-nginx 一侧（VST 证明） | 内容 |
| --- | --- | --- | --- |
| `BridgeReqLine.reqline_bridge` | `NgxReqLine.ngx_reqline`、`NgxReq.rl_host` | `SpecRequestLine.parse`（`Verif_request_line.body_ngx_http_parse_request_line`） | 从新请求开始、偏移 0 处解析一整行：结果（接受 / 拒绝 / 要更多字节）、消耗的字节数、方法字节（`request_start .. method_end`）、版本号，以及 `ngx_http_process_request_line` 交给 `ngx_http_validate_host` 的主机（`host_start .. host_end`）都相同 |
| `BridgeChunked.chunked_bridge` | `NgxChunked.ngx_chunked lim` | `SpecChunked.chunked`（`Verif_chunked.body_ngx_http_parse_chunked`） | 请求体调用方（`keep_trailers = 0`，`NGX_OK` 时取 `ctx->size` 个数据字节、把 `ctx->size` 置 0 再调用）在整个输入上：body、剩余字节、错误、要更多字节都相同；`lim = NGX_MAX_OFF_T_VALUE / 16` |
| `BridgeHeaders.headers_bridge` | `NgxHeaders.ngx_headers` | `SpecHeader.parse`（`Verif_header.body_ngx_http_parse_header_line`） | `ngx_http_process_request_headers` 的循环（`underscores_in_headers off`、`ignore_invalid_headers on`，无 upstream）：字段名与值的字节（`header_name_start .. header_name_end`、`header_start .. header_end`）、丢掉 `invalid_header` 的行、剩余字节、错误都相同 |
| `BridgeHost.validate_host_bridge` | `NgxReq.validate_host` | `SpecHost.host_model`（`Verif_host.body_ngx_http_validate_host`） | 任意字节串：fv-http 接受当且仅当 C 返回 `NGX_OK` |
| `BridgePrh.prh_bridge`、`BridgePrh.ngx_req_prh` | `NgxReq.ngx_req` 在 `handle_all` 与读体之间的检查链（`BridgePrh.fv_prh`） | `SpecPrhHeader.spec_process_request_header`（`Verif_prh_header.body_ngx_http_process_request_header`） | `ngx_http_process_request_header`：对请求行给出的方法与版本、头部处理函数留下的 Host / Content-Length / Transfer-Encoding，fv-http 拒绝当且仅当 C 返回 `NGX_ERROR`；接受时 fv-http 读体的方式（chunked、定长、无体）就是 C 留在 `r->headers_in` 里的 `chunked` 与 `content_length_n`。`ngx_req_prh` 说明 `ngx_req` 正是按这条检查链决定的 |

五组定理都不依赖任何公理（`Print Assumptions` 为 `Closed under the global context`）。

`reqline_bridge` 这次多给出一项：C 留下的方法码 `r->method` 是方法字节的 `ReqLineStep.mval`。`prh_bridge` 用的方法码就是它，版本是 `1000 + minor`（`BridgePrh.reqline_major`：HTTP/0.9 之外主版本号只能是 1），所以两条定理接得上。`prh_bridge` 的前提是 fv-http 建模的默认配置（`allow_connect` 关），以及 `ngx_http_set_virtual_server` 被调用时成功（只在请求行和 Host 都没给出主机时调用，默认配置下取默认 server；fv-http 不建虚拟主机）。

`SpecPrhHeader.v` 用 CompCert 的机器整数（`Integers.Byte`、`Int64.max_signed`），所以 `bridge/compcert/` 原样带上 CompCert 3.18 的 `lib/Coqlib.v`、`lib/Zbits.v`、`lib/Integers.v`（LGPL-2.1 或更高版本，另有 INRIA 非商业许可，见文件头；哈希在 `bridge/compcert/MANIFEST.sha256`），逻辑路径与 fv-nginx 的 VST 证明里相同（`compcert.lib`）。`Integers.v` 引用的 `Archi` 只用到 `ptr64`，`bridge/compcert/Archi.v` 是只含这一项的替身（取 x86_64 的值），`Byte` 与 `Int64` 不依赖它。

fv-nginx 一侧这条合同有一处要注意：它的审计结果（`build-status.tsv`）记着依赖一个未证明的 `Parameter`，`Verif_hash_find.base_aligned8`（来自它调用的 `ngx_http_set_virtual_server` 所用的 `ngx_hash_find` 证明，说散列表基址按 8 字节对齐）。这是 fv-nginx 的可信基，不是桥接引入的；桥接定理本身没有公理。

fv-nginx 一侧的模型原样复制在 `bridge/nginx/`，`bridge/nginx/MANIFEST.sha256` 记下它们的哈希；它们来自 fv-nginx 的 `results/ngx_http_parse_request_line-proof-1.31.10`、`ngx_http_parse_chunked-proof`、`ngx_http_parse_header_line-proof-1.31.9`、`ngx_http_validate_host-proof`、`ngx_http_process_request_header-proof`（这几个结果的 `targets` 都含 1.31.10；`ngx_http_parse.c` 在 1.31.9 与 1.31.10 之间没有变化）。fv-nginx 更新这些文件时，按哈希核对后再复制。

请求行分几次读到、或被挪到更大的缓冲区时，fv-nginx 的 `SpecProcessLine.reach_parse` 说明结果与一次读完整行相同，所以 `reqline_bridge` 也覆盖调用方。chunked 和头部行的调用方按「一个缓冲区装下全部输入」建模；跨缓冲区续读没有证明。

## 找到并改掉的两处模型错误

做桥接前先用抽取出来的两组模型跑了差分测试（`bridge/difftest/`，随机生成请求行、主机、头部行、chunked 输入，各数十万次），找到两处 fv-http 模型与 C 不一致；改掉之后差分测试不再有分歧，上面的定理也是在改过的模型上证的。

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

- `ngx_http_process_connection`、unique header 检查和 1xx 处理：fv-nginx 有前两项的 VST 结果（`ngx_http_process_connection-proof`、`ngx_http_process_unique_header_line-proof`），但它们的合同直接讲 `r->headers_in` 里的指针与标志，没有像 `SpecPrhHeader` 那样的纯函数模型可以比较，这次没有接。`NgxReq.handle_all` 与这两个处理函数之间仍是人工核对（再加上 `validation/nginx-h2h3/` 在 HTTP/2、HTTP/3 上对同一批处理函数的实测）。
- chunked 与头部行跨缓冲区续读（见上）。
- 实现上限（缓冲区大小、`max_headers`、`client_max_body_size`）照旧不在模型里。

## 构建

`nix develop -c dune build` 会一起编译 `bridge/`（`bridge/theories/ReqLineStep.v` 最慢，约两分钟；内存紧张时加 `-j1`）。差分测试：`nix develop -c dune exec bridge/difftest/diff.exe -- SEED N`。
