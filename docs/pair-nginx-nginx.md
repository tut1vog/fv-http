# nginx 串联 nginx：请求走私（细化版）

`theories/NgxNgx.v`。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh`）。

## 和 PR 86 的区别

`Pair.pair_ngx_ngx`（PR 86）和 `ReqFwdDev.pair_dev_ngx_ngx` 已经证过 nginx 自己串联自己，但那一版：

- 前端只有一种写法（`Pair.ngx_fwd`，不带任何 `proxy_set_header`）；
- 后端把整条连接当作一个字符串一次读完（`be_stream`），读的边界、提前回应、隧道都表达不出来；
- 证不出来的配置没有给见证。

这次两端都还是 nginx 1.31.10 的代码级模型（前端 `ngx_http_proxy_create_request`，后端 `NgxReq.ngx_req`，它经 `implementations/nginx/bridge/` 连到 `implementations/nginx/proofs` 的 VST 证明），细化的是配置、读的粒度、提前回应、隧道这几层。

## 结论

| 情况 | 结论 | 定理 |
| --- | --- | --- |
| 默认配置（`Connection: close`） | **无走私** | `pair_ngx_ngx_x`、`pair_ngx_ngx_reads` |
| keep-alive（`proxy_set_header Connection ""` + upstream `keepalive`） | **无走私** | 同上（空值的头不发送） |
| 任意不碰 `Host` / `Content-Length` / `Transfer-Encoding` 的 `proxy_set_header`（值里可以有 CTL） | **无走私** | 同上，`NgxTomcat.set_ok` |
| 字段值带 CTL、target 含 RFC 3986 之外的字节（`slash_safe`：`/` 加上不含 SP、HTAB、CR、LF 的字节） | **无走私** | 同上，类 `ngx_front_x` 包含 `ReqFwdDev` 的两条放宽 |
| 任意读切分 | **无走私** | `pair_ngx_ngx_reads` |
| 后端 nginx 先回应、不读体就关连接（关闭请求缓冲时 `r->reading_body`） | **无走私** | `pair_ngx_ngx_reads`（`early` 任取） |
| 前端 `proxy_request_buffering off`，收到提前回应后停止写体并关连接 | **无走私** | `pair_ngx_ngx_reads`（`tail_ok`） |
| WebSocket 配置（`Upgrade $http_upgrade`、`Connection "upgrade"`），任意读切分 | **无走私**：后端读到前缀，隧道就是前端当隧道转的字节 | `pair_ngx_ws_ngx` |
| `proxy_set_header Content-Length` 设成不等于体长的值 | keep-alive 下**有走私见证**；默认配置下后端读完这条就关，体不会被当成请求 | `ngx_ngx_set_cl_smuggles` |
| `proxy_set_header Transfer-Encoding chunked`（单独设） | **后端拒绝**（CL 与 TE 并存，400） | `ngx_ngx_set_te_refused` |
| 同上再加 `proxy_set_header Content-Length ""` | **有走私见证**：体按 chunked 读，`0\r\n\r\n` 之后的字节成了第二条请求 | `ngx_ngx_set_te_smuggles` |
| `proxy_pass http://b$uri`（或别的带 `$uri` 的变量写法） | **有走私见证**，默认配置下也成立 | `ngx_ngx_uri_var_smuggles` |
| keep-alive 配置，上游应用对不带 `Upgrade` 的请求回 101，客户端带了 `Upgrade` | **有走私见证**；默认配置下没有（后端读完就关） | `ngx_ngx_ka_101_smuggles` |

「无走私」的形状和 `Pair.v` 一样：后端交给应用的请求序列是前端转发序列的**前缀**，每个位置的方法、target、内容都相同。

## 证明的关键一步：解析器不往后看

`ngx_req_ext`：nginx 的请求解析器（请求行 `ngx_reqline`、头部 `ngx_headers`、chunked `ngx_chunked`、按 Content-Length 取体）接受一段缓冲区时，在它后面接任何字节，结果都是同一条请求，剩余部分只是多接了那些字节。四个状态机各证一条（`rrun_ext`、`hrun_ext`、`ngx_run_ext`，以及 CL 分支的 `firstn`/`skipn`），再拼起来。

由它直接得到两件事：

1. **读切分不影响结果。** nginx 读请求是把每次读到的字节接在缓冲区后面，再从请求开头解析（`ngx_http_read_request_header`、`ngx_http_alloc_large_header_buffer` 保留半条请求；一条请求处理完，已经读进来的后续字节留在 `hc->busy` 里给下一条，`ngx_http_set_keepalive`），不会丢字节。模型 `ngx_rd` 就是这个读循环。缓冲区只是整条连接的前缀，所以 nginx 在缓冲区上接受的请求，就是它在整条连接上接受的那条（`ngx_req_ext`），而整条连接上那条就是前端写的那条（`ReqFwdDev.faithful_dev_ngx`）。
2. **截断的请求不会被接受**（`ngx_req_cut`）。前端写了一半就停的请求是某个完整写出的严格前缀；nginx 若接受它，就会以非空的剩余接受完整写出，和 faithful 矛盾。

`ngx_rd_prefix` 把这些合成一条：对任何 nginx 在其上 faithful 的写出类、任何读切分、任何「哪些请求提前回应后关闭」的选择、两端一致的切隧道判定，以及末尾可选的一条截断请求，后端交出的都是前缀，隧道（如果切了）就是前端当隧道发的字节。

## 配置

前端是 `NgxTomcat.ngx_fwd_set`：`Pair.ngx_fwd` 前面加若干 `proxy_set_header` 行。这里的类 `ngx_front_x` 要求：

- 加的头不是 `Host`、`Content-Length`、`Transfer-Encoding`（`set_ok`）；`Host` 的值是单独的参数 `hostv`，`proxy_set_header Host $host` 就是选它；
- 请求行和客户端字段满足 `ReqFwdDev` 的放宽条件：字段值可以带 CTL（NUL、CR、LF 除外），target 可以是严格写法，也可以是 `slash_safe` 的不透明串（后端把它当一个词，`ReqFwdDev.ngx_req_twin`）。

`ngx_front_x_wider`、`ngx_front_dev_x`、`ngx_front_set_x`：PR 86 的 `Pair.ngx_front`、`ReqFwdDev.ngx_front_dev`、`NgxTomcat.ngx_front_set` 都在这个类里，所以旧定理是新定理的特例。`cfg_default`、`cfg_keepalive`、`cfg_ws` 是三种常见配置对应的 `set_ok` 实例。

## 提前回应

两种都在 `pair_ngx_ngx_reads` 里：

- **后端先回应。** nginx 在没读体时就结束请求，要么调用 `ngx_http_discard_request_body` 按分帧把体读掉丢弃（和正常读体一样，停在边界），要么在不缓冲读体的过程中结束（`r->reading_body`），这时 `ngx_http_finalize_connection` 置 `r->keepalive = 0` 并关闭连接。读循环里的 `early` 参数选出哪些请求走后一种，定理对任意 `early` 成立。
- **前端停止写体。** `proxy_request_buffering off` 时前端收到最终回应后可能不再写体，但只有 `u->request_body_sent` 时才把上游连接放回 keepalive 池（`ngx_http_upstream_free_keepalive_peer`），所以被截断的请求一定是这条连接上的最后一条。`tail_ok` 就是这条截断的请求。

nginx 把客户端的 `Expect` 去掉（`ngx_req_hidden`），自己回 `100 Continue`，所以 `Expect.abort_then_reuse_desyncs` 那种形状经过 nginx 不会出现。

## WebSocket

后端 nginx 切隧道时，把已经读进 `r->header_in`、在这条请求之后的字节交给隧道（`ngx_http_upstream_process_upgraded` 里 `header_in->last > header_in->pos` 的分支），不像 Node.js 那样丢掉（Node 的 D16）。所以在任何读切分下，隧道都从边界开始：读循环在切换处返回 `r ++ concat reads`。

切换判定：nginx 在上游回 101 **且自己收到的请求带 `Upgrade`** 时才切（`ngx_http_proxy_process_status_line` 里 `if (r->headers_in.upgrade) u->upgrade = 1`）；回了 101 但不切时置 `u->keepalive = 0`，关掉上游连接。WebSocket 配置下前端转发的 `Upgrade` 正是客户端的，所以两端在同样的请求上切换；不切的那一端（两端都不切）前端关连接，之后没有字节。`pair_ngx_ws_ngx` 对任意 `status` 函数成立。

## 证不出来的地方

每条都是对模型的计算，**没有在真实的两台 nginx 上复现**。

**改分帧头。** `set_ok` 不能去掉 `Content-Length`、`Transfer-Encoding`：

- `ngx_ngx_set_cl_smuggles`：`proxy_set_header Content-Length 0` 替换了 `$proxy_internal_body_length`，体照样发出。keep-alive 配置下后端把体（一条完整的 `GET /admin`）读成第二条请求。默认配置下同一个头部节里有 `Connection: close`，后端读完 `POST /p` 就关连接，体不会被当成请求。
- `ngx_ngx_set_te_refused`：单独加 `Transfer-Encoding: chunked` 时 nginx 仍写 `Content-Length`，后端 nginx 拒绝两者并存的请求。这一条后端是 nginx 才安全，换成按 RFC「TE 优先」读的后端就不一定了。
- `ngx_ngx_set_te_smuggles`：再加 `proxy_set_header Content-Length ""` 去掉 CL 后，体原样发出却标着 chunked，体以 `0\r\n\r\n` 开头时后面的字节成了新请求。

**`proxy_pass` 里用 `$uri`。** 带变量的 `proxy_pass` 把求值后的 URI 原样写到请求行上（`ngx_http_proxy_create_key` 的 `plcf->proxy_lengths` 分支，不转义），而 `$uri` 是解码、规范化后的路径（`NgxUri.ngx_norm`，只拒绝 `%00`）。客户端的 target 里写 `%0D%0A`，转发的请求行里就有 CR LF。`ngx_ngx_uri_var_smuggles` 依次算出：前端接受客户端请求；`ngx_norm` 解出带 CR LF 的路径；这个路径不是 `slash_safe`；后端读出 `GET /a` 和 `GET /admin` 两条。默认配置也挡不住，因为 nginx 写的 `Connection: close` 落在注入的第二条请求里。不带变量、带 URI 部分的 `proxy_pass` 会转义（`NgxUri.ngx_escape_safe`），不受影响。同样的问题也出现在 `proxy_set_header X-... $uri` 这类把 `$uri` 放进头部值的写法上（值里有 CR LF，不满足 `field_ok_ctl`），这里没有单独算。

**keep-alive 配置 + 不带 `Upgrade` 的 101。** 前端是否切隧道看客户端请求有没有 `Upgrade`，而 keep-alive 配置会把 `Upgrade` 去掉（`ngx_req_hidden`），后端收到的请求里没有。如果后端的上游应用对这类请求回 101（客户端能控制状态码的接口，就是已知的 WebSocket 走私场景），后端不切隧道、把 101 转回前端，连接保持；前端却切了隧道，把客户端之后的字节原样发给后端，后端把它们读成请求。`ngx_ngx_ka_101_smuggles` 算出这一点，并说明默认配置下（请求带 `Connection: close`）后端读完就关，不会出现。规避办法是在需要 WebSocket 的 location 用 WebSocket 配置（转发 `Upgrade`），其余 location 不让上游对普通请求回 101，或不开上游 keep-alive。

## 范围

- 只做了 HTTP/1.1。H2 端到端（前端用 H2 收、H1 发）没有做。
- 只做了请求方向。响应方向（前端 nginx 读后端 nginx 的响应）在 `NgxFwd`、`NgxRespAgree` 里另有结论，这里没有和读循环合起来。
- `hostv` 要求是合法的 `Host` 值；`proxy_set_header Host $http_host` 这类把客户端原值转过去的写法，若值不合法，后端会拒绝，不会走私，但这一点没有写成定理。
- `proxy_http_version 1.0` 没有建模（1.31.10 的默认是 1.1）。
- 读循环只证了安全方向（交出的是前缀）。「读切分不同，交出的请求条数也完全相同」要求解析器的错误结果也不往后看，chunked 状态机在缓冲区末尾的 `size_cap` 检查让这一点需要额外的不变式，没有做。
- target 里有 SP、HTAB、CR、LF 的写法不在类里；正常的 `proxy_pass`（不带变量）不会写出这样的 target（不带 URI 部分时原样转发 nginx 收到的 target，带 URI 部分时转义），上面 `$uri` 的见证说明带变量时会。
