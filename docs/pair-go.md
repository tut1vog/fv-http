# Go（ReverseProxy、Caddy、Traefik）在组合里：请求走私与响应错位

`theories/GoReq.v`、`theories/GoPair.v`、`theories/GoResp.v`。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh` 的 Go 一组）。Go 一侧是**读源码得出的模型**，不是代码级证明，也还没有差分实测（见 `docs/go-profile.md`）；在这些模型之上，下面的定理是严格证明。

## Go 写给上游的请求：`go_fwd`

`httputil.ReverseProxy` 把读到的请求交给 `http.Transport`，由 `Request.write` 写出：

- 请求行：方法、`URL.RequestURI()`、`HTTP/1.1`；
- Host（不合法时写空）；
- 分帧字段**只由** `ContentLength`/`TransferEncoding` 决定，不看头部 map：来的是 chunked 就写 `Transfer-Encoding: chunked`，有 n>0 字节写 `Content-Length: n`，空的 POST/PUT/PATCH 写 `Content-Length: 0`；
- 其余字段：去掉逐跳字段和 Connection 列出的名字，去掉 Host、User-Agent、Content-Length、Transfer-Encoding、Trailer 和不是 token 的名字；
- 内容：按长度原样写，或每次读一块写一个 chunk，trailer 不转发。

`go_fwd_is_qser`：只要 `go_fwd_ok` 成立，Go 写出的就是一次 `qser` 写出（`NgxTomcat.qw_ok_vis`）。`go_front_ok`：Go 对它读到的任何请求（`GoReq`）转发出去的写出都在 `NgxTomcat.qw_ok_vis` 里，所以后端的忠实性只需在这个类上证一次。

## 请求方向的配对定理（`GoPair.v`）

| 前端 → 后端 | 定理 |
| --- | --- |
| Go → 任何 RFC profile | `pair_go_rfc` |
| Go → nginx / HAProxy / Tomcat 类 / Envoy 类 / Go 类 | `pair_go_ngx`、`pair_go_hap`、`pair_go_tomcat`、`pair_go_env`、`pair_go_go` |
| nginx / HAProxy / Pingora / Envoy → Go | `pair_ngx_go`、`pair_hap_go`、`pair_pg_go`、`pair_env_go` |
| 升级（101 之后才双向拷贝） | `pair_go_ws_rfc`、`pair_go_ws_go`、`pair_ngx_ws_go` |

每条都说：后端读出的请求，逐个位置就是前端转发的请求的一个前缀，没有多出来的。

## 响应方向的配对定理（`GoResp.v`）

`go_rd rd`：读者 `rd` 读出的每个响应都是 `GResp` 的一个读法。`go_rfaithful`：这样的读者对任何 `rw_ok` 写出要么拒绝、要么读出写出的状态码和内容并停在边界。

| 前端 → 后端 | 定理 |
| --- | --- |
| Go → nginx / HAProxy / Tomcat 类 / Envoy 类 / Go 类 | `rpair_go_ngx`、`rpair_go_hap`、`rpair_go_tomcat`、`rpair_go_env`、`rpair_go_go` |
| nginx / HAProxy / Pingora → Go | `rpair_ngx_go`、`rpair_hap_go`、`rpair_pg_go` |

每条都说：前端为第 i 个转发的请求读到的响应，就是后端对第 i 个请求的回答。Go 作后端的前提 `go_ok`：处理函数至少写够它声明的 Content-Length，且自己不设分帧字段。

## 证不出的地方：见证

- `go_raw_te_smuggles`：Director 直接往 `req.Header["transfer-encoding"]` 写小写键，绕过规范化和 RQ:100 的排除，Go 同时写出自己的 `Content-Length` 和原样的 `transfer-encoding: chunked`；按 TE 优先读的后端（RFC 宽松收方，或 Go 自己，G5）读出第二个请求 `GET /admin`。这是 WAF/中间件插件里常见的写法错误，`go_fwd_ok` 的 `set_ok` 条件就是把它排除的。
- G4、G5、G8（`docs/go-profile.md`）：Go 作后端时，前端如果原样转发 HTTP/1.0+TE、TE+CL 或带体的 CONNECT，边界会分歧；上面的定理里前端都不会这样写，换一个会这样写的前端就不在覆盖内。
- `go_r1`：上游写 `Content-Length : 5` 时 Go 读到关闭；只会吞，不会错位。
