# nginx 与 Apache Tomcat 组合：请求走私

`theories/NgxTomcat.v`。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh`，新增 20 条）。

## 先说清楚证明建立在什么上

nginx 一侧是代码级的：`Pair.ngx_fwd` 是 `ngx_http_proxy_create_request` 的模型，nginx 读请求的模型经 `bridge/` 连到 fv-nginx 的 VST 证明。

**Tomcat 一侧不是。** Tomcat 是 Java 写的，没有像 VST 那样能把 Java 代码接到 Rocq 的工具链，仓库里也没有 Tomcat 解析器的函数模型。这里用的是 `TomcatProfile.v` 的 profile：每个决策点的取值是读 Tomcat 11.0.30 源码定的，再在真实 Tomcat 上用约 2300 个报文比对过（`docs/tomcat-profile.md`），没有发现「两边都接受却切出不同请求」的报文。所以：

- 下面的定理对「按 `tomcat_profile` 加 D1、D2 读请求的 Tomcat」成立，是严格证明；
- 这个模型和真实 Tomcat 是否一致，靠的是读源码和实测，**没有证明**。profile 漏掉的偏差，这里的定理覆盖不到。

## Tomcat 模型

Tomcat 读一条请求，用的是 `XReqLine.XReq tomcat_rldev tomcat_profile`（文件里叫 `TcReq`）：`tomcat_profile` 的 RFC 选择（裸 LF、宽松请求行、obs-fold 展开、CL 与 TE 并存时按 chunked 读并关闭连接等），加上两条请求行偏差 D1（请求行前的单独 CR 被跳过）和 D2（HTTP/0.9）。

**Tomcat 后端** `tomcat_be` 是一个类：凡是只接受 `TcReq` 允许的读法、读完一条请求后要么在边界接着读、要么关闭连接的函数都算。这个类故意放得很宽，下面这些都落在里面：

| Tomcat 行为 | 为什么在类里 |
| --- | --- |
| 所有限制（`Schema.tomcat_limits`：505、417、Host 语法、Catalina 的 URI 检查、chunk-size 位数、头部大小等） | 只会多拒绝 |
| D3（HTTP/1.0 absolute-form 用 target 的主机覆盖 Host） | 只多接受 HTTP/1.0 请求，nginx 只写 HTTP/1.1 |
| D4 与 G5（请求体懒读：应用不读体就先回应，之后吞掉体，超过 `maxSwallowSize` 就关闭） | 就是「边界处接着读，或关闭」；`tomcat_be_eclose` 说明 `Expect.be_eclose` 在类里 |
| `maxKeepAliveRequests`、`Connection: close`、出错 | 关闭 |

`tomcat_be_spec`：profile 的可执行读法本身在类里，所以下面的见证不是随便找的函数。

## 结论

| 组合 / 配置 | 结论 | 定理 |
| --- | --- | --- |
| nginx → Tomcat，默认配置 | **无走私** | `pair_ngx_tomcat` |
| nginx → Tomcat，keep-alive（`proxy_set_header Connection ""` + upstream `keepalive`） | **无走私** | `pair_ngx_tomcat`（空值的头不发送，与默认相同） |
| nginx → Tomcat，任意不碰 `Content-Length` / `Transfer-Encoding` 的 `proxy_set_header`（如 `Connection: close`、`X-Forwarded-For`） | **无走私** | `pair_ngx_tomcat`，`set_ok_close` |
| nginx → Tomcat，WebSocket（`Upgrade $http_upgrade`、`Connection "upgrade"`） | **无走私**：Tomcat 读到的是转发请求的前缀；若切到隧道，隧道字节就是 nginx 当隧道转的字节（或为空） | `pair_ngx_ws_tomcat`，`set_ok_ws` |
| nginx → Tomcat，`proxy_request_buffering off` 且 Tomcat 提前回应，nginx 没写完请求体 | **无走私**（nginx 不复用这条连接） | `pair_ngx_tomcat_abort` |
| nginx → Tomcat，`proxy_set_header Content-Length` 设成不等于体长的值 | **有走私见证** | `ngx_set_cl_smuggles` |
| Tomcat 上的应用（网关 servlet）→ nginx | 写出的分帧与内容一致时**无走私**；不一致时**有走私见证** | `pair_tomcat_ngx`、`tomcat_app_cl_mismatch` |

「无走私」的形状与 `Pair.v` 相同：后端交给应用的请求序列是前端转发序列的**前缀**，逐个位置方法、target、内容都相同。

## 证明的关键一步

`xreq_write`：对 nginx 写出的任何请求（`qw_ok_ctl`：严格请求行，字段值里可以有 CTL），Tomcat 的偏差读法 `XReq tomcat_rldev` 退化成 profile 的 RFC 读法 `Req tomcat_profile`。原因：

- D1 要求开头是 CR；nginx 写出的第一个字节是方法的字符（`lead_none`）。
- D2 要求请求行是「方法 SP target」；nginx 写的是「方法 SP target SP HTTP/1.1」，把它拆成 D2 的形状，target 里就得含 SP，而 `request-target` 不含 SP。

之后用 `Ambiguity.req_unique`（同一输入上，任意两个 profile 若都接受，读出的请求相同、剩余相同）对上 `qser_roundtrip_ctl`，得到 `tomcat_faithful`，再接 `Expect.be_stream_prefix_close` 得到整条连接上的结论。

`xreq_write` 对任意 profile、任意只含 `Http09` 的请求行偏差集合都成立，不依赖 Tomcat 的具体取值。

## Tomcat 的偏差逐条

| 偏差 | 会不会挪边界 | nginx → Tomcat |
| --- | --- | --- |
| D1 请求行前的单独 CR | 会挪请求的起点：`tc_d1_witness`（Tomcat 读出一个请求头，任何 RFC profile 都读不出） | 不出现：`xreq_write` |
| D2 HTTP/0.9 | 会让请求在请求行处结束：`tc_d2_witness`（Tomcat 读成一条完整请求并关闭，任何 RFC profile 都不接受） | 不出现：`xreq_write` |
| D3 HTTP/1.0 absolute-form 覆盖 Host | 不挪边界，只改接受与否 | 不出现：nginx 写 HTTP/1.1 |
| D4 `OPTIONS *` 先回应后读体，体格式错就关闭 | 不挪边界（关闭不会多切出请求） | 在 `tomcat_be` 类里；nginx 写的体格式总是对的 |
| RFC 选择：裸 LF、宽松请求行、obs-fold、TE+CL 按 chunked 并关闭 | 不挪边界（`req_unique`） | nginx 本来也不写这些 |

## WebSocket 配置

nginx 在上游回 101 且客户端请求带 `Upgrade` 时才切到隧道；回了 101 但不切隧道时，它把 `u->keepalive` 置 0，关掉这条上游连接（`ngx_http_proxy_module.c` 处理状态行的 `NGX_HTTP_SWITCHING_PROTOCOLS` 分支）。两种情况下，这条请求之后连接上都不再有 HTTP 请求，所以 nginx 写出的字节就是 `Tunnel.fwd_conn ftun_rfc`，隧道内容是客户端的字节或空。

Tomcat 只在应用（WebSocket 端点或 `HttpServletRequest.upgrade`）回 101 时切换。没有端点时它照常回 404 等，接着读下一条请求，这对应 `status ≠ 101`。切换时，Tomcat 把已经读进缓冲、在这条请求之后的字节交给升级处理器（`AbstractProtocol` 里的 `wrapper.unRead(processor.getLeftoverInput())`），不会像 Node.js 那样丢掉（Node 的 D16）。所以 Tomcat 的隧道从边界开始，就是模型里的 `be_ustream`。

`pair_ngx_ws_tomcat` 对**任意** `status` 函数成立，也就是不管应用对哪些请求回 101。`tunnel_agree_close` 是 `Tunnel.tunnel_agree` 加上「后端可以关闭」后的版本。

和 nginx + Node 不同，这里没有读切分的问题：Tomcat 的 `Http11InputBuffer.nextRequest` 把上一条请求之后的剩余字节挪到缓冲区开头继续用，一次读里有多少条请求都不丢。这一点来自读源码，模型里没有单独的读循环。

## 提前回应

`proxy_request_buffering off` 时，nginx 可能在请求体没写完时就收到 Tomcat 的最终响应，然后停止写体。nginx 只在 `u->request_body_sent` 时把上游连接放回 keepalive 池（`ngx_http_upstream_keepalive_module.c`，`ngx_http_upstream_free_keepalive_peer`），所以被截断的请求一定是这条连接上的最后一条。`pair_ngx_tomcat_abort`：Tomcat 读到的是完整请求的前缀。

这一条是对 `be_spec tomcat_profile`（profile 的 RFC 读法）证的，没有推广到整个 `tomcat_be` 类：截断后的字节不是「一条完整写出 + 剩余」的形状，`xreq_write` 用不上。D1、D2 在截断的字节上同样不会触发（开头是方法字符，请求行完整时带版本），但这一点没有写成定理。

nginx 把客户端的 `Expect` 去掉（`ngx_req_hidden`，`ngx_set_drops_expect`），自己回 `100 Continue`，所以 `Expect.abort_then_reuse_desyncs` 那种「只发了带 Expect 的头、没发体就复用连接」的形状经 nginx 不会出现。

## 证不出来的地方：配置里写了分帧头

`set_ok` 要求 `proxy_set_header` 的名字不是 `Host`、`Content-Length`、`Transfer-Encoding`（`Host` 的值另由 `hostv` 参数表示，`proxy_set_header Host $host` 就是选它）。这个条件不能去掉：

`ngx_set_cl_smuggles`：`proxy_set_header Content-Length 0` 会替换掉默认的 `$proxy_internal_body_length`，而 nginx 仍然转发请求体（`proxy_pass_request_body on`）。客户端发一个 `POST /p`，体是一条完整的 `GET /admin` 请求；Tomcat 按 `Content-Length: 0` 读完 `POST /p`，把体当作第二条请求，应用看到 `GET /admin`，nginx 从没转发过它。`ngx_set_cl_tomcat` 说明这个读法在 `tomcat_be` 类里。

这个见证是模型层的计算，没有在真实的 nginx 和 Tomcat 上复现。

## Tomcat 在前

Tomcat 不是代理。「Tomcat 在前」实际是 Tomcat 上的应用（网关 servlet）用 HTTP 客户端把请求转发给 nginx。分帧对不对取决于应用和它用的客户端：

- `pair_tomcat_ngx`：写出的请求属于 `qw_ok_ctl`（`Content-Length` 等于内容长度，或只有 `Transfer-Encoding: chunked`）时，nginx 读出的是写出序列的前缀。
- `tomcat_app_cl_mismatch`：应用照抄客户端的 `Content-Length`、却改了内容（或反过来）时，nginx 按头部切，把多出来的字节读成第二条请求。

这一方向没有 Tomcat 特有的内容，结论只看应用写出的字节。

## 范围

- Tomcat 一侧是 profile 模型，见开头。
- nginx 转发的 target 限于严格写法（`ngx_front_ctl`）。`ReqFwdDev` 里 nginx 还会转发 `slash_safe` 一类 target（含 `{`、`|` 等）；Tomcat 默认拒绝这些字节（限制），但 `relaxedPathChars`/`relaxedQueryChars` 打开后会接受，这时需要「Tomcat 把 target 当不透明的词」的引理，现在没有。
- 响应方向（nginx 读 Tomcat 的响应）没有做：nginx 读响应的一侧有 `NgxRespAgree`，但 Tomcat 写响应没有模型。
- h2c 升级（`Upgrade: h2c`）默认 Connector 不开；开了以后它是一种隧道，`pair_ngx_ws_tomcat` 保证双方对边界一致，但隧道里的 HTTP/2 请求本来就不经过 nginx 的检查，那是访问控制问题，不在这里的走私定义内。
- 没有建模 CONNECT（nginx 不转发 CONNECT，Tomcat 回 501）。
