# Envoy 在组合里：请求走私

`theories/EnvoyReq.v`（Envoy 作接收方）和 `theories/EnvoyPair.v`（Envoy 作前端时写给上游的请求，以及 Envoy 在前、在后的配对）。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh` 的 Envoy 一组，共 34 条）。

## 先说清楚证明建立在什么上

**Envoy 一侧不是代码级证明。** Envoy 的 H1 codec 是 C++，叠在 QUICHE 的 `BalsaFrame`（C++）上；C++ 没有像 VST（nginx）、Aeneas（HAProxy、httparse）那样到 Rocq 的通道，仓库里也没有 Envoy 的函数模型。这里和 Tomcat 一样：

- Envoy 读请求的方式是 `docs/envoy-profile.md` 的 profile `envoy_profile` 加上那里登记的七条偏差 D1–D7。profile 的取值来自读源码和对真实 Envoy 约 2300 个报文的实测，**没有证明**模型等于 Envoy；
- Envoy 写给上游的请求 `env_fwd` 是读 v1.40.2 源码写出的（下面逐条给出处），同样没有和 Envoy 的代码连起来；
- 在这两个模型之上，下面的定理是严格证明。profile 漏掉的偏差、写法模型和真实 Envoy 的出入，这些定理都覆盖不到。

源码位置（tag v1.40.2）：CI = `source/common/http/http1/codec_impl.cc`，CU = `source/common/http/conn_manager_utility.cc`，CM = `source/common/http/conn_manager_impl.cc`，CP = `source/common/http/http1/conn_pool.cc`，UR = `source/common/router/upstream_request.cc`。

## Envoy 读请求：`EnvReq`

`EnvReq` 是 `XReqLine.XReq` 的 Envoy 版本，profile 用 `envoy_profile`，偏差全部打开：

| 偏差 | 在模型里的位置 |
| --- | --- |
| D1 请求行前的单独 CR | `XLead` 的 `SkipBareCr`（`Schema.envoy_lead_dev`） |
| D2 chunk 数据后的多余字节 | `EChunked` 的 `EC_chunk`：数据后到 LF 之前可以有任意不含 LF 的字节 |
| D3 字段值里单独的 CR | `XFields` + `envoy_hdev` 的 `strip_lone_cr` |
| D4 obs-fold 并入后保留 HTAB/SP | `XFields` + `envoy_hdev` 的 `fold_keeps_ws` |
| D5 chunk 扩展为空或缺分号 | `EChunked` 用 `chunk_ext_ok envoy_cdev` |
| D6 重复 Host | `EnvReq` 不要 `host_ok` |
| D7 target 字节比 RFC 宽 | `TargetExtraBytes`（`Schema.envoy_reqline_dev`） |

trailer 按字段读（同样带 D3、D4），读完丢掉：Envoy 默认不转发 trailer（`enable_trailers` 关）。

**Envoy 后端** `envoy_be` 是一个类：凡是只接受 `EnvReq` 允许的读法，读完一条请求后要么在边界接着读、要么关闭连接的函数都算。限制（`Schema.envoy_limits`：版本 426、方法白名单、TE 与 CL 并存、chunk-size 溢出、头部大小等）只会多拒绝，都在类里；提前回应后 Envoy 重置这个流、关闭连接，`envoy_be_close` 说明「对任意请求选择关闭」仍在类里。

`EnvoyReq.v` 里有：

- `env_body_te_cl`、`env_body_cl_dup`、`env_body_te_chunked`：对**所有**输入，Envoy 的体读法拒绝 TE 与 CL 并存、两段 Content-Length、非 chunked 的编码。
- D1–D7 每条一个见证（`env_d1_witness` … `env_d7_witness`）。D1、D2、D3 是会挪边界的：D1 让 Envoy 读出一个请求头而任何 RFC profile 读不出；D2、D3 的见证说明 Envoy 接受、而**任何** profile 都不接受（D3 的例子里 Envoy 读出的内容是 12 字节，因为 `Content-Length: 1\r2` 去掉 CR 后是 12）。D4–D7 只改字段语义或接受与否。

## 证明的关键一步：`env_write`

对任何「中间件写出的请求」（`NgxTomcat.qw_ok_vis`：方法、版本按严格写法，target 是任意可见 ASCII，字段值里可以有 CTL，内容按 Content-Length 或 chunked 写），Envoy 读出的方法、target、字段节、内容都和写出的一模一样，并且停在写出的边界上。原因是这些写法上偏差都不触发：

- D1 要求开头是 CR，写出的第一个字节是方法字符；
- D2 要求数据后有多余字节，写出的是数据后紧跟 CRLF（`env_chunked_write`）；
- D3、D4 要求值里有单独 CR 或折行，写出的字段行是「名字: 值 CRLF」，值里没有 CR、LF（`env_fields_write`）；
- D5 要求扩展不合 `chunk-ext`，写出的 chunk 行是纯十六进制；
- D6、D7 只多接受，不挪边界；请求行只有一种切法（`NgxTomcat.xrl_write`）。

于是 `envoy_faithful`：类里每个后端在这类写法上都是「读对或者关闭」，再接 `Expect.be_stream_prefix_close` 得到整条连接上的结论。

## Envoy 写给上游的请求：`env_fwd`

- 请求行：方法、Envoy 路由用的 `:path`（absolute-form 已改写成 path）、`HTTP/1.1`（`RequestEncoderImpl::encodeHeaders`，CI:445）。
- 字段：`:authority` 写成 Host，其他字段照 header map 写（`encodeHeadersBase`，CI:143）。之前 `mutateRequestHeaders`（CU:120）删掉 Connection、Upgrade、TE（非升级请求时）、Keep-Alive、Proxy-Connection、Transfer-Encoding。参数 `ns` 是另外删掉的（Envoy 自己回 100-continue 时删 Expect，CM:1634；`request_headers_to_remove`），`ex` 是加上的（x-forwarded-proto、x-request-id、`request_headers_to_add` 等）。
- 分帧（CI:173-231）：header map 里有 Content-Length 就保留，内容照原样跟在后面；否则，有内容要来时加 `transfer-encoding: chunked`，每个数据缓冲一个 chunk（`absl::Hex`，小写），以 `0\r\n\r\n` 结束；只有头的请求加 `content-length: 0`，除非方法不带体。升级请求从不 chunk 编码。

近似（都不挪分帧字段，也不改分帧字段的值列表）：Host 写在最前，加上的字段其次，保留的字段在后，分帧字段在最后；TE 整个删掉（Envoy 会保留 `trailers`）；不转发 trailer。

`env_fwd_is_qser`：Envoy 按 `EnvReq` 读到一条请求，并且可检查的条件 `env_fwd_ok` 成立时，它写出的是一个 `qw_ok_vis` 写法，方法、target（路由后的）、内容都和读到的一致。`env_fwd_ok` 要求：方法合文法、target 是可见 ASCII 并以 `/` 开头（或者是严格的 `request-target`）、不是 CONNECT、写出的字段合 `field_ok_ctl`、Host 恰好一个、加上的字段不是分帧字段（`NgxTomcat.set_ok`）、转发的 Content-Length 是一个十进制数。

## 结论

| 组合 / 配置 | 结论 | 定理 |
| --- | --- | --- |
| Envoy → 任何 RFC profile 的接收方 | **无走私** | `pair_env_rfc` |
| Envoy → nginx | **无走私** | `pair_env_ngx` |
| Envoy → HAProxy | **无走私** | `pair_env_hap` |
| Envoy → Tomcat（`NgxTomcat.tomcat_be` 类） | **无走私** | `pair_env_tomcat` |
| Envoy → Envoy（`envoy_be` 类） | **无走私** | `pair_env_env` |
| nginx → Envoy（不碰分帧头的 `proxy_set_header`，target 可以是任意可见 ASCII） | **无走私** | `pair_ngx_env` |
| HAProxy → Envoy（转发可见 ASCII 的 target） | **无走私** | `pair_hap_env` |
| Pingora → Envoy | **无走私** | `pair_pg_env` |
| nginx → Envoy，WebSocket 配置 | **无走私**：Envoy 读到的是转发请求的前缀；切到隧道时隧道字节就是 nginx 当隧道转的字节（或为空） | `pair_ngx_ws_env` |
| Envoy → RFC 接收方 / Envoy，WebSocket 与通用升级（默认运行时开关） | **无走私**，同上 | `pair_env_ws_rfc`、`pair_env_ws_env` |
| Envoy 在请求写完之前收到上游的最终响应 | **无走私**（Envoy 关掉这条上游连接） | `pair_env_abort` |
| Expect | Envoy 自己回 100-continue 并删掉 Expect，「发了头不发体就复用连接」的形状经 Envoy 不出现 | `env_drops_expect` |
| Envoy 作后端时的路由 | 逐条按自己的 Host 路由，看到的 Host 就是前端写的 | `env_reads_hosts` |
| Envoy 作前端时连接池按上游主机而不是 Host 共享，后端「按连接上第一条请求路由」 | **路由错位的见证** | `env_pool_first_routing` |
| `request_headers_to_add` 设 Content-Length | **有走私见证** | `env_set_cl_smuggles` |
| 关掉运行时开关 `http_pause_generic_upgrade_request_body`，通用升级（非 WebSocket）被拒 | **有走私见证** | `env_generic_upgrade_smuggles` |

「无走私」的形状与 `Pair.v` 相同：后端交给应用的请求序列是前端转发序列的**前缀**，逐个位置方法、target、内容都相同。

## 升级与隧道

WebSocket 升级请求的内容在上游回 101 之前被暂停（UR:426）；通用升级（`Upgrade` 不是 websocket）在运行时开关 `envoy.reloadable_features.http_pause_generic_upgrade_request_body` 打开时也一样。这个开关是 `RUNTIME_GUARD`，默认开（`source/common/runtime/runtime_features.cc:111`）。所以 Envoy 只在 101 之后当隧道转字节，就是 `Tunnel.ftun_rfc`；上游回了别的最终响应，请求还没写完，Envoy 关闭上游连接（CP:59，「response before request complete」）。`pair_env_ws_rfc`、`pair_env_ws_env` 对任意 `status` 函数成立，用的是 `NgxTomcat.tunnel_agree_close`。

关掉这个开关时，Envoy 写完通用升级请求就接着写客户端的负载（`Tunnel.ftun_on_request`）。`env_generic_upgrade_smuggles`：Envoy 写出 `GET /u`（`Connection: Upgrade`、`Upgrade: foo`），`env_fwd_ok` 成立；客户端的负载是一条 `GET /evil`；上游不认这个升级（回 426），RFC 接收方把负载读成第二条请求。Envoy 只转发了一条。

Envoy 作后端时，codec 把升级请求之后的字节交给升级流，隧道从边界开始，即 `be_ustream`。

## 提前回应与 Expect

`pair_env_abort`：Envoy 看到上游的最终响应时请求还没写完，就不再写，并关闭这条上游连接（CP:59）。被截断的请求一定是这条连接上的最后一条，RFC 接收方读到的是完整请求的前缀。这一条对 `be_spec q`（任意 RFC profile）证明；证明用的是 `Expect.abort_then_close` 推广到 `qw_ok_vis` 写法后的版本 `abort_then_close_on`。没有推广到 `envoy_be`、`tomcat_be` 这样的类：截断后的字节不是「完整写法 + 剩余」的形状，类的定义说不出它在前缀上读不出东西。

`proxy_100_continue` 默认关：Envoy 自己回 `100 Continue`，把 Expect 从转发的请求里删掉（CM:1634）。`env_drops_expect`：`ns` 里有 `expect` 时，写出的 Expect 值只剩 `ex` 里配置加上的。

## 路由

- **Envoy 在后**：Envoy 对每个流单独选路由（HCM 按流的 `:authority`）。`EnvReads` 是 Envoy 在一条连接上一条接一条读出的请求，`env_reads_hosts`：前端写的是 `qw_ok_vis` 写法时，Envoy 读出的请求条数不超过写出的条数，逐条的 Host 就是前端写的 Host。所以「按第一条请求路由整条连接」的问题不在 Envoy 这一侧。
- **Envoy 在前**：上游连接池按上游主机（和协议）分，不按 Host 值分，Host 不同但路由到同一个 cluster 的请求会共用一条上游连接。`env_pool_first_routing`：Envoy 写出 Host 为 `a` 和 `b` 的两条请求（`env_fwd_ok` 都成立），RFC 接收方读出两条，逐条路由是 `[a; b]`，按第一条路由是 `[a; a]`。这对应 `ConnState.first_request_routing`，后端那样路由才有问题。连接池的说法来自读源码，没有建模。

## 证不出来的地方：配置里写了分帧头

`request_headers_to_add` 可以设 Content-Length（`HeaderUtility::isModifiableHeader` 只拒绝伪头部和 Host）。`env_set_cl_smuggles`：配置写 `content-length: 0`（覆盖客户端的值），客户端发 `POST /p`，内容是一条完整的 `GET /admin`；编码器保留配置的 Content-Length，内容照写。RFC 接收方和 `envoy_profile` 的可执行读法都读出 `POST /p` 和 `GET /admin` 两条。`env_fwd_ok` 在这里是假，因为 `set_ok` 不允许 `ex` 里有分帧字段，这个条件不能去掉。

两条走私见证都是模型层的计算，没有在真实的 Envoy 上复现。

## 范围

- Envoy 一侧是 profile 模型，写法是读源码写的模型，见开头。
- 升级请求在 `EnvReq` 里按普通请求读（CL/TE 照常）。真实的 Envoy 对升级请求不按 CL/TE 读内容，头之后的字节都给升级流。前端写的升级请求不带内容时两者一致；带内容的升级请求没有覆盖。
- `EChunked` 没有 chunk-size 的上限（真实的上限是 2^64−1，溢出就拒绝）：这只会多拒绝，类放宽了不影响结论。
- CONNECT 不在范围（`env_fwd_ok` 排除 CONNECT，Envoy 的 CONNECT 走单独的隧道路径）。
- 没有做的配对：Envoy 与 Node.js（Node 的读循环有读切分问题，见 `docs/pair-nginx-node.md`）、浏览器 → Envoy。
- 响应方向（Envoy 读上游响应）只有 `docs/envoy-profile.md` 的实测，没有定理。
