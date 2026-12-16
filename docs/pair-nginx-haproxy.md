# 试点：证明 nginx 与 HAProxy 的组合不可能发生请求走私

本文记录一个试点的结果：**要在 fv-http 里证明「某一对前端代理 + 后端」不可能走私，还缺什么**。试点的对象是 nginx 1.31.10 与 HAProxy 3.5.0，两种顺序都算（nginx 在前 / HAProxy 在前），外加各自跟自己的组合，以及跟任意 RFC 接收方的组合。

结论先写在前面：

- **定理已经证出来了**（`theories/ReqFwd.v`、`theories/Pair.v`，不含 `Admitted`，不依赖公理），形状是：前端接受并转发的任何字节流，后端切出的请求序列是前端转发序列的**前缀**，且逐个位置上方法、目标、内容都一致。换句话说，后端不可能看到一条前端没有转发过的请求。
- **它成立是有前提的**，前提共七条。其中**一条**这次补上了（请求方向的转发改写之前完全没有建模），**两条**是可判定的边条件，并各自配了一条见证定理说明实现确实会违反它们，**四条**是已知的、要扩模型才能覆盖的缺口。
- 试点期间发现的两端差异里，**没有**新的走私构造；两条见证都落在「两端对语法的宽松程度不同、但分帧一致」这一类上。

## 一、这次补了什么

`docs/kettle-mapping.md` 的扩展顺序建议里第 2 条是「代理改写请求后发往后端的那一步没有建模」。这次补的就是它：

| 文件 | 内容 |
| --- | --- |
| `theories/ReqFwd.v` | 请求方向的通用发送器 `qser`（HTTP/1.1 请求行 + 给定字段节 + 由 `qfr` 决定的内容分帧：Content-Length 或 chunked），可写条件 `qser_ok`/`qfr_ok`，往返定理 `qser_roundtrip`（严格接收方原样读回并停在同一字节）与 `qser_all_profiles`（任何 profile）。再往上是后端侧的 `faithful`（后端要么拒绝，要么恰好读出那一条请求、停在边界）与连接级的 `be_stream_prefix` |
| `theories/Pair.v` | 两端的请求方向转发模型：`ngx_fwd`（nginx `ngx_http_proxy_create_request`）与 `hap_fwd_req`（HAProxy `h1_make_reqline`/`h1_make_headers`/`h1_make_eoh`），各自证明写出的字节就是一个 `qser`（`ngx_fwd_is_qser`、`hap_fwd_is_qser`），再组合出四条配对定理 |

主定理：

```coq
(* nginx 在前，HAProxy 在后 *)
Theorem pair_ngx_hap fuel ws :
  Forall ngx_front ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).

(* HAProxy 在前，nginx 在后 *)
Theorem pair_hap_ngx lim fuel ws :
  Forall hap_front ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
```

`ws` 是前端在一条后端连接上先后转发的请求，`qstream ws` 是它实际写出去的字节，`qw_view` 取出（方法、目标、内容）。结论里的 `k` 就是「前缀」：后端可能少读几条（它拒绝或还在等），但**绝不会多读一条，也不会把同样的字节切成别的请求**。`pair_ngx_ngx`、`pair_hap_hap` 是同实现自组合，`pair_ngx_rfc`、`pair_hap_rfc` 把后端换成任意 RFC profile。

配套的具体算例（`vm_compute` 判定，不是定理的前提）：`e2e_ngx_to_hap`、`e2e_hap_to_ngx` 各走一条请求，`e2e_two_requests` 在一条连接上走两条。

### 证明是怎么拼起来的

关键在于两端已有的分帧一致定理（`NgxReq.ngx_req_agree`、`HapReq.hap_req_agree`）是对**任意** RFC 接收方陈述的。把它们实例化到 `strict`，再喂给 `qser_roundtrip` 的输出，就得到「后端若接受前端写出的字节，读到的就是前端那一条请求」。连接级那一步是对转发序列的归纳。所以这次没有重做两端的解析器模型，只补了发送那一侧。

## 二、定理的七条前提

### 已补（1 条）

**(1) 代理改写请求后发往后端的字节。** 就是上面这节。三处近似，都只涉及字段在节里的位置，不涉及分帧边界：

- 字段顺序：nginx 真实输出是「请求行、Host、重生成的 CL/TE、客户端其余头部」，模型照此；HAProxy 把重生成的 Content-Length 写在原 HTX 块的位置（缺失时写在节尾），模型一律写在节尾。
- nginx 的 URI 规范化（`ngx_http_process_request_uri` 的 unescape/merge_slashes、`proxy_pass` 带 URI 前缀时的路径替换）没有建模，模型转发收到的 target。这会改变后端看到的路径，是 V-H/H-V 的语义面，但不改变分帧。
- 配置项只取默认值：`proxy_http_version 1.1`（1.31.10 的默认）、`proxy_pass_request_headers on`、`proxy_set_header` 未改、缓存时的 HEAD→GET 与 `proxy_method` 未建模。

### 可判定的边条件（2 条），实现会违反

**(2) 写出去的字节必须是严格发送方能写的**（`qser_ok`：请求行在严格文法内、字段值在 `field_line_rest` 内且已 trim、恰好一个合法 Host）。两端都会转发严格文法之外的东西：

| 见证 | 内容 |
| --- | --- |
| `Pair.ngx_ctl_value_uncovered` | `X-A: \x01`：nginx 接受并会转发（字段值里的 CTL），`ngx_fwd_ok` 判为 false，所以配对定理不覆盖这条输入。同一条输入 HAProxy 直接拒绝（`hap_req w_ctl = RErr`）——这是试点里发现的一处两端非对称 |
| `Pair.hap_target_byte_uncovered` | `GET /a"b HTTP/1.1`：HAProxy 接受并会转发（`HapReq.hap_dev_target`），nginx 作为前端也接受（`NgxReqLine.ngx_target_bytes_needed`），所以两端都不拒绝，而 `hap_fwd_ok` 判为 false |

两条都**不是走私**：那些字节不是 CR、LF，也不是分帧字段，字段节和内容的边界没有变。缺的是**带偏差的发送器**：`qser` 现在只会写严格文法，要覆盖这两类，得让发送器带一个偏差参数（允许 `ctl_fields` 那样的值、非 token 的 target），并配一条「后端若接受，则边界仍一致」的定理。这是本清单里最便宜的一步，也是把这两条从「未覆盖」变成「有定理」的唯一一步。

**已补上**（`theories/ReqFwdDev.v`）。发送器还是 `qser`，放宽的是它的边条件 `qser_ok_dev`：字段值可以带 RFC 9110 §5.5 允许接收方保留的 CTL（`field_line_rest_ctl`；Connection 除外，它不是「安全上下文」，验证缺陷 V11 之后 `Spec.conn_noctl` 要求接收方拒绝。nginx 与 HAProxy 都不转发客户端的 Connection，所以这一条不缩小配对定理的覆盖），target 可以是「`/` 加上任意不含 SP、HTAB、CR、LF 的字节」（`slash_safe`）。CTL 这一支仍在 RFC 内：`qser_roundtrip_ctl` 证明 profile `strict_ctl`（strict 加 `ctl_fields`）原样读回。target 这一支没有任何 RFC profile 接受，所以改证「后端把 target 当作不透明的词」：同一串字节把 target 换成 `/` 之后，nginx 与 HAProxy 的模型除了报告的 target 外行为完全相同（`ngx_req_twin`、`hap_req_twin`，配合请求行的唯一读法 `ngx_rl_write`、`hap_rl_write`），而换过的那条正是严格写法，已有的一致定理直接适用。结论是 `ngx_dev_write`、`hap_dev_write`：后端若接受，读出的方法、target、内容与边界都和前端写的一样。连接级与配对：`be_stream_prefix_on`、`pair_dev_ngx_hap`、`pair_dev_hap_ngx`、`pair_dev_ngx_ngx`、`pair_dev_hap_hap`，任意 RFC 后端的 `pair_dev_ngx_rfc`（只放宽 CTL；RFC profile 本来就不接受 `slash_safe` 而不在 `request-target` 里的 target）。两条见证改为有定理：`ngx_ctl_value_covered`、`hap_target_byte_covered`，另加 `ngx_target_byte_covered`。新的边条件包含旧的（`ngx_fwd_ok_dev_wider`、`hap_fwd_ok_dev_wider`），`Pair` 的四条配对定理是它们的特例。

**(3) CONNECT 不在范围内。** `qser_ok` 排除 CONNECT：隧道里的字节根本不按请求分帧。Upgrade/101 之后的字节同理（响应侧 `LastHop.rfwd_up_keeps_upgrade` 只管字段，不管之后的字节流）。

Upgrade 一侧现已有定理（`theories/Tunnel.v`）：前端恰在看到 101 时切换，后端就读到转发请求的前缀且隧道字节一致（`tunnel_agree`）；只看请求头就切换的前端会让后端把隧道字节读成请求（`ws_smuggle`）。CONNECT 仍缺一个忠实的 authority-form 写法。

### 要扩模型的缺口（4 条）

**(4) 内容分帧的偏差词汇 `BodyDev`（CL.0 / 0.CL）。** 本次定理假设后端按它自己的模型读内容，而两个模型都会把 Content-Length 读满。`Kettle.cl0_needs_a_deviation` 已经证了：在 CL.0 载荷上任何 RFC profile 的读法唯一，所以「后端不读内容」只能是偏差，而偏差词汇（`Deviation.v`）只覆盖 chunk 行和字段节。**没有这块，配对定理说不了 CL.0 这一族**——不是说它被证明不可能，而是说模型里构造不出来，因为那个读法无处挂载。优先级最高。

**已补上**（`theories/BodyDev.v`）。后端偏差 `BodyDev` 是「方法、target → 不读 Content-Length 内容」的谓词；带偏差的后端 `be_xspec` 在偏差不生效或请求没有内容时仍然忠实（`faithful_xspec`），配对定理为 `pair_ngx_xspec`。这个条件是必要的：`cl0_backend_smuggles` 证明 nginx 在前、`cl0_all` 后端在后时，Kettle 的 CL.0 载荷让后端读出 `POST /x`（空内容）和 `GET /evil` 两条请求，而 nginx 只转发了一条（`cl0_backend_not_prefix`：不是任何前缀）。

**(5) 连接状态维度。** `be_stream` 对一条连接上的每个请求用同一个后端函数，`Stream.stream` 对整条连接用同一个 `Profile`。first-request validation/routing、double desync、pause-based desync 都要求读法随连接上的位置变化。要把 profile 变成「已处理请求数 → profile」，`Downgrade.RouteAgree` 也要靠它才能证。

**(6) Expect / 100-continue 与早响应。** 请求方向与响应方向的交错没有建模。2025 年那批攻击的核心是「前端把非 100 的最终响应读成不用再读内容了」，这需要把 `EarlyResponse.v`（HTTP/2 侧已有样板）搬到 HTTP/1.1 的连接模型上。

**(7) 时间维度。** pause-based desync 依赖超时后仍复用连接。RFC 9112 §6.3 要求把超时的报文视为不完整并关闭连接，所以这是对一条 MUST 的违反，可以陈述为偏差，但模型里现在只能用「不完整后仍继续读」代替。

## 三、试点里顺带发现的两端差异

都不是走私，但值得记一笔：

- **Host 的处理相反。** nginx 转发时把 Host 换成上游的主机名（`$proxy_host`，`ngx_http_proxy_headers` 里 Host 的值被配置覆盖）；HAProxy 原样保留客户端的 Host。所以「nginx 在前」时后端按另一个 Host 路由，「HAProxy 在前」时后端看到的是客户端给的 Host。如果后端按 Host 分虚拟主机，这两种顺序的攻击面不一样。这件事在分帧层面无害，在路由层面要靠 (5) 的连接/路由维度才能陈述。（2026-12-16 补：`theories/TwoHop.v` 的 `pair_hosts` 证明后端逐条读到的 Host 就是前端写出的 Host，`validation_each_safe`、`routing_first_safe` 是它在校验与路由上的推论。）
- **HAProxy 给没有分帧字段的请求补 `content-length: 0`**（`h1_make_eoh` 的 `H1S_F_BODYLESS_REQ`）。模型里这就是 `hap_fwd_req` 的 `QLen` 分支加 `cl_hdr 0`，是安全的一侧：后端不会把后续字节当成内容。
- **字段值里的 CTL：nginx 收、HAProxy 拒**（见上表）。「nginx 在前、HAProxy 在后」时这类请求会在后端被 400；反过来前端就先拒了。

## 四、下一步的顺序

1. ~~**带偏差的发送器**（前提 2）~~。已完成：`theories/ReqFwdDev.v`。
2. ~~**`BodyDev`**（前提 4）~~。已完成：`theories/BodyDev.v`。
3. ~~**连接级 profile**（前提 5）~~。已完成主体：`theories/ConnState.v`（排程、double desync 形状、first-request routing、停顿）。first-request routing、double desync、pause-based desync，外加 Host 路由分歧。
4. ~~**Expect 与早响应搬到 H1**（前提 6）~~。已完成分帧一半：`theories/Expect.v`（后端早答两种 RFC 做法都不分歧，前端停发内容后必须关闭）。

另外，结论依赖 profile 读源码读对了。nginx 与 HAProxy 的 C 代码层证明在并行进行；那边若发现 profile 有错，本文的定理前提要跟着改。
