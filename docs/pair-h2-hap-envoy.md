# HTTP/2、HTTP/3 客户端经 HAProxy、Envoy：接收方模型与请求走私

`theories/HapH2.v`（HAProxy 的 H2/H3 接收方）、`theories/EnvoyH2.v`（Envoy 的 H2/H3 接收方）、`theories/HapEnvH2Pair.v`（降级写出与配对定理）。所有定理不含 `Admitted`、不依赖公理（`scripts/check-assumptions.sh` 末尾一段逐条检查）。

`docs/pair-h2-nginx.md` 为 nginx 做了同样的事，并记下 HAProxy、Envoy 自己的 H2/H3 接收方没有建模；本文件补上这两个。

## 版本与读的源码

- **HAProxy 3.5.0**：`src/h2.c`（`h2_make_htx_request`、`h2_prepare_htx_reqline`、`h2_parse_cont_len_header`）、`src/mux_h2.c`（`h2c_dec_hdrs`、`h2c_frt_handle_data`）、`src/h3.c`（`h3_req_headers_to_htx`、`h3_check_body_size`）、`src/http.c`（`http_scheme_based_normalize`）、`include/haproxy/h1_htx.h`（`h1_get_uri`），以及加固配置 `include/haproxy/http-t.h`（`HTTP_HRD_UNTRUSTED_DEFAULT`、`HTTP_HRD_TRUSTED_DEFAULT`）。
- **Envoy 1.40.2**：HTTP/2 默认编解码器是 nghttp2 1.66.0（`envoy.reloadable_features.http2_use_oghttp2` 为 false），`lib/nghttp2_http.c`、`lib/nghttp2_helper.c`；Envoy 侧 `source/common/http/http2/codec_impl.cc`（`no_rfc9113_leading_and_trailing_ws_validation`、`http2_discard_host_header`）、`source/common/http/conn_manager_impl.cc`、`source/common/http/header_utility.cc`。HTTP/3 是 QUICHE 9e60ac2 的 `HeaderValidator`（`quiche/http2/adapter/header_validator.cc`）加 Envoy 的 `EnvoyQuicServerStream`。

## 模型

两个读取器都返回 HTTP/1.1 一侧要写的东西，而不是一个 RFC 意义的消息：

- `HapH2.hap_h2 hd body fs`、`HapH2.hap_h3 hd fin fs` 返回 `HReq m t fs cl`：方法、**HTTP/1.1 一侧写的 target**（经 `http_scheme_based_normalize` 与 `h1_get_uri`）、HTX 头部块（Host 的位置、cookie 合并、值去两端空白都按源码），以及 Content-Length。`hd : hhard` 是加固配置，默认的 "auto" 对非本地客户端是 `hd_untrusted`，对本地是 `hd_trusted`；所有定理对任意 `hd` 成立。
- `EnvoyH2.env_h2 ua body fs`、`EnvoyH2.env_h3 ua fin fs` 返回 `EReq m path auth fs cl`：方法、`:path`、`:authority`（HTTP/3 下 Host 会以 "," 并入）、普通字段与 Content-Length。`ua` 是 `headers_with_underscores_action`；定理对任意 `ua` 成立。

和 RFC 9113 / 9114 模型（`H2Msg.accept`、`H3Msg.h3_accept`）对照的偏差都有计算见证：

| 偏差 | HAProxy | Envoy |
| --- | --- | --- |
| 值两端空白 | 接受，**去掉**（cookie 合并后不去）：`hap_dev_edge_ws`、`hap_cookie_untrimmed` | 接受，**原样保留**：`env_dev_edge_ws` |
| Host 与 `:authority` | H2 有 `:authority` 时丢掉不同的 Host、用 `:authority` 生成（`hap_h2_drops_host`），没有时第二个 Host 静默丢掉（`hap_h2_second_host`）；没有 `:authority` 时不写 Host（`hap_h2_no_authority`）；H3 要求 authority 或 Host（`hap3_needs_authority`） | H2 有 `:authority` 时丢掉不同的 Host（`env_host_differs`）或拿它当 authority（`env_host_as_authority`）；H3 把 Host 以 "," 并入 authority（`env3_host_coalesced`，结果是合法 Host 却指向另一主机） |
| target | `*` 改写为 `/`（`hap_star_to_slash`），无 authority 时 `GET *` 原样（`hap_get_star`），非 http(s) scheme 写绝对 URI（`hap_other_scheme`），默认端口去掉（`hap_h2_default_port`） | `OPTIONS *` 编解码器接受、连接管理器回 404（`env_lim_asterisk`），`:path` 允许 0x80–0xFF（`env_path_high`） |
| 名字与值 | 带 `_` 的名字按配置删除（`hap_uscore_deleted`），删除后仍可出现伪头部（`hap_pseudo_after_deleted`）；CTL 按配置（`hap_ctl_profile`） | 坏名字静默丢掉（`env_drops_bad_name`），值里带 CTL 的字段 H2 丢掉、H3 拒绝（`env_ctl_value`），`_` 按配置（`env_uscore`） |
| 其余 | CONNECT 前缀匹配（`hap3_connect_prefix`）、连接专用字段拒绝（`hap_refuses_conn_specific`）、CL 列表（`hap_cl_list`）、CONNECT 在 H2 上是隧道、H3 上拒绝（`hap_connect`） | 连接专用字段拒绝（`env_refuses_conn_specific`）、CL（`env_cl`）、隧道（`env_connect`） |

近似：Envoy 的 inline header 合并（同名字段合成一行）没有建模，字段按到达顺序一行一个；流控、SETTINGS、HPACK/QPACK 本身、响应方向不在模型内。

## 降级就是已有的 H1 写出器

两者都没有单独的 H2→H1 翻译器：

- HAProxy 把流变成 HTX 消息，服务器侧的 `mux_h1` 写出，与客户端协议无关。这个写出器就是 `Pair.hap_fwd_req`（去掉 `hap_req_hidden`，按长度或 chunked 写分帧）。mux_h2 在交出字节**之前**就拒绝越过 Content-Length 的 DATA，流提前结束也拒绝；mux_quic 经 `h3_check_body_size` 相同。
- Envoy 把流变成 header map，`RequestEncoderImpl` 写出，就是 `EnvoyPair.env_fwd`：Host 是 `:authority`，target 是 `:path`，HEADERS 帧没结束流时置「后面还有内容」（决定没有 Content-Length 时是否 chunked）。nghttp2 与 Envoy 的 HTTP/3 流对 DATA 与 Content-Length 不符的流 reset。

`EnvoyPair.env_fwd_is_qser` 要一条 H1 读法（`EnvReq`）来连接内容与 Content-Length；这里换成流层自己的检查，得到 `HapEnvH2Pair.env_fwd_dev`。

## 写出类与配对

新出现的轴仍然是值两端的空白：HAProxy 去掉（cookie 除外），Envoy 不去。`NgxH2Pair.qw_ok_ws` 已经装得下这种写出，nginx、HAProxy、任意 RFC profile、任意 Tomcat 后端在它上面 faithful。

- `hap_v2_front_ws`：HAProxy 为它经 H2（`hap_h2_rd_ok`）或 H3（`hap_h3_rd_ok`）接受的任何请求、在任意加固配置下写出的字节都在 `qw_ok_ws` 里，前提是 `hap_side`：target 是路径（或 `OPTIONS *`），且恰有一个合法 Host。
- `env_v2_front_ws`：Envoy 同样（`env_h2_rd_ok`、`env_h3_rd_ok`），前提 `env_side` 相同，外加 `set_ok` 的配置附加字段不是分帧字段。

`hap_side`、`env_side` 都可以在写出上检查，而且确实会不成立：`hap_get_star`、`hap_other_scheme`、`hap_h2_no_authority`。后端拒绝这类请求，什么都读不出，所以它们不是走私，但下面的定理不覆盖它们。证明只用到读取器的不变量：方法是 token 且不是 CONNECT，保留的字段名是 token、值里没有 NUL/CR/LF，Host 值不带两端空白（Envoy），Content-Length 至多一个且是十进制数字串（Envoy）。

| 情况 | 结论 | 定理 |
| --- | --- | --- |
| H2/H3 → HAProxy（任意加固配置）→ nginx 后端 | **无走私**（`hap_side` 成立的写出） | `pair_h2_hap_ngx`、`pair_h3_hap_ngx`（`pair_v2_hap_ngx`） |
| → HAProxy 后端 | **无走私** | `pair_h2_hap_hap`、`pair_h3_hap_hap` |
| → 任意 RFC 9112 接收方 | **无走私**，target 在 `request-target` 里（`rt_target`） | `pair_h2_hap_rfc`、`pair_h3_hap_rfc` |
| → 任意 Tomcat 后端 | **无走私**，同上条件 | `pair_h2_hap_tomcat`、`pair_h3_hap_tomcat` |
| H2/H3 → Envoy（任意 `headers_with_underscores_action`）→ nginx / HAProxy / RFC / Tomcat | **无走私**，条件同 HAProxy 各行 | `pair_h2_env_ngx`、`pair_h3_env_ngx`、`pair_h2_env_hap`、`pair_h3_env_hap`、`pair_h2_env_rfc`、`pair_h3_env_rfc`、`pair_h2_env_tomcat`、`pair_h3_env_tomcat` |
| 流中途失败（reset、DATA 越过 Content-Length），写出已开始 | **无走私**：后端读到完整请求的前缀，截断那条读不出 | `pair_v2_hap_abort_rfc`、`pair_v2_env_abort_rfc` |

「无走私」的形状与 `Pair.v` 相同：后端交给应用的请求序列是转发序列的前缀，每个位置的方法、target、内容都相同。`pair_v2_*` 对任意满足 `hap_rd_ok` / `env_rd_ok` 的读取器成立，H2、H3 两种形式是它的实例。

## 剩下的缺口

- 隧道（CONNECT、扩展 CONNECT）不在类里；`GET *`、非 http scheme 的绝对 URI、没有 Host 的 HAProxy 写出不在定理覆盖内（见上）。
- Envoy、Node、Pingora 作**后端**时，值两端带空白的写出仍没有证明（同 `docs/pair-h2-nginx.md`）；Envoy 前端写出的值保留两端空白，所以 Envoy → Envoy/Node/Pingora 的 H2 配对没有给出。
- Envoy 的 inline header 合并是近似；HAProxy 的 trailer 按严格 `field_ok` 作前提。
- 真实环境复现不在本次范围内（作为遗留问题记录）。
