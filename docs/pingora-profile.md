# Pingora 0.9.1 的 H1 profile（反向代理；函数模型 + 证明 + 实测）

和 nginx、HAProxy 一样，这份 profile 从**函数模型**出发：把 Pingora 读请求、读上游响应的代码写成 Rocq 函数，再证明它和 RFC 主规约（`Spec.v` 的 `Req`、`Response.v` 的 `Resp`）之间的关系。偏差都是**定理**：给出一段具体字节，证明 Pingora 的模型接受它，而任何 RFC profile 都不接受，或者接受但切在别处。每条偏差另外标注了是否**在真实的 Pingora 上实测**复现过。差分测试和 fuzz 不是这里的方法；实测只用来确认模型没有读错源码。

| 项 | 内容 |
| --- | --- |
| 版本 | Pingora 0.9.1（tag `0.9.1`，commit f86ffda5），httparse 1.10.1（Pingora 依赖 `httparse = "1"`） |
| 模型 | `theories/PingoraChunked.v`（chunked 与 trailer）、`theories/PingoraReq.v`（请求）、`theories/PingoraResp.v`（上游响应）、`theories/PingoraRespAgree.v`（上游响应的一致定理）、`theories/PingoraFwd.v`（写给上游的请求与配对定理） |
| Profile | `PingoraReq.pingora_profile` |
| 实测 | 两个小程序直接驱动 pingora-core 的会话对象：`HttpSession`（v1 server，读请求）喂入请求字节；`HttpSession`（v1 client，读响应）连到一个本地 TCP 服务器，后者回放响应字节后关闭。程序、输入与输出在 `diff/pingora/`（见文末） |

源码位置：S = `pingora-core/src/protocols/http/v1/server.rs`，C = `.../v1/client.rs`，M = `.../v1/common.rs`，B = `.../v1/body.rs`，H = `pingora-http/src/lib.rs`，P = `pingora-proxy/src/lib.rs`。

## 与 fv-httparse 的关系

Pingora 的请求行、字段节、状态行和 chunk-size 行都交给 httparse。fv-httparse 已经对 httparse 做了 Kani 有界证明、Aeneas 抽取到 Lean 的证明，以及两条 Bytes 等价证明；这里不重复那部分，而是把 httparse 的行为写成 Rocq 函数（`hp_req`、`hp_headers`、`hp_cs`、`hp_resp`），只证明 **Pingora 在 httparse 之上做的分帧决定**（CL/TE、chunked、keep-alive、URI 转义、CONNECT）。Rocq 模型与 fv-httparse 中 Lean 抽取的 `parse_chunk_size` 是对照源码写出来的，两者之间的等价没有机器检查；fv-httparse 的 README 里「parse_chunk_size 的 Lean 功能规约（对照 fv-http 的 Rocq 主规约）」一项就是要补上这一步。

## 定理

```coq
(* chunked：Pingora 读出的内容和停止位置，与任何 profile 读出的相同 *)
Theorem pg_chunked_agree p x b r d tr x' :
  pg_chunked x = PDone b r -> Chunked p x d tr x' -> b = d /\ r = x'.

(* 请求行：httparse 读出的方法、target 与任何 profile 的请求行一致 *)
Theorem pg_rl_agree ...

(* 整条请求：Pingora 接受、某个 profile 也接受时，方法、字段、body 和下一条请求的起点都相同；
   没有发生 URI 转义时 target 也相同 *)
Theorem pg_req_agree env q x m u v fs b r c escd rq r' c' :
  EscOk (pe_esc env) -> pe_connect env = false ->
  pg_req env x = PAccept m u v fs b r c escd -> Req q x rq r' c' ->
  req_method rq = m /\ req_fields rq = fs /\ req_body rq = b /\ r' = r /\
  (escd = false -> req_target rq = u).

(* 默认的转义（escape_illegal_request_line）满足 EscOk：只改第一行、保留方法 *)
Lemma esc_default_ok : EscOk esc_default.
Corollary pg_default_agree ...   (* 上面两条合起来，默认配置 *)
```

证明的结构：

- 字段节：httparse 的字段机（`hp_hdrs`）被证明是 HAProxy 已证的偏差关系 `XFields rfc_hdev hap_profile PFields` 的一个实例（值字节集合、token 集合相同），于是直接用 `HapReq.hap_det` 得到与任意 profile 的一致；
- 请求行：`pg_rl_agree` 自己证明；URI 转义的路径用抽象条件 `EscOk`（转义只改写第一行第一个词之后、第一个 LF 之前的部分）处理，`esc_default_ok` 证明 Pingora 的正则转义满足它；
- body：Transfer-Encoding 存在时用 `pg_chunked_agree`；否则 Content-Length 的解析（`content_length_parse_all`：每行可见 ASCII，按逗号分开、去空白、全是数字且不超过 u64、全部相等）被证明与 RFC 的 `cl_elems`/`decimal_value` 读出同一个长度。
- 前提 `pe_connect env = false` 是必要的：见偏差 R7。

全部定理不含 `Admitted`，`scripts/check-assumptions.sh` 检查它们不依赖任何公理。

响应方向（`PingoraResp.v`）有模型、冒烟测试和偏差定理；对应 `pg_req_agree` 的一致定理 `pg_resp_agree` 在 `PingoraRespAgree.v`，前提正好排除 S1–S4（见 `docs/forwarding-models.md` 第四节）。Pingora 写给上游的请求（`PingoraFwd.v`）与它作前端、作后端的配对定理见同一文档第一、二节。

## 决策点上的取值（`pingora_profile`）

| 决策点 | 取值 | 依据 | 实测 |
| --- | --- | --- | --- |
| `bare_lf_start` / `bare_lf_fields` | `true` / `true` | httparse 的 `newline!` 接受单独的 LF | ✓ |
| `bare_lf_trailer` | `false` | B 的 trailer 读取：每行必须以 CRLF 结束 | ✓（见 D5） |
| `skip_leading_empty` | `true` | httparse `skip_empty_lines` | ✓ |
| `lenient_request_line` | `false` | 默认配置只接受一个 SP | ✓ |
| `consume_ws_lines`、`unfold_obs_fold_fields` | `false` | 请求方向 httparse 拒绝以空白开头的行 | |
| `unfold_obs_fold_trailer` | `true` | trailer 行除 CR/LF 外不检查，读完丢弃，所以折叠行也通过 | ✓ |
| `te_with_cl` | `true` | S 读到两者都有时删去 Content-Length，并关闭连接 | ✓ keepalive=false |
| `cl_duplicates` | `true` | M `content_length_parse_all`：`1, 1` 和同值重复行合并 | ✓ |
| `te_in_http10` | `false` | S `validate_request`：HTTP/1.0 带 TE 拒绝 | ✓ 拒绝 |
| `other_codings` | `true` | M `is_chunked_encoding_from_headers` 只看最后一个元素 | ✓ |
| `bare_cr_*`、`nul_sp_*`、`ctl_fields` | `false` | httparse 拒绝 | |
| `userinfo_ok` | `false` | S `validate_request_authority` 拒绝带 `@` 的 authority | ✓ 拒绝 |
| `chunked_params` | `false` | `chunked;a=b` 不等于 `chunked`，按「最后的编码不是 chunked」拒绝 | |
| `ws_colon` | `false` | 请求方向 httparse 不允许名字后的空白 | |
| `comp_params` | `true` | 最后一个元素之前的编码不检查 | ✓ |

`PingoraReq.v` 末尾的 `pg_profile_*` 例子逐个检查：在这些决策点上 Pingora 接受的输入，`spec pingora_profile` 也接受并切出相同的 body；Pingora 拒绝的，它也拒绝。

## 请求方向的偏差

每条都是定理：Pingora 的模型接受，而**任何** profile 都不接受（`no_profile`：`Req p` 蕴含 `Req lenient`，后者由 `spec` 判定），或者接受但读法不同。

| # | 定理 | 见证 | 行为 | 读源码 | 实测 |
| --- | --- | --- | --- | --- | --- |
| R1 | `pg_dev_target` | `GET /a"b` | httparse 的 URI 表接受 0x21–0x7E 和 0x80–0xFF，`"` 不在 request-target 里 | ✓ | ✓ 接受，target 原样 |
| R2 | `pg_dev_frag` | `GET /a#b` | 接受 `#`，H `parse_request_target` 去掉片段后转发 `/a` | ✓ | ✓ 转发 `/a` |
| R3 | `pg_dev_space` | `GET /a b HTTP/1.1` | httparse 报 Version 错，S `escape_illegal_request_line` 把中间部分百分号编码后重新解析，读成 `/a%20b` | ✓ | ✓ target=`/a%20b` |
| R4 | `pg_dev_nohost` | HTTP/1.1 没有 Host | 不检查（RFC 9112 §3.2 要求 400） | ✓ | ✓ 接受 |
| R5 | `pg_dev_te` | `Transfer-Encoding: @, chunked` | 只看最后一行最后一个逗号之后的部分，前面不是 transfer-coding 的元素不检查 | ✓ | ✓ 按 chunked 读 |
| R6 | `pg_dev_conn` | `Connection: foo` 再 `Connection: close` | 只读第一行 Connection（`get_header`），保持连接；任何 profile 接受时都必须关闭（`close` 在连接选项里） | ✓ | ✓ keepalive=true |
| R7 | `pg_dev_connect` | `CONNECT a:1`，`Content-Length: 1`，后跟 `X` | 开启 `allow_connect_method_proxying` 时，S `init_body_reader` 不区分 CONNECT，把 `X` 读作 body；RFC 9110 §9.3.6 下所有 profile 都把 `X` 留在流里。默认配置下 P 直接回 405，此时 `pg_req_agree` 成立 | ✓ | ✓ body=`X` |

R3 是 Pingora 特有的：转义只发生在 httparse 失败之后，所以不改变分帧（`EscOk`），但转发给上游的 target 和客户端发来的不同。R6、R7 是能造成两跳之间分歧的：R6 让 Pingora 在客户端（或前一跳）认为连接已经结束时继续读下一条请求；R7 是一个经典的 CONNECT body 去同步，只在打开 CONNECT 代理时出现。

## chunked 的偏差（`PingoraChunked.v`）

httparse 的 `parse_chunk_size` 加上 Pingora 自己的 chunk 数据和 trailer 读取（B）。`pg_chunked_agree` 说明：两边都接受时读法一致；下面是只有 Pingora 接受的形状。

| # | 定理 | 见证（chunk 部分） | 行为 | 读源码 | 实测 |
| --- | --- | --- | --- | --- | --- |
| D1 | `pg_dev_empty_size` | `\r\n\r\n` | 没有十六进制数字时 chunk-size 当作 0 | ✓ | ✓ body 为空 |
| D2 | `pg_dev_size_ws` | `1 \r\n` | 数字后允许 SP/HTAB | ✓ | ✓ |
| D3 | `pg_dev_ext_any` | `1;=\r\n` | `;` 之后任意字节，不检查 chunk-ext 文法 | ✓ | ✓ |
| D4 | `pg_dev_ext_lf` | `1;a\nb\r\n` | 扩展部分里的单独 LF 也被跳过，直到 CR LF | ✓ | ✓ body=`x` |
| D5 | `pg_dev_trailer` | `0\r\nfoo\r\n\r\n` | trailer 行除 CR/LF 外不检查（没有冒号也行），读完丢弃 | ✓ | ✓ |
| D6 | `pg_lf_split` | `5;a\nbcd\r\n\r\n0\r\n\r\n0\r\n\r\n` | 与「chunk 行在 LF 处结束」的读者（CVE-2025-22871 之前的 Go 一类）切法不同：Pingora 读出 body `\r\n0\r\n`，后者读出 `bcd\r\n` 并多出一条请求的开头；没有任何 profile 接受这段字节 | ✓ | ✓ Pingora 读出 `\r\n0\r\n` |

D4/D6 是 chunk-extension 里单独 LF 的问题：Pingora 本身是一致的，但它前后如果有一个在 LF 处结束 chunk 行的实现，两边对同一段字节的切法不同。

## 上游响应方向的偏差（`PingoraResp.v`）

模型：httparse 的状态行（`skip_empty_lines`，`HTTP/1.0|1.1`，一个 SP，三位数字，再接 SP 加 reason 或直接行尾；状态码小于 100 拒绝），字段节沿用请求方向的模型；C `init_body_reader`、`validate_response`、`respect_keepalive`。Pingora 对响应另外打开了「名字后允许空白」和「允许 obs-fold」，模型没有包含这两项，所以模型接受的是 Pingora 接受的一个子集：下面每条见证模型都接受，因此 Pingora 也接受（实测也是如此）。

| # | 定理 | 见证 | 行为 | 读源码 | 实测 |
| --- | --- | --- | --- | --- | --- |
| S1 | `pg_resp_dev_te_comma` | `Transfer-Encoding: chunked,` | 取最后一个逗号之后（空），不是 chunked，按读到关闭处理；RFC 9110 §5.6.1 要求忽略空元素，严格 profile 也按 chunked 读，停在 `X` 之前 | ✓ | ✓ body=`0\r\n\r\nX` |
| S2 | `pg_resp_dev_te_param` | `Transfer-Encoding: chunked;a=b` | 同上，按读到关闭；允许参数的 profile 按 chunked 读，其余拒绝 | ✓ | ✓ |
| S3 | `pg_resp_dev_101` | 对普通请求回 101，带 `Content-Length: 1` | `101 => is_upgrade_req()` 为假时不做特殊处理，按 Content-Length 读；RFC 9112 §6.3 第 2 条：101 之后不再是 HTTP/1.1 | ✓ | ✓ body=`X` |
| S4 | `pg_resp_dev_connect` | 对 CONNECT 回 200，带 `Content-Length: 1` | 同样按 Content-Length 读；RFC 下是隧道。只在打开 CONNECT 代理时出现 | ✓ | ✓ body=`X` |
| S5 | `pg_resp_dev_lead_crlf` | 状态行前一个空行 | httparse `skip_empty_lines` 对响应也生效；RFC 9112 §2.2 只允许在请求行之前 | ✓ | ✓ 接受 |
| S6 | `pg_resp_dev_conn` | `Connection: foo` 再 `Connection: close` | 只读第一行，连接放回连接池；任何 RFC 客户端都必须关闭 | ✓ | ✓ reuse=true |

S1、S2 改变的是**内容**：Pingora 把 chunked 编码的字节当作内容原样转给客户端，并且不再复用这条上游连接（读到关闭的响应不复用），所以不会污染下一条请求。S3、S4 会把隧道里的字节当作这次响应的内容。S6 让 Pingora 在上游打算关闭的连接上发下一条请求，结果是请求失败重试，不是走私。

有一条保护是实测确认的：C `respect_keepalive` 在 body 之后还有多余字节（`has_bytes_overread`）时不复用上游连接，所以上游多发的字节不会被当作下一条响应的开头。

## 实测程序

`diff/pingora/` 下：`inputs.py` 生成全部输入，`fvprobe.rs`、`fvresp.rs` 复制到 Pingora 源码树的 `pingora-core/examples/` 下，用 `cargo build -p pingora-core --example fvprobe --example fvresp` 编译；`requests.txt`、`responses.txt` 是在 Pingora 0.9.1 上的输出。

- `fvprobe.rs`：对每个输入文件，`HttpSession::new(tokio_test::io::Builder::new().read(&input).build())`，`read_request`、`validate_request`，输出方法、`raw_path`、字段、`will_keepalive`，然后用 `read_body_bytes` 读完 body；
- `fvresp.rs`：本地起一个 TCP 服务器，收到请求头后回放输入文件并关闭；客户端 `HttpSession` 写出 GET（文件名以 `head_` 开头时 HEAD，`connect_` 开头时 CONNECT，`upg_` 开头时带 Upgrade），循环 `read_response` 跳过 1xx，读完 body，再调用 `respect_keepalive` 看是否复用。

两个程序都只调用 pingora-core 的公开接口，不经过 pingora-proxy；R7、S4 依赖的 CONNECT 开关在 pingora-proxy 一层，结论按读源码给出。

## 已知局限

- 响应方向的一致定理 `pg_resp_agree` 需要 `te_consistent`（S1、S2 的地方不成立）；模型不含响应专用的两个 httparse 开关，那两处 Pingora 接受得更多，定理不覆盖。
- 请求方向的 `pg_req` 没有模型 H `parse_request_target` 里可能的额外拒绝（`http::Uri` 的检查）。多拒绝不影响 `pg_req_agree`（它只约束接受的情形），实测的见证都被接受了。
- httparse 的 Rocq 模型与 fv-httparse 的 Lean 抽取之间没有机器检查的等价。
- 限制（Pingora 拒绝而 RFC 接受）没有逐条见证，只在 `Schema.pingora_limits` 里记了词汇：Content-Length 超过 u64（`LClValue`）、超过 256 个字段（`LFieldCount`）、状态码 000（`LStatusRange`）、默认配置下 CONNECT 回 405（`LConnect`）。请求行偏差 R1、R2 记为 `Schema.pingora_reqline_dev = [TargetExtraBytes]`，由 `pg_dev_target` 见证。
