# Apache httpd 2.4.72 的 H1 profile（读源码 + 实测，profile 本身没有证明）

**这份 profile 不是证明出来的。** 和 `docs/envoy-profile.md`（Envoy）、`docs/tomcat-profile.md`（Tomcat）一样，没有 httpd 解析器的函数模型，也没有精化定理。每个决策点的取值是**读 httpd 源码**得出的，然后**在真实的 httpd 上实测**：从发布 tarball 编译 httpd 2.4.72，分别以「服务器」（静态文件）和「反向代理」（mod_proxy_http）两种方式运行，把报文发过去，看它回 400/500/505 还是接受，作为代理时再看它写给上游的字节。在这份 profile 加偏差 A1–A6 之上证明的定理见 `docs/pair-apache.md`。

为什么不证？httpd 是 C，但请求读取分散在输入 filter 链上：bucket brigade、`ap_rgetline_core` 用试探读做的折行、HTTP_IN filter 里的 chunk 状态机。给这一层建 VST 模型是后续工作。

| 项 | 内容 |
| --- | --- |
| 版本 | Apache httpd 2.4.72（commit bb4b9b7c），archive.apache.org 发布 tarball 编译 |
| 配置 | 默认值：`HttpProtocolOptions Strict LenientMethods Allow0.9`（编译默认）、`MergeTrailers off`、不开 `StrictHostCheck`；代理用 `ProxyPass "/" "http://127.0.0.1:18081/"`，服务器路径用 `ProxyPass "/local" "!"` 加 `DocumentRoot` |
| Profile | `theories/ApacheProfile.v`：`apache_profile`（RFC 选择）、`apache_cdev`（chunk 偏差词汇）、`apache_hdev`（字段行，`rfc_hdev`） |
| 在它之上的定理 | `theories/ApacheReq.v`（httpd 作接收方、A1–A6 见证）、`theories/ApachePair.v`（请求方向配对）、`theories/ApacheResp.v`（响应方向配对），见 `docs/pair-apache.md` |

源码位置（tag 2.4.72）：PR = `server/protocol.c`，HF = `modules/http/http_filters.c`，UT = `server/util.c`，MH = `modules/proxy/mod_proxy_http.c`，PU = `modules/proxy/proxy_util.c`。

## 决策点上的取值

| 决策点 | 取值 | 依据 | 实测 |
| --- | --- | --- | --- |
| 请求行、字段节、trailer 的裸 LF | `false` | PR `read_request_line`、`ap_get_mime_headers_core` 在 strict 模式传 `AP_GETLINE_CRLF`，LF 前没有 CR → 400 | ✓ 400 |
| `skip_leading_empty` | `true` | PR `read_request_line` 跳过最多 10 个空行（上限进限制表） | ✓ CRLF 前导接受；`\r\r\n` 400 |
| `lenient_request_line` | `false` | PR `ap_parse_request_line`（strict）：三段之间恰好一个 SP，HTAB/VT/FF/CR/多个 SP → 400 | ✓ 400 |
| `consume_ws_lines` | `false` | PR：第一行字段就是折行 → 400（APLOGNO 03442） | ✓ |
| `unfold_obs_fold_fields` / `trailer` | `true` / `true` | PR：折行去掉开头的 SP/HTAB，换成一个 SP 接到上一行 | ✓ `X: 1` + `\t2` 转发成 `X: 1 2` |
| `te_with_cl` | `true` | PR `ap_read_request`：TE 是 chunked 时删掉 Content-Length，并 `AP_CONN_CLOSE` | ✓ 接受，转发 CL 3 |
| `cl_duplicates` | `false` | 两行 CL 被 `apr_table_compress` 合成 `3, 3`，`ap_parse_strict_length` 拒 → 400 | ✓ 400 |
| `te_in_http10` | `true` | 不看版本；HTTP/1.0 照样按 chunked 读，**而且不关连接**（偏差 A3） | ✓ |
| `other_codings` | `true` | UT `ap_is_chunked` 只看最后一个元素：`gzip, chunked` 接受（作服务器） | ✓ 服务器 200；代理 500（见下） |
| 裸 CR（四处） | `false` | 行只在 LF 结束；其他位置的 CR 在请求行是非 SP 空白、在值里是 CTL、在 chunk 行是「LF expected」，都 400 | ✓ |
| `nul_sp_*` | `false` | PR `ap_rgetline_core`（PR#43039）：行里有 NUL → `APR_EINVAL`，400。没有截断 | ✓ 请求行、字段、trailer 都 400 |
| `ctl_*` | `false` | PR `ap_scan_http_field_content` 遇到 HTAB 以外的 CTL → 400（02427） | ✓ 400 |
| `userinfo_ok` | `false` | PR strict：target 带 user/password → 400（02422） | ✓ 400 |
| `chunked_params` | `false` | `chunked;a=b` 最后一个元素不是 `chunked` → 400（02539） | ✓ 400 |
| `ws_colon` | `false` | 名字必须是 token 字符直到冒号（02426） | ✓ 400 |
| `comp_params` | `true` | `ap_is_chunked` 不看最后一个元素之前的内容 | — |

chunk 行（`apache_cdev = mkChunkDev true false (Some (2^63-1)) false false`）：HF `parse_chunk_size` 在十六进制后允许最多 10 个 SP/HTAB（RFC 7230 的勘误），`;` 之后的扩展只拒 HTAB 以外的 CTL，其余不检查，行要以 CRLF 结束。所以 `3 ` CRLF、`3;;;==` CRLF 都接受（`ext_skip`，偏差 A2）。chunk-size 按有符号 64 位累加，溢出 413。数据后面不是 CRLF → 400（实测）。

字段行（`apache_hdev = rfc_hdev`）：名字是 token，坏名字 400 而不是丢弃；值两端 OWS 去掉。无偏差。

## 偏差：httpd 接受、RFC profile 不接受（或读法不同）

每条在 `theories/ApacheReq.v` 有见证。

| # | 偏差 | 来源 | 见证 | 实测 |
| --- | --- | --- | --- | --- |
| A1 | `Transfer-Encoding` 最后一个元素之前的内容不检查：`@@, chunked`、`foo` + `chunked` 两行、`a b ,  chunked` 都按 chunked 读 | UT `ap_is_chunked` | `ap_a1_witness`：httpd 读出内容 `abc`，任何 RFC profile 都拒绝（lenient 回 400） | 服务器路径：两个请求都 200；代理：mod_proxy_http 拒非 `chunked` 的 TE，500 |
| A2 | chunk-size 后的 SP/HTAB 不需要 `;`，扩展不检查 | HF `parse_chunk_size` | `ap_a2_witness`（`3 ` CRLF） | ✓ 代理接受，转发 CL 3 |
| A3 | HTTP/1.0 请求用 chunked 分帧，httpd 不关连接 | PR `ap_read_request` 无版本检查 | `ap_a3_witness`：httpd 读完连接保持；任何 RFC profile 读完都关连接（RFC 9112 §6.1） | ✓ `Connection: keep-alive` 下第二个请求也被回答 |
| A4 | HTTP/0.9：`GET /` CRLF 是一个完整请求 | PR，`Allow0.9` 默认 | `ap_a4_witness` | ✓ |
| A5 | 主版本不是 1（`HTTP/2.0`、`HTTP/9.5`）当 HTTP/1.1 读 | PR `ap_parse_request_line` 只拒主版本 0 | `ap_a5_witness`（RFC profile 回 505） | ✓ 代理按 1.1 转发 |
| A6 | target 可以是任意可见 ASCII（`/w[`、`?x`） | PR strict 只拒 CTL 和空白 | `ap_a6_witness` | ✓ 转发时百分号编码：`/w%5B`、`/%FF`、`?x` → `/?x` |

A1 会挪边界：httpd 作服务器时按 chunked 读，RFC profile（以及前面若按 CL 或拒绝的代理）不同。A3 会挪「连接是否继续」：httpd 在 HTTP/1.0 chunked 请求后继续读下一个请求。

另外 httpd 在 target 里接受 obs-text（0x80–0xFF），`TargetExtraBytes` 没有这个字节类（schema 缺口，见下）。

## 限制：RFC profile 接受、httpd 拒绝（`ApacheReq.apache_limits`）

| 限制 | 内容 |
| --- | --- |
| `LReqLineWs` | 请求行多余或非 SP 空白（strict） |
| `LTargetBytes` | target 带 fragment、userinfo、非 http scheme |
| `LHostSyntax` | 空 Host、两行 Host（实测都 400） |
| `LExpect` | `100-continue` 以外的 Expect → 417 |
| `LDupUnique` | 两行 Content-Length |
| `LClValue`、`LChunkSizeValue` | 超过 2^63-1 |
| `LTeEmptyElem` | `chunked` 后面的空元素 |
| `LChunkExtBws` | chunk-size 后超过 10 个 SP/HTAB |
| `LFieldSection`、`LFieldCount` | 行长 8190、100 个字段 |

这些只多拒绝，httpd 仍在 `apache_be` 类里。

## 连接管理

- 持久与否：`ap_set_keepalive`，HTTP/1.1 默认持久，`Connection: close` 关闭；HTTP/1.0 要 `Connection: keep-alive`。
- TE 与 CL 并存 → 关闭（`ap_te_cl_closes` 对所有输入证明）。
- 提前回应（读体之前回 4xx/5xx）：`ap_discard_request_body` 读掉体，读不了就关闭。`apache_be_close` 说明「任意时候选择关闭」仍在类里。

## httpd 作反向代理时写给上游的请求（mod_proxy_http）

实测（上游是回显服务器）：

- 请求行：方法、规范化后的 target（`proxy_http_canon` 做百分号编码；含 CTL/SP 的 path 或 query 拒绝，MH 10415/10408）、`HTTP/1.1`；
- 字段：Host 第一个（PU `ap_proxy_create_hdrbrgd`），然后保留的字段，然后 `X-Forwarded-For/Host/Server`，然后分帧字段，最后 `Connection: Keep-Alive`（或 close / Upgrade）；
- 删掉：Connection 里列出的、Keep-Alive、Upgrade、Trailer、TE、Expect、Proxy-* 等；
- 分帧（MH `ap_proxy_http_prefetch`）：有体时按读到的长度写 Content-Length（`003` 写成 `3`），流式发送时用 chunked；GET 无体不写 CL；TE 不是精确的 `chunked` → 500。

## 响应方向

- httpd 作后端写响应（HF `ap_http_header_filter`、`ap_content_length_filter`）：204/304 去掉 CL/TE；HEAD 无体；已知长度写 CL；未知长度在 HTTP/1.1 持久连接上用 chunked；否则以关闭结束。handler 设的 Content-Length 和写出的不一致时 httpd 不截断（和 Tomcat 不同），模型对此加前提（`ApacheResp.ap_ok`）。
- httpd 作前端读上游响应（PU `ap_proxy_read_headers`）：比 RFC 宽（裸 LF、头部里夹着的 `HTTP/x.x nnn` 行跳过、两个 CL 取第一个、名字尾随空白）。这些宽松在**格式正确的响应**上不触发；模型只要求 httpd 的读法在接受时与 RFC 最宽的响应 profile 一致（`ApacheResp.ap_rd`），没有对这些宽松做实测，也没有单独建模。

## schema 表达不了的地方

- G1：target 里的 obs-text（0x80–0xFF）httpd 接受，`TargetExtraBytes` 只覆盖可见 ASCII。配对定理里所有写法的 target 都是可见 ASCII，所以不影响定理；直接对 httpd 发 obs-text target 的情形没覆盖。
- G2：A5「主版本不是 1 当 1.1 读」不在 `ReqLineDev` 词汇里，只在 `ApReq` 里（`1 <= maj` 与 `ap_minor`）。
- G3：A3 是连接语义的偏差（不关连接），schema 里 `te_in_http10` 只说接受与否。

## 实测

下面的结果是在本机编译的 httpd 2.4.72 上手工发送报文得到的（脚本没有放进仓库的 `diff/`，只作确认）：

| 报文 | 代理（`/`） | 服务器（`/local/x`，后接第二个请求） |
| --- | --- | --- |
| 请求行或字段里有 NUL | 400 | — |
| `Transfer-Encoding: gzip` / 乱码 / `gzip, chunked` | 500 | 两个 200（A1） |
| `x chunked` | — | 400 |
| chunk-size 后 BWS / 扩展乱码 | 接受，转发 CL 3 | 两个 200 |
| `HTTP/2.0`、`HTTP/9.5` | 按 1.1 转发 | 两个 200 |
| `GET /`（0.9） | 接受 | — |
| 两行 Host / 两行 CL / 空 Host | 400 | 400 |
| 裸 LF、`\r\r\n` 前导 | 400 | — |
| obs-fold | 转发成一行 | — |
| TE + CL | 接受，转发 CL 3 | — |
| HTTP/1.0 + chunked + keep-alive | 两个响应（A3） | 两个 200 |
| `chunked;a=b`、值里 CTL、chunk 数据后多余字节、trailer 里 NUL、userinfo、冒号前空白 | 400 | — |
| `Content-Length: 003` | 转发 `Content-Length: 3` | — |
