# Node.js 26.15.0 `http` 模块（llhttp 9.5.0）的 H1 profile（函数模型 + 精化证明，实测只做确认）

这份 profile 走的是 nginx、HAProxy 那条路：先把 llhttp 的状态图逐状态写成 Rocq 函数模型，再**证明**模型与规范的关系，偏差由证明里证不过的地方给出，每条偏差都是一条定理（模型接受、而任何 RFC profile 都不接受，或者 RFC 要求关闭连接）。真实的 Node.js 只用来**确认**这些结论：把每条见证发给 Node.js 26.15.0，看到的行为都和模型的计算一致。没有做差分测试或 fuzzing，结论也不依赖它们。

下文每条结论都标了出处：

- **证明**：Rocq 定理，`scripts/check-assumptions.sh` 检查过不含 Admitted、不依赖公理；
- **读源码**：模型按源码逐状态转写，这一步没有机器检查（llparse 生成的 C 没有和模型对过）；
- **实测**：在 Node.js 26.15.0 上看到了同样的行为（`validation/node/witnesses.py`，结果在 `validation/node/results.md`）。

| 项 | 内容 |
| --- | --- |
| 版本 | Node.js v26.15.0（commit d818f1a8），自带 llhttp 9.5.0（llhttp tag v9.5.0，commit 51a7cb1f）；`process.versions.llhttp` 实测为 9.5.0 |
| 配置 | `http.createServer()` 的默认值：不设 `insecureHTTPParser`、`httpValidation`，不加 `--insecure-http-parser`，于是 `calculateLenientFlags` 返回 `kLenientNone`（common.js:317–327）；`requireHostHeader = true`；没有 `upgrade` 监听器时 `shouldUpgradeCallback` 为假（server.js:626） |
| 模型 | `theories/Llhttp.v`：请求行、字段节（含逐字段的 Content-Length / Transfer-Encoding / Connection / Upgrade 自动机）、chunked、一条消息 `ll_req`、一条连接 `ll_stream` |
| 定理 | `theories/LlhttpHeaders.v`：`node_profile` 与 `ll_headers_refines`；`theories/LlhttpReq.v`：`node_req_agree`；`theories/NodeReq.v`：十八条偏差的见证、Node.js 读循环 `node_feed` |
| 实测 | `validation/node/witnesses.py`（启动 `server.js` 回显服务器，逐条发送），结果 `validation/node/results.md` |

源码位置的缩写：T = llhttp `src/llhttp/http.ts`，U = `src/llhttp/url.ts`，K = `src/llhttp/constants.ts`，N = `src/native/http.c`（都在 llhttp v9.5.0）；J = Node.js `lib/internal/http/server.js`，C = `src/node_http_parser.cc`（都在 v26.15.0）。

## 两层

1. **llhttp**：llparse 写的状态图（T、U），编译成 C；`http.c` 里手写的 `llhttp__before_headers_complete`（N:11）和 `llhttp__after_headers_complete`（N:37）决定有没有内容、内容怎么分帧、是不是升级。分帧完全在这一层。Node.js 默认不开任何 lenient 标志，所以 http.ts 里每个 lenient 分支都走严格的一边，模型只写了这一边。
2. **Node.js 的 JavaScript 层**：J 的 `parserOnIncoming` 检查 HTTP/1.1 有没有 Host（J:1429，只看有没有，不看几个、不看值）、处理 `Expect`、决定升级给不给 `upgrade`/`connect` 监听器（J:1139）；C 的 `Parser::Execute`（C:897–930）把每次读到的缓冲区交给 llhttp。这一层不改 llhttp 切出的边界，但有一处会**丢字节**（D16），见下文。

llhttp 只认它方法表里的方法（K:206–340，含 RTSP 与 ICE 的方法），也只认 HTTP、RTSP、ICE 三种协议名。

## 证明了什么

| 定理 | 内容 |
| --- | --- |
| `LlhttpHeaders.ll_headers_refines` | llhttp 的字段节状态机**恰好**接受 `Fields node_profile` 的字段节，字段相同、结束位置相同；llhttp 多做的事都在逐字段的 `lindex_all` 里，它只会拒绝或置标志。头部和 trailer 用同一组状态（T:1100），所以对两者都成立 |
| `LlhttpReq.ll_reqline_back` | llhttp 读完的请求行一定是：CR/LF 的任意组合、方法表里的方法、一串 SP、URL 字节（0x21–0x7E）、（可选）一串 SP 和 `HTTP|RTSP|ICE/d.d`、CRLF |
| `LlhttpReq.ll_chunked_agree` | llhttp 与任一 profile 都读完一段 chunked 内容时，读出的数据、trailer 和结束位置相同 |
| `LlhttpReq.node_req_agree` | **分帧一致**：llhttp 接受一条请求、某个 RFC profile 也接受同样的字节时，两边的方法、target、版本（且协议一定是 HTTP）、字段节都相同；除了「升级提前退出」（非 CONNECT 的 Upgrade 请求，按 llhttp 的计算没有内容）以外，内容、trailer 和下一条请求的起点也相同 |
| `NodeReq.node_dev_*` | 十八条偏差，每条一个见证：模型接受，而 `forall p, ~ exists r rest c, Req p w r rest c`（任何 profile 都不接受，经 `spec lenient` 计算）或「任何 `Req` 都要求关闭连接」 |
| `NodeReq.node_dev_upgrade_chunked` | `node_req_agree` 的例外是真的：存在一条报文，llhttp 认为没有内容并升级，而一个 RFC profile 读出一段 chunked 内容和其后的下一条请求 |

`node_req_agree` 的意思是：除 D18 那一种情形外，Node.js 与任何合规实现之间的分歧都只是「一边接受、一边拒绝」（或者连接要不要保持），不会是「两边都接受、却切在不同的字节上」。走私需要的是后者，所以 D1–D15 单独看都不会挪动边界；能挪动边界的是 D16–D18，它们都不在语法层，而在升级与连接状态上。

## 决策点上的取值（`node_profile`）

「字段节」一栏的取值由 `ll_headers_refines` 证明（模型对这些点的选择是唯一使等价成立的选择）；其余取值读源码得出，实测确认。

| 决策点 | 取值 | 依据 | 出处 |
| --- | --- | --- | --- |
| `bare_lf_start`（请求行裸 LF） | `false` | U:181–185，URL 后单独的 LF 是 `HPE_CR_EXPECTED`；版本后同（T:532） | 读源码，实测 400 |
| `bare_lf_fields` / `bare_lf_trailer` | `false` / `false` | 字段值后必须 CR LF | **证明**，实测 400 |
| `skip_leading_empty` | `true` | T:276–277 `start` 跳过 CR 和 LF（单独的 CR 也跳，见 D1） | 读源码，实测 |
| `lenient_request_line` | `true` | T:490 与 `req_spaces_before_url` 允许一串 SP；HTAB、VT、FF 不算分隔 | 读源码，实测（双 SP 接受，HTAB 400） |
| `consume_ws_lines` | `false` | 第一行以 SP 开头是 `HPE_UNEXPECTED_SPACE` | **证明**，实测 400 |
| `unfold_obs_fold_fields` / `_trailer` | `false` / `false` | 续行以 SP/HTAB 开头是错误（没有 `LENIENT_HEADERS`） | **证明**，实测 400 |
| `te_with_cl` | `false` | T:608、T:616：两者同时出现是错误 | 读源码，实测 400 |
| `cl_duplicates` | `false` | T:783 第二行 Content-Length 是错误；`1, 1` 不是数字 | 读源码，实测 400 |
| `te_in_http10` | `true` | 不看版本；但连接保持的决定与 RFC 不同，见 D15 | 读源码，实测 |
| `other_codings` | `true` | 只看最后一个元素是不是 `chunked`（T:747–770） | 读源码，实测 |
| `chunked_params` | `false` | `chunked;x=1` 不进 `header_value_te_chunked_last`，不算 chunked，于是 TE 而非 chunked，回 400（N:37）；带 Upgrade 时例外，见 D18 | 读源码，实测 400 |
| `comp_params` | `true` | `gzip;q=1` 作为普通 token 通过 | 读源码，实测 |
| `bare_cr_start` / `bare_cr_fields` / `bare_cr_trailer` / `bare_cr_chunk` | `false` | CR 后必须是 LF | 字段节**证明**，其余读源码；实测 400 |
| `nul_sp_fields`、`ctl_fields`（及 trailer） | `false` | 字段值只允许 HTAB、SP、VCHAR、obs-text（K:444） | **证明**，实测 400 |
| `userinfo_ok` | `true` | U 的 `server_with_at` | 读源码，实测 |
| `ws_colon` | `false` | 冒号前的空白不是 token 字节 | **证明**，实测 400 |

逐字段的特殊处理（`lindex`，读源码）：名字不区分大小写地比对 `content-length`、`transfer-encoding`、`connection`、`proxy-connection`（K:505，与 Connection 同等对待）、`upgrade`；Content-Length 是 u64 十进制，溢出即错；`chunked` 之后再出现 Transfer-Encoding 是错误（T:733）；Connection 的 `close`、`keep-alive`、`upgrade` 分别置标志，多行 Connection 的标志按「或」累积。

## 偏差：模型接受、任何 profile 都不接受

「出处」一栏：所有见证的「模型接受、规范拒绝」都是**证明**（`NodeReq.v` 的定理）；「实测」表示 Node.js 26.15.0 上看到的一样。

| # | 行为 | 见证 | 定理 | 源码 | 出处 |
| --- | --- | --- | --- | --- | --- |
| D1 | 请求行前的单独 CR 当作空行跳过 | `\r\r\nGET / …` | `node_dev_lead_cr` | T:276 | 证明 + 实测 |
| D2 | 版本 `HTTP/2.0` 当作 HTTP/1 请求接受（0.9、1.0、1.1、2.0 都收） | `GET / HTTP/2.0` | `node_dev_h20` | T:306 | 证明 + 实测 |
| D3 | 协议名 RTSP、ICE 也在同一个解析器里接受 | `GET / RTSP/1.0` | `node_dev_rtsp` | T:493–500 | 证明 + 实测 |
| D4 | target 收 0x21–0x7E 的任意字节（`{}"\|^` 等），片段 `#f` 也收下 | `GET /a{b}#f` | `node_dev_target` | K:374、U | 证明 + 实测 |
| D5 | `*` 后面还有字节 | `GET *x` | `node_dev_star` | U:82 | 证明 + 实测 |
| D6 | authority 里两个 `@`（只拒绝紧挨着的 `@@`） | `http://a@b@c/` | `node_dev_two_at` | U:104–109 | 证明 + 实测 |
| D7 | HTTP/0.9 请求行后面照样读字段节和内容，并保持连接 | `GET /x` + Host + `Content-Length: 3` + `abc` | `node_dev_h09`、`node_h09_keep` | T:458–466（0.9 直接进 `headers_start`） | 证明 + 实测（应用看到 v0.9 的请求和下一条请求） |
| D8 | Transfer-Encoding 的元素不必是 token，只看最后一个是不是 `chunked` | `a@b, chunked` | `node_dev_te_junk` | T:747–770 | 证明 + 实测 |
| D9 | chunk-ext：空名字、空值、token 值里夹引号 | `1;=x`、`0;a=`、`0;a=b"c"` | `node_dev_ext_*` | T:1011–1050 | 证明 + 实测 |
| D10 | 两个 Host | `Host: a` `Host: b` | `node_dev_two_host` | J:1429 只看有没有 | 证明 + 实测 |
| D11 | CONNECT 用 origin-form target | `CONNECT /x` | `node_dev_connect_path` | N:11 | 证明 + 实测（没有 `connect` 监听器时连接被销毁） |
| D12 | Upgrade 请求带不合法的 Transfer-Encoding（`gzip`）：llhttp 先判定升级、不再检查 TE | `Upgrade` + `Connection: upgrade` + `TE: gzip` | `node_dev_upg_te`、`node_upg_te_upgrade` | N:37–60 | 证明 + 实测 |
| D13 | HTTP/1.0 的 `Connection: keep-alive, close`：保持连接 | | `node_dev_ka_close` | N:156（非 1.1 只看 keep-alive） | 证明（任何 `Req` 都要求关闭）+ 实测（下一条请求交给了应用，回应没发出去） |
| D14 | HTTP/1.0 的 `Proxy-Connection: keep-alive`：保持连接 | | `node_dev_proxy_ka` | K:505 | 证明 + 实测 |
| D15 | HTTP/1.0 带 chunked 和 keep-alive：保持连接（RFC 9112 §6.1 要求关闭） | | `node_dev_h10_chunked` | N:156 | 证明 + 实测 |
| D16 | Upgrade 请求后面的字节，在同一次读里就丢掉，在下一次读里就当作新请求 | `U+N2` 一次发 vs 分两次发 | `node_dev_upgrade_split`、`node_upgrade_next_read` | C:922–929、J:626 | 证明（`node_feed` 模型）+ 实测 |
| D17 | `Connection: close`（含 **trailer 里的** close）后同一次读里还有请求：回 400，而且 400 代替了第一条请求的回应 | close + 流水线请求 | `node_close_pipe`、`node_trailer_close`、`rfc_trailer_close` | T:1158、J:1021 | 模型计算 + 实测 |
| D18 | Upgrade 请求的 TE 是 `chunked;x=1`：llhttp 认为没有内容并升级，带 `chunked_params` 的 profile 读出 chunked 内容和其后的下一条请求 | 见定理 | `node_dev_upgrade_chunked` | T:755–770、N:37 | 证明 + 实测（无监听器时内容和下一条请求被丢掉；有监听器时它们成了 `head`） |

D1、D7 在 nginx、Tomcat 上也有同名偏差；D13–D15 与 nginx 的连接偏差（`NgxConn`）同属一类。

### 从 D16–D18 看 Kettle 的几类攻击

对照 `docs/kettle-mapping.md`：

- **第 9 类（连接状态、pause-based desync）**：D16 是一个读边界决定边界的实例。`NodeReq.node_feed` 把「每次读到的缓冲区」作为输入，同一串字节分一次读还是两次读，应用看到的请求数不同（`node_dev_upgrade_split`）。被丢掉的那次读之后，下一次读里的请求照常回答（`node_upgrade_next_read`）：一个对 Node.js 流水线发送的前端，会把第三条请求的回应当成第二条的——这是响应队列错位，第 3 类的前提。这是本仓库第一次把「读边界」写进模型。
- **第 1 类（TE 混淆）**：D18 是 `node_req_agree` 唯一的例外，也是一处真正的边界分歧：前端（按 `chunked_params` 读）认为 `1\r\nZ\r\n0\r\n\r\n` 是内容、后面是第二条请求；Node.js 认为请求在空行处结束并升级。有 `upgrade` 监听器（WebSocket 服务器的常见情形）时，内容和第二条请求一起进了升级后的 socket；没有时被丢掉。D12 是同一条路径上的「接受与拒绝」分歧。
- **第 3 类（响应队列投毒）**：D17 让一条合法请求的回应被 400 取代，前端看到的回应数和请求数对不上。
- **第 2 类（头部混淆）**：D1、D7、D8、D9 都是「能表达、已证、不挪边界」的接受分歧，单独不构成走私；与另一跳的相反选择组合时才有用。

## 限制：RFC 允许接受、Node.js 拒绝

限制不挪动边界：Node.js 回 4xx 并关闭（读源码，部分实测）。

| 行为 | 见证 | 源码 |
| --- | --- | --- |
| 方法只认 llhttp 方法表里的（K:206–340），其他回 400 | `FOO / HTTP/1.1` | T:276 起的 `after_start_req`；实测 400 |
| 版本只认 0.9、1.0、1.1、2.0 | `HTTP/1.2` | T:306；实测 400 |
| 请求行用 HTAB 分隔 | `GET\t/` | 实测 400 |
| Content-Length、chunk-size 超过 2^64 − 1 | | llhttp `mulAdd` |
| 头部总长超过 16 KiB（`maxHeaderSize`）回 431 | | C、J |
| Expect 不是 `100-continue`（只对 1.1）回 417 | `Expect: foo` | J；实测 417 后下一条请求照常回答 |
| HTTP/1.1 没有 Host 回 400 | | J:1429；实测：同一次读里的下一条请求仍交给了应用，它的回应没发出去 |

另外，`maxHeadersCount`（默认 2000）只截断 `req.headers`，不改变解析，不算限制。

## schema 表达不了的地方

| # | 内容 |
| --- | --- |
| G1 | 请求行前的单独 CR（D1）：`skip_leading_empty` 只管空行。**已补**：`Schema.node_lead_dev = [SkipBareCr]`，语义是 `XReqLine.XL_cr`，见证 `node_dev_lead_cr`（`Schema.node_reqline_dev_witnessed`） |
| G2 | HTTP/0.9 行后接字段节（D7）、RTSP/ICE 协议名（D3）、HTTP/2.0（D2）：规范的请求行只有 `HTTP/1.x` |
| G3 | 方法白名单：规范接受任何 token 方法，没有「只认这些方法」的决策点。**已补成限制**：`Schema.v` 的 `LMethodAllow`，列在 `node_limits` |
| G4 | 升级提前退出（D12、D18）：内容分帧依赖 Upgrade/Connection 标志，规范里升级不影响分帧 |
| G5 | 连接保持（D13–D15）：规范把 `persistent` 写死为 RFC 9112 §9.3，没有「HTTP/1.0 只看 keep-alive」的选择 |
| G6 | 读边界（D16）：`Req`/`stream` 的输入是字节串，不是一列读；`node_feed` 是本仓库第一个以读为单位的模型，还没有对应的规范侧关系 |

## 配置

| 配置 | 效果 |
| --- | --- |
| `insecureHTTPParser: true`、`--insecure-http-parser` 或 `httpValidation: 'insecure'` | `kLenientAll`：打开 llhttp 全部 lenient 标志（裸 LF、obs-fold、CL+TE 等），模型不覆盖 |
| `httpValidation: 'relaxed'` | 只开 `kLenientHeaderValueRelaxed`（common.js:320–321），模型不覆盖 |
| `requireHostHeader: false` | 不检查 Host |
| `shouldUpgradeCallback` / `upgrade` 监听器 | 决定 D16、D18 里升级后的字节是给监听器还是丢掉 |

## 客户端方向

没有做。Node.js 的 `http.request` 用同一个 llhttp 以 `HTTP_RESPONSE` 类型解析响应，状态行与字段节的状态图大部分共用；后续可以照 `docs/curl-profile.md` 的 `RProfile` 写，字段节部分可以直接复用 `ll_headers_refines`。
