# WAF：规则看到的与后端执行的

对象：ModSecurity v3（libmodsecurity 3.0.18，经 ModSecurity-nginx 1.0.5 挂在 nginx 上，规则一般是 OWASP CRS）与 Coraza 3.8.1（Go，`coraza/http` 中间件与 coraza-caddy 2.7.0）。代码在 `theories/Waf.v`，不含 Admitted、不依赖公理（`scripts/check-assumptions.sh` 的 `CheckWaf` 段）。依据全部是读源码，没有在真实环境复现。

## 模型

WAF 在模型里是一个**检查器**，不是一个新的解析器。两个开源 WAF 都检查宿主已经解析好的请求：

| | 方法、target | 字段 | 内容 |
| --- | --- | --- | --- |
| ModSecurity-nginx | `msc_process_uri(r->unparsed_uri, 请求行的方法)` | `r->headers_in` 全部 | access 阶段调 `ngx_http_read_client_request_body` 读完整个内容（已去 chunked），再逐缓冲区 `msc_append_request_body`；proxy 在 content 阶段才开始，所以 `proxy_request_buffering off` 时转发的也是已检查的内容 |
| Coraza（Go 中间件） | `req.Method`、`req.URL.String()` | `req.Header`、`req.Host`、`req.TransferEncoding` 的每个值 | 调下一个 handler 之前 `tx.ReadRequestBodyFrom(req.Body)`（`net/http` 已去分帧），然后把 `req.Body` 换成 `io.MultiReader(已检查部分, 剩余部分)` |

所以对一个在线 WAF，字节只被切一次（宿主的解析器），「WAF 看到的是不是后端执行的」拆成两个问题：

1. **分帧**：后端从宿主转发的字节里切出的，是不是恰好宿主解析出的那些请求？这就是宿主与后端的配对定理（`ReqFwd.be_stream_prefix`、`ReqFwdDev.be_stream_prefix_on`），nginx 在前、nginx/HAProxy/任意 RFC profile 在后已经证过。
2. **覆盖**：WAF 放行的每个请求，规则是否看到了它的全部？这里 WAF 自己唯一的决策点是内容上限（`SecRequestBodyLimit`、`SecRequestBodyLimitAction`）。

定义：

- `insp`：规则看到的一个请求（方法、target、字段、被检查的那部分内容）；`iview` 取方法、target、被检查的内容。
- `waf_cfg`、`waf_body`：内容访问开关、上限、超限动作；`waf_body` 给出规则看到的内容，或 `None`（因长度拒绝）。
- `waf_front F c rules (i, w)`：属于前端类 `F` 的一个转发 `w`，与同一次解析得到的检查 `i`，且规则放行了它。被规则拒绝的请求不转发，不出现。检查的字段不受约束（是客户端的字段，前端会改写），下面的定理都不依赖它们。

**bypass 的判据**：后端执行的第 j 个请求，不等于 WAF 在第 j 个位置检查并放行的那个请求（方法、target、或内容不同，或者 WAF 那里根本没有第 j 个）。`waf_no_bypass` 证明的是它的否定，且对任意 `rules` 成立；每个见证都另给一条具体规则，被执行的请求过不了它。

## 两个 WAF 的内容上限（读源码）

| | libmodsecurity 3.0.18 | Coraza 3.8.1 |
| --- | --- | --- |
| 内容访问默认 | 未设置算 On（`requestBodyAccess`） | Off（`NewWAF`）；推荐配置 On |
| 上限默认 | 134217728（`kRequestBodyDefaultLimit`）；0 表示不限 | 134217728；推荐配置 13107200 |
| 超限动作默认 | Reject（`bodyLimitAction`） | Reject |
| 何时算超限 | 长度 **大于** 上限（`limit < len + current_size`） | 长度 **大于等于** 上限（`io.CopyN` 读满上限即拒绝） |
| Reject | 403（只在引擎 On 时；DetectionOnly 不拒绝） | 413 |
| ProcessPartial | 写入前 `limit` 字节后返回 0，连接器停止传缓冲区，请求照常转发 | 读前 `limit` 字节检查，`MultiReader` 把剩下的接回 `req.Body` |

在 `Waf.v` 里：`modsec_cfg`、`coraza_cfg`、`modsec_default`、`coraza_default`、`coraza_recommended`；`coraza_rejects_at_limit` 是边界差一个字节的计算（Coraza 拒得更多，不是 bypass）。

## 定理

| 定理 | 内容 |
| --- | --- |
| `full_reject`、`full_modsec`、`full_coraza` | 内容访问 On 且动作 Reject 时，放行的请求内容都被完整检查（`full`） |
| `not_full_off`、`not_full_partial` | 访问 Off 或 ProcessPartial（上限 > 0）不是 `full` |
| `waf_no_bypass` | 任意前端类 `F`、在 `F` 上忠实的任意后端、任意规则、`full` 配置：后端执行的请求按位置就是规则检查并放行的请求的前缀（方法、target、内容都相同），一个也不多 |
| `waf_exec_allowed` | 反过来读：后端执行的每个请求都被规则完整检查并放行过 |
| `msn_no_bypass_ngx`、`msn_no_bypass_hap` | ModSecurity 在 nginx 里，前端类 `NgxNgx.ngx_front_x`（默认、keep-alive、WebSocket、任意非分帧 `proxy_set_header`、字段值 CTL、不透明 target），后端 nginx 或 HAProxy |
| `msn_no_bypass_rfc` | 前端类 `Pair.ngx_front`，后端任意 RFC profile |
| `msn_no_bypass_h2_ngx`、`msn_no_bypass_h2_hap`、`msn_no_bypass_h3_ngx` | HTTP/2、HTTP/3 客户端经 nginx（`NgxH2Pair` 的降级类） |
| `msn_no_bypass_cl0` | CL.0 后端（`BodyDev`），在偏差不作用于带内容请求的前提下 |
| `waf_no_bypass_close` | 同上，后端可以在一个请求后关闭连接（`Expect.faithful_close_on`：httpd、Tomcat、Envoy） |
| `msn_no_bypass_ap` | ModSecurity 在 nginx 里（前端类 `NgxTomcat.ngx_front_vis`），后端 Apache httpd 2.4.72（`ApacheReq.apache_be`） |
| `msa_no_bypass_ngx`、`msa_no_bypass_hap`、`msa_no_bypass_rfc`、`msa_no_bypass_ap` | ModSecurity v2（mod_security2 2.9.16）在 Apache httpd 里，前端类 `ApachePair.ap_front`（mod_proxy_http），后端 nginx、HAProxy、任意 RFC profile、httpd；`modsec2_cfg`：Reject 时与 v3 同一语义（长度大于上限即 413），`full_modsec2` |
| `coraza_no_bypass_ngx`、`coraza_no_bypass_hap`、`coraza_no_bypass_rfc`、`coraza_no_bypass_ap`、`coraza_no_bypass_go` | Coraza 在 Go `net/http` 里，前端类 `GoPair.go_front`（`httputil.ReverseProxy`），后端 nginx、HAProxy、任意 RFC profile、httpd、Go（`GoReq.go_be`）；前提是 Coraza 看到的 `req.URL.String()` 与写给上游的 `URL.RequestURI()` 相同 |
| `msn_no_bypass_go`、`msa_no_bypass_go` | ModSecurity（nginx 或 httpd）在前，Go 在后 |
| `coraza_app_body_whole`、`inproc_exec`、`inproc_no_bypass` | 进程内（WAF 与应用共用一次解析，如 Coraza 的 `WrapHandler`）：应用读到的总是整个内容；配置 `full` 时就是规则检查过的内容 |

## bypass 见证（都在模型上算出）

| 见证 | 配置 | 规则看到的 | 后端执行的 | 需要解析分歧吗 |
| --- | --- | --- | --- | --- |
| `partial_bypass` | 两个 WAF，上限 4，ProcessPartial | `POST /x`，内容 `aaaa` | `POST /x`，内容 `aaaaevil`（nginx、HAProxy、strict 后端都一样） | 不需要：只是覆盖不全 |
| `inproc_partial_bypass` | Coraza 进程内，同上 | `aaaa` | 应用读到 `aaaaevil` | 不需要 |
| `msn_set_cl_bypass` | `proxy_set_header Content-Length 0`，keep-alive 上游 | `POST /p`，内容是 `GET /admin ...` | `POST /p` 与 `GET /admin` | 要（`NgxNgx.ngx_ngx_set_cl_smuggles`） |
| `msn_cl0_bypass` | CL.0 后端 | `POST /x`，内容是 `GET /evil ...` | `POST /x` 与 `GET /evil` | 要（`BodyDev.cl0_backend_smuggles`） |
| `msn_uri_var_bypass` | `proxy_pass http://b$uri` | target 仍是百分号编码的 `/a%20HTTP/1.1%0D%0A...` | `GET /a` 与 `GET /admin` | 要（`NgxNgx.ngx_ngx_uri_var_smuggles`） |
| `msn_ws_101_bypass` | keep-alive 上游对无 `Upgrade` 的请求回 101 | `GET /s` | `GET /s` 与 `GET /admin`（隧道字节，ModSecurity 不检查） | 要（`NgxNgx.ngx_ngx_ka_101_smuggles`） |

结论：对在线 WAF，**分帧层面的 WAF bypass 恰好就是宿主与后端之间的走私**；已有的每个走私见证都是一个与规则无关的 WAF bypass，已有的每条配对定理加上 `full` 配置就是一条 no-bypass 定理。WAF 自己只多出一个维度：内容上限动作。ProcessPartial 不需要任何解析器分歧就能绕过内容规则。

## 没做的

- **Coraza 的 target**：Coraza 检查 `req.URL.String()`，`httputil.ReverseProxy` 写给上游的是 `URL.RequestURI()`（path 重新转义、query 原样）；`coraza_*` 只说两者相同的请求，两者不同时（absolute-form、转义被改写）规则看到的 target 与后端收到的不同，没有建模。Caddy `reverse_proxy` 用自己的 transport，也没有单独建模。
- **ModSecurity v2 的 ProcessPartial**：mod_security2 在越过上限的那个 bucket 读完后才停，检查的前缀长度取决于 bucket 切分，没有建模；只用了 Reject。
- **httpd 的 target 规范化**：`waf_front` 要求检查的 target 等于转发的 target；mod_proxy_http 默认转发规范化后的 target，而 ModSecurity 看的是 `r->unparsed_uri`，所以 `msa_*` 只说规范化不改变 target 的请求（或 `nocanon`）。
- **规则本身**：`rules` 是任意谓词，CRS 的变换（`t:urlDecodeUni`、`t:normalizePath`）、paranoia level、multipart/JSON/XML 内容解析与后端的内容解析是否一致，不在本文件。这是另一类 WAF bypass（内容解析分歧），与分帧无关。
- **target 规范化**：`proxy_pass` 带 URI 部分时 nginx 转发规范化后的路径（`NgxUri`），规则看的是 `r->unparsed_uri`；本文件只覆盖不带 URI 部分的 `proxy_pass`，`$uri` 变量的情形只给了见证。
- **DetectionOnly**：什么都不拒绝，不建模。
- **闭源 WAF**（Cloudflare、AWS WAF 等）：只能当一个黑盒前端，没有源码可读，前端类要靠实测给出。
- **真实环境复现**：没有做。
