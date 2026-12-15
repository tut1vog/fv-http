# 浏览器作 HTTP/1.1 客户端：client-side desync

`theories/Browser.v` 给浏览器建了一个 HTTP/1.1 客户端模型，并把它和已有的服务器模型配成对，用来陈述 James Kettle 2022 年的 client-side desync（*Browser-Powered Desync Attacks*）。

攻击的形状：服务器对一个 POST 不读 Content-Length 宣布的内容就回答，并且保持连接（`BodyDev` 的偏差）；浏览器读完这个回答后复用连接发下一个请求；服务器把留在连接上的内容当成下一个请求的开头。攻击者是受害者浏览器里的一个网页，只能做 `fetch` 或表单能做的事。

## 模型

| 部分 | 定义 | 依据 | 可信度 |
| --- | --- | --- | --- |
| 攻击者能控制什么 | `fetch`、`fetch_allowed` | Fetch 标准；Chromium `net/http/http_util.cc` 的 `kForbiddenHeaderFields`、`kForbiddenMethods`、`IsValidHeaderValue` | 标准文本，高 |
| 浏览器写出的请求 | `br_write` | Chromium `HttpNetworkTransaction::BuildRequestHeaders`（Host、`Connection: keep-alive`、有内容或 POST/PUT 时写 Content-Length）、`HttpStreamParser::SendRequest`（小内容和头部合在一次写里） | 源码，高 |
| 连接复用 | `chrome_reuse`、`firefox_reuse` | Chromium `HttpStreamParser::CanReuseConnection`、`HttpResponseHeaders::IsKeepAlive`；Firefox `nsHttpConnection::OnHeadersAvailable`、`CanReuse`、`PushBack`/`Activate`，`nsHttpTransaction::HandleContentStart` | 只有源码，没有规范，低一档 |

`fetch_allowed` 的要点：

- 方法是 token，不是 CONNECT、TRACE、TRACK（不分大小写）。
- `no-cors` 模式与表单只能用 GET、HEAD、POST（表单只有 GET、POST），字段只能是 CORS-safelisted 的四个名字，值里没有 CTL（所以是严格的 `field_ok`）；表单不能加字段。
- GET、HEAD 不带内容。
- 任何模式下都不能设禁用字段名（Host、Content-Length、Transfer-Encoding、Connection、Expect、TE、Upgrade……以及 `proxy-`、`sec-` 前缀），字段值里没有 NUL、CR、LF。
- target 来自 URL 序列化，是合法的 origin-form。
- `cors` 模式下需要预检的请求按「预检通过」算入模型。这只会让安全定理更强（攻击者能力取了上界）。

浏览器自己加的字段（User-Agent、Accept、Cookie、Origin、Referer、Sec-Fetch 等）是参数 `ua`，只要求它们是合法字段、名字不是 Host/Content-Length/Transfer-Encoding（`ua_ok`）。

浏览器不做流水线（Chromium 和 Firefox 现在都没有 HTTP/1.1 pipelining），所以一条连接上服务器读到的就是浏览器在这条连接上依次写出的请求拼起来（`br_conn`）。

## 定理

**页面碰不到分帧。** `br_write_framing`：不论页面怎么调用 fetch，写出的请求没有 Transfer-Encoding，Content-Length 只能是浏览器自己算的那个，Host 只有一个。`br_write_ok`：每个写出都是 `ReqFwd.qser` 能产生的写出（字段值允许 CTL，即 `qw_ok_ctl`）；不用 `cors` 模式时是严格的 `qw_ok`（`br_write_ok_simple`）。

**配对定理：没有 client-side desync。** `pair_browser_on`：对任何在浏览器写出上忠实的服务器，不论哪些页面在浏览器里跑、发了什么，服务器从连接上读到的请求逐位置就是浏览器写出的请求（的前缀），所以浏览器读到的第 i 个回答就是服务器对浏览器第 i 个请求的回答。实例：

| 服务器 | 定理 |
| --- | --- |
| 任何 RFC profile（含 `node_profile`、`tomcat_profile`、`envoy_profile`） | `pair_browser_spec` |
| nginx 1.31.10 | `pair_browser_ngx` |
| HAProxy 3.5.0 | `pair_browser_hap` |
| Node.js 26.15.0（llhttp，`be_node`） | `pair_browser_node`（不含 `cors` 模式：Node 的忠实性只在严格写出上证过） |
| 提前回应后关闭连接的服务器 | `pair_browser_eclose` |
| Tomcat 后端类（懒读内容、提前回应后关闭） | `pair_browser_tomcat` |

**带内容分帧偏差的服务器。** `pair_browser_xspec`：服务器的 `BodyDev` 偏差 `d` 只要在页面带内容的请求上不触发，就仍然没有 desync。`browser_get_only_safe`：`no-cors` 和表单里只有 POST 能带内容，所以一个只对 GET/HEAD/OPTIONS 之类不读内容、对 POST 读内容的服务器，对这类攻击者是安全的（`browser_get_head_options_safe`）。这个结论依赖攻击者被限制在 `no-cors`：`cors_options_smuggles` 说明，预检放行时页面可以给 OPTIONS 带内容，同一个服务器就会读出走私的请求。

**见证。**

- `csd_smuggles`：`fetch('/x', {method:'POST', mode:'no-cors', body:'GET /evil HTTP/1.1\r\nHost: a\r\n\r\n'})`，服务器对 `/x` 不读内容（`cl0_paths`），读出浏览器从没写过的 `GET /evil`。
- `csd_hijack`：页面留下一个不完整的请求 `GET /redirect HTTP/1.1\r\nX: y`，受害者随后在同一条连接上导航到 `/`。服务器把受害者的请求行读进 `X` 的值里，读出的第二个请求是 `GET /redirect`（带着受害者那条请求后面的字段，浏览器的 Cookie 就在其中），所以受害者对 `/` 的导航拿到的是 `/redirect` 的回答。`csd_hijack_reused`：服务器对被跳过内容的 POST 给出普通的 HTTP/1.1 Content-Length 回答时，两家浏览器都会复用连接，攻击成立。

**连接复用。**

- `chrome_reuse`：回答的结尾能找到（Content-Length 或 chunked）；keep-alive（Connection/Proxy-Connection 里第一个 `keep-alive` 或 `close` 说了算，没有时 HTTP/1.1 复用、HTTP/1.0 不复用）；读缓冲里回答之后没有多余字节。
- `firefox_reuse`：任何 `close` 都不复用；408 不复用；HTTP/1.0 只有带 `keep-alive` 才复用；不分帧的回答随连接结束；回答之后多出的字节被推回（`PushBack`）、在下一次 `Activate` 时丢掉，不影响复用。
- `reuse_disagree`：`Connection: keep-alive, close`，Chromium 复用，Firefox 不复用。`reuse_disagree_extra`：回答后面已经有字节时，Chromium 不复用，Firefox 复用（并丢掉那些字节）。
- `csd_needs_reuse`：浏览器不复用时，服务器对这条连接的读法只由攻击者的那一次写出决定：走私出来的东西只能由页面自己的字节组成，受害者后面的请求不在这条连接上。
- `complete_leftover_answered`、`incomplete_leftover_waits`：为什么公开的载荷都把走私请求留成不完整的。完整的走私请求在受害者请求出现之前就被读、被回答了；那个回答要么在第一个回答结束时已经在浏览器缓冲里（Chromium 因此放弃连接，`chrome_extra_no_reuse`；Firefox 丢掉它），要么晚到、被当成受害者请求的回答——取决于时序。不完整的走私请求让服务器等待，受害者的字节到达之前什么都不回答，浏览器看到的是一个干净结束的回答。

## 没有建模的部分

- **时序。** 服务器的下一个回答在浏览器读完当前回答时是否已经到了缓冲里，是 `chrome_reuse`/`firefox_reuse` 的输入 `extra`，不是模型算出来的。
- **浏览器的响应解析器。** 复用函数接收的是回答的视图（状态码、版本、Connection 记号、能否找到结尾），不是字节。Chromium 与 Firefox 的状态行、字段节解析与 RFC 的偏差没有转写。
- **连接池。** 哪些请求会被放到同一条连接上（按 origin、凭据模式、网络分区键分池）没有建模；模型假设受害者的后续请求和攻击者的请求落在同一个池里，这是攻击成立所需的前提，不影响安全定理。
- **流式上传。** Chromium 只在 HTTP/2 及以上允许 `ReadableStream` 请求体，Firefox 不支持，所以 `br_write` 总是 Content-Length 分帧；即便有 chunked 写出，它也是 `qser` 的写出，忠实服务器的结论不变。
- **复用策略的来源。** 两家浏览器的复用策略没有正式规范，模型是从 Chromium 与 Firefox main 分支的源码读出来的（见上表的函数名），没有做实测；可信度比 RFC 部分低一档。
