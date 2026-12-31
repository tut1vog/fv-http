# DELTA-IV-Q1：真实代理接会提前响应的源站

问题：源站可能在请求正文收完之前就给出响应。nginx 1.31.10 或 HAProxy 3.5.0 之后接 Node.js 26.15.1 或 Tomcat 11.0.30，都用默认配置并复用上游连接，响应会不会交给错误的请求？

[DELTA-IV-B1](delta-iv-b1.md) 证明：对整类“较弱”的源站，代理必须遵守一条严格的复用规则 `bare`，即请求有正文时，响应用完后不再复用这条连接。两个真实代理都没有这条规则。本阶段问：对真实的 Node.js，这条规则是否真的必要。

## 一、结论

| 组合 | 响应归属正确的条件 | 定理 |
| --- | --- | --- |
| 代理 + Node.js（默认配置） | 没有一个请求在响应结束之后，其余部分才被解析器拒绝或超时。这个条件恰好充要 | `NodeCause.node_exact_in` |
| nginx + Node.js（默认配置） | 只剩超时：没有一个请求在响应结束之后仍未在 `requestTimeout`（默认 300 秒）内收完。这个条件恰好充要 | `NodeNgx.nginx_sized`、`NodeNgx.node_sized` |
| HAProxy + Node.js（默认配置） | 同上，另需每个请求的完整文本都能被 llhttp 接受 | `NodeNgx.node_whole` |
| 任一代理 + Tomcat（非异步 servlet） | 没有额外条件 | `TomcatSource.tomcat_right` |

所以 `bare` 不是真实 Node.js 之后的必要规则。它对整类较弱的源站必要，是因为那一类允许源站无缘无故地再给一次响应；Node.js 只在两种情况下才会。

结论是归属正确，不是每个请求都得到响应：Tomcat 与 Node.js 都可能在提前响应之后关闭连接（`TwoSources.cut_run`）。

## 二、Node.js 什么时候会多给一次响应

响应结束之后，Node.js 的解析器仍在读这个请求剩下的正文。此时若出错，`socketOnError` 会再写一个 4xx。源码中有两个原因，说的都是这个请求剩下的部分：

1. 剩下的字节被解析器拒绝（400）；
2. 从第一个字节起 300 秒内没有收完（408）。

`NodeCause` 把它们作为一个关于请求的性质 `bad`，它只说收到的字节与时间，不提响应。由此证明：

- 没有这样的请求，Node.js 就提供较强的源站保证，与任何守序的代理组合都正确（`NodeCause.cause_once`、`NodeCause.cause_right`）；
- 只要有一个，不论是第几个，就存在一次归属错误的执行。即使代理像 nginx 那样，等请求全部写出、响应全部收到之后才复用连接，也是如此（`NodeCause.cause_wrong`）。

## 三、第一个原因在 nginx 之后不会出现

这里不再把“被解析器拒绝”当作假设，而是用已有的 llhttp 函数模型判断：

- llhttp 拒绝的字节，后面再来什么也还是拒绝（`LlhttpSent.ll_req_err`）。所以一个能被完整接受的请求，没有哪一部分会被拒绝（`LlhttpSent.ll_req_part`）；
- 一个长度字段正确、没有 `Transfer-Encoding` 与 `Upgrade` 的请求，头部一旦读完，正文必定读完，并且恰好停在它的末尾（`LlhttpSent.head_whole`）；
- nginx 代理模型写出的请求都是这样的（`NodeNgx.nginx_sized`、`NodeNgx.nginx_writes_sized`）。默认配置下它先收完正文，再用长度字段发送，分块的客户端请求也是如此。

头部仍可能被拒绝，例如字段值含控制字符。那时响应还没有开始，Node.js 只给一个 400，归属不受影响。

HAProxy 会边收边发，并用分块编码转发分块的请求。它的结论因此以“完整文本能被 llhttp 接受”为前提。没有证明这个前提对它写出的每个请求都成立，特别是带尾部字段的请求。

## 四、对使用者的意义

nginx 之后的 Node.js，要排除剩下的超时情形，任取其一即可：

- 让 `clientError` 监听器在出错时只关闭连接，不写响应（`NodeSource.node_quiet_right`）；
- 代理在有正文的请求之后不复用连接（B1 的 `bare`）。

这两条都是充分条件，不是唯一的办法。

## 五、四个问题

1. **新的安全知识。** 默认配置的 Node.js 出现归属错误的准确条件，以及 nginx 的写法排除了其中一个原因。源站“可能多答一次”本身不足以说明代理的复用规则必须更严，还要看它在什么情况下多答。
2. **适用范围。** HTTP/1.1，一条上游连接，不使用流水线的代理。nginx 1.31.10 开启上游长连接并缓冲请求正文；HAProxy 3.5.0；Node.js 26.15.1 默认的 `clientError` 处理；Tomcat 11.0.30 的非异步 servlet。
3. **证明与依据。** 上面的定理都经过证明，没有公理。llhttp 与 nginx 写出请求的部分建立在已有的函数模型上。以下来自源码阅读，没有证明：Node.js 的 `server.js` 与超时检查，Tomcat 的机制，两个代理的复用条件（nginx 的 `ngx_http_upstream_free_keepalive_peer` 要求 `request_body_sent`；HAProxy 的 `h1s_destroy` 要求请求与响应都已结束）。
4. **哪些假设可能改变结论。** 见下表。

| 编号 | 没有证明或没有覆盖的内容 | 会改变结论吗 |
| --- | --- | --- |
| DELTA-O53 | 请求在响应结束后超过 300 秒仍未收完，在 nginx 之后能否发生 | 会。能发生，就有归属错误的执行 |
| DELTA-O54 | HAProxy 写出的分块请求，包括尾部字段，llhttp 是否都接受 | 会，只影响 HAProxy + Node.js |
| DELTA-O55 | 把两个代理的字节级模型与 Node.js、Tomcat 接成联合执行。目前请求边界一致在 nginx 与 Node.js 之间已有证明（`NgxNode.pair_ngx_node_reads`），响应定界一致与 Tomcat 一侧没有。暂缓，需要时再做 | 可能 |
| DELTA-O48 | Tomcat 的异步 servlet | 会 |

nginx 的 WebSocket 配置不在内。没有运行过真实软件。
