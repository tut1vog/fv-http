# HTTP/3 条款基线（H3-S0）

本表逐条列出 RFC 9114 与 RFC 9204 中带 BCP 14 关键词的句子，并标注当前状态。「100%」的分母是除「范围外」与「实现上限」之外的全部条目，与 `docs/rfc-requirements.md`、`docs/h2-requirements.md` 的算法一致。

条目由 `scripts/rfc-reqs/extract-html.py` 从 quicwg/base-drafts 仓库 gh-pages 分支上的已发布 HTML（`rfc9114.html`、`rfc9204.html`；2026-12-13 读取）抽取，状态由 `scripts/rfc-reqs/classify-h3.py` 给出。RFC 9114 与 RFC 9204 的 xml2rfc 源文件在本环境能访问的主机上已不存在（发布后 quicwg/base-drafts 删掉了草案源），所以这一条线读的是渲染后的 HTML，关键词由 `<span class="bcp14">` 标出。

两条约定决定了分母：

- **同时约束接收方与发送方的句子，要两边都形式化才算完成**，所以即使接收那一半已经证明，这类条目仍记在发送方阶段 H3-S8。

- **「范围外」只给那些既不能移动报文边界、也不改变接收方接受集的条款**：端点发现、ALPN 与版本协商、连接复用、连接关闭策略、运维限制，以及 QUIC 传输层自己负责的部分（空闲超时、0-RTT 重放）——本开发信任 QUIC，见 `docs/h2-h3-design.md` §1。

## 汇总

| RFC | 已形式化 | 有意近似 | 待做 | 实现上限 | 范围外 | 合计 |
| --- | --- | --- | --- | --- | --- | --- |
| RFC 9114 | 96 | 12 | 47 | 0 | 85 | 240 |
| RFC 9204 | 28 | 0 | 14 | 2 | 3 | 47 |
| 合计 | 124 | 12 | 61 | 2 | 88 | 287 |

范围内（不含范围外与实现上限）共 197 条，已形式化 124 条，约 63%。

## 按阶段的待做条目

| 阶段 | 内容 | 条目数 |
| --- | --- | --- |
| H3-S1 | 帧层全集：变长整数、帧布局、长度自洽与截断 | 0 |
| H3-S2 | 流层：双向流、单向流、控制流与流类型 | 0 |
| H3-S3 | 报文语义：成帧、字段、伪头与 CONNECT | 0 |
| H3-S4 | SETTINGS、初始化顺序与扩展协商 | 0 |
| H3-S5 | 取消、拒绝与错误码 | 0 |
| H3-S6 | 服务器推送 | 0 |
| H3-S7 | QPACK（RFC 9204）：静态表、动态表、编码器/解码器流与阻塞 | 0 |
| H3-S8 | 发送方模型与 QPACK 编码器 | 61 |

## 阶段划分

HTTP/3 分八个阶段补齐，顺序与 HTTP/2 那条线一致：先把帧层与流层做成
全集，再补报文语义，然后是 SETTINGS、取消与推送，最后才是 QPACK 与
发送方模型。QPACK 之所以排在倒数第二，是因为它比 HPACK 多了编码器流、
解码器流与阻塞流三套状态，依赖前面的流层模型。

| 阶段 | 内容 | 依赖 |
| --- | --- | --- |
| H3-S1 | 帧层全集 | 已有 `theories/H3Wire.v` 的变长整数与请求流扫描 |
| H3-S2 | 流层 | H3-S1 |
| H3-S3 | 报文语义 | H3-S2，报文层复用 `H2Msg`/`H2Resp` |
| H3-S4 | SETTINGS 与扩展协商 | H3-S2 |
| H3-S5 | 取消、拒绝与错误码 | H3-S2 |
| H3-S6 | 服务器推送 | H3-S4、H3-S5 |
| H3-S7 | QPACK | H3-S2 |
| H3-S8 | 发送方模型与 QPACK 编码器 | 以上全部 |

与 HTTP/2 不同的两点已经在 `theories/H3Wire.v` 里证过，不随补全而变：
一条流只承载一个请求（`h3_at_most_one_request`），所以 H3 这一侧没有
请求序列可供分歧；RFC 9114 在两个校验点上比 RFC 9113 更严
（`h3_conformance_stronger`），所以 H2 那个 RFC 内部的路由见证在 H3 上
不存在。


## RFC 9114

| # | § | 关键词 | 状态 | 原文 |
| --- | --- | --- | --- | --- |
| 0 | 2.2 | MUST | 范围外：注册表与编辑性条款 | The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown here. |
| 1 | 3.1 | MUST | 范围外：端点发现与 Alt-Svc | Upon receiving a server certificate in the TLS handshake, the client MUST verify that the certificate is an acceptable match for the URI's origin server using the process described in Section 4.3.4 of [HTTP]. |
| 2 | 3.1 | MUST NOT | 范围外：端点发现与 Alt-Svc | If the certificate cannot be verified with respect to the URI's origin server, the client MUST NOT consider the server authoritative for that origin. |
| 3 | 3.1 | MAY | 范围外：端点发现与 Alt-Svc | A client MAY attempt access to a resource with an "https" URI by resolving the host identifier to an IP address, establishing a QUIC connection to that address on the indicated port (including validation of the server certificate as described above), and sending an HTTP/3 request message targeting the URI to the server over that secured connection. |
| 4 | 3.1 | SHOULD | 范围外：端点发现与 Alt-Svc | Connectivity problems (e.g., blocking UDP) can result in a failure to establish a QUIC connection; clients SHOULD attempt to use TCP-based versions of HTTP in this case. |
| 5 | 3.1 | MAY | 范围外：端点发现与 Alt-Svc | Servers MAY serve HTTP/3 on any UDP port; an alternative service advertisement always includes an explicit port, and URIs contain either an explicit port or a default port associated with the scheme. |
| 6 | 3.1.1 | MAY | 范围外：端点发现与 Alt-Svc | On receipt of an Alt-Svc record indicating HTTP/3 support, a client MAY attempt to establish a QUIC connection to the indicated host and port; if this connection is successful, the client can send HTTP requests using the mapping described in this document. |
| 7 | 3.1.2 | MUST | 范围外：端点发现与 Alt-Svc | Prior to making requests for an origin whose scheme is not "https", the client MUST ensure the server is willing to serve that scheme. |
| 8 | 3.2 | MAY | 范围外：QUIC 版本与 ALPN 协商 | The use of other QUIC transport versions with HTTP/3 MAY be defined by future specifications. |
| 9 | 3.2 | MUST | 范围外：QUIC 版本与 ALPN 协商 | HTTP/3 clients MUST support a mechanism to indicate the target host to the server during the TLS handshake. |
| 10 | 3.2 | MUST | 范围外：QUIC 版本与 ALPN 协商 | If the server is identified by a domain name ([DNS-TERMS]), clients MUST send the Server Name Indication (SNI; [RFC6066]) TLS extension unless an alternative mechanism to indicate the target host is used. |
| 11 | 3.2 | MAY | 范围外：QUIC 版本与 ALPN 协商 | Support for other application-layer protocols MAY be offered in the same handshake. |
| 12 | 3.2 | MUST | 范围外：QUIC 版本与 ALPN 协商 | After the QUIC connection is established, a SETTINGS frame MUST be sent by each endpoint as the initial frame of their respective HTTP control stream. |
| 13 | 3.3 | MAY | 范围外：连接复用策略 | Once a connection to a server endpoint exists, this connection MAY be reused for requests with multiple different URI authority components. |
| 14 | 3.3 | MUST | 范围外：连接复用策略 | To use an existing connection for a new origin, clients MUST validate the certificate presented by the server for the new origin server using the process described in Section 4.3.4 of [HTTP]. |
| 15 | 3.3 | MUST NOT | 范围外：连接复用策略 | If the certificate is not acceptable with regard to the new origin for any reason, the connection MUST NOT be reused and a new connection SHOULD be established for the new origin. |
| 16 | 3.3 | SHOULD | 范围外：连接复用策略 | If the reason the certificate cannot be verified might apply to other origins already associated with the connection, the client SHOULD revalidate the server certificate for those origins. |
| 17 | 3.3 | SHOULD NOT | 范围外：连接复用策略 | Clients SHOULD NOT open more than one HTTP/3 connection to a given IP address and UDP port, where the IP address and port might be derived from a URI, a selected alternative service ([ALTSVC]), a configured proxy, or name resolution of any of these. |
| 18 | 3.3 | MAY | 范围外：连接复用策略 | A client MAY open multiple HTTP/3 connections to the same IP address and UDP port using different transport or TLS configurations but SHOULD avoid creating multiple connections with the same configuration. |
| 19 | 3.3 | SHOULD | 范围外：连接复用策略 | When either endpoint chooses to close the HTTP/3 connection, the terminating endpoint SHOULD first send a GOAWAY frame (Section 5.2) so that both endpoints can reliably determine whether previously sent frames have been processed and gracefully complete or terminate any necessary remaining tasks. |
| 20 | 4.1 | MUST | 已形式化 | A client MUST send only a single request on a given stream. |
| 21 | 4.1 | MUST | 已形式化 | On a given stream, receipt of multiple requests or receipt of an additional HTTP response following a final HTTP response MUST be treated as malformed. |
| 22 | 4.1 | MUST | 已形式化 | Receipt of an invalid sequence of frames MUST be treated as a connection error of type H3_FRAME_UNEXPECTED. |
| 23 | 4.1 | MAY | 生成侧（H3-S8 发送方模型） | A server MAY send one or more PUSH_PROMISE frames before, after, or interleaved with the frames of a response message. |
| 24 | 4.1 | MUST | 已形式化 | PUSH_PROMISE frames are not permitted on push streams; a pushed response that includes PUSH_PROMISE frames MUST be treated as a connection error of type H3_FRAME_UNEXPECTED. |
| 25 | 4.1 | MAY | 生成侧（H3-S8 发送方模型） | Frames of unknown types (Section 9), including reserved frames (Section 7.2.8) MAY be sent on a request or push stream before, after, or interleaved with other frames described in this section. |
| 26 | 4.1 | MUST NOT | 有意近似（Transfer-Encoding 的禁止由 H2Msg.conn_specific 覆盖，未按 H3 错误码重述） | Transfer codings (see Section 7 of [HTTP/1.1]) are not defined for HTTP/3; the Transfer-Encoding header field MUST NOT be used. |
| 27 | 4.1 | MAY | 已形式化 | A response MAY consist of multiple messages when and only when one or more interim responses (1xx; see Section 15.2 of [HTTP]) precede a final response to the same request. |
| 28 | 4.1 | MUST | 生成侧（H3-S8 发送方模型） | After sending a request, a client MUST close the stream for sending. |
| 29 | 4.1 | MUST NOT | 生成侧（H3-S8 发送方模型） | Unless using the CONNECT method (see Section 4.4), clients MUST NOT make stream closure dependent on receiving a response to their request. |
| 30 | 4.1 | MUST | 生成侧（H3-S8 发送方模型） | After sending a final response, the server MUST close the stream for sending. |
| 31 | 4.1 | SHOULD | 范围外：增量处理策略 | Because some messages are large or unbounded, endpoints SHOULD begin processing partial HTTP messages once enough of the message has been received to make progress. |
| 32 | 4.1 | SHOULD | 范围外：连接关闭与错误上报策略 | If a client-initiated stream terminates without enough of the HTTP message to provide a complete response, the server SHOULD abort its response stream with the error code H3_REQUEST_INCOMPLETE. |
| 33 | 4.1 | MAY | 范围外：连接关闭与错误上报策略 | When the server does not need to receive the remainder of the request, it MAY abort reading the request stream, send a complete response, and cleanly close the sending part of the stream. |
| 34 | 4.1 | SHOULD | 范围外：连接关闭与错误上报策略 | The error code H3_NO_ERROR SHOULD be used when requesting that the client stop sending on the request stream. |
| 35 | 4.1 | MUST NOT | 已形式化 | Clients MUST NOT discard complete responses as a result of having their request terminated abruptly, though clients can always discard responses at their discretion for other reasons. |
| 36 | 4.1 | SHOULD | 范围外：连接关闭与错误上报策略 | If the server sends a partial or complete response but does not abort reading the request, clients SHOULD continue sending the content of the request and close the stream normally. |
| 37 | 4.1.1 | MAY | 已形式化 | Once a request stream has been opened, the request MAY be cancelled by either endpoint. |
| 38 | 4.1.1 | RECOMMENDED | 范围外：连接关闭与错误上报策略 | When possible, it is RECOMMENDED that servers send an HTTP response with an appropriate status code rather than cancelling a request it has already begun processing. |
| 39 | 4.1.1 | SHOULD | 生成侧（H3-S8 发送方模型） | Implementations SHOULD cancel requests by abruptly terminating any directions of a stream that are still open. |
| 40 | 4.1.1 | SHOULD | 生成侧（H3-S8 发送方模型） | The server SHOULD abort its response stream with the error code H3_REQUEST_REJECTED. |
| 41 | 4.1.1 | MUST NOT | 已形式化 | Servers MUST NOT use the H3_REQUEST_REJECTED error code for requests that were partially or fully processed. |
| 42 | 4.1.1 | SHOULD | 生成侧（H3-S8 发送方模型） | When a server abandons a response after partial processing, it SHOULD abort its response stream with the error code H3_REQUEST_CANCELLED. |
| 43 | 4.1.1 | SHOULD | 生成侧（H3-S8 发送方模型） | Client SHOULD use the error code H3_REQUEST_CANCELLED to cancel requests. |
| 44 | 4.1.1 | MAY | 已形式化 | Upon receipt of this error code, a server MAY abruptly terminate the response using the error code H3_REQUEST_REJECTED if no processing was performed. |
| 45 | 4.1.1 | MUST NOT | 已形式化 | Clients MUST NOT use the H3_REQUEST_REJECTED error code, except when a server has requested closure of the request stream with this error code. |
| 46 | 4.1.1 | MAY | 已形式化 | If a stream is cancelled after receiving a complete response, the client MAY ignore the cancellation and use the response. |
| 47 | 4.1.1 | SHOULD NOT | 已形式化 | However, if a stream is cancelled after receiving a partial response, the response SHOULD NOT be used. |
| 48 | 4.1.1 | SHOULD NOT | 范围外：重试与幂等性策略 | Only idempotent actions such as GET, PUT, or DELETE can be safely retried; a client SHOULD NOT automatically retry a request with a non-idempotent method unless it has some means to know that the request semantics are idempotent independent of the method or some means to detect that the original request was never applied. |
| 49 | 4.1.2 | MUST NOT | 已形式化 | Intermediaries that process HTTP requests or responses (i.e., any intermediary not acting as a tunnel) MUST NOT forward a malformed request or response. |
| 50 | 4.1.2 | MUST | 已形式化 | Malformed requests or responses that are detected MUST be treated as a stream error of type H3_MESSAGE_ERROR. |
| 51 | 4.1.2 | MAY | 生成侧（H3-S8 发送方模型） | For malformed requests, a server MAY send an HTTP response indicating the error prior to closing or resetting the stream. |
| 52 | 4.1.2 | MUST NOT | 已形式化 | Clients MUST NOT accept a malformed response. |
| 53 | 4.2 | MUST | 已形式化 | Characters in field names MUST be converted to lowercase prior to their encoding. |
| 54 | 4.2 | MUST | 已形式化 | A request or response containing uppercase characters in field names MUST be treated as malformed. |
| 55 | 4.2 | MUST NOT | 已形式化 | An endpoint MUST NOT generate an HTTP/3 field section containing connection-specific fields; any message containing connection-specific fields MUST be treated as malformed. |
| 56 | 4.2 | MAY | 已形式化 | The only exception to this is the TE header field, which MAY be present in an HTTP/3 request header; when it is, it MUST NOT contain any value other than "trailers". |
| 57 | 4.2 | MUST | 有意近似（§7.6.1 的删除动作属翻译层，模型只给出接收方的拒绝） | An intermediary transforming an HTTP/1.x message to HTTP/3 MUST remove connection-specific header fields as discussed in Section 7.6.1 of [HTTP], or their messages will be treated by other HTTP/3 endpoints as malformed. |
| 58 | 4.2.1 | MAY | 已形式化 | To allow for better compression efficiency, the Cookie header field ([COOKIES]) MAY be split into separate field lines, each with one or more cookie-pairs, before compression. |
| 59 | 4.2.1 | MUST | 已形式化 | If a decompressed field section contains multiple cookie field lines, these MUST be concatenated into a single byte string using the two-byte delimiter of ; (ASCII 0x3b, 0x20) before being passed into a context other than HTTP/2 or HTTP/3, such as an HTTP/1.1 connection, or a generic HTTP server application. |
| 60 | 4.2.2 | MAY | 已形式化 | An HTTP/3 implementation MAY impose a limit on the maximum size of the message header it will accept on an individual HTTP message. |
| 61 | 4.2.2 | SHOULD NOT | 生成侧（H3-S8 发送方模型） | An implementation that has received this parameter SHOULD NOT send an HTTP message header that exceeds the indicated size, as the peer will likely refuse to process it. |
| 62 | 4.3 | MUST NOT | 已形式化 | Endpoints MUST NOT generate pseudo-header fields other than those defined in this document. |
| 63 | 4.3 | MUST NOT | 已形式化 | Pseudo-header fields defined for requests MUST NOT appear in responses; pseudo-header fields defined for responses MUST NOT appear in requests. |
| 64 | 4.3 | MUST NOT | 已形式化 | Pseudo-header fields MUST NOT appear in trailer sections. |
| 65 | 4.3 | MUST | 已形式化 | Endpoints MUST treat a request or response that contains undefined or invalid pseudo-header fields as malformed. |
| 66 | 4.3 | MUST | 已形式化 | All pseudo-header fields MUST appear in the header section before regular header fields. |
| 67 | 4.3 | MUST | 已形式化 | Any request or response that contains a pseudo-header field that appears in a header section after a regular header field MUST be treated as malformed. |
| 68 | 4.3.1 | MUST NOT | 已形式化 | The authority MUST NOT include the deprecated userinfo subcomponent for URIs of scheme "http" or "https". |
| 69 | 4.3.1 | MUST | 有意近似（翻译层：HTTP/1.1 侧的构造动作，模型只给出接收方的判定） | To ensure that the HTTP/1.1 request line can be reproduced accurately, this pseudo-header field MUST be omitted when translating from an HTTP/1.1 request that has a request target in a method-specific form; see Section 7.1 of [HTTP]. |
| 70 | 4.3.1 | SHOULD | 生成侧（H3-S8 发送方模型） | Clients that generate HTTP/3 requests directly SHOULD use the :authority pseudo-header field instead of the Host header field. |
| 71 | 4.3.1 | MUST | 有意近似（翻译层：HTTP/1.1 侧的构造动作，模型只给出接收方的判定） | An intermediary that converts an HTTP/3 request to HTTP/1.1 MUST create a Host field if one is not present in a request by copying the value of the :authority pseudo-header field. |
| 72 | 4.3.1 | MUST NOT | 已形式化 | This pseudo-header field MUST NOT be empty for "http" or "https" URIs; "http" or "https" URIs that do not contain a path component MUST include a value of / (ASCII 0x2f). |
| 73 | 4.3.1 | MUST | 已形式化 | All HTTP/3 requests MUST include exactly one value for the :method, :scheme, and :path pseudo-header fields, unless the request is a CONNECT request; see Section 4.4. |
| 74 | 4.3.1 | MUST | 已形式化 | If the :scheme pseudo-header field identifies a scheme that has a mandatory authority component (including "http" and "https"), the request MUST contain either an :authority pseudo-header field or a Host header field. |
| 75 | 4.3.1 | MUST NOT | 已形式化 | If these fields are present, they MUST NOT be empty. |
| 76 | 4.3.1 | MUST | 已形式化 | If both fields are present, they MUST contain the same value. |
| 77 | 4.3.1 | MUST NOT | 有意近似（无强制 authority 的 scheme 下，模型无法判断请求目标里是否本来就没有 authority） | If the scheme does not have a mandatory authority component and none is provided in the request target, the request MUST NOT contain the :authority pseudo-header or Host header fields. |
| 78 | 4.3.2 | MUST | 已形式化 | This pseudo-header field MUST be included in all responses; otherwise, the response is malformed (see Section 4.1.2). |
| 79 | 4.4 | MUST | 已形式化 | A CONNECT request MUST be constructed as follows: |
| 80 | 4.4 | MAY | 范围外：扩展协商属于部署与扩展文档 | Extension frames MAY be used if specifically permitted by the definition of the extension. |
| 81 | 4.4 | MUST | 已形式化 | Receipt of any other known frame type MUST be treated as a connection error of type H3_FRAME_UNEXPECTED. |
| 82 | 4.4 | SHOULD NOT | 范围外：CONNECT 隧道与 TCP 侧行为 | TCP connections that remain half closed in a single direction are not invalid, but are often handled poorly by servers, so clients SHOULD NOT close a stream for sending while they still expect to receive data from the target of the CONNECT. |
| 83 | 4.4 | MUST | 范围外：CONNECT 隧道与 TCP 侧行为 | Correspondingly, if a proxy detects an error with the stream or the QUIC connection, it MUST close the TCP connection. |
| 84 | 4.4 | MUST | 范围外：CONNECT 隧道与 TCP 侧行为 | If the proxy detects that the client has reset the stream or aborted reading from the stream, it MUST close the TCP connection. |
| 85 | 4.4 | SHOULD | 范围外：CONNECT 隧道与 TCP 侧行为 | If the stream is reset or reading is aborted by the client, a proxy SHOULD perform the same operation on the other direction in order to ensure that both directions of the stream are cancelled. |
| 86 | 4.4 | SHOULD | 范围外：CONNECT 隧道与 TCP 侧行为 | In all these cases, if the underlying TCP implementation permits it, the proxy SHOULD send a TCP segment with the RST bit set. |
| 87 | 4.4 | SHOULD | 范围外：资源限制与运维策略 | Since CONNECT creates a tunnel to an arbitrary server, proxies that support CONNECT SHOULD restrict its use to a set of known ports or a list of safe request targets; see Section 9.3.6 of [HTTP] for more details. |
| 88 | 4.6 | SHOULD | 生成侧（H3-S8 发送方模型） | A server SHOULD use push IDs sequentially, beginning from zero. |
| 89 | 4.6 | MUST | 已形式化 | A client MUST treat receipt of a push stream as a connection error of type H3_ID_ERROR when no MAX_PUSH_ID frame has been sent or when the stream references a push ID that is greater than the maximum push ID. |
| 90 | 4.6 | MUST | 已形式化 | When the same push ID is promised on multiple request streams, the decompressed request field sections MUST contain the same fields in the same order, and both the name and the value in each field MUST be identical. |
| 91 | 4.6 | MAY | 已形式化 | A server MAY push requests that have the following properties: |
| 92 | 4.6 | MUST | 有意近似（服务器对某个 origin 是否权威属于部署事实，模型只建了检查的位置） | The server MUST include a value in the :authority pseudo-header field for which the server is authoritative. |
| 93 | 4.6 | MUST | 范围外：端点发现与 Alt-Svc | If the client has not yet validated the connection for the origin indicated by the pushed request, it MUST perform the same verification process it would do before sending a request for that origin on the connection; see Section 3.3. |
| 94 | 4.6 | MUST NOT | 范围外：端点发现与 Alt-Svc | If this verification fails, the client MUST NOT consider the server authoritative for that origin. |
| 95 | 4.6 | SHOULD | 已形式化 | Clients SHOULD send a CANCEL_PUSH frame upon receipt of a PUSH_PROMISE frame carrying a request that is not cacheable, is not known to be safe, that indicates the presence of request content, or for which it does not consider the server authoritative. |
| 96 | 4.6 | MUST NOT | 已形式化 | Any corresponding responses MUST NOT be used or cached. |
| 97 | 4.6 | MAY | 范围外：资源限制与运维策略 | These associations do not affect the operation of the protocol, but they MAY be considered by user agents when deciding how to use pushed resources. |
| 98 | 4.6 | SHOULD | 生成侧（H3-S8 发送方模型） | The server SHOULD send PUSH_PROMISE frames prior to sending HEADERS or DATA frames that reference the promised responses. |
| 99 | 4.6 | SHOULD | 范围外：资源限制与运维策略 | Clients SHOULD abort reading and discard data already read from push streams if no corresponding PUSH_PROMISE frame is processed in a reasonable amount of time. |
| 100 | 4.6 | MUST NOT | 有意近似（推送响应的缓存存储留给 Cache.v） | Pushed responses that are not cacheable MUST NOT be stored by any HTTP cache. |
| 101 | 4.6 | MAY | 范围外：资源限制与运维策略 | They MAY be made available to the application separately. |
| 102 | 5.1 | SHOULD | 范围外：QUIC 传输层负责，本开发信任 QUIC | HTTP/3 implementations will need to open a new HTTP/3 connection for new requests if the existing connection has been idle for longer than the idle timeout negotiated during the QUIC handshake, and they SHOULD do so if approaching the idle timeout; see Section 10.1 of [QUIC-TRANSPORT]. |
| 103 | 5.1 | MAY | 范围外：QUIC 传输层负责，本开发信任 QUIC | A gateway MAY maintain connections in anticipation of need rather than incur the latency cost of connection establishment to servers. |
| 104 | 5.1 | SHOULD NOT | 范围外：QUIC 传输层负责，本开发信任 QUIC | Servers SHOULD NOT actively keep connections open. |
| 105 | 5.2 | MAY | 范围外：连接关闭与错误上报策略 | This identifier MAY be zero if no requests or pushes were processed. |
| 106 | 5.2 | SHOULD | 范围外：连接关闭与错误上报策略 | Upon sending a GOAWAY frame, the endpoint SHOULD explicitly cancel (see Sections 4.1.1 and 7.2.3) any requests or pushes that have identifiers greater than or equal to the one indicated, in order to clean up transport state for the affected streams. |
| 107 | 5.2 | SHOULD | 范围外：连接关闭与错误上报策略 | The endpoint SHOULD continue to do so as more requests or pushes arrive. |
| 108 | 5.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | Endpoints MUST NOT initiate new requests or promise new pushes on the connection after receipt of a GOAWAY frame from the peer. |
| 109 | 5.2 | MAY | 范围外：连接关闭与错误上报策略 | Clients MAY establish a new connection to send additional requests. |
| 110 | 5.2 | MAY | 范围外：连接关闭与错误上报策略 | Servers MAY reject individual requests on streams below the indicated ID if these requests were not processed. |
| 111 | 5.2 | SHOULD | 范围外：连接关闭与错误上报策略 | Servers SHOULD send a GOAWAY frame when the closing of a connection is known in advance, even if the advance notice is small, so that the remote peer can know whether or not a request has been partially processed. |
| 112 | 5.2 | MAY | 生成侧（H3-S8 发送方模型） | An endpoint MAY send multiple GOAWAY frames indicating different identifiers, but the identifier in each frame MUST NOT be greater than the identifier in any previous frame, since clients might already have retried unprocessed requests on another HTTP connection. |
| 113 | 5.2 | MUST | 已形式化 | Receiving a GOAWAY containing a larger identifier than previously received MUST be treated as a connection error of type H3_ID_ERROR. |
| 114 | 5.2 | MAY | 范围外：连接关闭与错误上报策略 | Like the server, the client MAY send subsequent GOAWAY frames so long as the specified push ID is no greater than any previously sent value. |
| 115 | 5.2 | MAY | 范围外：连接关闭与错误上报策略 | Once all accepted requests and pushes have been processed, the endpoint can permit the connection to become idle, or it MAY initiate an immediate closure of the connection. |
| 116 | 5.2 | SHOULD | 范围外：连接关闭与错误上报策略 | An endpoint that completes a graceful shutdown SHOULD use the H3_NO_ERROR error code when closing the connection. |
| 117 | 5.3 | MAY | 范围外：连接关闭与错误上报策略 | Before closing the connection, a GOAWAY frame MAY be sent to allow the client to retry some requests. |
| 118 | 5.4 | MUST | 范围外：连接关闭与错误上报策略 | If a connection terminates without a GOAWAY frame, clients MUST assume that any request that was sent, whether in whole or in part, might have been processed. |
| 119 | 6.1 | SHOULD | 范围外：QUIC 传输参数与资源配额 | In order to permit these streams to open, an HTTP/3 server SHOULD configure non-zero minimum values for the number of permitted streams and the initial stream flow-control window. |
| 120 | 6.1 | SHOULD | 范围外：QUIC 传输参数与资源配额 | So as to not unnecessarily limit parallelism, at least 100 request streams SHOULD be permitted at a time. |
| 121 | 6.1 | MUST | 已形式化 | Clients MUST treat receipt of a server-initiated bidirectional stream as a connection error of type H3_STREAM_CREATION_ERROR unless such an extension has been negotiated. |
| 122 | 6.2 | MUST | 范围外：QUIC 传输参数与资源配额 | Therefore, the transport parameters sent by both clients and servers MUST allow the peer to create at least three unidirectional streams. |
| 123 | 6.2 | SHOULD | 范围外：QUIC 传输参数与资源配额 | These transport parameters SHOULD also provide at least 1,024 bytes of flow-control credit to each unidirectional stream. |
| 124 | 6.2 | SHOULD | 生成侧（H3-S8 发送方模型） | Endpoints SHOULD create the HTTP control stream as well as the unidirectional streams required by mandatory extensions (such as the QPACK encoder and decoder streams) first, and then create additional streams as allowed by their peer. |
| 125 | 6.2 | MUST | 已形式化 | Recipients of unknown stream types MUST either abort reading of the stream or discard incoming data without further processing. |
| 126 | 6.2 | SHOULD | 有意近似（§6.2 中止读取时的错误码由 profile 字段 sp_abort_code 记录，未限制取值） | If reading is aborted, the recipient SHOULD use the H3_STREAM_CREATION_ERROR error code or a reserved error code (Section 8.1). |
| 127 | 6.2 | MUST NOT | 已形式化 | The recipient MUST NOT consider unknown stream types to be a connection error of any kind. |
| 128 | 6.2 | SHOULD NOT | 有意近似（模型结构上先读流类型/推送流头再决定，未建模中途丢弃数据的实现） | As certain stream types can affect connection state, a recipient SHOULD NOT discard data from incoming unidirectional streams prior to reading the stream type. |
| 129 | 6.2 | MAY | 生成侧（H3-S8 发送方模型） | Implementations MAY send stream types before knowing whether the peer supports them. |
| 130 | 6.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | However, stream types that could modify the state or semantics of existing protocol components, including QPACK or other extensions, MUST NOT be sent until the peer is known to support them. |
| 131 | 6.2 | MUST | 已形式化 | A receiver MUST tolerate unidirectional streams being closed or reset prior to the reception of the unidirectional stream header. |
| 132 | 6.2.1 | MUST | 生成侧（H3-S8 发送方模型） | Each side MUST initiate a single control stream at the beginning of the connection and send its SETTINGS frame as the first frame on this stream. |
| 133 | 6.2.1 | MUST | 已形式化 | If the first frame of the control stream is any other frame type, this MUST be treated as a connection error of type H3_MISSING_SETTINGS. |
| 134 | 6.2.1 | MUST | 已形式化 | Only one control stream per peer is permitted; receipt of a second stream claiming to be a control stream MUST be treated as a connection error of type H3_STREAM_CREATION_ERROR. |
| 135 | 6.2.1 | MUST NOT | 生成侧（H3-S8 发送方模型） | The sender MUST NOT close the control stream, and the receiver MUST NOT request that the sender close the control stream. |
| 136 | 6.2.1 | MUST | 已形式化 | If either control stream is closed at any point, this MUST be treated as a connection error of type H3_CLOSED_CRITICAL_STREAM. |
| 137 | 6.2.1 | SHOULD | 范围外：QUIC 传输参数与资源配额 | Because the contents of the control stream are used to manage the behavior of other streams, endpoints SHOULD provide enough flow-control credit to keep the peer's control stream from becoming blocked. |
| 138 | 6.2.2 | MUST | 已形式化 | Only servers can push; if a server receives a client-initiated push stream, this MUST be treated as a connection error of type H3_STREAM_CREATION_ERROR. |
| 139 | 6.2.2 | SHOULD NOT | 有意近似（模型结构上先读流类型/推送流头再决定，未建模中途丢弃数据的实现） | A client SHOULD NOT abort reading on a push stream prior to reading the push stream header, as this could lead to disagreement between client and server on which push IDs have already been consumed. |
| 140 | 6.2.2 | MUST | 已形式化 | Each push ID MUST only be used once in a push stream header. |
| 141 | 6.2.2 | MUST | 已形式化 | If a client detects that a push stream header includes a push ID that was used in another push stream header, the client MUST treat this as a connection error of type H3_ID_ERROR. |
| 142 | 6.2.3 | MAY | 生成侧（H3-S8 发送方模型） | They MAY also be sent on connections where no data is currently being transferred. |
| 143 | 6.2.3 | MUST NOT | 已形式化 | Endpoints MUST NOT consider these streams to have any meaning upon receipt. |
| 144 | 6.2.3 | MAY | 生成侧（H3-S8 发送方模型） | When sending a reserved stream type, the implementation MAY either terminate the stream cleanly or reset it. |
| 145 | 6.2.3 | SHOULD | 有意近似（§6.2 中止读取时的错误码由 profile 字段 sp_abort_code 记录，未限制取值） | When resetting the stream, either the H3_NO_ERROR error code or a reserved error code (Section 8.1) SHOULD be used. |
| 146 | 7.1 | MUST | 已形式化 | Each frame's payload MUST contain exactly the fields identified in its description. |
| 147 | 7.1 | MUST | 已形式化 | A frame payload that contains additional bytes after the identified fields or a frame payload that terminates before the end of the identified fields MUST be treated as a connection error of type H3_FRAME_ERROR. |
| 148 | 7.1 | MUST | 已形式化 | In particular, redundant length encodings MUST be verified to be self-consistent; see Section 10.8. |
| 149 | 7.1 | MUST | 已形式化 | When a stream terminates cleanly, if the last frame on the stream was truncated, this MUST be treated as a connection error of type H3_FRAME_ERROR. |
| 150 | 7.2.1 | MUST | 已形式化 | DATA frames MUST be associated with an HTTP request or response. |
| 151 | 7.2.1 | MUST | 已形式化 | If a DATA frame is received on a control stream, the recipient MUST respond with a connection error of type H3_FRAME_UNEXPECTED. |
| 152 | 7.2.2 | MUST | 已形式化 | If a HEADERS frame is received on a control stream, the recipient MUST respond with a connection error of type H3_FRAME_UNEXPECTED. |
| 153 | 7.2.3 | SHOULD | 生成侧（H3-S8 发送方模型） | The server SHOULD abort sending the resource, but the mechanism to do so depends on the state of the corresponding push stream. |
| 154 | 7.2.3 | SHOULD | 生成侧（H3-S8 发送方模型） | If the push stream is open, the server SHOULD abruptly terminate that stream. |
| 155 | 7.2.3 | MAY | 生成侧（H3-S8 发送方模型） | If the push stream has already ended, the server MAY still abruptly terminate the stream or MAY take no action. |
| 156 | 7.2.3 | SHOULD | 生成侧（H3-S8 发送方模型） | Regardless of whether a push stream has been opened, a server SHOULD send a CANCEL_PUSH frame when it determines that promise will not be fulfilled. |
| 157 | 7.2.3 | SHOULD NOT | 生成侧（H3-S8 发送方模型） | A client SHOULD NOT send a CANCEL_PUSH frame when it has already received a corresponding push stream. |
| 158 | 7.2.3 | SHOULD | 生成侧（H3-S8 发送方模型） | The client SHOULD abort reading the stream with an error code of H3_REQUEST_CANCELLED. |
| 159 | 7.2.3 | MUST | 已形式化 | Receiving a CANCEL_PUSH frame on a stream other than the control stream MUST be treated as a connection error of type H3_FRAME_UNEXPECTED. |
| 160 | 7.2.3 | MUST | 已形式化 | If a CANCEL_PUSH frame is received that references a push ID greater than currently allowed on the connection, this MUST be treated as a connection error of type H3_ID_ERROR. |
| 161 | 7.2.3 | MUST | 已形式化 | If a server receives a CANCEL_PUSH frame for a push ID that has not yet been mentioned by a PUSH_PROMISE frame, this MUST be treated as a connection error of type H3_ID_ERROR. |
| 162 | 7.2.4 | MUST | 生成侧（H3-S8 发送方模型） | A SETTINGS frame MUST be sent as the first frame of each control stream (see Section 6.2.1) by each peer, and it MUST NOT be sent subsequently. |
| 163 | 7.2.4 | MUST | 已形式化 | If an endpoint receives a second SETTINGS frame on the control stream, the endpoint MUST respond with a connection error of type H3_FRAME_UNEXPECTED. |
| 164 | 7.2.4 | MUST NOT | 生成侧（H3-S8 发送方模型） | SETTINGS frames MUST NOT be sent on any stream other than the control stream. |
| 165 | 7.2.4 | MUST | 已形式化 | If an endpoint receives a SETTINGS frame on a different stream, the endpoint MUST respond with a connection error of type H3_FRAME_UNEXPECTED. |
| 166 | 7.2.4 | MUST NOT | 生成侧（H3-S8 发送方模型） | The same setting identifier MUST NOT occur more than once in the SETTINGS frame. |
| 167 | 7.2.4 | MAY | 已形式化 | A receiver MAY treat the presence of duplicate setting identifiers as a connection error of type H3_SETTINGS_ERROR. |
| 168 | 7.2.4 | MUST | 已形式化 | An implementation MUST ignore any parameter with an identifier it does not understand. |
| 169 | 7.2.4.1 | SHOULD | 生成侧（H3-S8 发送方模型） | Endpoints SHOULD include at least one such setting in their SETTINGS frame. |
| 170 | 7.2.4.1 | MUST NOT | 已形式化 | Endpoints MUST NOT consider such settings to have any meaning upon receipt. |
| 171 | 7.2.4.1 | MUST NOT | 生成侧（H3-S8 发送方模型） | These reserved settings MUST NOT be sent, and their receipt MUST be treated as a connection error of type H3_SETTINGS_ERROR. |
| 172 | 7.2.4.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | An HTTP implementation MUST NOT send frames or requests that would be invalid based on its current understanding of the peer's settings. |
| 173 | 7.2.4.2 | SHOULD | 已形式化 | Each endpoint SHOULD use these initial values to send messages before the peer's SETTINGS frame has arrived, as packets carrying the settings can be lost or delayed. |
| 174 | 7.2.4.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | Endpoints MUST NOT require any data to be received from the peer prior to sending the SETTINGS frame; settings MUST be sent as soon as the transport is ready to send data. |
| 175 | 7.2.4.2 | SHOULD NOT | 范围外：增量处理策略 | Clients SHOULD NOT wait indefinitely for SETTINGS to arrive before sending requests, but they SHOULD process received datagrams in order to increase the likelihood of processing SETTINGS before sending the first request. |
| 176 | 7.2.4.2 | SHOULD | 有意近似（记住服务器设置与否是存储策略，模型只建了「记住了什么」这一侧） | Clients SHOULD store the settings the server provided in the HTTP/3 connection where resumption information was provided, but they MAY opt not to store settings in certain cases (e.g., if the session ticket is received before the SETTINGS frame). |
| 177 | 7.2.4.2 | MUST | 生成侧（H3-S8 发送方模型） | A client MUST comply with stored settings -- or default values if no values are stored -- when attempting 0-RTT. |
| 178 | 7.2.4.2 | MUST | 生成侧（H3-S8 发送方模型） | Once a server has provided new settings, clients MUST comply with those values. |
| 179 | 7.2.4.2 | MUST NOT | 范围外：QUIC 传输层负责，本开发信任 QUIC | If the server cannot determine that the settings remembered by a client are compatible with its current settings, it MUST NOT accept 0-RTT data. |
| 180 | 7.2.4.2 | MAY | 已形式化 | A server MAY accept 0-RTT and subsequently provide different settings in its SETTINGS frame. |
| 181 | 7.2.4.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | If 0-RTT data is accepted by the server, its SETTINGS frame MUST NOT reduce any limits or alter any values that might be violated by the client with its 0-RTT data. |
| 182 | 7.2.4.2 | MUST | 生成侧（H3-S8 发送方模型） | The server MUST include all settings that differ from their default values. |
| 183 | 7.2.4.2 | MUST | 已形式化 | If a server accepts 0-RTT but then sends settings that are not compatible with the previously specified settings, this MUST be treated as a connection error of type H3_SETTINGS_ERROR. |
| 184 | 7.2.4.2 | MUST | 已形式化 | If a server accepts 0-RTT but then sends a SETTINGS frame that omits a setting value that the client understands (apart from reserved setting identifiers) that was previously specified to have a non-default value, this MUST be treated as a connection error of type H3_SETTINGS_ERROR. |
| 185 | 7.2.5 | MUST NOT | 生成侧（H3-S8 发送方模型） | A server MUST NOT use a push ID that is larger than the client has provided in a MAX_PUSH_ID frame (Section 7.2.7). |
| 186 | 7.2.5 | MUST | 已形式化 | A client MUST treat receipt of a PUSH_PROMISE frame that contains a larger push ID than the client has advertised as a connection error of H3_ID_ERROR. |
| 187 | 7.2.5 | MAY | 已形式化 | A server MAY use the same push ID in multiple PUSH_PROMISE frames. |
| 188 | 7.2.5 | MUST | 已形式化 | If so, the decompressed request header sets MUST contain the same fields in the same order, and both the name and the value in each field MUST be exact matches. |
| 189 | 7.2.5 | SHOULD | 已形式化 | Clients SHOULD compare the request header sections for resources promised multiple times. |
| 190 | 7.2.5 | MUST | 已形式化 | If a client receives a push ID that has already been promised and detects a mismatch, it MUST respond with a connection error of type H3_GENERAL_PROTOCOL_ERROR. |
| 191 | 7.2.5 | SHOULD | 已形式化 | If the decompressed field sections match exactly, the client SHOULD associate the pushed content with each stream on which a PUSH_PROMISE frame was received. |
| 192 | 7.2.5 | SHOULD | 生成侧（H3-S8 发送方模型） | A server SHOULD avoid reusing a push ID over a long period. |
| 193 | 7.2.5 | MUST | 已形式化 | If a PUSH_PROMISE frame is received on the control stream, the client MUST respond with a connection error of type H3_FRAME_UNEXPECTED. |
| 194 | 7.2.5 | MUST NOT | 生成侧（H3-S8 发送方模型） | A client MUST NOT send a PUSH_PROMISE frame. |
| 195 | 7.2.5 | MUST | 已形式化 | A server MUST treat the receipt of a PUSH_PROMISE frame as a connection error of type H3_FRAME_UNEXPECTED. |
| 196 | 7.2.6 | MUST | 已形式化 | A client MUST treat receipt of a GOAWAY frame containing a stream ID of any other type as a connection error of type H3_ID_ERROR. |
| 197 | 7.2.6 | MUST | 已形式化 | A client MUST treat a GOAWAY frame on a stream other than the control stream as a connection error of type H3_FRAME_UNEXPECTED. |
| 198 | 7.2.7 | MUST | 已形式化 | Receipt of a MAX_PUSH_ID frame on any other stream MUST be treated as a connection error of type H3_FRAME_UNEXPECTED. |
| 199 | 7.2.7 | MUST NOT | 生成侧（H3-S8 发送方模型） | A server MUST NOT send a MAX_PUSH_ID frame. |
| 200 | 7.2.7 | MUST | 已形式化 | A client MUST treat the receipt of a MAX_PUSH_ID frame as a connection error of type H3_FRAME_UNEXPECTED. |
| 201 | 7.2.7 | MUST | 已形式化 | A MAX_PUSH_ID frame cannot reduce the maximum push ID; receipt of a MAX_PUSH_ID frame that contains a smaller value than previously received MUST be treated as a connection error of type H3_ID_ERROR. |
| 202 | 7.2.8 | MAY | 生成侧（H3-S8 发送方模型） | These frames have no semantics, and they MAY be sent on any stream where frames are allowed to be sent. |
| 203 | 7.2.8 | MUST NOT | 已形式化 | Endpoints MUST NOT consider these frames to have any meaning upon receipt. |
| 204 | 7.2.8 | MUST NOT | 生成侧（H3-S8 发送方模型） | These frame types MUST NOT be sent, and their receipt MUST be treated as a connection error of type H3_FRAME_UNEXPECTED. |
| 205 | 8 | MAY | 已形式化 | An endpoint MAY choose to treat a stream error as a connection error under certain circumstances, closing the entire connection in response to a condition on a single stream. |
| 206 | 8 | MUST | 已形式化 | Because new error codes can be defined without negotiation (see Section 9), use of an error code in an unexpected context or receipt of an unknown error code MUST be treated as equivalent to H3_NO_ERROR. |
| 207 | 8.1 | SHOULD | 生成侧（H3-S8 发送方模型） | Implementations SHOULD select an error code from this space with some probability when they would have sent H3_NO_ERROR. |
| 208 | 9 | MUST | 已形式化 | Implementations MUST ignore unknown or unsupported values in all extensible protocol elements. |
| 209 | 9 | MUST | 已形式化 | Implementations MUST discard data or abort reading on unidirectional streams that have unknown or unsupported types. |
| 210 | 9 | SHOULD | 已形式化 | However, where a known frame type is required to be in a specific location, such as the SETTINGS frame as the first frame of the control stream (see Section 6.2.1), an unknown frame type does not satisfy that requirement and SHOULD be treated as an error. |
| 211 | 9 | MUST | 范围外：扩展协商属于部署与扩展文档 | Extensions that could change the semantics of existing protocol components MUST be negotiated before being used. |
| 212 | 9 | MUST | 范围外：扩展协商属于部署与扩展文档 | If a setting is used for extension negotiation, the default value MUST be defined in such a fashion that the extension is disabled if the setting is omitted. |
| 213 | 10.3 | MUST | 已形式化 | Requests or responses containing invalid field names MUST be treated as malformed. |
| 214 | 10.3 | MUST | 已形式化 | Any request or response that contains a character not permitted in a field value MUST be treated as malformed. |
| 215 | 10.4 | MUST | 范围外：资源限制与运维策略 | Where multiple tenants share space on the same server, that server MUST ensure that tenants are not able to push representations of resources that they do not have authority over. |
| 216 | 10.5 | SHOULD | 范围外：资源限制与运维策略 | A client that accepts server push SHOULD limit the number of push IDs it issues at a time. |
| 217 | 10.5 | SHOULD | 范围外：资源限制与运维策略 | Implementations SHOULD track the use of these features and set limits on their use. |
| 218 | 10.5 | MAY | 范围外：资源限制与运维策略 | An endpoint MAY treat activity that is suspicious as a connection error of type H3_EXCESSIVE_LOAD, but false positives will result in disrupting valid connections and requests. |
| 219 | 10.5.1 | MAY | 已形式化 | This setting is only advisory, so endpoints MAY choose to send field sections that exceed this limit and risk having the request or response being treated as malformed. |
| 220 | 10.6 | MUST NOT | 范围外：压缩与机密性属于安全考虑 | Implementations communicating on a secure channel MUST NOT compress content that includes both confidential and attacker-controlled data unless separate compression contexts are used for each source of data. |
| 221 | 10.6 | MUST NOT | 范围外：压缩与机密性属于安全考虑 | Compression MUST NOT be used if the source of data cannot be reliably determined. |
| 222 | 10.8 | MUST | 已形式化 | An implementation MUST ensure that the length of a frame exactly matches the length of the fields it contains. |
| 223 | 10.9 | MUST | 范围外：QUIC 传输层负责，本开发信任 QUIC | The anti-replay mitigations in [HTTP-REPLAY] MUST be applied when using HTTP/3 with 0-RTT. |
| 224 | 11.2.1 | SHOULD | 范围外：注册表与编辑性条款 | If an entry is present in only one registry, every effort SHOULD be made to avoid assigning the corresponding value to an unrelated operation. |
| 225 | 11.2.1 | MAY | 范围外：注册表与编辑性条款 | Expert reviewers MAY reject unrelated registrations that would conflict with the same value in the corresponding registry. |
| 226 | 11.2.1 | MUST | 范围外：注册表与编辑性条款 | In addition to common fields as described in Section 11.2, permanent registrations in this registry MUST include the following field: |
| 227 | 11.2.1 | MUST | 范围外：注册表与编辑性条款 | Specifications of frame types MUST include a description of the frame layout and its semantics, including any parts of the frame that are conditionally present. |
| 228 | 11.2.1 | MUST NOT | 范围外：注册表与编辑性条款 | Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values. |
| 229 | 11.2.2 | SHOULD | 范围外：注册表与编辑性条款 | If an entry is present in only one registry, every effort SHOULD be made to avoid assigning the corresponding value to an unrelated operation. |
| 230 | 11.2.2 | MAY | 范围外：注册表与编辑性条款 | Expert reviewers MAY reject unrelated registrations that would conflict with the same value in the corresponding registry. |
| 231 | 11.2.2 | MUST | 范围外：注册表与编辑性条款 | In addition to common fields as described in Section 11.2, permanent registrations in this registry MUST include the following fields: |
| 232 | 11.2.2 | SHOULD | 范围外：注册表与编辑性条款 | A default SHOULD be the most restrictive possible value. |
| 233 | 11.2.2 | MUST NOT | 范围外：注册表与编辑性条款 | Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values. |
| 234 | 11.2.3 | MAY | 范围外：注册表与编辑性条款 | Use of values that are registered in the "HTTP/2 Error Code" registry is discouraged, and expert reviewers MAY reject such registrations. |
| 235 | 11.2.3 | MUST | 范围外：注册表与编辑性条款 | Permanent registrations in this registry MUST include the following field: |
| 236 | 11.2.3 | MUST NOT | 范围外：注册表与编辑性条款 | Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values. |
| 237 | 11.2.4 | MUST | 范围外：注册表与编辑性条款 | In addition to common fields as described in Section 11.2, permanent registrations in this registry MUST include the following fields: |
| 238 | 11.2.4 | MUST | 范围外：注册表与编辑性条款 | Specifications for permanent registrations MUST include a description of the stream type, including the layout and semantics of the stream contents. |
| 239 | 11.2.4 | MUST NOT | 范围外：注册表与编辑性条款 | Each code of the format 0x1f * N + 0x21 for non-negative integer values of N (that is, 0x21, 0x40, ..., through 0x3ffffffffffffffe) MUST NOT be assigned by IANA and MUST NOT appear in the listing of assigned values. |

## RFC 9204

| # | § | 关键词 | 状态 | 原文 |
| --- | --- | --- | --- | --- |
| 0 | 1.1 | MUST | 范围外：注册表与编辑性条款 | The key words "MUST", "MUST NOT", "REQUIRED", "SHALL", "SHALL NOT", "SHOULD", "SHOULD NOT", "RECOMMENDED", "NOT RECOMMENDED", "MAY", and "OPTIONAL" in this document are to be interpreted as described in BCP 14 [RFC2119] [RFC8174] when, and only when, they appear in all capitals, as shown here. |
| 1 | 2.1 | MAY | 生成侧（H3-S8 发送方模型） | An encoder MAY insert any entry in the dynamic table it chooses; it is not limited to field lines it is compressing. |
| 2 | 2.1 | MUST | 生成侧（H3-S8 发送方模型） | An encoder MUST emit field representations in the order they appear in the input field section. |
| 3 | 2.1.1 | MUST NOT | 生成侧（H3-S8 发送方模型） | If the dynamic table does not contain enough room for a new entry without evicting other entries, and the entries that would be evicted are not evictable, the encoder MUST NOT insert that entry into the dynamic table (including duplicates of existing entries). |
| 4 | 2.1.2 | MUST | 生成侧（H3-S8 发送方模型） | An encoder MUST limit the number of streams that could become blocked to the value of SETTINGS_QPACK_BLOCKED_STREAMS at all times. |
| 5 | 2.1.2 | MUST | 已形式化 | If a decoder encounters more blocked streams than it promised to support, it MUST treat this as a connection error of type QPACK_DECOMPRESSION_FAILED. |
| 6 | 2.1.3 | SHOULD NOT | 范围外：流量控制死锁的规避属于 QUIC 流量控制，本开发信任 QUIC | To avoid these deadlocks, an encoder SHOULD NOT write an instruction unless sufficient stream and connection flow-control credit is available for the entire instruction. |
| 7 | 2.2 | MUST | 已形式化 | The decoder MUST emit field lines in the order their representations appear in the encoded field section. |
| 8 | 2.2.1 | SHOULD | 范围外：流量控制死锁的规避属于 QUIC 流量控制，本开发信任 QUIC | While blocked, encoded field section data SHOULD remain in the blocked stream's flow-control window. |
| 9 | 2.2.1 | MUST | 已形式化 | If it encounters a Required Insert Count smaller than expected, it MUST treat this as a connection error of type QPACK_DECOMPRESSION_FAILED; see Section 2.2.3. |
| 10 | 2.2.1 | MAY | 已形式化 | If it encounters a Required Insert Count larger than expected, it MAY treat this as a connection error of type QPACK_DECOMPRESSION_FAILED. |
| 11 | 2.2.2.1 | MUST | 生成侧（H3-S8 发送方模型） | After the decoder finishes decoding a field section encoded using representations containing dynamic table references, it MUST emit a Section Acknowledgment instruction (Section 4.4.1). |
| 12 | 2.2.2.2 | MAY | 生成侧（H3-S8 发送方模型） | A decoder with a maximum dynamic table capacity (Section 3.2.3) equal to zero MAY omit sending Stream Cancellations, because the encoder cannot have any dynamic table references. |
| 13 | 2.2.3 | MUST | 已形式化 | If the decoder encounters a reference in a field line representation to a dynamic table entry that has already been evicted or that has an absolute index greater than or equal to the declared Required Insert Count (Section 4.5.1), it MUST treat this as a connection error of type QPACK_DECOMPRESSION_FAILED. |
| 14 | 2.2.3 | MUST | 已形式化 | If the decoder encounters a reference in an encoder instruction to a dynamic table entry that has already been evicted, it MUST treat this as a connection error of type QPACK_ENCODER_STREAM_ERROR. |
| 15 | 3.1 | MUST | 已形式化 | When the decoder encounters an invalid static table index in a field line representation, it MUST treat this as a connection error of type QPACK_DECOMPRESSION_FAILED. |
| 16 | 3.1 | MUST | 已形式化 | If this index is received on the encoder stream, this MUST be treated as a connection error of type QPACK_ENCODER_STREAM_ERROR. |
| 17 | 3.2 | MUST NOT | 已形式化 | Therefore, duplicate entries MUST NOT be treated as an error by the decoder. |
| 18 | 3.2.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | The encoder MUST NOT cause a dynamic table entry to be evicted unless that entry is evictable; see Section 2.1.1. |
| 19 | 3.2.2 | MUST | 已形式化 | It is an error if the encoder attempts to add an entry that is larger than the dynamic table capacity; the decoder MUST treat this as a connection error of type QPACK_ENCODER_STREAM_ERROR. |
| 20 | 3.2.3 | MUST NOT | 生成侧（H3-S8 发送方模型） | The encoder MUST NOT set a dynamic table capacity that exceeds this maximum, but it can choose to use a lower dynamic table capacity; see Section 4.3.1. |
| 21 | 3.2.3 | MAY | 已形式化 | When the client's 0-RTT value of the SETTING is zero, the server MAY set it to a non-zero value in its SETTINGS frame. |
| 22 | 3.2.3 | MUST | 已形式化 | If the remembered value is non-zero, the server MUST send the same non-zero value in its SETTINGS frame. |
| 23 | 3.2.3 | MUST NOT | 生成侧（H3-S8 发送方模型） | When the maximum table capacity is zero, the encoder MUST NOT insert entries into the dynamic table and MUST NOT send any encoder instructions on the encoder stream. |
| 24 | 4.1.1 | MUST | 已形式化 | QPACK implementations MUST be able to decode integers up to and including 62 bits long. |
| 25 | 4.2 | MUST | 生成侧（H3-S8 发送方模型） | Each endpoint MUST initiate, at most, one encoder stream and, at most, one decoder stream. |
| 26 | 4.2 | MUST | 已形式化 | Receipt of a second instance of either stream type MUST be treated as a connection error of type H3_STREAM_CREATION_ERROR. |
| 27 | 4.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | The sender MUST NOT close either of these streams, and the receiver MUST NOT request that the sender close either of these streams. |
| 28 | 4.2 | MUST | 已形式化 | Closure of either unidirectional stream type MUST be treated as a connection error of type H3_CLOSED_CRITICAL_STREAM. |
| 29 | 4.2 | MAY | 已形式化 | An endpoint MAY avoid creating an encoder stream if it will not be used (for example, if its encoder does not wish to use the dynamic table or if the maximum size of the dynamic table permitted by the peer is zero). |
| 30 | 4.2 | MAY | 已形式化 | An endpoint MAY avoid creating a decoder stream if its decoder sets the maximum capacity of the dynamic table to zero. |
| 31 | 4.2 | MUST | 已形式化 | An endpoint MUST allow its peer to create an encoder stream and a decoder stream even if the connection's settings prevent their use. |
| 32 | 4.3.1 | MUST | 生成侧（H3-S8 发送方模型） | The new capacity MUST be lower than or equal to the limit described in Section 3.2.3. |
| 33 | 4.3.1 | MUST | 已形式化 | The decoder MUST treat a new dynamic table capacity value that exceeds this limit as a connection error of type QPACK_ENCODER_STREAM_ERROR. |
| 34 | 4.3.1 | MUST NOT | 生成侧（H3-S8 发送方模型） | This MUST NOT cause the eviction of entries that are not evictable; see Section 2.1.1. |
| 35 | 4.4.1 | MUST | 已形式化 | If an encoder receives a Section Acknowledgment instruction referring to a stream on which every encoded field section with a non-zero Required Insert Count has already been acknowledged, this MUST be treated as a connection error of type QPACK_DECODER_STREAM_ERROR. |
| 36 | 4.4.3 | MUST | 已形式化 | An encoder that receives an Increment field equal to zero, or one that increases the Known Received Count beyond what the encoder has sent, MUST treat this as a connection error of type QPACK_DECODER_STREAM_ERROR. |
| 37 | 4.5.1.1 | MUST | 已形式化 | If the decoder encounters a value of EncodedInsertCount that could not have been produced by a conformant encoder, it MUST treat this as a connection error of type QPACK_DECOMPRESSION_FAILED. |
| 38 | 4.5.1.2 | MUST NOT | 生成侧（H3-S8 发送方模型） | The value of Base MUST NOT be negative. |
| 39 | 4.5.1.2 | MUST | 已形式化 | An endpoint MUST treat a field block with a Sign bit of 1 as invalid if the value of Required Insert Count is less than or equal to the value of Delta Base. |
| 40 | 4.5.4 | MUST | 已形式化 | When the 'N' bit is set, the encoded field line MUST always be encoded with a literal representation. |
| 41 | 4.5.4 | MUST | 已形式化 | In particular, when a peer sends a field line that it received represented as a literal field line with the 'N' bit set, it MUST use a literal representation to forward this field line. |
| 42 | 7.1.3 | MUST NOT | 已形式化 | An intermediary MUST NOT re-encode a value that uses a literal representation with the 'N' bit set with another representation that would index it. |
| 43 | 7.1.3 | MUST | 已形式化 | If QPACK is used for re-encoding, a literal representation with the 'N' bit set MUST be used. |
| 44 | 7.1.3 | MUST | 已形式化 | If HPACK is used for re-encoding, the never-indexed literal representation (see Section 6.2.3 of [RFC7541]) MUST be used. |
| 45 | 7.4 | SHOULD | 实现上限（profile 上限字段） | These limits SHOULD be large enough to process the largest individual field the HTTP implementation can be configured to accept. |
| 46 | 7.4 | MUST | 实现上限（profile 上限字段） | If an implementation encounters a value larger than it is able to decode, this MUST be treated as a stream error of type QPACK_DECOMPRESSION_FAILED if on a request stream or a connection error of the appropriate type if on the encoder or decoder stream. |
