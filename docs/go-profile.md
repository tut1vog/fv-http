# Go net/http 的 H1 profile（Go 1.27.5）

`theories/GoProfile.v`（取值）、`theories/GoReq.v`（Go 作接收方的读法与偏差见证）、`theories/GoResp.v`（响应方向）。Go 标准库的 HTTP/1.1 服务器、`httputil.ReverseProxy` 和 `http.Transport` 被 Caddy、Traefik 以及大量 Go 服务直接使用，所以这一个 profile 同时覆盖它们（前提是它们自己的处理函数不改分帧字段；Caddy 和 Traefik 都不改）。

## 先说清楚建立在什么上

- profile 的每个取值、每条偏差都是**读源码**得出的（tag `go1.27.5`，commit `f5502b77`），出处行号写在 `GoProfile.v` 和 `GoReq.v` 的注释里。
- **还没有做差分实测**：没有像 Envoy、Tomcat 那样把报文同时喂给真实的 Go 二进制和 `fvh_server` 比较。读源码漏掉的行为，下面的定理都覆盖不到。这是已知缺口。
- 没有 Go 代码到 Rocq 的通道，所以和 Envoy、Tomcat 一样，模型是关系（「Go 可能的读法」），刻意比 Go 宽：Go 的每个读法都在模型里，模型多出的读法只会让定理更难证、不会让它变假。

源码位置（`src/` 下）：RQ = `net/http/request.go`，TR = `net/http/transfer.go`，SV = `net/http/server.go`，CH = `net/http/internal/chunked.go`，TP = `net/textproto/reader.go`，RS = `net/http/response.go`。

## profile 取值（`go_profile`）

| 决策点 | 取值 | 依据 |
| --- | --- | --- |
| 请求行、字段、trailer 只用 LF 结尾 | 接受 | TP:60 `readLineSlice` |
| 请求行前空行 | 接受（只在同连接前一条是 POST 之后，且最多 4 字节 CR/LF；收窄部分算限制） | SV:1045 |
| 请求行宽松空白 | 否 | RQ:1040 只按单个 SP 切 |
| 字段节开头的空白行 | 拒绝 | TP:546 |
| obs-fold | 展开成 SP（字段和 trailer） | TP:136 |
| TE 与 CL 并存 | 按 chunked 读，删掉 CL，**不关连接**（偏差 G5） | TR:715 |
| 重复 CL | 字符串相同则合并 | TR:674 |
| HTTP/1.0 的 TE | **忽略**（偏差 G4） | TR:646 |
| 其他传输编码 | 拒绝（501） | TR:655 |
| 单独的 CR、NUL、CTL | 拒绝 | TP:733、SV:1078、CH:186 |
| 冒号前空白 | 头部拒绝（SV:1074 校验名字），trailer 不校验（偏差 G7） | TP:778 |
| chunk 扩展 | `;` 后整段不检查；chunk-size 后的尾随 SP/HTAB 去掉 | CH:180 |

## 偏差（每条在 `GoReq.v` 里有见证定理）

| 编号 | 内容 | 见证 |
| --- | --- | --- |
| G1 | target 可以含 RFC 3986 之外的可见字节和 obs-text（`url.ParseRequestURI` 只拒 CTL） | `go_d1_witness` |
| G2 | Host 值只查 `validHostByte`，`a:b` 也收 | `go_d2_witness` |
| G3 | chunk 行 `3 `（尾随 SP，非 chunk-ext） | `go_d3_witness` |
| G4 | HTTP/1.0 + keep-alive + TE chunked：Go 当无体请求读、连接留着，下一条请求从 `0\r\n\r\n` 开始；RFC 收方读 chunked | `go_d4_witness` |
| G5 | TE + CL：Go 按 chunked 读后**继续**读下一条；RFC 要求之后关连接 | `go_d5_witness` |
| G6 | 请求行前单独的 CR | `go_d6_witness` |
| G7 | trailer 行名字带空格（`A B: c`） | `go_d7_witness` |
| G8 | CONNECT 带 Content-Length：Go 把 `abc` 读成内容，RFC 收方把它当隧道开头 | `go_d8_witness` |
| G9 | `GET *` | `go_d9_witness` |

G4、G5、G8 会挪请求边界：它们是 Go 作**后端**时的风险点。配对定理之所以还成立，是因为前端（nginx、HAProxy、Pingora、Envoy、Go 自己）写出的请求从不触发它们（`go_write`：对任意 `NgxTomcat.qw_ok_vis` 写出，Go 读出的正是写出的内容并停在写出的边界）。

## 限制（只会多拒绝）

`go_limits`：主版本只能是 1、TE 只能是一个 `chunked`、CL 重复必须是相同字符串、CL 是 63 位以内的十进制、chunk-size 1–16 个十六进制位、`5 ;x`（`;` 前的空白）不收、头部大小上限。`go_body_te_other` 证明对**所有**输入，非 chunked 的 TE 都没有读法。

## 响应方向（`GoResp.v`）

- Go 读上游响应（`http.ReadResponse` + `readTransfer`）：模型 `GResp`。状态行在第一个 SP 处切、跳过空格、取三字节状态码（三个数字时就是它们的值）；字段名**不校验**，`Content-Length : 5` 是名字为 `Content-Length ` 的字段，于是这个响应没有长度、读到连接关闭（`go_r1`，宽松 RFC 读者按长度 5 读；Go 的读法只会吞掉后面的响应，不会提前结束，所以不造成响应队列错位）；HTTP/1.0 响应的 TE 被忽略；1xx（101 除外）跳过。
- Go 服务器写响应（`chunkWriter.writeHeader`）：模型 `go_rw`。204/304 去掉长度字段；HEAD 只发长度不发体；处理函数给了 Content-Length 就按它（多写的被 `ErrContentLength` 截掉）；处理函数一次写完就自动补 Content-Length；否则 HTTP/1.1 用 chunked，HTTP/1.0 读到关闭。少写（比声明的短）时 Go 关连接，这一点没有建模，`go_ok` 要求处理函数至少写够声明的长度，和 Tomcat 的处理一样。
