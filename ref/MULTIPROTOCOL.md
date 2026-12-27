# REF-VI 至 IX

HTTP 字节处理和连接控制都取自 Rocq 提取结果，[main.ml](main.ml) 和 [quic.py](quic.py) 只搬运字节，见 [TRUST.md](TRUST.md)。完整构建和验收方法见 [README](README.md)。以下命令在仓库根目录运行。服务端使用单独终端，端口设为 0 时会打印操作系统分配的端口。

## REF-VI · HTTP/1.1 代理

```sh
_build/ref-http server 8080
_build/ref-http proxy 8081 8080
_build/ref-http client 127.0.0.1 8081 GET / --count=3
curl --noproxy '' --proxy http://127.0.0.1:8081 --data-binary 'hello' http://127.0.0.1:8080/chunk
```

固定单个回环上游。目标和 Host 不能选择套接字。代理按序处理下游请求，每次新建上游连接。普通 HTTP/1.1 请求可复用下游，1.0 关闭。依照 HFProxy 解析绝对形式目标、处理 Host、移除逐跳字段、添加 Via、控制 Max-Forwards、解码分块并重新定长，丢弃 trailer。检测到自身 Via、CONNECT 或代理凭据时拒绝。CONNECT 只看头部就回 403，不等待它声明的内容。这个缓冲代理不代替上游发 100，对 100-continue 返回最终 417。完整收到的请求才向上游发出。上游响应可以包含中间响应。无效响应或上游连接失败可返回 502。

[RefProxy](../theories/RefProxy.v) 的 `proxy_forward` 给出真实下游输入的 Req、HFProxy.FwdReq、严格上游 ReqOctets，以及方法和正文等式。`proxy_back` 证明 Resp、FwdResp、状态和正文保留及严格输出。`proxy_series` 从代理读取和交付动作推出整组 FwdAll 与精确序列化。`proxy_persistent` 约束复用，`proxy_early_ok` 检查提前答复，`proxy_post`、`proxy_echo` 覆盖任意非空上传及任意回显字节。[RefRelay](../theories/RefRelay.v) 把代理写成控制两条连接的状态机。`relay_runs` 证明任意调度下两侧都是 HF 的连接执行，`relayed_origin` 证明每个下游响应来自对应请求的上游响应，或者是代理自己的回答。关闭下游连接时，最后一个响应带 Connection: close。上游发来中间响应后中断，代理返回 502。

## REF-VII · HTTP/2

```sh
_build/ref-http h2-server 8082
_build/ref-http h2-client 127.0.0.1 8082 GET / 3
printf hello | _build/ref-http h2-client 127.0.0.1 8082 POST / 4
```

使用明文先验连接。支持 GET、HEAD、POST。客户端先发多条流的 HEADERS，再按相反顺序发送非空 DATA。输出按流号排序。服务端支持多流输入，首部按连接顺序通过 HPACK 处理，按流组装。[RefH2Run](../theories/RefH2Run.v) 的控制器决定何时读写，每一帧在发送和接收时都经过 HF 的检查。

客户端每批 1 至 32 条流。单次发出的 DATA 最多 16384 字节，各方向本批正文合计最多 65535 字节，单个头块须能放进一个支持的帧，发送字段名和值分别短于 127 字节。接收范围包括流号不超过 255、对端初始流窗口至少 16384、表容量至少 4096 的会话。不提供 TLS、推送、RESET 恢复或通用窗口调度，超域输入使控制器放弃连接。[RefH2Conform](../theories/RefH2Conform.v) 的 `mux_conforms`、`mux_reports` 和 `mux_failed` 覆盖任意执行。

- [RefH2](../theories/RefH2.v) 和 [RefH2Proof](../theories/RefH2Proof.v) 的 `open_checked`、`serve_checked`、`read_checked`、`receive_exact` 连接 HF 字节、帧、状态、流控、设置、HPACK 和消息检查。另有前缀、明文目标及发送检查。
- [RefH2Flow](../theories/RefH2Flow.v) 的 `server_complies` 和 `client_complies` 证明双方发出的每个 DATA 都满足 `HFH2DebtHistory.sender_complies`。服务端日志中对端的帧与己方答复可任意交错，只要求答复在该流开启之后。
- [RefH2Send](../theories/RefH2Send.v) 的 `batch_progress` 和 `service_progress` 分别证明支持批次的构造和合规 POST 队列的服务端进展。[RefH2Progress](../theories/RefH2Progress.v) 的 `h2_interleaved` 证明两个任意单字节 POST 的双向交错交换，流 3 先于流 1 完成，响应归属及正文均准确。[RefH2Date](../theories/RefH2Date.v) 检查无钟配置。

## REF-VIII · HTTP/3

```sh
_build/ref-quic/bin/python ref/quic.py server 8443 cert.pem key.pem
_build/ref-quic/bin/python ref/quic.py client 127.0.0.1 8443 ca.pem GET --count 3
printf hello | _build/ref-quic/bin/python ref/quic.py client 127.0.0.1 8443 ca.pem POST
```

手动运行需匹配的 PEM 证书、私钥及信任根，证书的 IP SAN 须覆盖 127.0.0.1。自动测试临时生成本机证书，客户端验证该证书，测试结束后临时目录清除。测试无需自备凭据。

每条 QUIC 连接启动一个提取核心进程。传输层提供已协商 h3 的加密连接、控制流和按流有序的二进制片段、流号、FIN 与复位通知。控制器 [RefH3Run](../theories/RefH3Run.v) 按流缓存，在 FIN 决定一次，拒绝重复交付，并决定流号和关闭码。支持 GET / 与 POST /，正文小于 16384 字节。服务端只接受 https 且 authority 精确匹配本地监听地址和端口。控制流限双方使用本实现的默认设置序言。采用 HF 的静态 QPACK 子集，受单字节前缀、静态索引和原文字段表示限制。不实现动态表更新、推送及全部错误码映射。客户端得到全部回答后用 0x100 关闭。遇到复位或不支持的输入用 0x101 关闭，对端打开 QPACK 流或保留类型的流也在其中，所以不能与一般 HTTP/3 实现互通。[RefH3Conform](../theories/RefH3Conform.v) 的 `h3_conforms`、`h3_reports` 和 `h3_closes` 覆盖任意执行。

[RefH3](../theories/RefH3.v) 的 `ref3_decode_ok` 将字节解析接到 InstQpack 和 Qpack 的解码关系。`ref3_server_sound`、`ref3_client_sound` 检查两端消息，`ref3_mux_projection`、`ref3_once` 给出流隔离和单次交付。`ref3_progress` 覆盖任意合法流号、分段及其他流交错的 GET、POST 构造族。其存在性实例用 authority 为 a。[RefMuxPolicy](../theories/RefMuxPolicy.v) 的 `scoped_write` 和 `scoped_progress` 针对实际监听地址检查，证明已构造成功的匹配请求在任意分段下可得到相应答复。

## REF-IX · 跨版本消息转换

```sh
printf 'POST / HTTP/1.1\r\nHost:a\r\nContent-Length:2\r\n\r\nok' |
  _build/ref-http translate request 1 2 https |
  _build/ref-http translate request 2 3 https |
  _build/ref-http translate request 3 1 https
printf 'HTTP/1.1 200 OK\r\nContent-Length:2\r\n\r\nok' |
  _build/ref-http translate response 1 3 POST |
  _build/ref-http translate response 3 1 POST
```

输入与输出均为二进制。版本 1 是完整 HTTP/1.1 消息，2 是带连接前言、只使用流 1 的单条 HTTP/2 消息，3 是一条已完成的 HTTP/3 请求流负载，控制流独立。请求命令的 http 或 https 参数声明 HTTP/1.1 腿的传输上下文，不会自动创建 TLS。转换保留 scheme。响应参数是对应的请求方法。

支持共同可表示的 GET 和 POST、非空合法主机、常规字段和正文。过滤逐跳字段并重建定界。拒绝不能无损表示的输入，包括非空 trailer、拆分的 Cookie 以及不支持的编码。CLI 不承担多路复用连接间的实时网关调度。

[RefBridge](../theories/RefBridge.v)、[RefBridgeWire](../theories/RefBridgeWire.v) 和 [RefBridgeProgress](../theories/RefBridgeProgress.v) 对每次成功转换重新解码并证明规范化后的各项等值。请求保留方法、scheme、authority、路径、按序常规字段和正文。响应保留状态、按序常规字段和正文。`all_pairs` 覆盖三版本任意有向组合的单字节 POST 与反向 200 响应。`h1_h3_exchange` 将 1 与 3 的双向实例扩展到任意小于 16384 字节的正文。

## 验收和可信边界

[独立审查](AUDIT-MUX.md) 记录了初审反例及修复后复核。新增代理、HTTP/2、HTTP/3 均运行于未提供应用时钟的配置。HTTP/1.1 源站仍使用时间戳。验收只覆盖上文各自的支持域。两端调度、累计输入和写出前缀现在由提取的控制器处理。HTTP/3 的 QUIC 连接与证书绑定仍属于传输层，OCaml 和 Python 程序本身没有机器证明。

在 M1 所列基础上，新增可信部分包括 [提取映射](ExtractRef.v) 中 Zarith 与正整数的转换、OCaml 字节码运行时、Python 子进程管道、aioquic 的 QUIC 与 TLS、证书验证、操作系统 UDP。运行路径没有调用第三方 HTTP、HPACK 或 QPACK 接口。测试中的 Node、curl 与 Python HTTP 库仅作为独立端点。进程保留消息和连接历史，未做生产并发、资源或可用性保证。
