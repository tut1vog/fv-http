# REF-VI 至 IX

HTTP 字节处理和连接控制都取自 Rocq 提取结果，[main.ml](main.ml) 和 [quic.py](quic.py) 只搬运字节，见 [TRUST.md](TRUST.md)。完整构建和验收方法见 [README](README.md)。以下命令在仓库根目录运行。服务端使用单独终端，端口设为 0 时会打印操作系统分配的端口。

## REF-VI · HTTP/1.1 代理

```sh
_build/ref-http server 8080
_build/ref-http proxy 8081 8080
_build/ref-http client 127.0.0.1 8081 GET / --count=3
curl --noproxy '' --proxy http://127.0.0.1:8081 --data-binary 'hello' http://127.0.0.1:8080/chunk
```

固定单个回环上游。目标和 Host 不能选择套接字。代理按序处理下游请求，每次新建上游连接。普通 HTTP/1.1 请求可复用下游，1.0 关闭。依照 HFProxy 解析绝对形式目标、处理 Host、移除逐跳字段、添加 Via、控制 Max-Forwards、解码分块并重新定长，丢弃 trailer。检测到自身 Via、CONNECT 或代理凭据时拒绝。CONNECT 只看头部就回 403，不等待它声明的内容。这个缓冲代理不代替上游发 100，对 100-continue 返回最终 417。完整收到的请求才向上游发出。上游响应可以包含中间响应。无效响应或上游连接失败可返回 502。上游的 206 若把 Content-Range 或 Content-Type 列为逐跳字段，也以 502 代替。

[RefProxy](../theories/RefProxy.v) 的 `proxy_forward` 给出真实下游输入的 Req、HFProxy.FwdReq、严格上游 ReqOctets，以及方法和正文等式。`proxy_back` 证明 Resp、FwdResp、状态和正文保留及严格输出。`proxy_series` 从代理读取和交付动作推出整组 FwdAll 与精确序列化。`proxy_persistent` 约束复用，`proxy_early_ok` 检查提前答复，`proxy_post`、`proxy_echo` 覆盖任意非空上传及任意回显字节。[RefRelay](../theories/RefRelay.v) 把代理写成控制两条连接的状态机。`relay_runs` 证明任意调度下两侧都是 HF 的连接执行，`relayed_origin` 证明每个下游响应来自对应请求的上游响应，或者是代理自己的回答。`proxy_history` 从同一次执行的实际收发内容给出每条请求的上游连接、转发的字节和响应来源，`relay_history` 证明这份历史就是 HF 两侧连接的执行。[RefRelayConform](../theories/RefRelayConform.v) 的 `relay_holds` 把下游的会话与状态序列、每条上游连接的执行与生命期绑定到同一次执行，`joint_holds` 给出代理与任意合规的客户端和多个上游服务器的联合执行。关闭下游连接时，最后一个响应带 Connection: close。上游发来中间响应后中断，代理返回 502。

## REF-VII · HTTP/2

```sh
_build/ref-http h2-server 8082
_build/ref-http h2-client 127.0.0.1 8082 GET / 3
printf hello | _build/ref-http h2-client 127.0.0.1 8082 POST / 4
```

使用明文先验连接，由用户保证对端支持 HTTP/2。支持 GET、HEAD、POST。服务端把每条请求的字段段读成它所表示的请求，由 HTTP/1.1 的同一个源站回答，所以方法、目标、条件和错误状态的处理与之相同。POST 带有 `Expect: 100-continue` 时立即回 100。合法的 CONNECT 收到头部就在该流上回 4xx，不建立隧道，同一连接上的其他请求照常完成。

[RefH2Run](../theories/RefH2Run.v) 的控制器只有一个状态，就是 HF 审计对已经过帧的记录。收到的帧逐个审计，接下来说什么由这个状态算出：先是欠下的 SETTINGS 确认、PING 答复和窗口补充，再是某条流的下一段内容。它遵守对端的窗口、并发上限和 GOAWAY，接受 103 等中间响应、流复位和尾部。客户端关闭推送，收到对端的 SETTINGS 之后才发出第一条请求。这比 RFC 9113 §3.4 的要求晚一步，换来的是不会因超过并发上限而被拒绝。

客户端对每条请求输出 `stream=1 status=200` 这样的一行，或者 `reset`、`unprocessed`、`lost`。连接中途失败时也先输出这些结果，再说明原因。有请求没有得到回答时，进程以失败退出。放弃连接时写出带错误码的 GOAWAY，原因分为对端违反协议、超出本程序的限制和没有通过审计三类，只有第一类归咎于对端。

- [RefH2Conform](../theories/RefH2Conform.v) 的 `http2_holds` 和 [RefHFConforms](../theories/RefHFConforms.v) 的 `http2_conforms` 对任意执行给出全部结论，[RefH2Watch](../theories/RefH2Watch.v) 是审计层，[RefH2Wire](../theories/RefH2Wire.v) 是编码器，[RefH2App](../theories/RefH2App.v) 连接到 HTTP/1.1 的源站。
- [RefH2Safe](../theories/RefH2Safe.v) 的 `never_stuck` 证明程序没有内部失败，[RefH2Abort](../theories/RefH2Abort.v) 给出放弃连接的依据和 GOAWAY 的含义，[RefH2Fault](../theories/RefH2Fault.v) 把依据分为三类。
- [RefH2Ex](../theories/RefH2Ex.v) 是具体的执行：两个程序之间的两条流、CONNECT 与 GET 共存、失败时保留结果，以及三类放弃的例子。
- 两个程序直接相连的封闭系统：[RefH2Pair](../theories/RefH2Pair.v) 定义执行，[RefH2Way](../theories/RefH2Way.v) 和 [RefH2Duo](../theories/RefH2Duo.v) 是双方状态之间保持的关系，[RefH2Rest](../theories/RefH2Rest.v) 证明不会互相等待，[RefH2Origin](../theories/RefH2Origin.v) 给出请求和响应的来源，[RefH2Closed](../theories/RefH2Closed.v) 是总结论，[RefH2Support](../theories/RefH2Support.v) 给出支持的输入，[RefH2Flows](../theories/RefH2Flows.v) 是窗口用尽、复位、GOAWAY、中断和同内容响应的具体执行。
- [RefH2](../theories/RefH2.v) 和 [RefH2Proof](../theories/RefH2Proof.v) 是最初的单消息读写函数，现在只用于 REF-IX 的消息转换。原先针对旧调度器的四个文件（流量、发送、进展、无钟配置）已删除，结论由上面各项代替。旧调度器在支持批次上的进展定理由 `RefH2Closed.closed_ends` 和 `RefH2Closed.closed_done` 代替。

剩余的限制见 [CONFORMANCE.md](CONFORMANCE.md#10-http2-阶段的结论)。

## REF-VIII · HTTP/3

```sh
_build/ref-quic/bin/python ref/quic.py server 8443 cert.pem key.pem
_build/ref-quic/bin/python ref/quic.py client 127.0.0.1 8443 ca.pem GET --count 3
printf hello | _build/ref-quic/bin/python ref/quic.py client 127.0.0.1 8443 ca.pem POST
```

手动运行需匹配的 PEM 证书、私钥及信任根，证书的 IP SAN 须覆盖 127.0.0.1。自动测试临时生成本机证书，客户端验证该证书，测试结束后临时目录清除。测试无需自备凭据。

每条 QUIC 连接启动一个提取核心进程。传输层提供已协商 h3 的加密连接，以及按流有序的二进制片段、流号和 FIN，并分别通知流复位、停止发送和连接终止。控制器 [RefH3Run](../theories/RefH3Run.v) 决定每条流的用途、何时发出请求、怎样回答以及全部错误码。

**服务范围。** 服务端与 HTTP/1.1、HTTP/2 源站是同一个服务：回答 GET / 与 POST /，其他方法、路径和 authority 得到相应的状态码，`Expect: 100-continue` 先得到 100。合法的 CONNECT 得到 4xx，不提供隧道。不提供推送和早期数据。内容长度不限。客户端接受任意状态码、中间响应和尾部，一次报告全部请求的结果。

**QPACK。** 作为解码器，两端都支持动态表，容量 4096，最多 16 条阻塞流，按 RFC 9204 发送确认、取消和插入计数。作为编码器，两端默认只用静态表和原文表示，不开启编码器流，RFC 9204 §2.1 允许这样做。加上 `--table 容量 阻塞流数` 后改用 [RefH3Dynamic](../theories/RefH3Dynamic.v) 的动态表层：按参数声明自己的限制，在对端声明的限制内用动态表编码。客户端的请求在对端的 SETTINGS 到达之前就发出，所以实际用到动态表的是源站的响应。

**对端的合法选择。** 单向流按首部的类型识别，不依赖流号和到达次序。[RefH3Door](../theories/RefH3Door.v) 的 `uni_right` 把每条流的读取对应到 HF 的流类型和控制流转换，`unknown_tolerated` 证明未知与保留类型不引起错误。对端可以使用任意合法设置。客户端不等待对端的 SETTINGS 就发出请求。

**结束的方式。** 单条请求出错时只结束这一条流：不提供的请求、被取消的请求和 GOAWAY 之后的请求为 0x10b，不完整的请求为 0x10d，格式错误的请求为 0x10e，其他流继续。客户端对 GOAWAY 排除的请求以 0x10c 停止读取。放弃整条连接时，错误码与依据对应，例如关键流关闭为 0x104，控制流缺少 SETTINGS 为 0x10a，帧出现在错误的流上为 0x105，字段段无法解码为 0x200。源站收到 SIGTERM 后以 GOAWAY 声明不再接受新的请求，把已经开始的回答完。客户端得到全部结果后以 0x100 关闭。[RefH3Fault](../theories/RefH3Fault.v) 的 `stops_grounded` 和 [RefH3Acts](../theories/RefH3Acts.v) 的 `http3_holds` 证明每次放弃、复位和停止读取都有依据。放弃的原因分为对端违规、本地限制和传输三类，程序写到标准错误。

**互操作实验。** `test_mux.py` 让提取程序的服务端和客户端分别与 aioquic 自带的 HTTP/3 层通信，后者使用 ls-qpack 编解码，两个方向都包含并发请求和分段正文。另有逐事件的测试，直接向控制器给出手写的字节。双方共用同一个 QUIC 传输库，所以这只是一次独立 HTTP/3 层的实验，不能说明与一般 HTTP/3 实现互通。

**封闭系统。** 本仓库的客户端与源站直接相连时，[RefH3Closed](../theories/RefH3Closed.v) 证明任意切分、交错和中断下的安全性，以及不中断时的完成。`test_mux.py` 用提取的两个程序按同样的传输规则作随机调度，核对报告，其中包括取消、拒绝、GOAWAY，以及双方各种表容量与阻塞流上限下的动态表。见 [CONFORMANCE.md](CONFORMANCE.md#http3-封闭系统)。

[RefH3](../theories/RefH3.v) 的 `ref3_decode_ok` 将字节解析接到 InstQpack 和 Qpack 的解码关系。`ref3_progress` 和 [RefMuxPolicy](../theories/RefMuxPolicy.v) 的 `scoped_write`、`scoped_progress` 针对最初的单消息读取函数，证明匹配的 GET、POST 请求在任意合法流号、分段和交错下可得到相应答复。现在的程序不再调用那个读取函数，这些定理作为消息构造的独立结果保留。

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

在 M1 所列基础上，新增可信部分包括 [提取映射](ExtractRef.v) 中 Zarith 与正整数的转换、OCaml 字节码运行时、Python 子进程管道、aioquic 的 QUIC 与 TLS、证书验证、操作系统 UDP。运行路径没有调用第三方 HTTP、HPACK 或 QPACK 接口。测试中的 Node、curl、Python HTTP 库与 aioquic 的 HTTP/3 层仅作为独立端点。进程保留消息和连接历史，未做生产并发、资源或可用性保证。
