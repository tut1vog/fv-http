# REF · HTTP/1.1

基线为 fv-http `d8b56b34231dd11f2c46dbd34014ab3bf1fa47c4`。本分支有可运行的双端、Rocq 证明和本机互操作实验。**REF-M1 尚未验收**，审查清单见 [REVIEW.md](REVIEW.md)。

## 复现

在仓库根目录，使用包含 Rocq、Stdlib、Dune、OCaml、findlib 和 Zarith 的环境。本轮实测 Rocq 9.1.1、Dune 3.23.1、OCaml 4.14.2、Zarith 1.14。Rocq 9.1 下脚本在 `_build/ref91` 创建源码副本，依照仓库 `scripts/check-cross-build.py` 的转换将 Abbreviation 拼写改为 Notation。源树保持不变。其他版本直接调用 Dune，本轮未实测 9.2。

```sh
./ref/build.sh --check
python3 -B ref/test.py _build/ref-http
python3 -B ref/interop.py _build/ref-http
```

第一条命令构建证明和提取的程序，并用 `rocq check` 复查依赖闭包。省略 `--check` 可跳过复查。后两条命令只绑定回环临时端口。互操作脚本另需 curl、Node.js 和 Python 3。测试程序不进入构建或提取。

```sh
_build/ref-http server 8080
```

另开终端。客户端将收到的正文写到 stdout，响应归属序号、状态和 trailer 数量写到 stderr。响应序号从 0 开始。输出可以含二进制数据，流式输出须在进程成功退出后才视为完整。

```sh
_build/ref-http client 127.0.0.1 8080 GET / --count=3
_build/ref-http client 127.0.0.1 8080 GET / --count=3 --sequential
printf hello | _build/ref-http client 127.0.0.1 8080 POST /chunk --chunk --stdin --expect
printf hello | _build/ref-http client 127.0.0.1 8080 POST /early --stdin --expect
_build/ref-http client 127.0.0.1 8080 HEAD /
_build/ref-http client 127.0.0.1 8080 CONNECT a:80
_build/ref-http client 127.0.0.1 8080 GET / --upgrade
```

## 支持域及选择

- 使用 HF 的双端读取算法及其既定参数 `lenient_req`、`rlenient`、`RoleUA`，发送采用 strict 和 rstrict。HF 依赖的基础语法、可计算函数及其定理随之复用。未依赖任何软件专用 Profile、SD-II、HS 结论，未查原始 RFC 或现有实现源码，未从黑盒结果补写协议规则。复用 HF 自带函数意味着本实验不能证明另一个团队只看关系定义也能重写相同算法。
- 应用为单线程回显服务。普通请求收到 200，正文非空时返回原字节，空时返回 REF。HEAD 不发正文。默认用 Content-Length，路径 /chunk 选择 chunked 和固定扩展 trailer。解析保留字段和 trailer 列表，应用不转发对端的任意字段。CLI 仅构造示例所需字段。
- 当完整头部已到、请求未完成且满足 preview 检查时，/early 返回 413 并关闭，其他带相应 Expect 的非 CONNECT 请求可收到一次 100。若请求已完整到达，直接处理。客户端 --expect 先写头，收到 100 后或等待一秒仍无可读字节时继续。提前最终响应终止本次等待。
- --count 重复同一请求，默认流水线，--sequential 每次收到最终响应后再发送。Expect、CONNECT、Upgrade 走单次交换。成功 CONNECT 或协商示例协议 ref 的 101 产生切换和未处理尾部，TCP 示例在交接点结束，不实现隧道内协议。
- server 仅监听 IPv4 回环，客户端使用 IPv4 明文 TCP。调用者保证主机、方法、目标与所选选项适配。没有 TLS、代理、HTTP/2、HTTP/3 或协议转换。实现阶段的应用策略尚待审查，不能据此认定为 RFC 自由度。

## 证明范围

| 文件 | 实际保证 |
| --- | --- |
| [RefCore](../theories/RefCore.v) | 任意切分下 HF feed 的读取可靠性与进展，余串精确，消息按 req_sim 和 rsp_sim 比较。严格发送检查及任意 chunk 列表与合法 trailer 的拼接。 |
| [RefClient](../theories/RefClient.v) | client_sound 对从 cfresh 开始的任意有限事件列表给出 KRun。ownership 继承 HF 的请求归属。start_progress 和 poll_progress 分别在可发送与有待答请求的状态下证明进展。 |
| [RefServer](../theories/RefServer.v) | server_sound 覆盖等待、拒绝、结束和 ServerActs。reply_good 包括 Wrote、关闭选择及 SwitchOk。chunk_wire 直接证明生成字节对应指定正文与 trailer。server_progress 对完整 Req 给出非空响应。 |
| [RefLife](../theories/RefLife.v) | 实际提取的 drive 选择 Pull、Push 或 Disconnect。Running 只要求与函数计算出的动作一致。server_execution 将任意有限运行前缀映射到 SRun，保留全部输入、未消费输入、结束类型与输出。interrupted 覆盖写出任意前缀，terminated 覆盖关闭，terminal_write 覆盖末次发送与切换。 |
| [RefStream](../theories/RefStream.v) | q_stream 和 r_stream 证明已交付前缀与每种合法补全的正文一致。若最终出错，应用可已收到部分内容。 |
| [RefAdequacy](../theories/RefAdequacy.v) | exchange_progress 证明 build、Start、Sent、drive、Input、Poll 组成一次交换，原样保留任意流水线尾部，队列清空且可再发。arbitrary_body 给出任意字节正文的 POST 实例族。build_chunked 和 chunk_input_ok 另证任意正文的 chunked 构造和严格字节语义。no_wait_after_end 排除 EOF 后继续等待读取。 |

双端抽象分别为客户端事件折叠后的 HF 状态，以及服务端用输入、输出、日志和答复组补全的 HF 状态。100 之后的 Bodying 在证明中可对任何具有该头部的最终请求选择见证。运行时无需猜测未来正文。证明针对有限执行，未证明任意永不交付数据的环境下终止。

完整交换进展域 D 见 `RefAdequacy.domain`。它使用 HF 的 ser_ok、固定 Host 与 Content-Length 字段，排除 HEAD、CONNECT 和 /chunk。正文长度不限于测试样例。分段与流式定理覆盖更宽的 HF 读取域。单条完整交换定理尚未统一覆盖所有分段调度、部分写入、中间响应、提前响应和切换组合。一般的发送端、应用语义、字段规范、跨端 JRun 及所有 HF 层的联合符合性仍须单独核验。

## 信任边界

Rocq 内核、标准库、提取器、[ExtractRef.v](ExtractRef.v) 的自然数到 Zarith 及 byte 到 char 映射、OCaml 编译器和运行时、[main.ml](main.ml)、DNS、计时器、操作系统与 TCP 属于可信边界。OCaml 负责参数和应用选项、轮询、读写计数、字节转换、超时、异常到事件映射、流式前缀去重与输出。未证明这些代码到事件序列的精化。网络调用和 stdout 可能失败，成功进展需要足够内存、栈、可用连接及及时的完整输入和写入。

读取保留当前消息并重新解析，客户端还保留历史。服务端对流式输入报告已解码的前缀长度，完成后再回显。发送前已持有整个正文。慢连接、大报文和大量流水线可能导致高内存或栈耗尽。此版本供本机研究，未做生产资源控制。
