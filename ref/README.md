# REF · 可执行 HTTP 参考实现

首个版本在分支 `ref/http11` 上完成，基线为 fv-http `d8b56b34`。REF-F01 把它并入已最终验收的 HF（main `4eb841b8`），改用 HF 的最终角色入口，对应关系见[下文](#与-hf-最终入口的对应)。本目录提供 HTTP/1.1 双端与代理、明文 HTTP/2 多路复用、QUIC 上的 HTTP/3 和单消息跨版本转换。后四阶段的入口、证明与限制见 [REF-VI 至 IX](MULTIPROTOCOL.md)。总定理 `RefHFConforms.ref_conforms` 给出 HF 适用义务中已证的部分。入口清单中适用于三种协议的入口都已证，其中一个带有条件，逐条判定与各阶段的剩余义务见 [CONFORMANCE.md](CONFORMANCE.md)，总验收、未覆盖的内容和供其他研究线使用的接口见 [ACCEPTANCE.md](ACCEPTANCE.md)。可信边界见 [TRUST.md](TRUST.md)。REF-M1 的验收范围和独立复核结果见 [REVIEW.md](REVIEW.md)。

## 完整复验

准备下述 Rocq 工具链、Python 3、curl 和 Node.js。在仓库根目录执行以下命令。QUIC 传输包只需安装一次。网络测试仅使用本机临时端口。

```sh
python3 -m venv _build/ref-quic
_build/ref-quic/bin/pip install --only-binary=:all: -r ref/quic-requirements.txt
./ref/check.sh
```

脚本构建同一个可执行文件，复查全部 REF 模块及依赖、关键定理公理依赖以及四种网络角色和转换矩阵。仓库 CI 的 `ref` 检查组运行 `scripts/check-ref.sh`，它在此之外核对 HF 入口的对照表和总定理的陈述。已有环境可设置 `QUIC_PYTHON` 为装有相应传输依赖的解释器路径。若只需 HTTP/1.1 核心与互操作，可执行下一节的三条命令。

## REF-M1 复现

在仓库根目录，使用包含 Rocq、Stdlib、Dune、OCaml、findlib 和 Zarith 的环境。本轮实测 Rocq 9.1.1、Dune 3.23.1、OCaml 4.14.2、Zarith 1.14。Rocq 9.1 下脚本在 `_build/ref91` 创建源码副本，依照仓库 `scripts/check-cross-build.py` 的转换将 Abbreviation 拼写改为 Notation。源树保持不变。其他版本直接调用 Dune。并入 HF 最终基线后，在仓库 `flake.nix` 给出的 Rocq 9.3 环境中完整复验，命令为 `nix develop --command bash -c ./ref/check.sh`。未实测 9.2。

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

## REF-M1 支持域及选择

- 使用 HF 的双端读取算法。服务端参数为 `RefCore.reader`，与 `lenient_req` 只差一项：折行的字段行一律回 400（RFC 9112 §5.2 允许拒绝）。客户端参数为 `rlenient`、`RoleUA`，发送采用 strict 和 rstrict。HF 依赖的基础语法、可计算函数及其定理随之复用。未依赖任何软件专用 Profile、SD-II、HS 结论，未查原始 RFC 或现有实现源码，未从黑盒结果补写协议规则。复用 HF 自带函数意味着本实验不能证明另一个团队只看关系定义也能重写相同算法。
- 服务端只监听 IPv4 回环，单线程。对本机明文站点使用 HF 路由和条件求值。GET 返回固定表示 `REF`，HEAD 无正文，POST 回显非空字节串，空串返回 `REF`。常规资源允许 GET、HEAD、POST。默认定长，`/chunk` 在 HTTP/1.1 下分块，附带可丢弃的 `x-ref:done`，不把 trailer 合入首部。只处理未编码内容及 identity。没有验证器，忽略可选范围请求。Date 取自 UTC 时钟。
- 对仍需追加读取的 POST，`/early` 不接受进一步上传，发 413 和说明后关闭。已完整收到就正常处理。这是应用拒收策略，不表示存在固定容量上限。其他通过预览的请求有相应 Expect 时可收到一次 100。100 后分块错误会发最终错误并关闭。客户端 `--expect` 先发送头部，收到 100 或等待一秒仍无可读字节时继续。提前最终响应结束等待。
- 客户端直连 IPv4 HTTP 源站，拒绝绝对形式目标。默认只在待答方法幂等时流水线，`--sequential` 逐个等待。Expect、CONNECT、Upgrade 限一次。使用 `--chunk` 表示调用者已知对端支持该功能，显式选择测试分块和 trailer。CLI 已缓存正文，长度已知时该选项满足 `ReqFraming Must`，不满足 `Should`。普通发送遵循 `Should`。
- CONNECT 仅接通内置 `a:80` 回显服务，不向外建立连接。CONNECT 声明的内容长度为零时照常接通，零的写法不限（如 `00`、`0, 0`）。声明了非零长度或 Transfer-Encoding 时只看头部就回 400 并关闭。带 `Connection: close` 的 CONNECT 回 403 并关闭，不接通，请求之后的字节不回显。协议 `ref` 在 101 后先发起始请求对应的表示，再回显交接余串和后续字节。客户端在 HTTP 阶段结束时报告 switched 并交还控制权，CLI 随后关闭。M1 仅覆盖上述 HTTP/1.1 双端。其余入口的支持域单独列出。

## REF-M1 证明入口

| 文件 | 可核验的结论 |
| --- | --- |
| [RefExecution](../theories/RefExecution.v)、[RefJoint](../theories/RefJoint.v) | `reference_sound` 对所有有限 `Execution` 给出 HF 的 PRun、JRun 和分阶段不变量。客户端状态为事件折叠，服务端以 HF 见证补全日志，保留接收字节、结束种类、输出、待写余串或交接状态。允许两端交错、短写、丢失和任意中止。输入仅受 TCP 已写前缀与 FIN 顺序约束。 |
| [RefLife](../theories/RefLife.v)、[RefTimed](../theories/RefTimed.v)、[RefCalendar](../theories/RefCalendar.v) | 对单独运行的服务端，`server_execution`、`interrupted_with`、`terminal_write_with`、`terminated` 映射到 SRun。时间戳保留严格响应字节语义，`timed_end` 排除 EOF 后继续等待。100 后的 Bodying 可选任意兼容正文作见证。 |
| [RefClient](../theories/RefClient.v)、[RefTransport](../theories/RefTransport.v)、[RefEndpoint](../theories/RefEndpoint.v) | 任意事件的 KRun、归属和读取进展。`guarded_poll` 原子执行读与必要的 Abort。`poll_checked` 给出 `HFH1DuplexPolicy.processed`，`poll_no_reuse` 说明分帧可疑的响应之后不再发送。`serve_checked`、`rendered_checked` 给出 ServerActs、`HFIngressDecision.decision`、`HFIngressLines.lines_checked` 和 `HFH1Receive.after_request`。 |
| [RefIngress](../theories/RefIngress.v) | `verdict_decided` 证明服务端对任意输入的裁决都满足 HF 的最终接收入口，`read_checked_lines` 证明接受的请求通过逐行检查，`reader_spec` 说明折行拒绝之外与 `lenient_req` 一致。 |
| [RefMatch](../theories/RefMatch.v) | `quick_ok` 证明线性时间的语法匹配与 HF 的 `Abnf.matchb` 相等。提取的程序使用前者，长字段值不再使处理停顿。 |
| [RefCore](../theories/RefCore.v)、[RefStream](../theories/RefStream.v) | 字节构造与增量读取，余串及 req_sim、rsp_sim。`q_stream`、`r_stream` 保证交付前缀与所有合法补全一致。错误前可能已交付部分内容。 |
| [RefOutbound](../theories/RefOutbound.v)、[RefSend](../theories/RefSend.v)、[RefFields](../theories/RefFields.v) | `build_safe_send` 对实际接受的 CLI 请求证明严格字节、上下文、字段、分帧和 TrailerGen。`reply_framing` 与 `chunk_response_trailers` 检查服务端输出。 |
| [RefPolicy](../theories/RefPolicy.v)、[RefServer](../theories/RefServer.v)、[RefApp](../theories/RefApp.v)、[RefObligations](../theories/RefObligations.v) | 路由、条件求值、拒绝与处理、ServerActs、Wrote、普通方法的 MethodSem、405 和 501 的 ErrorOk、415 的 Refuses415、提前 413 的 ErrorOk。各定理的精确适用分支见其前提。 |
| [RefSwitch](../theories/RefSwitch.v) | `drive_switch`、`handoff_boundary`、`connect_semantics` 和 `handoff_echo` 检查协商、HTTP 结束与余串、内置服务及回显。`service_open` 证明新协议履行起始请求。 |
| [RefRound](../theories/RefRound.v)、[RefAdequacy](../theories/RefAdequacy.v) | `post_round` 对任意时钟、正文及尾流给出 build_safe、run_server、guarded_poll 的严格结果，归属 0、200、正文、尾流保留且可再发。`post_joint` 给出对应 JRun。`domain` 定义更广的常规请求域。 |
| [RefChunk](../theories/RefChunk.v) | `chunk_round` 对任意非空正文、时间戳与请求尾流，证明实际分块构造、服务端复用、客户端读出 200、逐字节正文和准确的 trailer。未在该定理中断言客户端复用。 |
| [RefProgress](../theories/RefProgress.v)、[RefSpecial](../theories/RefSpecial.v) | `paced_pipeline` 对任意长度合规流水线、任意写入切分和双向输入切分给出有序归属与复用。另证 100 后上传、提前最终答复、截断、错误、CONNECT 与 101 的进展和余串。 |

## REF-X：HTTP/1.1 的完整执行

REF-M1 与 REF-VI 的定理分别说明执行的某一方面。REF-X 对每个角色给出一条陈述，所有结论针对同一次执行，合在 `RefHFConforms.http1_conforms` 中。

| 文件 | 可核验的结论 |
| --- | --- |
| [RefWalk](../theories/RefWalk.v)、[RefMethod](../theories/RefMethod.v) | `Walk` 是 HF 服务器机器的一条状态序列，每步遵守拒绝、期待和取出新请求的条件。`walk_gives` 从它推出拒绝路径、`EPath`、生命期和处理次序。 |
| [RefOriginRun](../theories/RefOriginRun.v)、[RefOriginConform](../theories/RefOriginConform.v) | 源站的任意执行，包括写到一半、切换协议之后和关闭之后，都有这样一条序列，与接收会话的请求和响应逐条相同（`origin_holds`）。 |
| [RefUserLife](../theories/RefUserLife.v) | 客户端的发送节奏与生命期来自同一条序列（`user_life`）。 |
| [RefRelaySession](../theories/RefRelaySession.v)、[RefRelayConform](../theories/RefRelayConform.v) | 代理下游的会话，每条请求与同号的上游连接绑定。`relay_holds` 把两侧连接和实际收发的内容合为一条陈述。 |
| [RefRelayJoint](../theories/RefRelayJoint.v) | `joint_runs`：代理与任意合规的客户端和多个上游服务器交错运行，对每条上游连接都是一次 `HFInterleave.run`。 |
| [RefIncomplete](../theories/RefIncomplete.v) | 中断的消息在三个角色中的记录与关闭。 |
| [RefEntries](../theories/RefEntries.v) | 其余九个适用于 HTTP/1.1 的 HF 入口：目标与准入、交换与登记限制、协议切换、Content-Length 建议、代理对字段段、尾部和 206 的处理。其中尾部入口 `relay_response` 在代理单独运行时[带有条件](CONFORMANCE.md#8-条件成立的入口)。 |
| [RefRefusals](../theories/RefRefusals.v) | 方法未读出就拒绝的响应按任何方法读都相同，因此响应的归属不需要 HF 关于 HEAD 的一致性条件（`brief_responses`）。 |
| [RefSeat](../theories/RefSeat.v)、[RefClosed](../theories/RefClosed.v)、[RefClosedEx](../theories/RefClosedEx.v) | 用户、代理和各上游源站三个程序的封闭系统，每次执行都是 HF 的一次联合执行（`closed_joint`），用户收到的响应有确定的来源（`closed_answers`，没有前提），转发的响应满足 `relay_response`（`closed_trailers`），以及一次具体的执行。 |
| [RefH1Ex](../theories/RefH1Ex.v) | 客户端、代理和源站的一次具体联合执行，中断的例子，以及生命期不接受的次序。 |

## REF-X：HTTP/2 的完整执行

HTTP/2 双端的每次执行合在 `RefHFConforms.http2_conforms` 中，适用的 HF 入口全部已证，程序没有内部失败。客户端与源站直接相连的封闭系统合在 `RefHFConforms.http2_closed` 中：任意切分、交错和中断下，每个响应都有按流号和序号确定的来源；连接不中断时，执行一定结束，每条请求都得到正确的响应。各文件的分工见 [REF-VII](MULTIPROTOCOL.md#ref-vii--http2)，结论与剩余义务见 [CONFORMANCE.md](CONFORMANCE.md#10-http2-阶段的结论)。

## REF-X：HTTP/3 的完整执行

HTTP/3 双端的每次执行合在 `RefHFConforms.http3_conforms` 中，对端和传输事件任意。同一条 QUIC 连接两端的封闭系统合在 `RefHFConforms.http3_closed` 中，由三个文件给出。

| 文件 | 可核验的结论 |
| --- | --- |
| [RefH3Speak](../theories/RefH3Speak.v) | 两个程序各自会在每条流上写出什么。这份清单在执行之前就能写出，只要对方按它说话，自己也按它说话（`server_party`、`client_party`）。 |
| [RefH3Pair](../theories/RefH3Pair.v) | 封闭系统 `closed3` 和传输能够报告的事件 `brings`。双方始终满足对方的输入条件（`closed3_joined`）。 |
| [RefH3Closed](../theories/RefH3Closed.v) | 来源、实例对应和不放弃连接（`closed3_holds`），执行必然结束（`closed3_ends`），不中断时以全部请求得到回答而结束（`closed3_done`、`fair_finishes`）。 |

结论与剩余义务见 [CONFORMANCE.md](CONFORMANCE.md#http3-封闭系统)。

带 QPACK 动态表的程序单独面对任意对端的总定理是 `RefHFConforms.http3_dynamic_conforms`，两个这样的程序在公平调度下必然完成由 `RefHFConforms.http3_dynamic_fair` 给出，见 [CONFORMANCE.md](CONFORMANCE.md#动态表程序面对任意对端)。

### 与独立 HTTP/3 实现的互操作

`interop3.py` 让程序与 nghttp3（C）和 quic-go（Go，使用它自己的 QUIC）双向通信。它不参与证明和构建，也不在 CI 中运行，因为两个对端需要另外构建。只使用回环网络。

```sh
# nghttp3 1.12.0 官方发布包，用 cmake 安装到 $NG
gcc -O1 -Wall -o nw ref/interop3/nghttp3_worker.c -I$NG/include -L$NG/lib -lnghttp3 -Wl,-rpath,$NG/lib
(cd ref/interop3/quic-go && go build -o "$OLDPWD/qg" .)
# Python 环境需要 aioquic 与 pylsqpack
python3 -B ref/interop3.py _build/ref-http ./nw ./qg
```

## 与 HF 最终入口的对应

REF 不再保留自己的接收侧加严定义，`HFEndpointRead` 已删除。对应 HF [角色入口清单](../docs/hf-role-entry.md)如下。

| 事项 | HF 入口 | REF 定理 |
| --- | --- | --- |
| 请求边界与拒绝 | `HFIngressDecision.decision`、`HFIngressLines.lines_checked` | `RefIngress.verdict_decided`、`RefIngress.read_checked_lines`、`RefEndpoint.serve_checked` |
| CONNECT 声明内容 | `HFIngress.compatible` | `RefPolicy.payload_compatible`，不相容的请求只看头部拒绝并关闭 |
| HTTP/1.0 带 Transfer-Encoding 的请求 | `HFH1Receive.after_request` | `RefEndpoint.serve_checked` |
| 分帧可疑的响应 | `HFH1DuplexPolicy.processed` | `RefEndpoint.poll_checked`、`RefEndpoint.poll_no_reuse`，程序把这种响应当作不完整并以失败退出 |
| HTTP/2 发送额度 | `HFH2DebtHistory.sender_complies` | `RefH2Conform.mux_conforms`、`RefH2Watch.kept_flow` |
| 代理两侧的读取 | 同服务端与客户端 | `RefProxy.proxy_read_checked`、`RefProxy.proxy_reply_checked` |

## REF-M1 结论边界

支持域按功能给出。普通交换取 `domain`，使用 HF 的 ser_ok、合法明文目标与固定 Host、Content-Length，排除 HEAD、CONNECT、/chunk。流水线使用 `ordinary` 和 `batch_allowed`，非末项幂等。特殊路径采用 `safe_expect_transfer`、`safe_early_transfer`、`safe_switch` 等各自的构造族。D 的见证包含任意二进制正文。任意分段流水线及特殊路径的进展定理使用无时间戳渲染，带时间戳的任意执行受可靠性定理约束，完整带时间戳往返另有 `post_round`。不声称任意扩展、任意选项组合都有全程进展证明。

上面各定理是 REF-M1 逐项给出的。把它们与后来补齐的连接执行合成一条、并对照 HF 最终入口的定理是 `RefHFConforms.ref_conforms`。它的结论 `ProvedConformance` 只含已经证明的义务，适用而未证的入口在 [CONFORMANCE.md](CONFORMANCE.md) 单独列出。连接被放弃时改由 `RefHFConforms.ref_aborts` 给出依据，`RefHFConforms.ref_lives` 说明哪些输入下不会放弃。缓存、协商等没有提供的功能不在其中。

## 信任边界

从定理到运行的程序需要相信的内容集中写在 [TRUST.md](TRUST.md)。
