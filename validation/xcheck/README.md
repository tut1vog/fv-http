# 用独立来源的用例检查 H2/H3/gRPC 语义

H1 的规约有 HTTP Garden 的实测数据和 RFC 示例做对照。H2、H3、gRPC 之前只有 RFC 条款覆盖和自洽性证明，没有一份不来自本仓库的描述来检查它们。这个目录补上这份对照：把别人写的测试用例当作规范检查项，交给抽取出的模型，比较模型的判定和用例的期望。

不连接任何服务器，也不运行任何实现。用例只是字节串和期望结论，全部在模型上跑。

| 来源 | 版本 | 脚本 | 用例数 | 结果 |
| --- | --- | --- | --- | --- |
| h2spec 的 `http2`、`hpack`、`generic` 三组（MIT） | summerwind/h2spec `af83a65` | `h2spec_cases.py` | 147 + 2 条补充 | [`../results/xcheck-h2spec.txt`](../results/xcheck-h2spec.txt) |
| gRPC 的 `PROTOCOL-HTTP2.md`、`http-grpc-status-mapping.md`、`interop-test-descriptions.md` | grpc/grpc `10d0588`（`10d0588124cf676cba1a963082992aebd355c89a`） | `grpc_cases.py` | 79 | [`../results/xcheck-grpc.txt`](../results/xcheck-grpc.txt) |
| RFC 9204 附录 B 的五段交换及其变体，附录 A 的静态表 | quicwg/base-drafts gh-pages 的 rfc9204.html | `qpack_cases.py` | 24 | [`../results/xcheck-qpack.txt`](../results/xcheck-qpack.txt) |
| RFC 9114 §4.2–§4.3 的请求合法性（用 h2spec 8.1.2 组的字段表） | 同上的 rfc9114.html | `h3msg_cases.py` | 20 | [`../results/xcheck-h3msg.txt`](../results/xcheck-h3msg.txt) |
| RFC 9114 请求流经 RFC 9204 解码器连接（三态结果，第五轮复审 5.3） | 同上 | `h3q_cases.py` | 17 | [`../results/xcheck-h3q.txt`](../results/xcheck-h3q.txt) |

结论和逐条分诊在 `docs/validation.md` 的「第四轮」。

CI 用 `scripts/check-xcheck.sh` 重跑五组用例，与 `validation/results/xcheck-*.txt` 逐字比较，有任何变化（新通过或新失败）都失败。

## 运行

```sh
nix develop --command dune build ./validation/xcheck/xcheck.exe
X=_build/default/validation/xcheck/xcheck.exe
python3 validation/xcheck/h2spec_cases.py $X     # 约 4 分钟（5.1.2 开 101 条流）
python3 validation/xcheck/grpc_cases.py $X       # 约 20 秒
python3 validation/xcheck/qpack_cases.py $X
python3 validation/xcheck/h3msg_cases.py $X
python3 validation/xcheck/h3q_cases.py $X
```

## 哪些是模型，哪些是驱动

`XcheckDump.v` 只抽取模型自己的函数。`xcheck.ml` 把它们串起来，这部分是驱动代码，不属于规约，也没有证明。下面列出驱动做了什么，评审时应当把它和模型分开看。

**HTTP/2 连接（`H2` 命令）。** 模型没有一个「从字节到服务器事件」的组合函数，`H2Frame.conn_start`、`H2State.conn_run`、`H2Flow.flow_run` 各管一层。驱动按下面的顺序逐帧调用：

1. 前言（`H2Frame.preface`），首帧必须是 SETTINGS（与 `conn_start` 相同）；帧切分用 `H2Wire.frames`，不设长度上限，交给下一步判断；
2. `H2Frame.cont_step`（字段块连续性），然后 `H2Frame.frame_check`（每类帧的结构，最大帧长 16384）；
3. SETTINGS 走 `H2Settings.recv_settings`，初始窗口变化时调用 `H2Flow.set_initial`；PING 走 `H2Settings.ping_reaction`；
4. 其他已知类型走 `H2State.conn_recv`（服务器角色，并发上限 100），stream 0 上的帧也交给它（修订前 stream 0 上的 WINDOW_UPDATE 要由驱动分流）；
5. WINDOW_UPDATE 用 `H2Flow.credit` 记到发送方向的窗口，DATA 用 `H2Flow.flow_step` 记到接收方向的窗口，SETTINGS_INITIAL_WINDOW_SIZE 用 `H2Flow.set_initial` 作用于发送方向，与 `H2Flow.flow_frame` 的写法一致；
6. DATA 的 padding 用 `H2Wire.strip_pad`，HEADERS 用 `H2Wire.strip_headers`（padding 和 PRIORITY 标志带的 5 字节都去掉，与 `H2Wire.glue` 一致）；字段块收齐后用 `Hpack.hdecode_block` 解码（连接上共享一个动态表），`H2Resp.req_headers` 判断第二个 HEADERS 是不是 trailer；
7. END_STREAM 到达时用 `H2Msg.accept` 判断请求是否合法，合法就记 `RESP`。带 `+close` 的用例（h2spec 用 `VerifyStreamClose` 等服务器回完响应的那几条）在 `RESP` 之后用 `H2State.send_step` 施加服务器自己的 HEADERS+END_STREAM。

收到对方的 RST_STREAM 之后，该流上的消息不再交给消息层。服务器能发多少 DATA（h2spec 的几条流控用例）读的是发送方向该流的窗口（`H2Flow.win_of`），流不在表里时取当前的初始窗口。驱动的服务器只回 HEADERS，不发 DATA，所以期望值里算进了服务器响应体的用例（`6.9.2/2`）对不上。

两个 profile：`strict` 是 `H2State.p_strict`、`H2Flow.fp_tight`、`Hpack.p_std`、`H2Enc.mp_strictest`、校验 padding；`lenient` 是 `p_lenient`、`fp_default`、`Hpack.p_std`（Huffman 填充校验已不是决策点）、`VMinimal/VMinimal/PlFieldValue`、不校验 padding。closed 流上的帧另经 `H2ClosedSignal.recv_step_closed_by`，驱动按自己是否在该流上发过 RST_STREAM 给出它的输入。h2spec 依据 MUST 的用例要求两个 profile 都符合；依据 MAY 的（以及 RFC 9113 已经删掉的 RFC 7540 条款）只要有一个符合。

**gRPC（`GREQ`、`GRESP`、`GSTATUS`）。** 请求直接用模型自己的组合 `Grpc.grpc_server`。响应用 `H2Wire.frames`、`H2Wire.glue`、`Hpack.hdecode_block`（连接上共享动态表）把流变成头部节、DATA、RST_STREAM 的事件序列，交给 `Grpc.grpc_client`（中间响应、RST_STREAM 以及整条响应的 HTTP/2 合法性——`Grpc.h2_resp_stream` 经 `H2Resp.accept_resp`，profile 为 `Grpc.grpc_h2_profile`——都在模型里），`grpc-message` 用 `Grpc.grpc_message_text` 显示。

**QPACK（`QP`）。** `Qpack.v` 没有线格式解码器，也没有静态表（文件头说明了）。驱动自己解析 RFC 9204 §4.3 的编码器指令和 §4.5 的字段行表示，静态表来自附录 A（`data/qpack-static.json`，从 RFC 的 HTML 抽出）。容量、插入与驱逐、Required Insert Count、Base、静态和动态引用、阻塞流的判定全部调用 `Qpack.v` 的函数。字段行的动态引用用 `Qpack.field_ref_verdict`（同时拿 Required Insert Count 和 Base），编码方指令的引用用 `Qpack.encoder_ref_verdict`。解出一个 Required Insert Count 非零的字段节后，驱动把已确认数推进到它，相当于解码方发了 §4.4.1 的 Section Acknowledgment。修订前 `Qpack.dynamic_ref_verdict` 只有一个上界参数，当时另跑了一遍「当成 Required Insert Count」的读法（用例名带 `/ric`）；两种读法后来调用同一个函数，这 6 条成了重复执行，第四轮复审（U04）后删掉，驱动的 `+ric` 选项也一并去掉。

QPACK 用例的结论分三类来源（外部复审 R05、R06）：

- **模型判定**（抽取出的 Rocq 函数给出结论）：整个字段节的判定 `Qpack.qsection_verdict`（阻塞、逐行引用、由引用推出的「应有的 Required Insert Count」并与编码值比较，见 `qsection_ok_refs`、`qsection_expected_least`），编码方指令的插入、容量与引用（`encoder_ref_verdict`），`decode_insert_count`、`base_of`，连接上的调度（`qsch_step`：新到的字段节是立即解码还是排队——RIC 未到或本流已有字段节在等就排队——等待表、阻塞流计数与 SETTINGS_QPACK_BLOCKED_STREAMS 的比较、每条插入指令之后按流内顺序放行）。第三轮复审（T05）前阻塞流数是驱动传的常数 1；第四轮复审（U02）前「新到的字段节是否排队」还是驱动先试着解码再决定，本流已有字段节在等时会乱序解码新的字段节。
- **驱动提供的计算和状态**（不是模型的结论，但模型的判定依赖它）：把线上字节解析成 `Qpack.qline`（静态、动态及是否 post-base、字面量）以及前缀整数和字符串；静态表 JSON；按绝对索引取条目的名字和值来拼出字段表；已确认数的推进；按模型给的标签保存字段节的字节，模型交付时才解析（每条插入或复制指令之后调用一次 `qsch_step`）；解析时核对 Required Insert Count 与到达时读出的相同。
- **驱动自己决定的输出**：`NOENTRY`（静态表 JSON 或驱动的条目表里找不到，只在模型已经放行之后才会出现，现有用例里没有出现）；`BLK:<流>` 这个标签（模型给出 `SecBlocked` 且 `block_section` 接受时写出）。

修订前「应有的 Required Insert Count」（最大引用 + 1）由驱动自己算再交给 `ric_verdict`，阻塞也是驱动先判；现在两者都在 `qsection_verdict` 里，结果与修订前逐字相同。

## 比较粒度（第三轮复审 T06）

「N 条符合」在各组里含义不同，下表写明每组比较的是什么：

| 组 | 比较方式 |
| --- | --- |
| gRPC | 按期望的形式分三档，汇总行分别计数：整条输出相等；只比状态码或「读出调用」（期望以空格结尾，例如 `STATUS 8 `，状态码之后的 `msg=`、`msgs=` 不检查）；多个允许结果之一（只有 `resp/no-trailers`，两份官方文档各支持一种读法） |
| h2spec | 按 h2spec 的检查方式比较可观察量：连接错误或流错误及其错误码、是否收到响应、PING 回应、窗口值；不比较整条事件序列。MUST 要求两个 profile 都符合，MAY 与 RFC 7540 条款只要求其一 |
| QPACK | 模型输出的末尾与期望相等（期望是最后一个或几个事件，或 `ERR:` 错误）；记录文件保存整条输出，`check-xcheck.sh` 逐字比较，所以前面的事件变化也会被 CI 发现。第四轮复审（U03）前记录文件只存每条输出的最后 220 个字符，5 条被截断，这句话当时并不成立 |
| H3 报文 | 接受或 H3_MESSAGE_ERROR，整条输出相等，两个 profile 都要求 |

执行数、场景数与规范义务数（第四轮复审 U04）：

| 组 | 用例（不同场景） | 执行次数 | 说明 |
| --- | --- | --- | --- |
| h2spec | 149 | 298 | 每条在 strict、lenient 两个 profile 下各跑一次 |
| gRPC | 79 | 79 | `map/<状态码>` 与 `map-resp/<状态码>` 用同一个状态码分别检查单独查表和整条响应两条路径，算作不同场景 |
| QPACK | 24 | 24 | 删掉 6 条 `/ric` 重复执行后的 23 条，加上流内顺序 `blk/stream-order` |
| H3 报文 | 20 | 40 | 每条在两个 profile 下各跑一次 |

覆盖了多少条不同的规范义务（RFC 或 gRPC 文档的 MUST/SHOULD 条款）没有单独统计：一个场景常检查不止一条义务，同一条义务也有多个场景。条款级的覆盖见 `docs/rfc-coverage.md`。

所以这些数字是「用例检查的那个可观察量与独立来源一致」，不是「模型的全部输出与独立参考逐字相等」。逐字的回归由 `check-xcheck.sh` 对照记录文件保证，它说明的是模型没有变，不是参考给出了这些输出。

**HTTP/3 消息层（`H3MSG`）。** 字段表直接交给 `H3Msg.h3_accept`，不经过 QPACK 和帧层。

**HTTP/3 经 QPACK 解码器连接（`H3Q`）。** 驱动解析 §4.3 的编码器指令，变成 `QpackH3` 的事件（`CInsert`、`CCapacity`）；对每个 `REQ`，用 `H3Wire.h3_frames` 分帧，每个 HEADERS 帧的字段节按 §4.5 解析成 `QpackH3.qsec`（Required Insert Count 在到达时按当时的插入数解码一次）后作为 `CSection` 事件交给 `QpackH3.qc_step`。字段节何时解码、对哪张表解码、结果是否保存、阻塞流是否超限，都是 `qc_step` 的；`OUT` 用 `H3Msg.h3_outcome_q` 读请求流，解码器是 `QpackH3.dq_conn`，字段节按（流号, 在本流上的到达序号）认出，不看字节。请求流上被拒绝的帧类型（`h3_reject`：RFC 9114 §7.2 的控制流帧、保留的 HTTP/2 类型，以及客户端发来的 PUSH_PROMISE）由驱动给出。
