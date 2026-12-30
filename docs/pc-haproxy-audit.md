# PC-III-C1：HAProxy 3.5.0 源码对应审计与最小补证方案（PC91–PC100）

这一轮把 HAProxy 的手写连接模型 `PCHap.HBStep`（[`pc.md`](pc.md) PC22–PC28）对到 HAProxy 3.5.0 的真实 C 源码，做法与 nginx 的审计（[`pc-nginx-audit.md`](pc-nginx-audit.md)）相同，并直接沿用它的表格格式和检查器。这里没有新的 Rocq 证明，没有新的手写状态机，也不做整程序验证、终止性、内存安全或并发证明。

三种符合性分开说：

- **真实源码符合性**：C 程序 → `HBStep`。本轮只有人工审查（H5–H7）和未处理的环境封闭（H12）。
- **实现模型符合性**：`HBStep` → 后端 Profile `BStep hap_full_mr`。这是机器证明（H1–H4，`PCHap`、`PCEvidHap`）。
- **函数模型一致性**：C 解析函数 → `HapReq.hap_req`。五个函数合同是机器证明，一个靠人工审查，三个仍是 open（H8a–H8i）。

## PC91：版本、构建与配置

| 项 | 固定值 |
| --- | --- |
| 版本 | HAProxy 3.5.0，github.com/haproxy/haproxy 的 tag `v3.5.0`，提交 `cf7df90c5e5f6e0629cfe1626be938c5739a8385`。VST 抽取用的是同一个 tag：`implementations/haproxy/scripts/upstream.sha256`、`upstream_h1.sha256` 里的文件在本轮取得的源码上逐一核对通过 |
| 文件指纹 | [`implementations/haproxy/pc-source/fingerprints.tsv`](../implementations/haproxy/pc-source/fingerprints.tsv)：13 个文件 |
| 构建 | 默认 Makefile（`TARGET=linux-glibc`，不加 `USE_OPENSSL`、`USE_QUIC`）。审计的路径是纯 TCP 监听上的 H1 前端 mux，只要配置在 C-H1–C-H4 内，可选功能不影响这条路径 |

| 编号 | 配置条件 | 来源 |
| --- | --- | --- |
| C-H1 | `mode http`，纯 TCP bind，无 ssl、QUIC | 本轮（S04） |
| C-H2 | 无 proxy-protocol，无 `tcp-request connection` 规则；`option disable-h2-upgrade`。否则 HTTP/2 前言会把连接切到 h2 mux，那已经在 `HBStep` 之外（FC） | 本轮（S02、S09） |
| C-H3 | `http-hardening untrusted`（`HTTP_HRD_UNTRUSTED_DEFAULT`，`HapReq` 的读法）；不开 `accept-unsafe-violations-in-http-request`；没有 `http-request` 规则 | [`profile-design.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-design.md)、本轮（S28） |
| C-H4 | `tune.bufsize`、`tune.maxrewrite`、`tune.http.maxhdr` 固定；`hfull` 由前两者决定（H10，参数） | PC-F03、本轮（S13） |

C-H1 到 C-H4 登记为证据清单的 H15（`assumption`，标签 `config`）。`config` 现在也是 HAProxy 结论必须依赖的标签。

## PC92：复用 nginx 的证据清单与源码映射机制

不新建机制，只把 nginx 的做法参数化：

- `scripts/check-pc-source-map.py --impl haproxy`：读 `implementations/haproxy/pc-source/` 下同格式的三张表。模型取 `theories/PCHap.v` 的 `HBStep`，初态取 `HInitP`。设 `HAPROXY_SRC` 时核对 sha256 和函数行号。函数体证据列指向证据清单里的机器行（H8a–H8e），对应关系仍然只能是 review 或 open。
- `scripts/check-pc-evidence.py`：机器行新增两种审计类别。`hap:main` 要求定理出现在 `implementations/haproxy/scripts/check-assumptions.sh` 的列表里，`hap:h1` 要求出现在 `check-assumptions-h1.sh` 的列表里，两者都要求源文件里有这条定理。
- `test_check_pc_source_map.py` 对两个实现都做变异测试。

## PC93：连接初始化（H5）

`listener_accept` 接受连接，`session_accept_fd` 建立会话；在 C-H2 下没有 proxy-protocol 或连接规则，所以立即由 `conn_complete_session` 安装前端 mux，再由 `conn_install_mux_fe` 选 H1。`h1_init` 建立的 `h1c` 处于 IDLE，`ibuf` 为空，`h1s` 尚未创建，也还没读任何字节。这对应 `hinit`：流、内核队列、缓冲区、已读请求都为空，`h_closed` 和 `h_gave` 都为假。

结论：H5 由 open 变为 review。

## PC94：调度、缓冲区与静默步（H6）

以下步骤要么不改变 `HBStep` 的状态，要么只是 `HBStep` 不区分的内部步骤：

- 任务调度（`h1_io_cb`、订阅与唤醒）、定时器刷新；
- `h1_recv` 在缓冲区数据很少时调用 `b_slow_realign_ofs` 重新对齐，`h1_parse_msg_hdrs` 在数据跨越缓冲区末尾时也这样做。字节串不变，所以 `h_buf` 不变；
- `h1c_frt_stream_new` 分配 H1 流，缓冲区的分配与释放（`h1_get_ibuf`、`h1_release_buf`）。

FF：`h1_process_demux` 每次调用结束都用 `b_del` 删掉已经搬进 stream 的 HTX 的字节，而 `HBStep` 的 `h_buf` 一直保留到 `HAcc` 才删。两者的对应需要一个影子变量：`h_buf` 等于从请求开头起、已从套接字读到的字节，其中一部分在 HTX 里，一部分在 `ibuf` 里。这是 PC-III-C2 的投影要处理的，不是新的状态机。

结论：H6 由 open 变为 review。

## PC95：可观察事件与 `HBStep` 迁移（H7）

| `HBStep` | C 的位置 | 说明 |
| --- | --- | --- |
| `HRcv d` | `h1_recv` → `raw_sock_to_buf` | 拷入 `ibuf` 的字节是流在 `h_rcvd` 之后的前缀 |
| `HAcc` | `h1_process_demux` 走到 `H1_MSG_DONE`；`h1_set_cli_conn_mode` 决定保持或关闭 | 关闭标志就是 `hap_req` 给出的 `c` |
| `HRej` | `h1_handle_parsing_error`、`h1_handle_not_impl_err`（400、405、501） | `hap_req` 返回 `RErr` 的情形 |
| `HGive` | `h1_parse_msg_hdrs`：头部未完而 `ibuf` 已满，414 或 431 | `hfull` 的来源 |
| `HClose` | 读到 read0、出错、请求超时 408、keep-alive 超时、内部错误 500 | 都结束连接 |

审计发现的不一致：

| 编号 | 位置 | 内容 | 处理 |
| --- | --- | --- | --- |
| FA | S11、S26、S27 `h1s_new_sc`、`stream_new` | 头部解析完、请求体到达之前就建立 stream，请求体是流式转交的；`HAcc` 在消息结束时才提交。头部之后请求体出错时，C 的 stream 已经开始，`HRej` 记为没有读到请求 | H14：观察选择，按消息结束读请求 |
| FB | S19–S21、S23 请求体各函数 | 在已证的 size 行之外，请求体的分段解析、连续 chunk 快路径、chunk 后的 CRLF 都没有证明 | H8g（open） |
| FC | S09 `h1_process` | HTTP/2 前言默认把连接升级到 h2 mux | 配置 C-H2；关闭升级后回 405，`hap_req` 拒绝 HTTP/2.0，对应 `HRej` |
| FD | S13 `h1_parse_msg_hdrs`、S30 | 头部行数超过 `tune.http.maxhdr` 时，C 拒绝，而 `hap_req` 接受（`HapHeaders` 不建这条上限）；`HRej` 不可用，只有 `HClose` 能匹配，观察为 `BClose` 而不是 `BRead` | H14 |
| FE | S35 `h1s_finish_detach` | 下一个请求要等响应结束后才解析；`HBStep` 允许更早 | 过近似，方向符合 C ⊆ `HBStep` 的需要，不需处理 |
| FF | S11 `h1_process_demux` | 已搬进 HTX 的字节从 `ibuf` 删去，`h_buf` 却保留 | 投影的影子变量（PC94），PC-III-C2 处理 |

结论：H7 由 open 变为 review；FA、FD 登记为 H14。

## PC96：把 H8 拆开

H8 原来是一行审查，写的是「C 解析器包含于 `graph hap_req`：VST 覆盖若干片段，其余靠阅读」。现在拆成独立的函数合同和一条调用组合义务：

| 行 | 内容 | 类别 | 依据 |
| --- | --- | --- | --- |
| H8a | `h1_parse_chunk_size` 在连续内存上的 size 行 | 机器（`hap:main`） | `Verif_line.body_line`、`Bridge.c_line_ok`、`Bridge.c_line_complete` |
| H8b | `hex2i` | 机器（`hap:main`） | `Verif_hex2i.body_hex2i`、`SameAsOriginal.same_hex2i` |
| H8c | chunk 扩展 | 机器（`hap:main`） | `Verif_ext.body_ext` |
| H8d | Content-Length（值长度至少 1） | 机器（`hap:main`） | `Verif_clen.body_clen` |
| H8e | `h1_headers_to_hdr_list` 的运行（前端配置） | 机器（`hap:h1`） | `H1Main.body_ok`、`H1Run.rq_hdrs_ok` |
| H8f | 版本检查、头部之后的检查、`h1_handle_headers` 的三项检查 | 审查 | 手抄进 `HapReq`，`hap_dev_*` 的见证在真实 HAProxy 上跑过 |
| H8g | 请求体的分段解析、快路径、CRLF、size 行外层循环 | open | FB |
| H8h | Content-Length 的空值与终止 | open | — |
| H8i | 调用组合：`h1_process_demux` 分阶段调用，各段之后删去已消费字节，合起来等于在请求开头起的字节上调用一次 `hap_req` | open | nginx 的对应物是 `PCNgxFinal.caller_classify` |

H8 本身现在是这九行的组合（审查），H11 经 H8 依赖它们。

IV-III-A（[`iv-hap-v1.md`](iv-hap-v1.md)）之后：H8a、H8c、H8d 的 VST 证明直接以 HAProxy 自己的函数陈述，与 `HapReq` 各模型相同是另外的定理（H8m）；H8e 原来没有单独写明的前提与缺口登记为 H8k1（五个被调函数的合同）、H8k2（函数入口与 trailer 调用）、H8k3（标签机的结果读成一个阶段）；正文阶段的赋值与顺序登记为 H8k4。

IV-III-B1（[`iv-hap-v2.md`](iv-hap-v2.md)）之后：H8k3 由 open 变为 machine；新增三个 open 行：H8k5（等待之后的续读）、H8k6（正文错误的准确位置）、H8k7（返回时缓冲区里的字段内容）。

IV-III-B2（[`iv-hap-v3.md`](iv-hap-v3.md)）之后：H8g 由 open 变为 machine；H8k4 缩小到 `h1_process_demux` 的调用与删除，H8k6 仍未完成（公共合同中错误的位置是过近似，IV-F37）；新增 open 行 H8k8（正文函数调用的六个函数）。

IV-III-C1（[`iv-hap-v4.md`](iv-hap-v4.md)）之后：H8k7 由 open 变为 machine（返回时 C 内存中的起始行与字段）；新增 machine 行 H8k9（头部的增量语义）；H8k5 缩小到 C 的恢复路径与有改写的运行，原来要求的“改写是幂等的”不成立；H8k1 写明新的前提 `ccs_cnt`；`next_st` 的阅读从 H8k7 移到 H8k4。

IV-III-C2（[`iv-hap-v5.md`](iv-hap-v5.md)）之后：新增 machine 行 H8k10（调用者的运行就是一个请求的运行）与 H8k11（标签机上的实例与见证）；H8k4 缩小为“C 循环的每一趟都是 `HapDemux.DStep` 允许的一步”，因空间或 stream 而退出是非确定性的过近似；H8g 增加调用者一侧的连接。H8j 说的是候选模型 `IStepH`，没有改变。

IV-III-FINAL（[`iv-hap-final.md`](iv-hap-final.md)）之后：新增 machine 行 H8k12（完整请求的接口），H8k11 增加各种正文与拒绝的见证；没有新增前提。HAProxy 部分到此阶段性闭合。

## PC97：已有证明与源码清单的链接

| 证据 | 覆盖的源码行 | 证明了什么 | 不证明什么 |
| --- | --- | --- | --- |
| VST 主目录（7 条，`check-assumptions.sh`） | S17、S20、S22 | H8a–H8d 的函数合同 | 外层循环与组合 |
| `h1/`（26 条，`check-assumptions-h1.sh`） | S13、S14、S25 | `h1_headers_to_hdr_list` 的 Clight 运行 | `h1_parse_msg_hdrs` 的重对齐、`maxhdr`（FD） |
| `HapReq.hap_req_agree`、`hap_dev_*` | S12–S17 | 模型的读法与偏差 | 模型对 C 的忠实（除 VST 覆盖的片段） |
| `HapFull.hap_full_mr`、`hap_req_agree_full` | `HAcc` | 整条请求的读者 | 连接 |
| `HapTrace.hap_full_tr_sp`、`hap_full_stable`、`hap_trace_safe` | `HAcc` | 在 nginx 写出的字节上 `faithful_tr`、`accept_stable`；迁移安全性质 | — |
| `PCHap`（22 条） | 所有 `HBStep` 行 | `HBStep` → `BStep hap_full_mr`（H1），见证 `hap_witness` | C → `HBStep` |
| `PCEvidHap`（8 条） | — | Evidence 到 Profile 的实例（H2–H4） | Evidence 本身 |
| `PCEvid`（17 条，与 nginx 共用） | — | 四条义务充分 | — |

## PC98：运行域、配置与 EnvBack（H10、H12、H13）

| 编号 | 条件 | 来源 | 范围 | 保持 |
| --- | --- | --- | --- | --- |
| E-H1 | 收到的写都 `qw_ok`（H13） | 对端是严格发送方 | 只在单独运行时需要；与 nginx 组合时由 P0 解除 | 模型里沿步封闭；对 C 没有证明 |
| E-H2 | 从未因缓冲区满放弃（H10，`h_gave = false`） | `tune.bufsize` 与请求大小 | 单独与组合 | 是运行条件，不是可证的性质；与 nginx 组合时还需要 nginx 转发的头部大小上界（PC-F03） |
| E-H3 | 配置 C-H1–C-H4（H15） | 部署 | 单独与组合 | 不变 |
| E-H4 | 字节流语义 | 内核 | 单独与组合 | `HKernel`、`HRcv` 的定义 |

H12（C 程序停在环境里）仍是 open。

## PC99：双向覆盖矩阵与剩余义务

- [`source-map.tsv`](../implementations/haproxy/pc-source/source-map.tsv)：38 行源码，对应关系 review 34 行、open 4 行（都是 FB）。
- [`istep-basis.tsv`](../implementations/haproxy/pc-source/istep-basis.tsv)：`HInitP` 加 7 个构造子；6 个有源码依据，`HRecv`、`HKernel` 是环境。

H11 依赖的行，按四类：

| 类别 | 行 |
| --- | --- |
| 机器证明 | G1 G3 H1 H2 H3 H8a H8b H8c H8d H8e |
| 人工审查 | H5 H6 H7（本轮）、H8、H8f |
| 经验检查 | H9（抽取与去 goto 的差分测试） |
| 未覆盖义务 | open：H12、H8g、H8h、H8i；前提：H10、H13、H14、H15 |

## PC100：最小补证方案（PC-III-C2）与成本

**可以直接复用的：** 通用理论 `PCEvid`（四条义务、充分性、并行组合）；`PCHap` 的 `HBStep` 和它对 Profile 的符合性，以及各步的 `rel_*` 引理；`PCEvidHap.hap_impl_profile` 与 `hap_contract_profile`（部分正确的解析器就够了）；`PCEvidNginx.nh_impl_profile`（两份证据并排即得到链的符合性）；非空见证 `PCHap.hap_witness`；VST 的五个函数合同。

**确实需要新增的**（按顺序，都不建立新的手写状态机）：

1. H8i：分阶段调用的组合定理。头部每次都从缓冲区开头重新解析（S13），所以头部部分可以直接用 `hap_req` 的前缀稳定性（`HapTrace.hap_full_stable`）；需要新证的是请求体按段消费、`b_del` 之后与整段读取一致。这对应 nginx 的 `caller_classify`，预计在模型层完成。
2. 在 `HBStep` 上实例化 `PCEvid.Evidence`：实现一侧取「`HBStep` 加 FF 的影子变量」，投影删去影子变量；四条义务大多由已有的 `rel_*` 引理给出。
3. 用 `hap_witness` 给出满足环境的非空运行；用 `nh_impl_profile` 接入与 nginx 的组合。
4. 与 nginx 同口径的条件性报告。

H8g、H8h 是 VST 层的工作（外层循环与空值），它们不影响 C2 的结构，可以按投入另定。

**成本记录：**

| 项 | nginx（PC41–PC90） | HAProxy 本轮（PC91–PC100） |
| --- | --- | --- |
| 新增 Rocq | 5 个文件，2210 行，81 条定理（`PCNgxDecide`、`PCNgxCover`、`PCNgxFinal`、`PCNgxConn`、`PCNgxConnRun`） | 0 行 |
| 复用的已有定理 | — | `PCEvid` 17 条、`PCHap` 22 条、`PCEvidHap` 8 条、VST 7 条、`h1/` 26 条，共 80 条 |
| 新增检查脚本 | 源码映射检查器与测试（新建） | 检查器参数化：`check-pc-source-map.py` 加 `--impl`，`check-pc-evidence.py` 加两种审计类别 |
| 人工审查 | 40 行源码，10 个文件，PC83–PC87 | 38 行源码，13 个文件，PC93–PC95、PC98 |
| 任务数 | 50 | 10（C1），计划 C2 再 10 |

nginx 那一侧花在 Rocq 上的大部分工作（判定关系、按阶段分类、实现侧连接模型），HAProxy 不需要重做：`HBStep` 已经是按阶段读取的模型，决策步就是 `hap_req`，部分正确的合同规则也已有（`hap_contract_profile`）。剩下需要新证的主要只有 H8i 和投影。

## PC-III-C2：分段执行与 H8i（PC101–PC110，PC-F18–PC-F20）

PC100 的方案是在 `HBStep` 上加影子变量。PC-F18 指出这样容易循环：如果实现侧的迁移以 `HBStep` 的迁移为前提，证明就什么也没说。所以本轮改为一个独立的实现侧模型，`HBStep` 只出现在结论里。

### PC101–PC106：分段调用的组合（`theories/PCHapStage.v`）

- PC101 `scall`：一次阶段调用，输入是它看到的缓冲区，输出是消费的字节、下一阶段与交出的请求体字节，或者等待、错误、消息结束。定义里没有 `HBStep`，也没有 `hap_req`。头部阶段用 `head_dec`（`hap_reqline` 与 `hap_headers` 及其后的检查），chunked 阶段用 `kcall`（size 行 `chunk_line`、数据、CRLF、`trailers`）。
- PC102 `hap_req_head`、`head_dec_app`、`head_suffix`：头部阶段每次从缓冲区开头解析，完成前不消费。这里复用了已有的前缀稳定性引理（`hap_reqline_app`、`hap_headers_app`）。
- PC103 `lres`、`lres_step`：Content-Length 请求体按段读，与一次读完相同。
- PC104 `kres`、`kcall_go`、`kcall_wait`、`kcall_err`、`kcall_fin`：chunked 请求体按段读。整段解析器 `hap_chunked` 在「已消费 ++ 任意后续」上的结果，等于从到达的阶段继续的结果。
- PC105 `SInv`：已消费的历史与缓冲区合起来是这条请求的逻辑输入。对任意后续 `y`，`hap_req (H ++ B ++ y)` 是当前阶段的剩余结果 `sres`。`sinv_init`、`sinv_recv`、`sinv_go` 说明它在初始、收字节、消费时都保持。
- PC106 `stage_wait`、`stage_err`、`stage_fin`、`stage_graph`：分阶段调用的每个结论（结束、错误、等待）都是 `hap_req` 在「历史 ++ 缓冲区」上的结论。

PC-F19：这是增量解析的正确性，即分段、保留状态的执行与一次整体解析结果相同。它不同于前缀稳定性（`hap_req_app`、`hap_full_stable`），后者只说一个已完成的解析在追加字节后不变。头部阶段只需要前缀稳定性，因为它不保留部分状态；请求体两种读法需要 PC103、PC104 的新证明。

### PC107：实现侧连接模型与四条义务（`theories/PCHapImpl.v`）

`IStepH` 的状态是流、计数器、影子历史 `i_hist`、缓冲区 `i_buf`、阶段 `i_ph`、已交出的请求体 `i_out`、请求表和两个标志。步如下：

| 步 | 条件 | 标签 | 对应 `HBStep` |
| --- | --- | --- | --- |
| `IRecv`、`IKern`、`IRcv` | 与 `HBStep` 相同 | 可见、内核（模型的隐藏步）、可见 | `HRecv`、`HKernel`、`HRcv` |
| `ICall` | `scall` 给出 `SGo` | 静默 | 无（投影不变） |
| `IDone` | `scall` 给出 `SFin` | 提交请求 | `HAcc` |
| `IErr` | `scall` 给出 `SErr` | 拒绝并关闭 | `HRej` |
| `IGive` | `scall` 等待且 `hfull (i_hist ++ i_buf)` | 关闭并放弃 | `HGive` |
| `IClose` | — | 关闭 | `HClose` |

PC-F18 的四点：

1. 影子变量 `i_hist` 只由实现实际消费的输入定义：`ICall` 追加这次调用消费的字节，`IDone` 清空。
2. 它的更新规则来自阶段调用的合同 `scall`，不来自 `HBStep`。
3. 投影 `ipi` 把 `h_buf` 取为 `i_hist ++ i_buf`。投影后的状态满足 `HBStep`，这一点是单独证明的（`istep_obs`）。
4. `IStepH` 没有任何一步以 `HBStep` 的迁移或 `hap_req` 为前提。剩下的手工桥是 H8j：C 的 `h1_process_demux` 循环就是 `IStepH`。它登记为前提（assumption），不是审查。

四条义务全部机器证明：`istep_init`、`istep_internal`、`istep_obs`、`istep_envback`，合成 `hap_stage_evidence`。经 `hap_impl_profile` 得到 `hap_stage_profile`（`IStepH` 在 `IEnv` 上符合后端 Profile）。`IEnv` 是 `DomH` 在实现自己状态上的读法。

### PC108：非空见证

| 定理 | 运行 | 静默调用 |
| --- | --- | --- |
| `ihap_witness_cl` | `w_post`（Content-Length 2）分两次投递：头部加 1 字节，再 1 字节 | 3 |
| `ihap_witness_chunk` | chunked 请求分五次投递，切在头部中、size 行中、数据中、空 trailer 之前 | 6 |
| `ihap_witness_one` | `w_close` 一次投递、一次调用读完并关闭 | 0 |

三条运行都满足 `IEnv`，结束时历史与缓冲区为空（单次读的那条以关闭结束）。

### PC109：与 nginx 组合（`implementations/nginx/bridge/PCNgxHapStage.v`）

`nh_stage_profile`：nginx 的实现侧连接模型 `PCNgxConn.IStep` 与 `IStepH` 并排，在 `Env ∧ IEnv` 上符合联合 Profile `JStepL`，前提是 nginx 的五个局部合同。证明只是把 `ngx_conn_evidence` 与 `hap_stage_evidence` 代入已有的 `nh_impl_profile`。

### PC-F20：H14 与 H8h 拆分

| 行 | 内容 | 条件 | 依赖 | 状态 |
| --- | --- | --- | --- | --- |
| H14a | 提交点：模型在消息结束时提交请求，C 在头部之后就建立 stream | 只在请求完整时读它；头部之后的请求体错误记为没有读到请求 | 无已证依据 | 前提，交 P3/PES 评审 |
| H14b | 资源上限的拒绝观察为关闭：超过 `tune.http.maxhdr`（只有 `HClose` 匹配）；超出缓冲区（`HGive`/`IGive`） | 定理不区分这些拒绝与关闭 | H10、H15（上限来自配置） | 前提，交 P3/PES 评审 |
| H8h1 | Content-Length 空值的函数正确性 | — | — | open |
| H8h2 | 终止：不需要。符合性是部分正确，调用不返回就没有下一步，停住的运行符合任何 Profile | — | `PCCore.conforms_stop`、`PCCore.conforms_diverge` | 机器证明 |

### PC107 证据等级与 PC110 条件性报告

四条义务在两条边上分开记账：

| 边 | 初态 | 内部步 | 可见步 | 环境 |
| --- | --- | --- | --- | --- |
| `IStepH` → `HBStep` | H5m 机器 | H6m 机器 | H7m 机器 | H12m 机器 |
| C → `HBStep` | H5 审查 | H6 审查 | H7 审查 | H12 open |
| C 的调用循环 → `IStepH` | H8j 前提 | 同左 | 同左 | 同左 |

模型一侧的 `EnvBack`（H12m）成立，不把 H12 升级：H12 讲的是 C 程序停在环境里，仍是 open。

H11 依赖的 32 行，按类别：

| 类别 | 行 |
| --- | --- |
| 机器证明（17） | G1 G3 H1 H2 H3 H8a H8b H8c H8d H8e H8h2 H8i H5m H6m H7m H12m H16 |
| 人工审查（5） | H5 H6 H7 H8 H8f |
| 经验检查（1） | H9 |
| 前提（6） | H8j H10 H13 H14a H14b H15 |
| open（3） | H12 H8g H8h1 |

与 PC99 比：H8i 由 open 变为机器证明。它没有作为整体前提重新引入，换来的是一条更窄的手工桥 H8j（C 循环就是 `IStepH`）。H8h 的终止部分不再是义务。H8g（请求体 C 函数的外层组合）和 H8h1（空值）仍是 open。H11 与 P3 仍是有条件的。

结论的三种区分：

- 真实源码符合性：C → `HBStep` 只有人工审查（H5–H7），H12 open，H8g、H8h1 open，H8j 是前提。没有机器证明。
- 实现模型符合性：`IStepH` → `HBStep` → `BStep` 是机器证明（H16），组合 `IStep ‖ IStepH` → `JStepL` 也是（P4）。
- 函数模型一致性：`scall` 的分段组合等于 `hap_req`（H8i），五个 C 函数合同（H8a–H8e）。

**成本对比（PC110）：**

| 项 | nginx（PC41–PC90） | HAProxy（PC91–PC110） |
| --- | --- | --- |
| 新增 Rocq | 5 个文件，2210 行，81 条定理 | 3 个文件，1006 行，51 条定理（`PCHapStage` 606 行 28 条，`PCHapImpl` 336 行 22 条，`PCNgxHapStage` 64 行 1 条） |
| 判定关系 | 新建（`IDec`、`IDecX`、`IDecY`），合同 5 个 | 不新建：决策就是 `hap_req`，组合定理直接落到它的图上 |
| 实现侧模型 | `IStep`，22 个构造子，三个调用方状态机 | `IStepH`，8 个构造子，一个阶段变量 |
| 复用 | `PCEvid` | `PCEvid`、`PCHap`、`PCEvidHap`、`PCEvidNginx`、`HapTrace` 前缀稳定性、`HapChunked` 的 `chunk_line` 引理 |
| 手工桥 | N5–N7 审查，N8o1–N8o5 控制流阅读 | H5–H7 审查，H8j 前提 |
| 仍 open | N13、N8n | H12、H8g、H8h1 |

HAProxy 便宜的原因是：头部阶段完成前不消费，请求体阶段的状态很小（剩余长度或 chunk 阶段），整段解析器 `hap_req` 已经存在。nginx 的头部和请求行是带部分状态的状态机，要逐个调用方证明。

## PC-F21–PC-F23：终止、组合环境与组合见证

### PC-F21：H8h2 的证据等级

上一轮的 H8h2 把「终止不需要」登记为机器证明，引用的是 `conforms_stop`、`conforms_diverge`。这两条定理只说明有限迹符合性不观察停止和内部发散，没有说具体的 HAProxy C 函数不返回时就不再产生可观察行为。现在拆成三层：

| 行 | 内容 | 等级 |
| --- | --- | --- |
| H8h2 | 通用语义：停住的运行符合任何 Profile，内部发散不被观察 | 机器证明 |
| H8h3 | HAProxy 的阶段函数（`h1_parse_msg_hdrs`、`h1_parse_msg_data`、`h1_parse_msg_chunks`、`h1_parse_msg_tlrs`）不返回时，这条请求没有任何可观察步：返回之前不提交、不转发、不应答 | 前提 |
| — | 一般终止性 | 研究范围之外 |

H8 依赖 H8h3，H11 的依赖由 32 行变为 33 行（前提 7 行）。

### PC-F22：组合中的 `qw_ok`

`PCEvidNginx.nh_impl_profile` 对 HAProxy 一侧只要求 `h_gave = false`：写入合法这一半，在模型组合中由 nginx 的转发给出（`PCNginxHap.nh_domh`）。所以消去可以提升到 `IStep ‖ IStepH`：

- `PCHapImpl.hap_stage_evidence_gave`：环境只取 `IGave`（从未放弃）时，四条义务同样成立；
- `PCNgxHapStage.nh_stage_profile_dis`：组合在 `Env ∧ IGave` 上符合联合 Profile。

P4 的 `discharges` 列写 H13。H10（从未放弃）仍然保留，组合不消去它。

### PC-F23：组合见证

`PCNgxHapStageRun.nh_stage_witness` 用 nginx 的函数模型合同（满足 `LocalContracts`）跑出一条 `IStep ‖ IStepH` 的可达运行：

1. nginx 走 `PCNgxConnRun.icmds_ex`：两个请求，请求行等待一次。
2. 两次提交各是一个同步步，HAProxy 在同一步收到转发。
3. HAProxy 分两次投递读入（49 字节，再到 96 字节）。第一条请求经头部、请求体两次、结束共四次调用读完，第二条请求两次调用读完，共 4 次静默调用，两个请求都提交。

运行结束时 nginx 的 `Env` 与 HAProxy 的 `IGave` 成立。`nh_stage_witness_dis` 说明这条运行落在 `nh_stage_profile_dis` 的环境里。
