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
| C-H3 | `http-hardening untrusted`（`HTTP_HRD_UNTRUSTED_DEFAULT`，`HapReq` 的读法）；不开 `accept-unsafe-violations-in-http-request`；没有 `http-request` 规则 | [`profile-design.md`](profile-design.md)、本轮（S28） |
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
