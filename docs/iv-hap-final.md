# IV-III-FINAL：HAProxy 阶段性闭合（IV141–IV150）

> fv-http 为 HAProxy 3.5.0 建立了独立于候选 Profile 和 SD 的 HTTP/1 单请求实现语义，并在显式可信前提下，机器证明了调用者有限运行到请求语义的精化，以及特定条件下的原始输入分解和分段无关性。头部与正文的主要 C 函数证明已接到这个语义上。这是**带显式可信前提的实现语义精化证明**：C 的调用者就是语义中的调用者，仍靠阅读（H8k4）。

这句话不包含：任意真实 HAProxy 执行都符合某个候选 Profile；任意真实执行都被覆盖；完整二进制符合性；响应方向与转发；终止性、一般的内存安全与并发安全；HTX 的内存管理。

本轮之后，不再主动加深 HAProxy 的证明。剩余义务登记在 [`pc-evidence.tsv`](pc-evidence.tsv)，由使用者按需要重新打开。

## 三个问题

**消除了哪些未经证明的假设？**

- “没有改写时，请求就是从收到的字节读出的”：原来只对请求结果陈述。现在有直接的定理，输入恰好是头部段、正文、剩余字节依次相接（`HapFinal.quiet_exact`）。
- “两种到达方式停在同一个字节”：IV-F45 指出 `demux_same` 没有这一点。现在已证明（`HapFinal.quiet_same`）。
- 有改写时，剩余字节就是输入末尾的条件，从头部段的结尾放宽到整个消息的结尾（`HapFinal.reports_rest`）。

**新增了哪些不可避免的可信前提？** 没有。

**距离真实程序语义还剩多少层？** 仍是三层：

1. C 函数到函数合同：头部剩 H8k1、H8k2 与恢复路径 H8k5，正文剩 H8k8；
2. 函数合同到阶段调用：头部与正文都已证明；trailer 从标签机开始；
3. 阶段调用到调用者：从调用者的语义开始都已证明，C 循环到它靠阅读（H8k4）。

<a id="iv141"></a>
## IV141：对象与适用范围

| 项目 | 内容 |
| --- | --- |
| 对象 | HAProxy 3.5.0。C 证明所用文件的哈希在 `implementations/haproxy/scripts/upstream.sha256` 与 `upstream_h1.sha256`。调用者只供阅读，`src/mux_h1.c` 的 SHA-256 是 `3f41e55a7649ec0b1984586d1b57d599d41a310bf5e3f315be184b84ea413d48` |
| 平台 | x86-64，LP64 |
| 方向 | 前端连接上的请求，每次一个。请求完成后留下的字节属于下一个请求，不在同一次运行中继续 |
| 配置 | H15：`mode http`，明文 TCP，`http-hardening untrusted`，没有放宽违规的选项，`tune.bufsize` 固定（语义中的 `cap`）。解析器初值带 `H1_MF_NO_PHDR` 与 `H1_MF_CLEAN_CONN_HDR` |
| 不含 | HTTP/2 前言的升级，从 TCP 升级来的连接，隧道，响应 |
| 运行 | 有限运行，部分正确性（H8h3） |

<a id="iv142"></a>
## IV142：证明链

    C 函数 ──VST、标签机──▶ 函数合同 ──▶ 阶段调用 ──▶ 调用者 DStep ──demux_sem──▶ RSem ──▶ Reports
                                                        ▲
                                  C 的 h1_process_demux ┘ 靠阅读（H8k4）

| 环节 | 头部，首次调用 | 头部，恢复调用 | 正文 | trailer |
| --- | --- | --- | --- | --- |
| C 函数到合同 | `H1Main.body_ok`、`MachStage.body_head`；返回时的内存 `MachBuf.head_return` | —（H8k5） | `Verif_data.body_parse_msg_data` | —（H8k2） |
| 合同到阶段调用 | `MachStage.mach_ok` | `MachInc.mach_inc_ok`，从 `mcall` 开始 | `BodyRun`、`BodyObs.data_run` | `MachStage.mach_ok`，从标签机开始 |
| 阶段调用到调用者 | `MachDemux.call_fresh`、`mach_demux` | `MachDemux.mach_demux` | `DemuxObs.demux_body_pre`、`demux_body_step` | `MachDemux.mach_demux` |
| 调用者到请求 | `HapDemuxSem.demux_sem`、`demux_done` | 同左 | 同左 | 同左 |
| 请求到接口 | `HapFinal.reports_buffer`、`quiet_exact`；标签机上 `MachFinal.mach_reports` | 同左 | 同左 | 同左 |

标签机的证明与 VST 的证明在两次构建中检查，通过 `model/` 的同一组定义连接。没有一条定理同时引用两者。

<a id="iv143"></a>
## IV143：C 合同与实现语义的接口

| C 合同给出 | 语义中的对象 | 吻合程度 | 差额由谁承担 |
| --- | --- | --- | --- |
| 头部调用返回时的 `state`、`next`、`flags` | `InWait` 保存的状态，`InDone` 的状态与标志 | 相同 | 头部之后的检查是参数 `mpost`（H8f） |
| 头部调用的返回值大于 0 | `InDone` 的长度 | 相同 | — |
| 返回 -1、-2 | `InErr` | 合并。`h1_parse_msg_hdrs` 也把两者合并 | 字段过多归入拒绝，不归入资源限制 |
| 返回时的缓冲区与字段表 | `InDone`、`InWait` 的缓冲区与字段 | 首次调用相同 | 恢复调用 H8k5；trailer H8k2 |
| 正文调用的三种结束（`data_post`） | `BodyCall` 的 `RdOk`、`RdErr`、`RdLimit` | 相同，除了缓冲区已满 | `FULL`、`WAIT`（H8k4） |
| 正文调用后的缓冲区 | `d_buf`，从用掉的字节之后开始 | 之前的字节两边都不承诺 | — |
| 正文错误的位置 | `RdErr` 的位置 | 过近似 | H8k6 |
| `body_len` | `q_body` | 模 2^64 | 没有定理使用它的准确值 |
| 出错时 HTX 的内容 | — | 两边都不承诺 | — |
| 调用开始时的内存 | `Holds`、`clean` | 正文调用之间已证明 | 从头部到正文的交接 H8k4 |

核对没有发现合同与语义互相矛盾的地方。

<a id="iv144"></a>
## IV144：剩余可信前提

**连接前提**（需要阅读源码才能相信）：

| 行 | 内容 | 影响什么 |
| --- | --- | --- |
| H8k4 | C 循环的每一趟都是 `DStep` 允许的一步；抽象的资源退出覆盖对应的 C 分支；正文调用前的内存 | 全部从调用者开始的结论 |
| H8k5 | C 的恢复入口就是 `mcall` | 头部分多次到达的请求 |
| H8k2 | `h1_headers_to_hdr_list` 的函数入口；trailer 的调用与结尾 | 头部；带 trailer 的请求 |
| H8k1 | 五个字段值函数的合同，以及 `ccs_wf`、`ccs_len`、`ccs_bits`、`ccs_cnt` | 头部 |
| H8k8 | 正文函数调用的六个函数的规范 | 正文 |
| H8k6 | 正文错误的位置 | 只影响位置，不影响是否出错 |
| H8f | 头部之后的检查。语义对任意检查成立，真实的检查靠阅读 | 哪些请求被拒绝 |
| H8h1 | 空的 Content-Length 值 | 头部，经由 H8k1 |
| H8h3 | 不返回的 C 调用不产生可观察的步骤 | 部分正确性的解释 |

**配置：** H15。

**只属于候选一侧，独立语义不使用：** H8j（手写模型 `IStepH`）、H8i、H8m、H5–H7、H10–H14、H16。

**工具可信基：** Rocq 内核；CompCert 的 Clight 语义与 `clightgen`；VST 可靠性证明所依赖的公理；从 HAProxy 源码抽取函数的脚本、替代头文件与去 goto 的改写。

<a id="iv145"></a>
## IV145：非空性

都是语义实例的见证，使用 `MachWit` 的字段值解析，不是真实执行。

| 阶段或结束 | 见证 |
| --- | --- |
| 头部，首次调用完成；等待后恢复并完成 | `MachFinal.in_one`；`MachDemux.run_ok`、`MachFinal.in_pieces` |
| 头部，撤销后重新解析 | `MachDemux.run_undone` |
| 头部，等待时改写 | `MachIncWit.rewritten`（增量语义，不在调用者中） |
| 正文：没有；定长；chunked | `MachFinal.no_body`；`counted`；`in_one` |
| 正文经过快速转发 | `MachDemux.run_ok` |
| trailer | `MachFinal.in_one` |
| 完成 `DBlk` | `MachDemux.run_ok`、`MachFinal.in_one` 等 |
| 拒绝 `DRefuse`：头部；正文；trailer | `MachDemux.run_refused`；`MachFinal.body_refused`；`trailer_refused` |
| 限制 `DLimit`：头部；正文 | `MachDemux.run_limited`；`MachFinal.body_limited` |
| 中断 `DCut`；无法创建 stream `DOther` | `MachDemux.run_cut`；`run_no_stream` |
| 解析已完成，但没有成功返回 | `MachFinal.reported_not_returned` |
| 正文 C 合同的三种结束 | `BodyObs.ends_ok`、`ends_err`、`ends_limit` |
| `quiet_same` 的前提同时成立 | `in_one` 与 `in_pieces`：同一输入，一次与分三次到达 |

没有见证的：trailer 占满缓冲区；连接失败（`XReset`）；trailer 阶段因空间不足退出。它们的条件在定义中直接可见。

<a id="iv146"></a>
## IV146：原始字节、改写与剩余输入

记 `w` 为收到的全部字节，`rest` 为解析完成时消息之后留在缓冲区的字节。

| 问题 | 任意完成的运行（`reports_buffer`、`reports_rest`） | 没有改写与撤销的运行（`quiet_exact`） |
| --- | --- | --- |
| 请求从什么读出 | 一个与 `w` 一样长的缓冲区 `y`：头部段、正文、`rest` 依次相接 | `w` 本身 |
| `y` 与 `w` 的关系 | 从位置 `m` 起相同，`m` 见下文 | 相同 |
| 消费的长度 | `w` 的长度减去 `rest` 的长度 | 同左 |
| `rest` 是 `w` 的末尾 | 是，只要消息的结尾不早于 `m` | 是 |
| 正文是原始字节 | 是，只要头部段的结尾不早于 `m` | 是 |
| 头部段是原始字节 | 不保证：Connection、Upgrade 可能被改写 | 是 |

**`m` 从哪里来（IV-F46）。** `m` 由头部段的解析历史 `HPoint` 决定：

| 历史中的一步 | `m` 变成 |
| --- | --- |
| 开始 | 0 |
| 又收到字节 | 不变 |
| 一次调用等待 | 当时已收到的全部长度 |
| 撤销一个长度为 `n` 的头部段 | `m` 与 `n` 中较大的一个 |

所以撤销不一定改变 `m`：先等待过、后撤销时，`m` 仍可能是等待时的位置。`reports_buffer` 与 `reports_rest` 只说这样的 `m` 存在，单看它们的陈述，`m` 取整个输入的长度也成立。需要知道 `m` 的来源时，用 `HapFinal.reports_history`：它保留 `HPoint`，对历史归纳就得到上表。

位置 `m` 之前具体改写了什么，没有定理。`MachIncWit.rewritten` 说明字段值确实可以不同。

<a id="iv147"></a>
## IV147：分段无关性及其限制

`quiet_same`：两次完成的运行，等待时都没有改写缓冲区、没有留下 Connection 标志，也没有撤销过头部段；两边的输入补上某个后缀后相同。那么：

- 起始行、字段、标志、正文、trailer 相同；
- 停在同一个字节。补上后缀之后，剩余字节相同。

它不包含：

| 情形 | 状态 |
| --- | --- |
| 等待前改写过字段 | 字段值可以不同（`MachIncWit.rewritten`） |
| 撤销过头部段 | 没有结论 |
| 一边完成，另一边拒绝或还在等待 | 没有结论。拒绝可以推迟（`MachIncWit.delayed`） |
| 以限制、中断结束的运行 | 没有结论。结果取决于缓冲区大小与环境 |
| 调用次数、交付正文的时机 | 不比较 |

<a id="iv148"></a>
## IV148：候选独立性与公理

| 检查 | 命令 | 结果 |
| --- | --- | --- |
| 模块依赖 | `python3 scripts/check-iv-layers.py --impl haproxy` | 实现语义 78 个文件，实现观察 13 个；都不加载参考解析器、手写模型、连接模型、Profile v3、SD、PES、TD-α、TD-Σ |
| 不含候选的构建，核心部分 | `implementations/haproxy/tools/build-semantics.sh core` | 13 个文件，158 条结论，全部封闭 |
| 标签机 | `implementations/haproxy/scripts/check-assumptions-h1.sh` | 97 条，只有 CompCert 的参数与经典公理 |
| C 合同 | `implementations/haproxy/scripts/check-assumptions.sh semantics` | 27 条，只有 VST 的公理 |

本轮没有增加公理，没有修改 C 合同与已有定义。

<a id="iv149"></a>
## IV149：给其他研究分支的接口

三种用法，从抽象到具体，任选一种。它们都不要求采用某个 Profile 或 SD。

| 需要什么 | 文件 | 主要入口 |
| --- | --- | --- |
| 解析完成的请求与剩余字节，不关心读取过程 | `HapFinal`；标签机上 `MachFinal` | `Reports`、`Returned`、`QuietReports`、`Reads`；`reports_buffer`、`quiet_exact`、`quiet_same` |
| 同上，并且需要缓冲区的来历 | `HapFinal` | `reports_history`、`HPoint` |
| 没有完成的请求：等待、拒绝、限制、中断 | `HapDemuxSem` | `RSem`、`Agrees`、`demux_sem`、`end_cause` |
| 逐步行为：接收、偏移、阶段调用、退出 | `HapDemux`、`HapInc`、`HapBody` | `DStep`、`DRun`、`step_ground`、`call_next` |
| 落到真实函数 | `MachBuf`、`MachStage`；`Verif/DemuxObs` | `head_return`、`body_head`；`demux_body_step` |

    From HapFV Require HapDemux HapDemuxSem HapFinal.

**观察时点（IV-F47）。** `Reports` 与 `QuietReports` 说的是**解析完成**时的状态（`DBlk`），这时调用可能还没有返回。它们不说请求已经交给 stream，也不涉及转发。

- 解析完成之后，这次调用仍可能因为无法创建 stream 而以 `DOther` 结束（`HapDemuxSem.end_final`；见证 `MachFinal.reported_not_returned`）。
- 需要“调用已带着这个状态返回”时，用 `Returned`：同样的内容，另外要求位置是 `LOut`。
- 两个关系在同样的 `w`、`r`、`rest` 上成立（`reports_returned`、`quiet_returned`），所以上面的定理对 `Returned` 都可以使用。这说的是存在一次成功返回的运行，不是每次解析完成的运行都会成功返回。

**使用时必须保留的条件：**

1. H8k4，以及用到恢复调用时的 H8k5；在标签机上还有 `mcfg_ok`（H8k1）；
2. `Reports` 只说明解析完成的运行得到什么。不能由它得出“每个输入都有结果”或“结果唯一”；唯一性只在 `QuietReports` 之间成立；
3. 不能把 `DLimit` 或抽象的资源退出当作对请求的拒绝，也不能得出“真实程序一定在这里退出”；
4. 头部段的字节只在 `QuietReports` 时是原始输入；
5. 头部之后的检查是参数。要得到“HAProxy 拒绝某个请求”，需要代入具体的检查（H8f）。

**自己定义观察。** `hreq` 只是一种选择。候选可以从 `dst`、事件序列或 `RSem` 定义自己的观察。

<a id="iv150"></a>
## IV150：版本基线与冻结

| 项目 | 内容 |
| --- | --- |
| 版本 | HAProxy 实现语义 1.0 |
| 清单 | `implementations/haproxy/iv-baseline.tsv`，每个文件一个代码哈希 |
| 检查 | `python3 scripts/check-iv-layers.py`，每个 PR 的本地检查都运行 |
| 修改 | 代码变化后检查失败，需要用 `--baseline 新版本号` 登记，并在本节说明改了什么 |

冻结的含义与 nginx 相同：可以修改，但修改对使用者可见。

| 版本 | 内容 |
| --- | --- |
| 0.1–0.3 | IV-III-A 至 B2：阶段语义、标签机、正文 |
| 0.4 | IV-III-C1：增量头部 |
| 0.5 | IV-III-C2：调用者；0.5.1 给资源退出命名 |
| 1.0 | IV-III-FINAL：接口 `HapFinal`，标签机上的 `MachFinal`。已有定义没有改动 |

## 路线

| 阶段 | 目标 |
| --- | --- |
| IV-IV | 多实现观察与可复用接口的审计，见 [`iv-iv.md`](iv-iv.md) |
| IV-V | 根据 JD、TD 的候选进展决定后续适配 |
