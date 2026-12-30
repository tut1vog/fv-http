# IV-II-A：nginx 连接保持决策（IV11–IV20）

> **部分退役。** 报告中的双实现 PES 结论（`IVHapPES`、`IVNgxHap`、`IVNgx*PES`、`nh_pes*`）已移出 HEAD，由[固定提交](history.md)保存。组合到联合 Profile 的结论保留在 `IVNgxHapStage.nh_stage_i`。

本轮是 IV-II 的试点，对象是证据表中的 N8k：nginx 在一次请求之后是否保持连接。IV-I 时它是一条人工前提（`CloseR ⊆ graph t_close`，依据是读源码）。

**结论。** nginx 1.31.10 的 `ngx_http_handler` 在 Clight 语义下的每一次执行，只要入口内存表示一个来自客户端的请求，运行到 `ngx_http_core_run_phases` 时 `r->keepalive` 就等于 `SpecKeepalive.handler_keepalive` 的值。由此得到

`StateRep v st i` 且 `KaRun ge i k` ⟹ `(k =? 0) = t_close v st`（`KeepLink.keepalive_close`），

所以 `CloseR := CloseK (KaRun ge)` 时，`PCNgxDecide.LocalContracts` 的第五个合同是定理，不再是前提（`KeepLink.close_contract`）。`KaRun` 与 `CloseK` 的定义都不提到 `t_close` 或 `keep_of`。

N8k 没有被整体消除。它拆成四行：两行机器证明，两行人工审查（见 IV19）。

## 三个问题

**消除了哪些未经证明的假设？** 一条：“保持连接的判定公式与源码一致”。`docs/impl-closure.md` 中“输入已接；判定公式人工”的后半句到此有了程序语义的证明。其余四个局部合同（Host、头部处理、`process_request_header`、target）没有变化。

**新增了哪些不可避免的可信前提？** 没有新的种类。对这个函数，新依赖的是：CompCert 的 Clight 语义与 `clightgen`（arm64，LP64），以及逐字切取源码的脚本 `extract.sh`；其他 VST 单元已有同样的依赖。原先混在 N8k 里、没有写明的两件事现在单独登记为人工审查：字段在两个函数之间的传递（N8k2），以及之后的提前关闭（N8k3）。

**距离真实程序语义还剩多少层？** 对这一个判定，C 源码到模型的这一层已经是机器证明，剩下字段传递中的两个调用方函数靠审查。对整个 nginx，仍是 IV-I 所说的两层：C 源码到 `IStep`（N5–N7、N13、N8h–N8j 等未变），以及真实二进制到 C 源码。

## IV11：依赖审计

| 对象 | 是什么 | 本轮之后 |
| --- | --- | --- |
| `BridgePrh.keep_of v st` | fv-http 读者的保持连接公式：`n_ctype` 为 1 时关闭，为 2 时保持，否则看版本是否不低于 1.1 | 不变 |
| `ImplDecide.t_close v st` | `negb (keep_of v st)`，决策函数 `c_req` 使用 | 不变 |
| `CloseR` | `LocalContracts` 的参数，程序在版本 `v`、处理状态 `st` 下给出的关闭标志 | 取 `IVNgxClose.CloseK (KaRun ge)` |
| `lc_close` | `CloseR v st b → b = t_close v st` | 由假设变为定理 |

源码依据（`implementations/nginx/pc-source/source-map.tsv` 的 S17、S20）：

- S17 `ngx_http_process_connection` 写 `connection_type`。已有 VST 合同（M07）。
- S20 `ngx_http_handler` 的 `switch` 由 `connection_type` 与 `http_version` 写 `r->keepalive`。此前没有任何合同，这是 N8k 真正缺的部分。

[`keepalive-writes.tsv`](../implementations/nginx/pc-source/keepalive-writes.tsv) 登记了 `src/http` 中对 `keepalive`、`connection_type`、`method`、`http_version`、`internal` 的全部 58 处直接赋值。`scripts/check-keepalive-writes.py` 与源码双向比较。其中只有 `ngx_http_handler` 的 3 处可能把 `r->keepalive` 设为非零，其余 15 处都是清零。这个比较看不到经由其他指针的写入或整个结构体的复制。

## IV12：源码、配置与字段

- 版本：nginx 1.31.10。`clight/ngx_http_handler-proof/extract.sh` 从发布版逐字切出函数，并从头文件切出它读写的完整结构体，包括全部字段与位域。脚本对读取的 12 个文件核对 SHA-256。
- 配置宏：`NGX_HTTP_CACHE`、`NGX_HTTP_GZIP`、`NGX_HTTP_HEADERS`、`NGX_HTTP_X_FORWARDED_FOR` 打开，不含 SSL、HTTP/2、HTTP/3 与 PCRE。
- 与连接层审计的差异：[`pc-nginx-audit.md`](pc-nginx-audit.md) 固定的构建关闭了 gzip 模块，并编入 SSL、HTTP/2、HTTP/3 模块。这会改变结构体布局，并去掉函数末尾对 gzip 位的赋值；`switch` 本身不含条件编译。证明只针对这里切出的配置，对其他布局是同一段源码上的类比，不是定理。
- 相关字段：`method`、`http_version`、`headers_in.connection_type`（2 位）、`keepalive`（1 位）、`internal`（1 位）。`keepalive`、`lingering_close`、`internal` 在同一个 32 位单元中，所以证明必须处理位域的读写。

## IV13、IV16：程序侧的判定关系

`KaDefs.KaRun ge i k` 的含义：存在一段内存，其中 `*r` 的字段是 `i`（`ReqRep`），从 `ngx_http_handler` 的入口出发，按 CompCert 的 `Clight.step2` 执行到第一次调用 `ngx_http_core_run_phases`，此时 `r->keepalive` 读出 `k`。

| 定理 | 内容 |
| --- | --- |
| `ClightDet.step2_det`、`ClightDet.quiet_first_call` | 没有外部事件的 Clight 步骤是确定的；所以找到一条到达该调用的路径，就确定了所有执行 |
| `KaRun.handler_runs` | 从任何满足 `ReqRep` 的内存出发，函数运行到该调用，并留下 `handler_keepalive` 的值 |
| `KaRun.ka_run_model` | 任何执行的结果都是 `handler_keepalive i` |

没有用 VST 合同，因为 VST 2.17 的左值只取完整存储单元，不支持位域。直接在 Clight 语义上证明还有一个好处：结论关于执行本身，不需要把部分正确性合同读成执行关系（N8h 的那种读法）。证明只覆盖这一段直线代码，不涉及一般终止性、完整内存安全或并发安全。

## IV14：状态表示

`IVNgxClose.StateRep v st i`：方法不是 CONNECT；`connection_type` 等于 `n_ctype st` 且不超过 2；`v` 是 `http_version` 的译码；`http_version` 小于 2000。

`IVNgxClose.accepted_rep` 证明 `c_req` 接受的每个请求都满足它：版本范围来自请求行解析器模型（`version_range`），连接类型来自对各 Connection 行折叠 `SpecConnType.conn_type`（`ctype_is_fold`），CONNECT 由 `process_request_header` 拒绝（`prh_ok_not_connect`）。

## IV15：字段传递

| 环节 | 依据 |
| --- | --- |
| 请求行解析器写 `method`、`http_version` | VST（N8a） |
| `ngx_http_process_connection` 写 `connection_type` | VST（M07，`ConnTypePure.conn_type_pure`） |
| `ngx_http_process_request_header` 归还三个字段，值不变 | VST 合同；`SemKeep.prh_keeps` 从合同中读出这一点 |
| `ngx_http_process_request`、`ngx_http_read_early_body` | **人工审查**：两者之间没有对这些字段的直接赋值 |
| `r->internal` 在入口为 0；日志对象与 `*r` 不重叠 | **人工审查**：`internal` 只在重定向、子请求与脚本中置 1，都在此之后 |

## IV17、IV18：合同与连接级证明

| 定理 | 内容 | 内核 |
| --- | --- | --- |
| `IVNgxClose.closek_contract` | 对任何答案符合 `handler_keepalive` 的程序关系 `KR`，`CloseK KR` 满足 `lc_close` | dune |
| `IVNgxCloseConn.ngx_conn_evidence_k`、`IVNgxCloseConn.ngx_conn_profile_k` | `IStep` 的连接级证据与 Profile 符合性，`CloseR := CloseK KR`，不再需要关闭合同 | dune |
| `IVNgxClosePES.nh_pes_k` | IV-I 的 `nh_pes`，同样换用 `CloseK KR` | dune |
| `KeepLink.keepalive_close`、`KeepLink.close_contract` | 取 `KR := KaRun ge`，与 Clight 证明合并 | 一体化构建（Rocq 9.1.1） |
| `KeepLink.conn_evidence`、`KeepLink.conn_profile` | 连接级证据与符合性，`CloseR := CloseK (KaRun ge)` | 一体化构建 |

`nh_pes_k` 没有放进一体化构建，因为它需要两个连接模型的全部文件。在那里它的前提 `KeepaliveOf KR` 与 `SemKeep.keepalive_of` 是同一个陈述，但这一步合并没有由同一个内核检查。这一边界登记为 N8k4，见 [`iv-v3.md`](iv-v3.md#iv-f03)。

**提前关闭单独处理。** 上面的合同只说 `ngx_http_handler` 的局部决策。之后 nginx 还会在 15 处把 `r->keepalive` 清零，原因是配置、连接历史、时间、响应内容或进程退出。`IStep` 用两种方式容纳它：参数 `early`，以及在任何状态都允许的 `SClose`。`IVNgxClose.final_close` 写明最终标志是局部决策与清零的析取。何时发生提前关闭属于环境，这里没有证明；“之后只会清零，不会再置一”依靠赋值表与审查（N8k3）。

## IV19：证据拆分

| 行 | 内容 | 状态 |
| --- | --- | --- |
| N8k | `CloseK (KaRun ge)` 满足关闭合同；每个被接受的请求都有答案 | 机器证明（一体化构建） |
| N8k1 | `ngx_http_handler` 的每次执行给出 `handler_keepalive`；范围内每组字段都有执行 | 机器证明（单元审计） |
| N8k2 | 进入处理函数时字段就是被调函数留下的值 | 人工审查，部分有 VST 依据 |
| N8k3 | 之后只有清零；提前关闭由 `early` 或 `SClose` 表示 | 人工审查；发生时机属于环境 |

剩余义务：

- N8k2 可以继续机器化：为 `ngx_http_process_request` 与默认配置下的 `ngx_http_read_early_body` 写合同。预计归入 IV-II-C，与调用方的程序语义一起处理。
- N8k3 需要全程序的不变式，不适合单独做。

## IV20：非空性与审计

- **非空性。** `KaWit.wit_rep` 对范围内的每组字段构造具体内存，所以 `KaRun wge i k` 恰好等价于 `k = handler_keepalive i`（`KaWit.ka_run_exact`）；保持与关闭两种结果都出现（`KaWit.both_answers`）。`KeepLink.accepted_closes` 说明每个被接受的请求都有对应的程序执行。
- **公理。** 桥接文件对全局环境封闭（`scripts/check-iv.sh`）。Clight 单元只依赖 Rocq 标准库的经典与外延公理，以及 CompCert 的参数 `external_functions_sem`、`inline_assembly_sem`；证明的路径上没有外部调用。没有本项目自己的公理。
- **指纹。** 单元的每个文件在 `units.tsv` 中有 SHA-256；`extract.sh` 核对源文件；赋值表与源码双向比较。
- **构建。** `make -C implementations/nginx U=ngx_http_handler-proof` 单独构建并审计该单元；`tools/build-e2e.sh` 构建一体化内核并按 `e2e/axioms.txt` 审计。

## 试点的经验

- 直线代码加位域的小函数，直接在 Clight 小步语义上证明是可行的，`ClightDet` 可以重用。含循环或外部调用的函数仍应使用 VST。
- 收益最大的是先查清一条人工前提究竟对应哪几段代码。N8k 的输入早已证明，缺的只是一个 `switch`。
- IV-II-B 从 N8i 开始（已由 [`iv-v3.md`](iv-v3.md) 完成 B1）：头部处理函数的分派与唯一性检查。它与本轮的 `connection_type` 折叠直接相连。
