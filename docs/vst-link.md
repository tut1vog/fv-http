# VL：nginx 的 VST 合同与组合安全定理在同一内核中连接

本阶段回应 EV-IV 的两项发现（[`ev-v4.md`](ev-v4.md)）：

- IA-E05 / CLM-47：`ImplSecure.impl_no_smuggle` 与 nginx 的 VST 函数体证明只经同一份 `model/` 源文件相连。两个 Rocq 版本分别编译这份源文件，没有一次内核检查跨过两边，主定理的证明项不引用任何 VST 定理。
- IA-S01 / CLM-48：`impl_sat` 只见证主定理的前提非空，没有涉及 VST 合同的前置条件；两组前提不在同一个陈述里。

本阶段只做形式化证明，不改 EV 的文件，不改调用边合同（CL2）的文件。

## 1. 结论

| 问题 | 之前 | 现在 |
| --- | --- | --- |
| VST 定理与主定理是否在同一个内核里检查 | 否：VST 在 Rocq 9.1.1，主定理在 Rocq 9.3，`model/` 编译两次 | 是：`tools/build-e2e.sh` 用 Rocq 9.1.1、VST 2.17 把 `model/` 编译一次，七个 VST 单元和主定理的全部依赖（182 个源文件）都建立在这一次编译上 |
| 合同里的模型函数是不是决策用的那个常量 | 靠文件哈希相等 | 是同一个常量，内核检查（例如 `Verif_host` 的合同与 `ImplDecide.c_req` 都引用 `NginxFV.SpecHost.host_model`） |
| 决策函数的每次模型调用是不是某个已证合同的实例 | 没有陈述 | `Link.v` 的 VL03：对请求行、Host 校验、头部行（头部循环的每一次调用）、chunked、`process_request_header`、上游写出、连接类型，给出合同实例，前置条件的 PROP 部分成立，合同的结果就是决策用的值 |
| 有没有一个证明项同时引用 VST 定理与 `impl_no_smuggle` | 没有 | `Link.nginx_c_no_smuggle` |
| 两组前提能否在同一次运行上同时成立 | 只有主定理一侧（`impl_sat`） | `Joint.nginx_c_sat`：同一次运行（`ImplSecure.final`）上主定理的前提、结论与这次运行中每次已证 C 函数调用的合同前提（PROP 部分）同时成立 |

主定理的陈述没有变：`ImplSecure.impl_no_smuggle` 仍在 Rocq 9.3 的 dune 构建中检查；本阶段在 Rocq 9.1.1 中再检查一遍它和它的全部依赖，并在那里陈述端到端定理。

## 2. 构建（VL00）

`implementations/nginx/tools/build-e2e.sh`。在 CI 中它是增量计划的一个目标 `e2e/nginx`（[`ci.md`](ci.md)）：输入指纹覆盖它读到的每个文件，只有输入变了才在 `e2e-unit` 中重建，否则复用 main 上可信运行对同一组输入的结果；汇总任务 `nginx-e2e` 核对结果与公理并写入账本；每日定时运行从头构建。

1. 按 `implementations/nginx/e2e/closure.txt` 复制主定理一侧的源文件（`theories/` 的 168 个、`bridge/` 的 14 个）与全部 `model/` 文件。唯一的改动是把 Rocq 9.2 起才有的关键字 `Abbreviation` 写回 9.1 的 `Notation`（同一个缩写语法）。复制后的文件哈希写入 `_build/e2e/staged.sha256`。`check-e2e.py --closure`（`build` 任务）核对 `closure.txt` 恰是 `e2e/*.v` 传递需要的文件。
2. 每个单元按 `units.tsv` 复制，与 `build-unit.sh` 相同的文件、相同的 sha256 核对、相同的 clightgen（`create_request` 单元用 x86_64-linux 的 clightgen），只是不带 `model/` 文件，并挂在各自的逻辑前缀 `NginxFV.<Tag>` 下（`e2e/units.txt`）。这样各单元可以同时加载：同名文件（每个单元都有自己的 `VerifLib`、`Verif_header` 等）是不同的库，而所有单元看到的是同一个 `NginxFV.Spec*`。
3. 编译主定理一侧与 `e2e/Link.v`、`e2e/Joint.v`、`e2e/MainLinks.v`，再运行 `e2e/Audit.v`（三条端到端定理的 `Print Assumptions`），`check-e2e.py --audit` 要求每条公理都在 `e2e/axioms.txt` 中。`e2e/*.v` 不含 `Admitted`、`Axiom`、`Parameter`。

| 单元（前缀） | 函数 | 决策中的用途 |
| --- | --- | --- |
| `RL` | `ngx_http_parse_request_line` | `c_req` 的第一步 |
| `Host` | `ngx_http_validate_host` | 请求行里的 Host（`c_host_ok`） |
| `Hdr` | `ngx_http_parse_header_line`（1.31.9 起的语法） | 头部循环 `BridgeHeaders.hcaller` |
| `Prh` | `ngx_http_process_request_header` | 头部之后的检查 |
| `Chk` | `ngx_http_parse_chunked` | 请求体循环 `BridgeChunked.caller` |
| `Pcr` | `ngx_http_proxy_create_request` | 实现写出 `ImplConn.cwrite_k` |
| `Conn` | `ngx_http_process_connection` | Connection 头的连接类型（`BridgeConn.c_handle`） |

## 3. 定理

| 编号 | 定理 | 内容 |
| --- | --- | --- |
| VL01 | `Link.code_contracts` | 七条 `semax_body`，陈述由 `type of` 从单元的定理读出，不复写任何合同 |
| VL02 | `Link.pre_prop`、`post_ret`（Ltac） | 求值 funspec 对象本身，读出前置条件的 PROP 列表与后置条件的返回值；VL03 的 `*_pre`、`*_ret` 都由它们生成，合同改了这里随之改变 |
| VL03 | `rl_call`、`host_call`、`hdr_call`、`hdr_calls`、`chk_call`、`prh_call`、`pcr_call`、`conn_call` | 决策对模型函数的每类调用都是合同实例：PROP 成立，合同的结果是决策用的值；`host_call` 还经 `validate_host_bridge` 说明 C 函数返回 `NGX_DECLINED` 当且仅当 fv-http 的 `validate_host` 拒绝；`hdr_calls` 说明头部循环可能到达的每个位置都在合同范围内（用 `Props_header.phl_ok_fresh` 保证下一个位置不越界） |
| VL04 | `Link.nginx_c_no_smuggle` | 一个陈述：代码合同（VST），请求行、Host、头部循环、chunked 的调用覆盖，以及 `impl_no_smuggle` |
| VL05 | `Joint.nginx_c_sat` | `impl_sat` 的同一次运行（一个带 `Content-Length` 的 POST）上：主定理的前提与 `ChainSecure1`；决策读到的缓冲区是 C 缓冲区 `cbytes xw`；`parse_request_line` 的调用满足合同前提且结果相同；头部循环的每次调用都满足合同前提；`process_request_header` 的输入满足 `prh_in_valid`，在找到虚拟主机且 `allow_connect` 为 0 时合同计算的输入就是决策的输入，结果为 `NGX_OK`；`create_request` 合同写出的字节（默认 `proxy_pass` 配置）加上请求体就是 nginx 写出的字节 |
| MC09 | `MainLinks.main_links`、`MainLinks.nginx_c_no_smuggle_mc` | MC 闭合的 5 条主路径被调合同（[`main-contracts.md`](main-contracts.md)）：每条是被调函数体在调用方复合类型环境中满足调用方合同的 `semax_body`，加上这份合同就是 `code_contracts` 所用 `Gprog` 中那一条（`In`）；陈述由 `type of` 读出。`nginx_c_no_smuggle_mc` 是 `nginx_c_no_smuggle` 与它们的合取，同样经 `Audit.v` 审计公理 |

## 4. 由此改变的依赖边

按 EV-IV 的边类型（[`ev-protocol-v4.md`](ev-protocol-v4.md) 第 3 节）：

| 边 | EV-IV | 本阶段之后 |
| --- | --- | --- |
| Spec 纯函数 ↔ VST 函数体证明（IA-E05） | `shared_source` | 七个单元为 `kernel`：同一次编译、同一个常量，`nginx_c_no_smuggle` 的证明项引用七条 `semax_body` |
| `impl_no_smuggle` → VST 定理 | 无 | `kernel`（经 `nginx_c_no_smuggle`）；但这是合取，不是蕴含，见第 5 节 |
| VST 前置条件 ↔ 主定理前提 | 不在同一陈述 | `nginx_c_sat` 在同一次运行上同时给出；限于 PROP 部分 |

这些是本仓库对 EV 的输入，EV 的评级由 EV 分支独立决定。

## 5. 仍未建立的

- **C 执行与状态机步的关系。** 连接状态机的步仍是模型函数的值。`semax_body` 说的是：在满足前置条件的内存中调用 C 函数，结束时后置条件成立。从它推出「nginx 运行时这一次调用返回了模型给出的值」要用 VST 的可靠性定理（把 `semax_body` 实例化到 Clight 的执行），本阶段没有做。所以 `nginx_c_no_smuggle` 是代码合同、调用覆盖与组合定理的合取：内核检查它们在同一组常量上同时成立，但主定理的结论不是由 VST 定理推出的。下一步是对单个函数调用陈述 Clight 执行层面的结论（从 VST 的 `semax_prog` 或函数级的可靠性引理出发），再把状态机的一步改写成「C 函数的执行结果」。
- **调用顺序。** 决策按什么顺序调用这些函数仍是 nginx 调用方代码的人工核对（IA-E08；`CallerCompose`、`CallerHandoff` 证明了三个调用方状态机的组合，但不在 `impl_no_smuggle` 的依赖上）。
- **前置条件的空间部分。** VL03、VL05 只说明 PROP 部分成立，没有构造满足 SEP 部分的内存。
- **配置与环境前提。** `process_request_header` 合同还要求虚拟主机与日志配置（`vn_ok`、`cands_ok`、`srv_ok` 等），`create_request` 合同的前置条件整体没有在调用点上检查（只说明了它的输出字节）。这些属于部署与配置（R3c、R3d）。
- **被调合同。** 七条 `semax_body` 的 `Gprog` 里的被调合同仍是假设，与 [`limitations.md`](limitations.md) 第 2 节相同。
- **两个跨层不匹配**（本阶段发现）：
  - `validate_host` 的合同要求主机名长度小于 `SIZE_MAX`，模型的缓冲区没有长度上界。`host_call` 把它写成前提；任何实际缓冲区都满足它。
  - `parse_header_line` 与 `parse_chunked` 的合同要求缓冲区非空（`0 < Zlength s`，为了让指针比较有定义）。当请求行恰好在缓冲区末尾结束时，决策会在空缓冲区上调用头部循环，这次调用不在合同范围内。`hdr_calls` 因此以非空为前提。nginx 的缓冲区在 `b->pos` 之前总有 `b->start`，这个前提在 C 中可以去掉，但需要改合同，本阶段没有改，留作后续。
- **Rocq 版本。** 端到端定理在 Rocq 9.1.1 中检查；主定理同时在 Rocq 9.3 中检查。两次检查用的源文件只差 `Abbreviation`/`Notation` 这一个关键字（`staged.sha256` 记录复制后的文件）。

## 之后的扩展：KeepLink（IV-II-A）

`e2e/KeepLink.v` 与单元 `Hnd`（`ngx_http_handler-proof`）加入同一个内核，把 `ngx_http_handler` 的 Clight 执行与连接模型的关闭合同接在一起；闭包因此增加 `PCNgxConn` 一侧的文件（`e2e/closure.txt`）。`nginx_c_no_smuggle` 及其七个单元没有变化。见 [`iv-v2.md`](iv-v2.md)。

## 之后的扩展：HandLink（IV-II-B1）

`e2e/HandLink.v` 与单元 `Uniq`（`ngx_http_process_unique_header_line-proof`）加入同一个内核，从三个头部处理函数的 VST 合同读出单次调用的结果，再得到头部处理合同。这里仍是把部分正确性合同读成调用关系。见 [`iv-v3.md`](iv-v3.md)。

## 之后的扩展：TargetLink（IV-II-B2）

`e2e/TargetLink.v` 从请求行解析函数（单元 `RL`）的 VST 合同读出五个指针字段，得到原始 target 的合同，再与 `HandLink`、`KeepLink` 组合。单元列表没有变化，闭包增加 `IVNgxTarget.v`。见 [`iv-v4.md`](iv-v4.md)。

## 之后的扩展：HostLink（IV-II-B3）

`e2e/HostLink.v` 与单元 `PHost`（`ngx_http_process_host-proof`）加入同一个内核。它从三份合同读出 Host 的处理：校验函数（单元 `Host`）、请求行处理函数的事件关系（单元 `RL` 中的 `Verif_process_line_defs.v`）、Host 头部的处理函数（单元 `PHost`），再与 `TargetLink`、`HandLink`、`KeepLink` 组合。闭包增加 `IVNgxHost.v`。见 [`iv-v5.md`](iv-v5.md)。

## 之后的扩展：PrhLink（IV-II-B4）

`e2e/PrhLink.v` 从 `ngx_http_process_request_header`（单元 `Prh`）、User-Agent 处理函数（单元 `Conn`）与 Proxy-Connection 处理函数（单元 `Uniq`）的合同读出其余的局部关系，再与 `HostLink`、`TargetLink`、`HandLink`、`KeepLink` 组合成 `local_contracts_all`。单元列表没有变化，闭包增加 `IVNgxPrh.v`。见 [`iv-v6.md`](iv-v6.md)。

## 之后的扩展：StateLink（IV-II-C1）

`e2e/StateMem.v`、`StateMem2.v` 把六个头部处理函数的合同放到同一块共享内存上，`StateCs.v` 比较三个单元的结构体，`StateLine.v` 读出请求行函数交给头部读取的请求，`StateLink.v` 把五个阶段在同一份状态上组合。单元列表没有变化，闭包增加 `IVNgxObs.v`、`IVNgxAgent.v`、`IVNgxReqState.v`、`IVNgxState.v`。见 [`iv-v7.md`](iv-v7.md)。
