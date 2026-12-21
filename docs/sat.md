# SAT：合同前置条件的可满足性

MC 之后，主定理在 C 层面依赖 7 个单元的 `semax_body`。每条 `semax_body` 都是蕴含式：**如果**调用时内存与参数满足前置条件，函数体就按合同运行。若前置条件不可满足，定理就是空真的。CL2-03 只覆盖了部分全局量（`sat-matrix.tsv`）；VL 的 `rl_call` 等只覆盖前置条件的 PROP 部分（纯逻辑条件）。SAT 阶段要建立的是：**完整的** VST 前置条件（PROP、参数、全局量、SEP）可以在同一个内存状态中同时成立。

## 保证等级

| 等级 | 含义 |
| --- | --- |
| SAT-A | 存在至少一组 WITH 值与一个内存状态，满足完整前置条件 |
| SAT-B | 对明确规定的输入域中的每个输入，都存在满足完整前置条件的内存状态 |
| SAT-C | 从程序初始化或可达执行状态推出调用点满足完整前置条件（留给 EX、L3） |

本阶段的目标是请求行解析器 `ngx_http_parse_request_line` 达到 SAT-B。

## SAT02：可满足性谓词

可满足性直接取 funspec 对象本身的前置条件，不另写一个较弱的谓词。VST 2.17 中前置条件的类型是 `argsEnviron -> mpred`：`argsEnviron` 是全局环境与实参列表，`mpred` 是 rmap（带资源与层级的 juicy memory）上的谓词。

```
pre_of spec x : argsEnviron -> mpred   (* 用 Ltac 对 funspec 求值读出，同 rl_post *)
SatPre spec x  :=  forall n, exists ae phi, level phi = n /\ app_pred (pre_of spec x ae * TT) phi
```

- `* TT`：前置条件是精确的（只拥有它列出的资源）。`P * TT` 在某个 rmap 上成立，当且仅当 `P` 在它的某个子 rmap 上成立，所以两者的可满足性相同。见证的内存可以多出调用方帧中的其他资源。
- `forall n`：每个步数层级都有见证，排除只在层级 0 上空真成立的情况。
- PROP、`PARAMS`（`ae` 的实参就是 `r`、`b`）、`GLOBALS`（`gv` 由 `ae` 的全局环境给出）都是前置条件本身的一部分，不单独处理。

见证的来源是 VST 自己的程序初始化引理 `initialize.global_initializers`：对 CompCert 的初始内存 `Genv.init_mem prog = Some m`，膨胀后的 rmap 满足 `globvars2pred gv (prog_vars prog)`。所以思路是：构造一个**见证程序**，它包含被验证函数的 Clight 程序，并把调用所需的对象（请求结构体、缓冲区结构体、字节数组）作为带初值的全局变量；然后证明

1. `Genv.init_mem` 对见证程序成功（CompCert `Genv.init_mem_exists`，需要初值对齐、符号都有定义）；
2. `globvars2pred gv vars ⊢ pre_of spec x ae * TT`，其中 `r`、`b`、`buf` 是这些全局变量的地址，`gv` 是见证程序的全局环境；
3. 由 1、2 与 `global_initializers` 得到 `SatPre spec x`。

见证程序中的对象是静态分配的，nginx 中它们来自内存池。SAT-B 说的是「存在一个满足前置条件的内存状态」，不说 nginx 运行到调用点时的内存就是这个状态（那是 SAT-C）。

## SAT01：七个主路径单元的完整前置条件

| 单元 | PROP | 参数 | 全局量 | SEP（拥有的对象） | 抽象谓词 | 构造难度 |
| --- | --- | --- | --- | --- | --- | --- |
| `parse_request_line` | 份额；`0 ≤ pos ≤ |s| ≤ cap`、`0 < cap`；`safe |s| pos m0` | `r`、`b` | `usual`（8 个 `uint`，静态常量） | 请求结构体的 21 个字段（`req_at`，值由模型状态 `m0` 与 `fixed` 给出）；缓冲区结构体的 `pos`、`last`；字节数组 `s`；其后 `cap - |s|` 字节的未初始化内存 | 无 | 低：全部具体，试点 |
| `validate_host` | 份额；`|s| < 2^64-1`；`alloc` 范围 | `host`、`portp`、`pool`、`alloc` | 无 | `ngx_str_t`；字节数组；端口（`portp` 为 NULL 时为 `emp`） | 无（`pool` 只作为参数交给被调 `ngx_pnalloc`） | 低 |
| `parse_header_line` | 份额；位置与长度范围；`lc0` 长 32；状态 `SName` 时的哈希起点约束；`f_up` 为指针或 NULL | `r`、`b`、`au` | `lowcase` 表（256 字节）、`"HTTP"` 字面量 | 请求结构体的头部解析字段；缓冲区 `pos`、`last`；字节数组；`valid_pointer (f_up fx)` | 无 | 低到中：字段多，`valid_pointer` 取 NULL 即可 |
| `parse_chunked` | 份额；位置与长度范围；`sz0 ≤ MAXOFF` | `r`、`b`、`ctx`、`kt` | 无 | chunked 上下文结构体；缓冲区 `pos`、`last`；字节数组 | 无 | 低 |
| `process_connection` | 头部元素 `field_compatible`；`off` 范围；值中含 NUL | `r`、`h`、`off` | `"close"`、`"keep-alive"` 字面量 | 头部表的槽位（`cells`）与每个元素的哈希字段；元素的值指针与字节；`connection_type` 字段 | 无 | 中：头部链表的形状 |
| `process_request_header` | 输入有效（`prh_in_valid`）；虚拟主机配置、服务器列表、日志、SNI 的良构条件；`log_strings_ok` | `r` | 9 个字面量、`vconf` 中的全局配置 | `RQ r h`、`LG`、`reqb`、`headers_in`、`method`、`http_version`；`vconf`（服务器名哈希、配置数组）；`ac_rep`；可选的头部元素 | `RQ`、`REG`、`LG`（节变量，单元定理对它们全称量化） | 高：配置结构深；抽象谓词需选具体实例 |
| `proxy_create_request` | 字节良构；表项、头部行、输出长度上界；多个指针非空 | `r` | 3 个字面量、`ngx_http_proxy_module` | 请求、上游、位置配置、上下文的二十多个字段；头部链表与部分；脚本码数组；缓冲链；`fps_rep`（脚本码的函数指针，需要函数在全局环境中） | `Rv`、`Rh`（节变量） | 高：对象最多，函数指针需要 `func_ptr` 见证 |

### 环境条件

- 7 个单元都在各自的 Clight 程序与复合类型环境中陈述。见证程序必须用同一个复合类型环境（同一份 `prog_types`），否则 `field_at` 的偏移不是同一个。
- 有抽象谓词的两个单元（`process_request_header`、`proxy_create_request`）：单元定理对这些谓词全称量化，可满足性只能对某个具体实例成立，并要说明这个实例与调用方实际持有的资源的关系。这是 SAT09 要登记的义务。
- 前置条件不涉及 `Espec`（外部调用规格），也不涉及锁或线程资源。

## SAT03–SAT06：请求行解析器的完整前置条件（SAT-B）

文件：`proofs/_shared/SatPre.v`（`SatPre`、`pre_intro`）、`proofs/_shared/SatMem.v`（初值到 `field_at`/`data_at`）、`proofs/ngx_http_parse_request_line-proof-1.31.10/SatParseLine.v`。

- **前置条件从 funspec 读出。** `rl_Pre` 由 Ltac 从 `ngx_http_parse_request_line_spec` 的 `NDmk_funspec` 中取出 `Pre`；`rl_Pre_is` 证明 `snd spec = NDmk_funspec _ _ _ rl_Pre _`。没有另写的可满足性谓词。
- **SAT03 见证程序。** `sat_prog s` 用单元自己的 `prog_types` 与复合类型环境，含四个静态变量：请求对象 `sat_req`（全零，只有 `method = NGX_HTTP_UNKNOWN`，即模型的 `fresh`）、缓冲区结构体 `sat_b`（`pos`、`last` 用 `Init_addrof` 指向 `sat_buf` 的 0 与 `|s|`）、字节数组 `sat_buf`（`s` 加一个空闲字节）、nginx 自己的 `usual` 表（单元的 `v_usual`，原样）。`sat_init_mem`：`Genv.init_mem` 成功；`sat_world`：VST 的 `global_initializers` 在每个层级给出满足 `globvars2pred` 的 rmap。
- **SAT04 各对象。** `req_wit`：请求对象的初值给出 `req_at` 的 21 个字段（`fresh` 状态、`fx0`）；`b_wit`：`pos`、`last` 的 `field_at`；`buf_wit`：`data_at` 字节数组加其后 1 字节的 `memory_block`；`usual_wit`：`data_at` 的 `usual_vals`。
- **SAT05 组合。** `rl_entails`：`globvars2pred gv vars ⊢ rl_Pre (sat_x s) (sat_ae s) * TT`，其中实参为 `(sat_req, sat_b)`，`gv` 为见证程序的全局环境；PROP（份额 `Ews` 可写可读、`0 ≤ 0 ≤ |s| ≤ |s|+1`、`safe |s| 0 fresh`）、`PARAMS`、`GLOBALS` 与 SEP 一起成立。
- **SAT06 非空真。** `rl_pre_sat`：对每个 `|s| + 1 < 2^64` 的字节串 `s`，`SatPre (rl_Pre (sat_x s))`。`SatPre_false` 说明 `SatPre` 排除恒假的前置条件。

## SAT07：接到端到端定理

`implementations/nginx/e2e/SatE2E.v`，与 `Link.v`、`Joint.v` 同一内核：

- `rl_call_sat x`：对 `Link.rl_call` 所用的同一调用实例（`s = cbytes x`、`cap = |s| + 1`、`pos = 0`、`fresh`），存在其余 WITH 值使 `Link.rl_pre`（PROP）成立且完整前置条件 `SatPre`；
- `nginx_c_sat_mem`：在 `Joint.nginx_c_sat` 那次运行中决策读到的缓冲区 `xw` 上实例化（长度条件由计算给出），公理经 `Audit.v` 审计。

与 `rl_call` 的差别只在份额：`rl_call` 取 `Tsh`，见证取 `Ews`（VST 给静态变量的份额；合同只要求可写、可读）。

## SAT08：输入域

请求行解析器达到 SAT-B 的输入域：所有满足 `|s| + 1 < Ptrofs.modulus` 的字节串，调用实例为 `pos = 0`、新请求（`fresh`）、`cap = |s| + 1`，即端到端定理用到的那一个。合同允许的其他实例（`pos > 0`、续解析时的中间状态 `m0`、更大的 `cap`）未做：那些实例的 `req_at` 含指向缓冲区内部的指针，需要另写初值。

## SAT09：其余六个单元的义务

| 单元 | 需要的见证 | 主要难点 |
| --- | --- | --- |
| `validate_host` | `ngx_str_t`、字节数组、端口；`pool` 只作参数 | 同请求行，可直接复用 `SatMem` |
| `parse_header_line` | 请求结构体的头部字段、`lowcase` 表、`"HTTP"`、`valid_pointer (f_up fx)` | 字段多；`valid_pointer` 取 NULL |
| `parse_chunked` | chunked 上下文、缓冲区、字节数组 | 低 |
| `process_connection` | 头部表槽位与元素链 | 链表形状 |
| `process_request_header` | `RQ`、`REG`、`LG` 的具体实例；`vconf` 的哈希与配置数组 | 抽象谓词须取实例，并说明与调用方资源的关系 |
| `proxy_create_request` | 二十多个字段、脚本码数组、`fps_rep` 的函数指针 | `func_ptr` 需要函数在见证程序的全局环境中，`Rv`、`Rh` 须取实例 |

## SAT10：可满足性矩阵与公理

| 单元 | 前置条件来源 | 等级 | 定理 |
| --- | --- | --- | --- |
| `parse_request_line` | `ngx_http_parse_request_line_spec` | SAT-B（`pos = 0`、`fresh`） | `SatParseLine.rl_pre_sat`、`SatE2E.nginx_c_sat_mem` |
| 其余六个 | 各自的 funspec | 只有 PROP（VL 的 `*_call`） | — |

证明依赖：`SatParseLine` 依赖单元的 `Verif_request_line_defs`（合同与 `req_at`）、clightgen 生成的 `ngx_http_parse_request_line`（类型环境、`v_usual`）、VST 的 `initialize.global_initializers` 与 CompCert 的 `Genv.init_mem_exists`；不依赖函数体证明。公理：`Print Assumptions SatParseLine.rl_pre_sat` 只有 VST 的标准公理（`prop_ext`、函数外延、经典逻辑、`ClassicalDedekindReals` 两条），端到端的 `nginx_c_sat_mem` 由 `Audit.v` 对照 `e2e/axioms.txt` 检查。

两项度量（用户 2026-12-21 评审）：主路径剩余未闭合合同 13 条（不变）；C 语义到安全结论的缺失推导环节不变（MC09 仍是合取）。SAT 新增的是：请求行调用的合同前提不再只是 PROP，而是完整前置条件可满足。

## 进度

- SAT01、SAT02：完成（上文）。
- SAT03–SAT08、SAT10：请求行解析器完成（SAT-B）。
- SAT09：其余六个单元的义务已登记，见证未做。
