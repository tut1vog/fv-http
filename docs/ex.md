# EX：从合同到 Clight 执行（请求行解析器试点）

SAT 说明请求行解析器合同的完整前置条件可满足。EX 再往前一步：让 VST 的可靠性定理落到一次真实的 Clight 执行上，执行的是单元里 clightgen 生成的 `ngx_http_parse_request_line` 函数体本身。

## 保证等级

| 等级 | 保证 | 本阶段 |
| --- | --- | --- |
| EX-A | 有满足前置条件的初始内存 | ✅（SAT 的见证对象作为见证程序的全局量） |
| EX-B | 从程序初始化到达满足前置条件的调用状态 | ✅（`main` 的函数体证明：从 `main_pre` 推出解析器的前置条件后调用） |
| EX-C | 由 VST 可靠性定理得到的执行安全 | ✅（`ex_safe`：从初始内存起任意步数不卡死） |
| EX-D | 正常返回时结果与纯函数模型对应 | ✅ 部分正确性：解析器若返回，返回码等于模型的 `r_rc`；终止性未证 |

三件事分开陈述：执行安全（不卡死，没有未定义行为）、正常返回时的功能正确性（返回码，靠 `main` 中的断言由安全推出）、终止性（未证，安全对不终止的执行也成立）。

## EX01：VST 2.17 的可靠性入口

- `semax_prog.semax_prog_rule`：整程序的 `semax_prog` 加 `Genv.init_mem` 给出 `main` 的 juicy 安全；
- `semax_prog.semax_prog_entry_point`：单个函数的入口，但返回类型限定为 `tint`，解析器返回 `long`，不能直接用；
- `NullExtension.NullExtension_whole_program_sequential_safety`（`tcb.VST_sound` 的实例）：无外部函数规格时，`semax_prog` 加初始内存给出 dry 层（CompCert 内存）上 `main` 的 `dry_safeN`，对每个步数成立。前提 `tcb.ec_mem_sub`（CompCert 内联内建函数在权限更多的内存上行为相同）是 VST 自己顶层定理的假设，这里作为定理的前提保留。
- floyd 的 `semax_prog` 经 `CSHL_Sound.semax_prog_sound` 转为 veric 的 `semax_prog`。

## EX02–EX03：执行、内存与资源；路线

`semax_prog` 要求程序中每个函数都有 `semax_body`、`main` 的规格是 `main_spec_ext'`（前置条件 `main_pre`：全部全局变量的初值 `globvars2pred`），类型环境与程序一致，全局变量与 `Vprog` 匹配。dry 安全说的是 CompCert 内存与 Clight 状态上的小步执行；VST 的 rmap 只在证明里出现。所以采用整程序路线：把 SAT 的见证程序加上解析器函数和一个调用它的 `main`。请求行解析器没有被调函数（`Gprog = []`），整程序不需要任何未证合同。

## EX04–EX08：`ExParseLine.v`

`implementations/nginx/proofs/ngx_http_parse_request_line-proof-1.31.10/ExParseLine.v`：

- `ex_prog s`：SAT 的四个全局对象，加 `sat_expect`（模型给出的返回码 `expect_rc s = r_rc (res_of s 0 fresh)`）、单元的 `f_ngx_http_parse_request_line`（原样）与 `main`。`main` 以 `&sat_req`、`&sat_b` 调用解析器，再把返回值与 `sat_expect` 比较，不等时解引用空指针（执行卡死）。
- `body_main_ex`：`main` 的函数体证明。`ex_glob` 由初值推出解析器前置条件的 SEP 部分；调用用的是单元合同本身；比较的分支不可达，因为合同的结果就是模型的结果。
- `prog_correct`：`semax_prog`。函数表用单元的 `body_ngx_http_parse_request_line` 与 `body_main_ex`；类型环境就是单元的（`cenvP`），按数据部分比较（`comp_env_map`，证明项用 `proof_irr`）。
- `ex_init_mem`：`Genv.init_mem` 成功。
- `ex_safe`：对每个 `|s| + 1 < 2^64` 的 `s`，在 `tcb.ec_mem_sub` 下，`ex_prog s` 的 Clight 执行从初始内存起对任意步数安全。

## EX09：接到端到端定理

`implementations/nginx/e2e/ExE2E.v`：`nginx_c_exec_rl` 在 `Joint.nginx_c_sat` 那次运行的决策缓冲区 `xw` 上实例化 `ex_safe`，并由 `Link.rl_call` 得到 `expect_rc (cbytes xw) = r_rc rw`，即程序断言的返回码就是决策所用的请求行结果。

## EX10：公理、依赖与范围

`Print Assumptions ExParseLine.ex_safe`：VST 的标准公理（`prop_ext`、函数外延、经典逻辑、`ClassicalDedekindReals` 两条、`Extensionality_Ensembles`），以及 `proof_irr`、`Eq_rect_eq`，CompCert 外部调用语义的参数 `Events.external_functions_sem`、`Events.inline_assembly_sem`，VST 的 `Clight_core.inline_external_call_mem_events`。后三项是 VST 顶层定理 `tcb.VST_sound` 本身依赖的参数；它们已加入 `e2e/axioms.txt`，由 `Audit.v` 检查。

依赖：`ExParseLine` 用到单元的函数体证明（`Verif_request_line.body_ngx_http_parse_request_line`）、SAT 的见证引理与 VST 的可靠性；不依赖其他单元。

非空真：`ex_safe` 的前提只有长度界与 `ec_mem_sub`；初始内存由 `ex_init_mem` 构造，不是假设。

范围：

- 执行的是见证程序，不是 nginx：请求对象与缓冲区是静态变量，解析器的调用方是 `main` 而不是 `ngx_http_process_request_line`；
- 终止性未证；
- 主定理的结论仍不由执行推出：`MainLinks`、`SatE2E`、`ExE2E` 与 `Link.nginx_c_no_smuggle` 仍是合取。EX 消除的是请求行这一次调用上「合同前提成立」与「C 函数体真的被执行」之间的空隙。

## 两项度量

- 主路径未闭合合同：13 条（不变）。
- C 语义到安全结论的缺失推导环节：请求行解析这一次调用现在有了 Clight 执行级的保证（安全与部分正确性）；其余六个单元的调用、调用顺序、以及由执行推出连接状态机的一步，仍缺。
