# EX：从合同到 Clight 执行（请求行解析器试点）

SAT 说明请求行解析器合同的完整前置条件可满足。EX 再往前一步：让 VST 的可靠性定理落到一次真实的 Clight 执行上，执行的是单元里 clightgen 生成的 `ngx_http_parse_request_line` 函数体本身。EX-I（EX01–EX10）得到执行安全；EX-II（EX11–EX20）把执行写成显式的小步关系，从安全推出可直接引用的可达性与返回结果定理。

## 保证等级

| 等级 | 保证 | 现状 |
| --- | --- | --- |
| EX-A | 有满足前置条件的初始内存 | ✅ SAT 的见证对象作为见证程序的全局量（`ex_init_mem`）；入口处内存中的缓冲区与 `b->pos`、`b->last` 由 `entry_witness` 读出 |
| EX-B | 从程序初始化到达解析器调用 | ✅ 小步可达性定理 `reach_entry`：初始状态经三步到达解析器入口，内存不变 |
| EX-C | 由 VST 可靠性定理得到的执行安全 | ✅ `ex_safe`：从 `Genv.init_mem` 给出的初始内存本身起，任意步数不卡死；`init_safe`、`safe_reach`：安全沿可达状态保持 |
| EX-D | 正常返回时结果与纯函数模型对应 | ✅ 部分正确性定理 `parser_return_correct`、`parser_rc`：返回值、`b->pos`、`r->state` 等于模型；终止性未证 |

三件事分开陈述：执行安全（不卡死，没有未定义行为）、正常返回时的功能正确性（由安全加 `main` 中的断言推出）、终止性（未证，安全对不终止的执行也成立）。

## EX01：VST 2.17 的可靠性入口

- `semax_prog.semax_prog_rule`：整程序的 `semax_prog` 加 `Genv.init_mem` 给出 `main` 的 juicy 安全；
- `semax_prog.semax_prog_entry_point`：单个函数的入口，但返回类型限定为 `tint`，解析器返回 `long`，不能直接用；
- `NullExtension.NullExtension_whole_program_sequential_safety`（`tcb.VST_sound` 的实例）：无外部函数规格时，`semax_prog` 加初始内存给出 dry 层（CompCert 内存）上 `main` 的 `dry_safeN`。前提 `tcb.ec_mem_sub`（CompCert 内联内建函数在权限更多的内存上行为相同）是 VST 自己顶层定理的假设，这里作为定理的前提保留。
- **陈述上的缺口**：该定理给出的安全落在一个存在量化的内存 `m'` 上，`m'` 与初始内存只经 `initial_core` 相连，而 Clight_core 的 `initial_core` 并不约束 `m'`。VST 的证明里 `m'` 就是初始内存，但陈述丢掉了这个等式。EX-I 的 `ex_safe` 曾直接沿用这个陈述，所以「从初始内存起安全」比当时的定理强。EX-II 的 `VstInitSafe.v` 用同一份证明重证了两条引理（`whole_program_sequential_safety_init`、`NullExtension_whole_program_sequential_safety_init`），把等式留在陈述里；`ex_safe` 现在直接说初始内存本身。
- floyd 的 `semax_prog` 经 `CSHL_Sound.semax_prog_sound` 转为 veric 的 `semax_prog`。

## EX02–EX03：执行、内存与资源；路线

`semax_prog` 要求程序中每个函数都有 `semax_body`、`main` 的规格是 `main_spec_ext'`（前置条件 `main_pre`：全部全局变量的初值 `globvars2pred`），类型环境与程序一致，全局变量与 `Vprog` 匹配。dry 安全说的是 CompCert 内存与 Clight 状态上的小步执行；VST 的 rmap 只在证明里出现。所以采用整程序路线：把 SAT 的见证程序加上解析器函数和一个调用它的 `main`。请求行解析器没有被调函数（`Gprog = []`），整程序不需要任何未证合同。

## EX04–EX08：`ExParseLine.v`

`implementations/nginx/proofs/ngx_http_parse_request_line-proof-1.31.10/ExParseLine.v`：

- `ex_prog s`：SAT 的四个全局对象、单元的 `f_ngx_http_parse_request_line`（原样）与 `main`。`main` 以 `&sat_req`、`&sat_b` 调用解析器，然后做三处检查（`check`），常量取自模型 `expect_res s = res_of s 0 fresh`：返回码 `expect_rc`、`b->pos - sat_buf` 等于 `expect_pos`、`r->state` 等于 `expect_state`。任一检查失败就解引用空指针（`crash`，执行卡死）。
- `body_main_ex`：`main` 的函数体证明。`ex_glob` 由初值推出解析器前置条件的 SEP 部分；调用用的是单元合同本身；三处失败分支不可达，因为合同的后置条件就是模型的结果。
- `prog_correct`：`semax_prog`。函数表用单元的 `body_ngx_http_parse_request_line` 与 `body_main_ex`；类型环境就是单元的（`cenvP`），按数据部分比较（`comp_env_map`，证明项用 `proof_irr`）。
- `ex_init_mem`：`Genv.init_mem` 成功。
- `ex_safe`：对每个 `|s| + 1 < 2^64` 的 `s`，在 `tcb.ec_mem_sub` 下，`ex_prog s` 的 Clight 执行从初始内存本身起对任意步数安全。

## EX09：接到端到端定理

`implementations/nginx/e2e/ExE2E.v`：`nginx_c_exec_rl` 在 `Joint.nginx_c_sat` 那次运行的决策缓冲区 `xw` 上实例化 `ex_safe`，并由 `Link.rl_call` 得到 `expect_rc (cbytes xw) = r_rc rw`。

## EX11–EX19：`ExRefine.v`（显式执行精化）

`implementations/nginx/proofs/ngx_http_parse_request_line-proof-1.31.10/ExRefine.v`。所有关系都是 Clight_core 的（与 `ex_safe` 相同的语义），模型只通过 `main` 比较的常量进入；没有任何定义或假设以「等于模型」为条件。

- EX11 `ex_steps`、`ex_reach`：`n` 步与任意步的执行关系（`corestepN`）。
- EX12 `ex_init`（初始内存与 `main` 的调用状态）、`parser_entry`（以 `&sat_req`、`&sat_b` 调用真实解析器函数体、返回到 `main` 的状态）、`parser_returns v m'`（从初始状态可达的、解析器已以值 `v` 返回到 `main`、内存为 `m'` 的状态）。
- EX13 `reach_entry`：初始状态经三步（进入 `main`、顺序语句、调用）到达解析器入口，内存不变。调用可达性是定理，不是假设。
- EX14 `entry_witness`：在该入口，实参是两个静态对象的地址；初始内存中 `b->pos = &sat_buf[0]`、`b->last = &sat_buf[|s|]`，`sat_buf[i] = s[i]`（`0 <= i < |s|`），即 SAT 的见证。
- EX15 `init_safe`、`safe_reach`：初始状态安全，且安全沿任意可达状态保持（用 VST 的 `cl_corestep_fun`，Clight_core 的步进是确定的）。
- EX16 `crash_unsafe`、`check_tmp`：失败的检查在下一步卡死；所以安全的执行中每处检查都通过，并把被检查的值钉死为常量。
- EX17 `parser_return_correct`、`parser_rc`：若解析器正常返回 `v`，则 `v = Vlong (Int64.repr (expect_rc s))`；返回码在 `[-2, 13]` 内（`expect_rc_range`），按有符号 64 位读出的就是模型返回码。证明从返回状态起逐步推进 `main` 的 17 步，再把三处表达式求值反演成内存读取。
- EX19（同一定理）：返回时内存 `m'` 中，`sat_b` 偏移 0（`b->pos`）读出 `Vptr sat_buf (expect_pos s)`，`sat_req` 偏移 576（`r->state`，`unsigned long`）读出 `expect_state s`。

EX19 还没覆盖的可观察结果：请求对象的其他字段（`method`、各 URI 指针、`http_version` 等，合同的后置条件都给出了，但 `main` 没有逐一检查）。每多检查一个字段，`main` 的证明加一处 `check`，`ExRefine` 加一次同样的读取反演，方法不变。

## EX18：实例化到 `Joint.xw`、`Joint.rw`

`ExE2E.nginx_c_exec_rl_ret`：在决策缓冲区 `cbytes xw` 上，初始状态存在；从它三步到达解析器入口；任何正常返回的值都是 `Vlong (Int64.repr (r_rc rw))`，有符号读出就是 `r_rc rw`。

## EX10、EX20：公理、依赖与范围

`Print Assumptions`（`e2e/Audit.v`）：VST 的标准公理（`prop_ext`、函数外延、经典逻辑、`ClassicalDedekindReals` 两条、`Extensionality_Ensembles`），以及 `proof_irr`、`Eq_rect_eq`，CompCert 外部调用语义的参数 `Events.external_functions_sem`、`Events.inline_assembly_sem`，VST 的 `Clight_core.inline_external_call_mem_events`；EX-II 另加 VST 的 `Clight_core.ef_deterministic_fun`（CompCert 标为确定的内联内建函数确实确定，VST 的 `cl_corestep_fun` 依赖它）。都是 VST 顶层定理及其步进引理本身依赖的参数，已登记在 `e2e/axioms.txt`。没有项目自定义公理。

依赖：`ExParseLine` 用到单元的函数体证明、SAT 的见证引理与 VST 的可靠性；`ExRefine` 只依赖 `ExParseLine` 与 VST/CompCert 的语义。不依赖其他单元。

非空真：`ex_safe`、`parser_return_correct` 的前提只有长度界与 `ec_mem_sub`；初始内存由 `ex_init_mem` 构造，到达解析器入口由 `reach_entry` 证明。`parser_returns` 是关于可达状态的条件：如果解析器从不返回，EX17 的结论平凡成立，这正是部分正确性与终止性的区别。

范围：

- 执行的是见证程序，不是 nginx：请求对象与缓冲区是静态变量，解析器的调用方是 `main` 而不是 `ngx_http_process_request_line`；
- 终止性未证（EX-III）；
- 主定理的结论仍不由执行推出：`MainLinks`、`SatE2E`、`ExE2E` 与 `Link.nginx_c_no_smuggle` 仍是合取。

## 两项度量

- 主路径未闭合合同：13 条（不变）。
- C 语义到安全结论的缺失推导环节：请求行解析这一次调用现在有显式的执行级定理（可达性、安全、返回值与两个可观察字段的部分正确性）；其余六个单元的调用、调用顺序、终止性，以及由执行推出连接状态机的一步，仍缺。
