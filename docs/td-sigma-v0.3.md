# TD-Σ v0.3：输出记录与评价准备

本轮是 TD-Σ-II-D，任务 TDS51–TDS60。它在 [TD-Σ v0.2](td-sigma-v0.2.md) 的两个评价族上，把四种结果从命题变成计算出的输出记录，分开执行与系统两个入口，并登记 JDC 1.2 的 C6（事实）、C7（复杂度）、C9（独立性）与 IV 组件语义的对应。没有新增成员。

登记在 [`evidence/td-sigma/v03.json`](../evidence/td-sigma/v03.json)，Rocq 在 [`theories/TSOut.v`](../theories/TSOut.v)（不含公理），由 `make check-td-sigma` 检查。本轮不进入正式 JDC 预审，不冻结，不做独立评价；没有接触 EB 封存材料，没有重新评分，没有按历史类别或预期答案设计适用关系。

## 三个核心问题

- **TD-Q1：本轮产生或实质改善了哪个具体候选理论？** 改善了 TD-Σ v0.2：候选现在计算自己的输出（TSOut），给出每个成员的状态、依据或未决原因，并有执行与系统两个分开的入口；计算出的判断就是 v0.2 中的结果。
- **TD-Q2：本轮对候选的现实解释能力获得了什么新证据？** 没有新增现实解释能力。按 LE-27 复用 LR 的三项模型见证，HC-04、HC-07、HC-10 从 GUARANTEE_ONLY 升为 MODEL_EXPLANATION，只在模型内；这三个成员不在评价族，输出记录不能回答。复核模型假设只给出条件结论，四项假设的状态不变；IV 的组件语义与 TD-Σ 的事实之间没有一条已证的对应；EF-PAIR 的独立性审计结果是 REFUTED。
- **TD-Q3：距离候选能够接受独立评价还剩哪些具体阻碍？** ET-VERDICT 与 ET-EXPLAIN 分开看。ET-VERDICT 的阻碍是记录格式的对应、MSD 不计算、评价数据的独立性与观察维度的度量；ET-EXPLAIN 的阻碍是没有适配程序、EF-PAIR 的独立性被否定，以及 IV 证据没有接上。

**预审决定：NOT_READY。** 两项任务都 NOT_READY；本轮不进入正式 JDC 预审，不冻结，不做独立评价。

| 任务 | 准备度 | 进展 | 阻碍 |
|---|---|---|---|
| ET-VERDICT | NOT_READY | 执行入口接收匿名执行、检查合法性、计算判断与完整记录，判断等于 TSEval 的结果；系统判断分开 | 去标识化执行记录的提交格式与 JDDomain.exec 的对应没有定义；MSD 的判断不计算；C9「评价数据」OPEN：评价材料的独立性由评价方判断；C7 的观察维度没有度量信息损失 |
| ET-EXPLAIN | NOT_READY | 没有进展：没有冻结的适配程序与参数规则 | 没有适配程序（RQ-23 第 1 项）；EF-PAIR 的参数、研究域与事实来源不支持独立评价，只能作模型内的条件性证明复用；F-CL0 的后端偏差是同源事实（G-SAME），回答只是条件结论；IV 的组件语义与 TD-Σ 的事实之间没有对应（MC-1 至 MC-6） |

## 0. 评审修正（TDS-F22–F26）

| 编号 | 内容 | 依据 |
|---|---|---|
| TDS-F22 | 输出记录只覆盖 EF-D1；整族判断保持，MT1、MTDB、MTDA 的回答保持，MSD 的回答不保持 | `TSOut.Out.step_complete`、`TSOut.Out.sd_not_kept` |
| TDS-F23 | TI-01 一致性只在两者都回答时成立，不是 v_exec = v_sys；系统入口是依赖运行的系统证据入口，原生系统评价 OPEN | `TSOut.Out.exec_without_sys`、`TSOut.Out.exec_sys_consistent` |
| TDS-F24 | EF-PAIR 的 C9 逐项写出依据：标签决定答案、实现模型依赖、同源、循环与既往接触分开；评价数据对将来的独立材料 OPEN | 无 |
| TDS-F25 | C7 的组合改为组合算子的分支数，legalb 为 O(m+n+mn)；TDS58 改为适用性审查；LR 的引用同步到 541412b | 无 |
| TDS-F26 | 检查器绑定实例的种类与输入、入口与定理实际调用的函数、拒绝实例的字段 | 无 |

## 1. 任务

| 编号 | 内容 | 依据 |
|---|---|---|
| TDS51 | 统一的候选输出记录：每个成员是否适用、说了什么、依据什么或为什么未决；适用成员、贡献成员与判断 | `TSOut.Out.explain`、`TSOut.Out.entry`、`TSOut.Out.status`、`TSOut.Out.reason`、`TSOut.Out.basis` |
| TDS52 | EF-D1 的真实输入输出接口：执行入口只收匿名执行并检查合法性，系统入口只收系统证据；两类判断分开 | `TSOut.Out.explain_exec`、`TSOut.Out.explain_sys`、`TSOut.legal_dec`、`TSOut.Out.explain_exec_refuses`、`TSOut.Out.v_exec_no_sys`、`TSOut.Out.v_sys_no_rec`、`TSOut.Out.exec_sys_consistent` |
| TDS53 | 四种结果接入输出记录：计算出的判断就是 TSEval 中的结果，冲突不可达 | `TSOut.Out.explain_correct`、`TSOut.Out.explain_iff`、`TSOut.Out.explain_no_conflict`、`TSEval.D1.d1_no_conflict` |
| TDS54 | 可独立检查的完整输出实例：原始输入、完整记录，检查器在输入上重新计算目标 | `TSOut.Out.out_skip2`、`TSOut.Out.out_agree`、`TSOut.Out.out_illegal`、`TSOut.Out.out_system` |
| TDS55 | C6 事实登记：每项事实的来源、版本、证据等级与可用的方向 | `docs/jd-c-iii-v1.md` |
| TDS56 | C9 五类独立性逐族审计，允许 OPEN 与 REFUTED | `docs/jdc-contract-v1.md` |
| TDS57 | 用公开开发材料复核模型假设的证据支持，只给条件结论 | `docs/kettle-mapping.md`、`docs/pair-nginx-haproxy.md` |
| TDS58 | IV 证据适用性审查：已完成审查，尚未建立任何已证明的候选对应关系 | `docs/iv-final.md` |
| TDS59 | C7 六维复杂度的初始登记（可重算的度量）与 TI-01 草案 | `TSOut.Out.explain_sys`、`TSOut.Out.exec_sys_consistent` |
| TDS60 | 重答 TD-Q1–Q3，分别判断 ET-VERDICT 与 ET-EXPLAIN 的预审准备度 | `docs/td-sigma-v0.3.md` |

## 2. 输出记录（TDS51、TDS53）

`TSOut.Out.explain` 对一个问题与一个评价对象算出记录。覆盖范围：EF-D1。输出记录只为 EF-D1 计算；EF-PAIR 没有计算的记录，只有 v0.2 的命题结果。判断是计算出来的，不再只是命题。MSD 是唯一不计算的成员：它保留原生数学语义，但不贡献可计算回答，记录不完整保留它的回答能力；它适用时 MT1 也适用并回答，所以整族判断的正确性不受影响（explain_correct）。v0.2 的 close4_out 证明了 MSD 在 close4 上回答 false；这里记录为 R_PROPOSITIONAL，因为这个回答不是由记录算出的。

| 保持的层次 | 状态 | 依据 |
|---|---|---|
| 整族判断 | KEPT | `TSOut.Out.explain_correct`、`TSOut.Out.explain_iff` |
| MT1 的回答 | KEPT | `TSOut.Out.step_said`、`TSOut.Out.step_complete` |
| MTDB 的回答 | KEPT | `TSOut.Out.step_said`、`TSOut.Out.step_complete` |
| MSD 的回答 | NOT_KEPT | `TSOut.Out.sd_not_kept` |
| MTDA 的回答 | KEPT | `TSOut.Out.step_said`、`TSOut.Out.step_complete` |

| 字段 | 内容 |
|---|---|
| `asked` | 问题 |
| `entries` | 每个成员一行：成员、是否适用、状态（回答及其依据，或未决的原因） |
| `applicable` | 适用的成员 |
| `contributing` | 给出回答的成员与回答 |
| `v_exec` | 只由执行级成员（MT1、MTDB、MSD）得到的判断 |
| `v_sys` | 只由系统级成员（MTDA）得到的判断 |
| `v_all` | 整个评价族的判断 |

| 依据 | 成员 | 定理 | 内容 |
|---|---|---|---|
| `B_T1_EXACT` | MT1 | `JCLocal.t1_exact` | T1 观察上的判定与目标等价 |
| `B_TDB_ALIGNED` | MTDB | `TDBeta.aligned_safe` | 对齐的执行两个目标都不发生 |
| `B_TDA_GUARANTEED` | MTDA | `TDAlphaEntry.decideAlpha_sound` | TD-α v1.0 判为 Guaranteed 时两个目标都不发生 |

| 未决原因 | 含义 |
|---|---|
| `R_NO_FACT` | 成员需要的事实没有给出，所以不适用 |
| `R_SILENT` | 成员适用，它的信息不决定答案（MTDB 不对齐；MTDA 没有判为 Guaranteed） |
| `R_PROPOSITIONAL` | 成员的判断是命题，记录不计算它（MSD 对 Q-CROSS） |
| `R_OUTSIDE` | 问题不是这个成员回答的（MSD 对 Q-END） |

| 判断 | v0.2 的结果 |
|---|---|
| `V_NOT_APPLICABLE` | NOT_APPLICABLE |
| `V_NO_ANSWER` | NO_ANSWER |
| `V_ANSWER` | ANSWER |
| `V_CONFLICT` | CONFLICT |

`TSOut.Out.explain_correct`：判断为 V_NOT_APPLICABLE 当且仅当不适用；V_ANSWER b 时整族回答 b；V_NO_ANSWER 时未决；从不是 V_CONFLICT。`TSOut.Out.explain_iff` 是反方向。冲突不可达来自 `TSEval.D1.d1_no_conflict`，不可达的证明保留。每一个 Said 都是成员真正说的话（`TSOut.Out.step_said`）。

## 3. 两个入口（TDS52）

| 入口 | 定义 | 输入 | 检查 | 拒绝 | 分开的依据 | 说明 |
|---|---|---|---|---|---|---|
| ENTRY-EXEC | `TSOut.Out.explain_exec` | 匿名执行 (wr, rd)：两列数字，没有组件身份、案例标识或结果标签 | TSOut.legal_dec（由 TSOut.legalb_spec 判定 JDDomain.Legal） | `TSOut.Out.explain_exec_refuses` | `TSOut.Out.exec_entry_no_sys`、`TSOut.Out.v_exec_no_sys` | 执行入口不接收系统事实，系统判断恒为 V_NOT_APPLICABLE |
| ENTRY-SYS | `TSOut.Out.explain_sys` | 系统 (W, R) 的 TD-α v1.0 证据，以及运行属于该系统的证明 | 由类型保证：SysFact r | — | `TSOut.Out.sys_entry_no_exec`、`TSOut.Out.v_sys_no_rec`、`TSOut.Out.v_sys_only_false` | 系统入口仍需要运行 r：它不需要执行记录证书，但不是不依赖执行对象的评价。只会回答「不能发生」或未决 |

执行判断 `v_exec` 与系统判断 `v_sys` 分别计算：去掉另一类事实，两者都不变（`TSOut.Out.v_exec_no_sys`、`TSOut.Out.v_sys_no_rec`）。两者同时回答时回答相同（`TSOut.Out.exec_sys_consistent`）。

## 4. 完整输出实例（TDS54）

具体实例由 `vm_compute` 在原始输入上算出。检查器把登记的记录写成 Rocq 的形式，与定理陈述比较，并在输入上按 JDDomain 的定义独立重算合法性、Q-CROSS 与 Q-END。

| 实例 | 定理 | 入口 | 输入 | 问题 | 各成员 | v_exec | v_sys | v_all |
|---|---|---|---|---|---|---|---|---|
| OI-1 | `TSOut.Out.out_skip2` | ENTRY-EXEC | `JDDomain.skip2` | CQC | E_T1：true（B_T1_EXACT）；E_TDB：R_SILENT；E_SD：R_PROPOSITIONAL；E_TDA：R_NO_FACT F_SYS，不适用 | V_ANSWER true | V_NOT_APPLICABLE | V_ANSWER true |
| OI-2 | `TSOut.Out.out_skip2_end` | ENTRY-EXEC | `JDDomain.skip2` | CQE | E_T1：false（B_T1_EXACT）；E_TDB：R_SILENT；E_SD：R_OUTSIDE；E_TDA：R_NO_FACT F_SYS，不适用 | V_ANSWER false | V_NOT_APPLICABLE | V_ANSWER false |
| OI-3 | `TSOut.Out.out_close4_end` | ENTRY-EXEC | `JDDomain.close4` | CQE | E_T1：true（B_T1_EXACT）；E_TDB：R_SILENT；E_SD：R_OUTSIDE；E_TDA：R_NO_FACT F_SYS，不适用 | V_ANSWER true | V_NOT_APPLICABLE | V_ANSWER true |
| OI-4 | `TSOut.Out.out_agree` | ENTRY-EXEC | `JDDomain.agree` | CQC | E_T1：false（B_T1_EXACT）；E_TDB：false（B_TDB_ALIGNED）；E_SD：R_PROPOSITIONAL；E_TDA：R_NO_FACT F_SYS，不适用 | V_ANSWER false | V_NOT_APPLICABLE | V_ANSWER false |
| OI-5 | `TSOut.Out.out_split4` | ENTRY-EXEC | `JDDomain.split4` | CQE | E_T1：true（B_T1_EXACT）；E_TDB：R_SILENT；E_SD：R_OUTSIDE；E_TDA：R_NO_FACT F_SYS，不适用 | V_ANSWER true | V_NOT_APPLICABLE | V_ANSWER true |
| OI-6 | `TSOut.Out.out_illegal` | ENTRY-EXEC | wr=[[0, 10]]，rd=[[0, 10, 12]] | CQC | 拒绝：不合法 | — | — | — |
| OI-7 | `TSOut.Out.out_bare` | — | 任意对象，没有事实 | 任意 | E_T1：R_NO_FACT F_REC，不适用；E_TDB：R_NO_FACT F_REC，不适用；E_SD：R_NO_FACT F_REC，不适用；E_TDA：R_NO_FACT F_SYS，不适用 | V_NOT_APPLICABLE | V_NOT_APPLICABLE | V_NOT_APPLICABLE |
| OI-8 | `TSOut.Out.out_system` | ENTRY-SYS | decideAlpha 判为 Guaranteed | 任意 | E_T1：R_NO_FACT F_REC，不适用；E_TDB：R_NO_FACT F_REC，不适用；E_SD：R_NO_FACT F_REC，不适用；E_TDA：false（B_TDA_GUARANTEED） | V_NOT_APPLICABLE | V_ANSWER false | V_ANSWER false |
| OI-9 | `TSOut.Out.out_system_undecided` | ENTRY-SYS | decideAlpha 没有判为 Guaranteed | 任意 | E_T1：R_NO_FACT F_REC，不适用；E_TDB：R_NO_FACT F_REC，不适用；E_SD：R_NO_FACT F_REC，不适用；E_TDA：R_SILENT | V_NOT_APPLICABLE | V_NO_ANSWER | V_NO_ANSWER |

## 5. 事实登记（C6，TDS55）

证据等级取 JD-C-III 第 2 节；OBJECT 是评价对象本身，不是机制事实。

| 等级 | 精确 | 上界 | 下界 | 含义 |
|---|---|---|---|---|
| G-SPEC | NO | CONDITIONAL | NO | 规范依据；上界另需实现符合规范 |
| G-IMPL | CONDITIONAL | CONDITIONAL | CONDITIONAL | 实现符合性证明，在已证明的层次上 |
| G-OBS | NO | NO | YES | 独立观察 |
| G-SAME | NO | NO | NO | 与待解释结论同源 |
| G-ASSUME | NO | NO | NO | 假设；依赖它的判定只能是条件结论 |
| OBJECT | YES | YES | YES | 评价对象本身（ET-VERDICT 的执行），不是机制事实 |

| 编号 | 事实 | 评价族 | 来源 | 版本 | 等级 | 需要的方向 | 用于 | 结论 | 说明 |
|---|---|---|---|---|---|---|---|---|---|
| C6-REC | F-REC | EF-D1 | 提交方给出的匿名执行（ET-VERDICT 的输入），经 TSOut.legal_dec 检查 | JDDomain（D1，冻结） | OBJECT | EXACT | MT1、MTDB 的两个方向的回答 | UNCONDITIONAL | 记录就是被判定的执行，不是关于组件的事实；来源独立性见 C9 的「评价数据」 |
| C6-SYS-W | F-SYS | EF-D1 | AlphaEvidence 的 WritesAll 项（gen_w、rfc_w），由提交方给出 | TD-α v1.0（tag td-alpha-v1.0） | OPEN | UPPER | MTDA 回答「不能发生」需要写方行为的上界 | CONDITIONAL | 证据项是证明，数学上精确；它是对规范（G-SPEC，只给条件上界）还是对实现（G-IMPL）给出的，没有登记。本轮没有任何实际系统的证据 |
| C6-SYS-R | F-SYS | EF-D1 | AlphaEvidence 的 ReadsAllR 项（gen_r、rfc_r）与 InScope 项 | TD-α v1.0（tag td-alpha-v1.0） | OPEN | UPPER | 同上，读方的上界 | CONDITIONAL | 同上 |
| C6-RFC | F-RFC | EF-PAIR | 后端是 RFC 读法 be_spec q，前端写出类在 qw_ok 内 | Spec、ReqFwd（RFC 9112 的形式化） | G-SPEC | UPPER | MPAIR 回答「不能读出前缀之外的内容」需要后端读法的上界 | CONDITIONAL | G-SPEC 给上界只在实现符合规范时成立，所以回答是条件结论：另需后端实现符合 RFC 读法 |
| C6-CL0-BE | F-CL0 | EF-PAIR | 后端偏差 cl0_all，取自 docs/kettle-mapping.md 对 CL.0 的公开描述 | docs/kettle-mapping.md（本仓库） | G-SAME | LOWER | MDEV 回答「可能」需要后端确实这样读（下界） | CONDITIONAL | 这一偏差与要解释的 CL.0 结论来自同一份描述，G-SAME 不能作下界；它也比描述宽（AS-1）。回答只是条件结论 |
| C6-CL0-FE | F-CL0 | EF-PAIR | 前端至少写出 nginx 模型的写出（ngx_front ⊆ front），模型由读源码写成并经差分测试核对 | nginx 1.31.10 proxy 模块（docs/pair-nginx-haproxy.md） | G-OBS | LOWER | MDEV 需要前端至少写出这条请求（下界） | CONDITIONAL | 差分测试是有限次观察，可以作下界；模型本身没有实现符合性证明（IV 的 nginx 语义只覆盖接收请求，不覆盖 proxy 模块的写出，见 TDS58 的 MC-1） |

等级不支持需要的方向时，用到它的回答只能是条件结论（CONDITIONAL）；检查器核对这一点。

## 6. 独立性审计（C9，TDS56）

| 类 | EF-D1 | 依据 | EF-PAIR | 依据 |
|---|---|---|---|---|
| 定义 | CONDITIONAL | 检查器核对：输出记录的 step、成员判定 t1_judge、t1_cross、t1_end、alignedb 的定义体不提到目标 QCross、QEnd、qcrossb、qendb 或 truth，三个文件中没有案例标识。完整的定义闭包审计（--measure）没有做 | REFUTED | 事实 F-CL0 的类型引用 Pair.ngx_front，即被描述组件 nginx 的实现模型，所以定义含被描述组件的实现模型。F-RFC 只引用 RFC 读法与写出类，不含实现模型。适用标签决定回答（TSEval.Pair.prefix_label_decides）本身不是否定的理由：有独立语义依据的严格充分条件也可以唯一决定答案 |
| 参数 | NOT_APPLICABLE | 没有非通用参数：输入是执行本身或 TD-α 的证据 | REFUTED | 偏差 cl0_all 取自描述 CL.0 结论的同一材料（C6-CL0-BE，G-SAME） |
| 研究域 | NOT_APPLICABLE | 共同研究域 D1，不是子域 | REFUTED | 两跳子域与 nginx 模型、CL.0 偏差在设计时已知；v0.2 为得到 HC-05 的见证而选定 F-CL0，是知道结论后的选择 |
| 机制事实 | OPEN | 本轮没有现实组件事实；将来 F-SYS 给出实际系统的证据时适用，证据来源没有登记 | REFUTED | 后端偏差是同源事实（G-SAME），没有独立来源；它不是循环依赖，同源事实也不自动等于循环论证，但第 4.3 节的五项审计没有做，所以不能进入 E |
| 评价数据 | OPEN | 设计时用到的执行都是 JDDomain 中本项目构造的例子；EB 封存材料从未读取。评价材料是否独立由评价方判断 | REFUTED（将来的独立材料：OPEN） | 对已接触的开发材料 REFUTED：设计者读过 docs/kettle-mapping.md、historical-correspondence.json 与 v0.1 的类别对照，HC-05 的解释是在知道结论后构造的；登记为既往接触，不声称盲评。对将来的独立材料 OPEN |

EF-PAIR 各类的依据分开写：

| 类 | 标签决定答案 | 实现模型依赖 | 同源 | 循环 | 既往接触 |
|---|---|---|---|---|---|
| 定义 | HOLDS：标签决定回答，单独不推出不独立 | F-CL0 含 nginx 实现模型 | — | — | — |
| 参数 | — | — | 是：与 CL.0 结论同源 | 否：参数不直接假定后端读出两条请求，这一点由 BodyDev.cl0_backend_smuggles 证明 | 是 |
| 研究域 | — | — | — | — | 是：选择时已知被比较实现的行为 |
| 机制事实 | — | 前端事实依赖 nginx 模型（G-OBS） | 是：后端偏差 | 否 | 是 |
| 评价数据 | — | — | — | — | 是：已接触材料 |

标签决定答案本身不推出不独立；同源也不自动等于循环论证。EF-PAIR 的问题在参数来源、研究域的选择与事实的取得过程，所以它暂时只用于模型内的条件性证明复用，不具备独立历史解释评价资格。

## 7. 模型假设复核（TDS57）

| 编号 | 假设 | 复核前 | 复核后 | 材料 | 材料支持什么 | 条件结论 |
|---|---|---|---|---|---|---|
| AR-1 | AS-1 | OVER_APPROXIMATES | OVER_APPROXIMATES | docs/kettle-mapping.md 第 123 行 | 材料说 CL.0 多发于错误响应、重定向、静态文件，或对 GET/HEAD/OPTIONS 不读内容；这支持「存在某些请求后端不读内容」，不支持「全部请求都不读」 | 若后端在载荷的方法与路径上不读内容，则 HC-05 的见证在模型中成立；cl0_methods、cl0_paths 可以表达这一条件，但 F-CL0 还不接受它们 |
| AR-2 | AS-2 | MODEL_ONLY | MODEL_ONLY | docs/pair-nginx-haproxy.md 第 50 行 | 模型只取默认配置（proxy_http_version 1.1、proxy_pass_request_headers on 等），缓存与 proxy_method 没有建模 | 若 nginx 1.31.10 以默认配置转发，且 proxy 模块的写出包含模型的写出，则前端假设成立；没有实现符合性证明 |
| AR-3 | AS-3 | MATCHED | MATCHED | docs/kettle-mapping.md 第 96 行（Kettle.cl0_needs_a_deviation） | 载荷形状与公开描述一致，并由 Kettle.cl0_needs_a_deviation 说明在 RFC 读法下唯一 | 若载荷是这一形状，则 RFC 读法唯一，偏差是必要的；只对这一个载荷，对一般载荷没有结论 |
| AR-4 | AS-4 | MODEL_ONLY | MODEL_ONLY | docs/pair-nginx-haproxy.md | 材料没有讨论连接复用、超时与多跳对这一见证的影响 | 若一条连接、后端以 strict Profile 读，则见证成立；其他情形 OPEN |

四项假设的状态都没有改变。复核只给出条件结论，不把模型结论推广到实际系统。

## 8. IV 证据适用性审查（TDS58）

已完成 IV 证据适用性审查，尚未建立任何已证明的候选对应关系。

| 来源 | 内容 | 位置 | 版本 |
|---|---|---|---|
| IV-NGX | nginx 实现语义 1.0（接收请求：请求行与头部，调用者 CStep 到 WRun） | main：docs/iv-final.md（IV-F26 接口，IV-F27 版本基线） | nginx 实现语义 1.0 |
| IV-HAP-C1 | HAProxy 3.5.0 增量头部解析的语义（IV121–IV130） | 草稿 PR #571（未合入） | claude/iv-iii-c1-incremental-headers@c78aba9 |
| IV-HAP-C2 | HAProxy 3.5.0 h1_process_demux 的调用者与请求语义 RequestSem（IV131–IV140，HapDemuxSem.demux_sem） | 草稿 PR #578（未合入，基于 #571） | claude/iv-iii-c2-demux@7dd7cb8 |

未合入的材料按分支与提交引用，只作为将来对应的目标，不当作已有成果。

| 编号 | TD-Σ 一侧 | IV 来源 | 状态 | 缺什么 | 补上后 | 使用条件 |
|---|---|---|---|---|---|---|
| MC-1 | EF-PAIR 的前端 Pair.ngx_front（nginx proxy 模块的写出） | IV-NGX | MISSING | IV 的 nginx 语义只覆盖接收请求，不覆盖 proxy 模块的写出；没有从 IV 的运行到 ReqFwd 写出类的对应 | C6-CL0-FE 从 G-OBS 变为条件性 G-IMPL | IV-F26 的五项使用条件，尤其 JRun、WRun 是过近似、结果不唯一（N8u2） |
| MC-2 | EF-PAIR 后端 be_spec q（F-RFC） | IV-NGX | MISSING | 没有定理说 nginx 作为后端接受的请求按 Spec.Req 读出；WRun 只到头部循环结束为止 | C6-RFC 对 nginx 后端由 G-SPEC 变为条件性 G-IMPL | 同上；正文与关闭判定之后的顺序靠阅读 |
| MC-3 | EF-PAIR 后端 be_spec q（F-RFC） | IV-HAP-C2 | MISSING | RequestSem 是 HAProxy 自己的请求语义，没有到 Spec.Req 或 Exec 读法的精化；PR 未合入 | HAProxy 作为后端时 C6-RFC 的条件性 G-IMPL | H8k1、H8k2、H8k4、H8k5、H8k8 等可信前提；只在 PR 合入后可以引用为已有成果 |
| MC-4 | EF-PAIR 后端偏差 be_xspec cl0_all（F-CL0） | IV-NGX、IV-HAP-C2 | NO_SOURCE | IV 没有构建任何忽略 Content-Length 的后端；这一事实在 IV 中没有对应物 | — | — |
| MC-5 | EF-D1 的执行 JDDomain.exec（F-REC 的来源） | IV-NGX、IV-HAP-C2 | MISSING | IV 的运行给出结果与剩余字节，没有映射到 D1 执行的读边界 rd；所以 ET-VERDICT 的输入还不能从实现语义得到 | 执行记录可由组件语义导出，C6-REC 的来源可追溯到实现 | IV-F26：不能由 CallerRun 得出每条流都有结果 |
| MC-6 | EF-D1 的系统证据 AlphaEvidence（F-SYS） | IV-NGX、IV-HAP-C2 | MISSING | 没有从 IV 的语义导出 TD-α 的 WritesAll 或 ReadsAllR 项 | C6-SYS-W、C6-SYS-R 的条件性 G-IMPL | TD-α v1.0 冻结，不改它的契约 |

## 8a. 复用 LR 的模型见证（LE-27）

按用户对 LR 应用性评审的裁决，复用 LR 在成员 Profile 空间内建立的三项见证。每一项是同一成员的两个 Profile，只差一个参数：一个由成员的安全定理给出安全，另一个被见证否定。

| 类别 | 成员 | v0.2 | v0.3 | 安全定理 | 否定 | 成对定理 | 原见证 | 区别 | 解释目标 |
|---|---|---|---|---|---|---|---|---|---|
| HC-04 | MH2 | GUARANTEE_ONLY | MODEL_EXPLANATION | `TSCand.h2_safe` | `LRSigma.h2_refuted` | `LRSigma.h2_pair` | `H2Trans.ex_cl_verbatim_smuggles` | 翻译方式：t_base（按数据长度写 Content-Length）安全，t_verbatim（照抄收到的 content-length）不安全 | 在模型中，照抄 content-length 的 HTTP/2 到 HTTP/1 翻译让后端读出第二条请求 |
| HC-07 | MTIME | GUARANTEE_ONLY | MODEL_EXPLANATION | `TSCand.time_safe` | `LRSigma.time_refuted` | `LRSigma.time_pair` | `ExpectTiming.expect_skip_smuggles` | 服务器动作：SFinalRead（早答后读完内容）安全，SFinalSkip（早答后跳过内容）不安全 | 在模型中，服务器早答后跳过内容，内容里的请求被读成下一条请求 |
| HC-10 | MBRW | GUARANTEE_ONLY | MODEL_EXPLANATION | `TSCand.brw_safe` | `LRSigma.brw_refuted` | `LRSigma.brw_pair` | `Browser.csd_smuggles` | 后端偏差的方法集合：[] 安全，[POST]（对 POST 不读内容）不安全 | 在模型中，浏览器发出 no-cors POST，后端不读其内容，内容被读成下一条请求 |

版本：PR #579（claude/lr-sigma-review@541412b，LR-F36–F38 之后的版本；本分支已合并该提交）。边界：只在模型内：不表示已有现实实现对应、已解释整个历史类别或已通过独立评价；历史解释等级仍需独立证据。三个成员都不在评价族，输出记录不能回答这三类问题；评价接口与解释能力是否保持（LR-F37 的第三层）没有验证。

LR 建议的裁决：

| 编号 | 状态 | 内容 | 来源 |
|---|---|---|---|
| LE-21 | ADOPTED | 八步检查用于实际发生的压缩，不作为构建候选的前置条件 | LR-IV-A（docs/lr-v7.md） |
| LE-22 | ADOPTED | 允许未来事实所需信息保留在局部扩展 | 同上 |
| LE-23 | ADOPTED | 删除理论时须保持判断（LR-F33） | 同上，修订后采纳 |
| LE-24 | ADOPTED | Strong 提升必须排除竞争解释被误删 | 同上 |
| LE-27 | ADOPTED | 复用三项模型见证，重新评估 HC-04、HC-07、HC-10 的模型解释等级；本轮已做（reevaluation） | LR-IV-A 的应用（PR #579），用户采纳并要求优先执行 |
| LE-28 | ADOPTED_REVISED | 四组区分（MBRW 的方法集合、MTIME 的服务器动作、MH2 的翻译方式、MDEV 的偏差）不能被完全遗忘；保留在公共核心、派生属性还是局部扩展由 TD 决定 | 同上，修订后采纳（LR-F36） |
| LE-29 | ADOPTED | 恒真判断不能作为解释信息等价的依据 | 同上 |
| LE-30 | PARTIAL | 接受 MPAIR 与 MDEV 的语义对应；不删除成员，等待评价接口保持检查（LR-F37） | 同上，部分采纳 |

## 9. 复杂度（C7，TDS59）与提交草案

| 维度 | 状态 | 方法 | 值 |
|---|---|---|---|
| 描述 | MEASURED | TSCand.v 中 Definition、Fixpoint、Inductive、Record 的个数（只数本文件，不含依赖） | 21 |
| 观察 | PARTIAL | EF-D1 每个成员观察的组成 | MT1、MTDB：(wr, marks rd) 两列；MSD：sd_hop；MTDA：五项证据。信息损失没有度量 |
| 组合 | MEASURED | 组合算子 TSOut.Out.combine 的分支数（if 一支加 match 的各支）；输出接口的规模另记在 note | 5（TSOut.v 共有 24 个 Definition、Fixpoint、Inductive、Record，这是输出接口的规模，不是组合算子的复杂度） |
| 域识别 | MEASURED | 适用关系与合法性检查的代价 | 适用关系只看两项事实是否给出，常数时间；legalb 检查两条链（O(m+n)）并对每个读比较一次 wend（O(n·m)，m、n 是写与读的个数），共 O(m+n+mn)；自然数比较按单位代价 |
| 判定 | PARTIAL | 每个成员判定的代价 | MT1：t1_cross、t1_end 为 O(|rd|·|wr|)；MTDB：alignedb 为 O(|rd|·|wr|)；MTDA：decideAlpha 在给定证据上常数时间；MSD 不计算。证据的获得不计 |
| 证明 | MEASURED | TSEval.v 与 TSOut.v 中 Theorem、Lemma、Corollary 的个数 | 65 |

计数由检查器在当前文件上重算。

`TD-SIGMA-0.3-DRAFT`，状态 DRAFT，层次 系统层。TI-01 的 system 字段：

| 项 | 状态 | 依据 | 内容 |
|---|---|---|---|
| `semantics` | PARTIAL | `TSOut.Out.explain_sys`、`TSOut.Out.v_sys_only_false` | 这是依赖运行的系统证据入口：输入是一个给定运行 r、系统 (W, R) 的 TD-α v1.0 证据与 r 属于该系统的证明；输出 V_ANSWER false（不能发生）或 V_NO_ANSWER（未决），不会回答「能发生」。不依赖执行对象的原生系统评价入口 OPEN |
| `target_relation` | PROVED | `TSOut.Out.explain_correct`、`TSOut.Out.sys_answer_all`、`TSEval.D1.d1_answer` | 有依据：系统判断给出「不能发生」时为真。不保证不漏：没有判为 Guaranteed 时未决 |
| `consistency` | PROVED | `TSOut.Out.exec_sys_consistent`、`TSOut.Out.exec_answer_all`、`TSOut.Out.exec_without_sys` | EF-D1 同时有执行级与系统级接口。两者都给出确定回答时回答相同，且都等于整族的回答（exec_sys_consistent）；没有证明 v_exec = v_sys：执行级可以回答而系统级未决（exec_without_sys）。EF-PAIR 没有执行级接口，它的 CQ-PREFIX 不与 Q-CROSS、Q-END 合并；哪些评价指标因此不适用没有登记（OPEN） |

| 字段 | 内容 | 状态 |
|---|---|---|
| C1 | 12 个成员的 Profile 类型（TSCand.P）；描述维度见 C7 | PARTIAL |
| C2 | 执行入口的匿名执行，系统入口的 TD-α 证据（TSOut）；EF-PAIR 的事实 | PARTIAL |
| C3 | 成员内 sys_i；跨成员组合不定义 | PARTIAL |
| C4 | EF-D1 的输出记录的判断等于 TSEval 的结果（TSOut.Out.explain_correct）；EF-PAIR 没有计算的记录 | PARTIAL |
| C5 | EF-D1 在 D1 上；EF-PAIR 是子域，研究域独立性 REFUTED | PARTIAL |
| C6 | 六项事实登记了来源、版本、等级与方向；F-SYS 的等级 OPEN，EF-PAIR 的回答都是条件结论 | PARTIAL |
| C7 | 六维中四维有可重算的度量，观察与判定部分登记 | PARTIAL |
| C8 | 输出记录已实现（TSOut.Out.explain），五项输出中判断、用到的事实、适用域可以由记录读出；与独立结论比对的项目、解释的证据类别没有实现 | PARTIAL |
| C9 | 五类逐族审计：EF-D1 一类 CONDITIONAL、两类 NOT_APPLICABLE、两类 OPEN；EF-PAIR 五类 REFUTED | PARTIAL |
| C10 | 反例：TSCand.dev_refuted、JDCarrier.sd_verdict_not_end、TSEval.D1.d1_facts_not_decide；限制见本报告 | PARTIAL |

JDC 第 4 节的五项输出：

| 项 | 状态 | 依据 | 内容 |
|---|---|---|---|
| 判断 | IMPLEMENTED | `TSOut.Out.explain` | v_all，以及分开的 v_exec、v_sys |
| 用到的事实及其证据等级 | PARTIAL | `TSOut.Out.explain` | 记录给出每个成员用到哪项事实（R_NO_FACT 指出缺哪项）；证据等级在 C6 登记，记录本身不带等级 |
| 适用域 | IMPLEMENTED | `TSOut.Out.explain` | applicable 与每行的 applies |
| 与独立结论比对的项目 | DESCRIBED | — | 没有实现 |
| 解释的证据类别 | DESCRIBED | — | 没有实现；EF-PAIR 的回答按 C6 都是条件结论 |

## 10. 下一步

- 为 MBRW、MTIME、MH2 写出到共同问题的对应，使三项模型解释进入评价族（检查评价接口是否保持，LR-F37）。
- 定义去标识化执行记录到 JDDomain.exec 的对应（ET-VERDICT）。
- 为 MSD 写出在 SD 载体上的判定，或从评价族中去掉它。
- F-CL0 改为接受 cl0_methods、cl0_paths，收窄 AS-1。
- 在 IV 成果合入后证明 MC-2 或 MC-5 之一。
- EF-PAIR 的事实改为不含答案的组件描述，再做独立性审计。

## 11. 局限

- MSD 的判断不计算；它适用时 MT1 也回答，所以判断不受影响，但记录里没有 MSD 的回答。
- 系统入口仍需要运行；没有完全脱离执行对象的系统评价。
- EF-PAIR 的独立性五类都被否定，F-CL0 是同源事实；EF-PAIR 的回答只能作条件结论。
- IV 的组件语义与 TD-Σ 的事实之间没有一条已证的对应；IV-HAP-C1、IV-HAP-C2 还没有合入。
- 复杂度只数本文件的定义与定理，不含依赖的闭包。
- LE-27 的三项见证来自未合入的 PR #579；它们只说明模型解释，三个成员还没有评价接口。

## 12. 复现

```sh
make check-td-sigma
dune build theories/TSOut.vo
```
