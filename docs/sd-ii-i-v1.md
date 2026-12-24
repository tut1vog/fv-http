# SD-II-I：授权结果与检查义务，R6 候选（SD286–SD295，首轮草稿）

SD-II-H 复核（版本 80aea6f）确认了授权许可与实际检查可以分离（`SHAuth.AuthDelChk` ⇒ `SHAuth.AuthDel`，反之不成立）。本轮的问题是：

> 一个请求符合所有授权策略，但系统没有实际执行应当执行的检查，是否构成独立安全保证的违反？

交付目标是一个能够进入 HTTP/1.1 联合安全性质的 R6 候选。本轮不扩展通用授权理论，不引入新的评价框架。

定义与证明：`theories/SIChk.v`。登记：`evidence/sd-ii-i/duty.json`；检查：`make check-sd-ii-i`。

**基线。** 本分支叠在 PR #644（SD-II-H）之上。首轮草稿，判断由实施 agent 一人作出，没有第二人复核。除联合运行 `u0` 外，执行都是视图见证。没有在任何实现或真实环境中复现任何行为。

## 0. 结论

1. **两项独立陈述（SD286）。** 授权结果正确性：`SHAuth.AuthCum` 或 `SHAuth.AuthDel`，与 `SHAuth.RespCover` 一起使用。检查义务 `CheckDuty Must`：策略指定组件 `k` 必须为目的 `q` 检查（`Must q k`，与 `Resp` 一样由策略给出）时，在每个有效、被处理、有义务的对象的路上，`k` 对这个对象做过一次通过的 `q` 检查。
2. **是独立违反（SD288、SD290）。** `result_without_checks`：前端负责，它的限制在被处理对象上成立，但没有任何检查。`AuthCum`、`RespCoverL`、`AuthDelChk` 都成立；前端必须检查时 `CheckDuty` 不成立；没有强制检查时 `CheckDuty` 成立。`duty_violation`：遗漏一次强制检查就违反 `CheckDuty`，与授权结果无关。回答是：在策略把检查定为强制的前提下，是；它违反的是检查义务，不是授权结果。哪些检查强制由 `Must` 决定，不由执行决定。
3. **各性质保证什么（SD287）。** `Covered`：每项义务路上有检查，不说检查的守卫在最终对象上成立。`Backed`：有一次检查的守卫在最终对象上成立；`Backed` ⇒ `Covered`（`backed_covered`），反之不成立（`covered_not_backed`）。`AuthDelChk`：每个负责组件的限制成立，或一个被委托者检查过；它不要求任何检查（`delchk_not_covered`：没有负责组件时它平凡成立）。
4. **原责任组件自己的检查（SD289）。** `AuthDelChk` 在负责组件自己的限制成立时不要求它检查（`own_unchecked`）。`AuthChk2` 把这一分支也改为“检查过且限制成立”；`AuthChk2` ⇒ `AuthDelChk`（`chk2_delchk`）。
5. **与决定条款的联系（SD290）。** `Must` 与 `Resp` 相同时，`CheckDuty` 正是 `SHAuth.live_deleg_pair` 需要的覆盖：`CheckDuty` ∧ `R3dec_live` ∧ 守卫可靠 ∧ `RenewDeleg` ⇒ `AuthDelChk`（`duty_live_delchk`）。`CheckDuty` ∧ `R3dec_strict` ∧ 守卫可靠 ⇒ `AuthChk2`（`duty_strict_chk2`）。
6. **无需重复检查的正常对照（SD291、SD292）。** SD-II-D 的联合运行 `u0`：前端检查它写出的 GET，后端读取处理，不再检查。只要求前端检查时 `CheckDuty` 成立（`u0_one_check`）；要求后端也检查时不成立（`u0_no_repeat`）。重复检查是策略的选择。
7. **来源有效性（SD293）。** `SrcWF`：每条来源边指向一个存在的消息。在它之下，`RespCover` 的责任见证是有效消息（`cover_live`，经 `anc_start_live`）。联合运行满足 `SrcWF`（`hx_wf`，经 `H1Joint.back_le`）。来源不良构时责任见证可以不是消息（`cover_bad_src`）。
8. **R6 候选（SD295）。** `R6c Must Deleg` := `RespCoverL` ∧ `CheckDuty Must` ∧ `AuthDel Deleg`（`r6c_parts` 给出它的三部分）。`u0` 上，前端负责、只有前端必须检查、累积授权、无委托时 `R6c` 成立（`u0_r6c`）。`H1Integrity` 原来的 R6（前端对每个目的 `Gated`）是“前端对每个目的都强制”的 `CheckDuty`（`gated_duty`）。

## 1. 定义

| 名称 | 内容 |
| --- | --- |
| `CheckDuty Must` | 有效被处理对象上的每项义务，路上每个 `Must` 组件都检查过 |
| `AuthChk2 Deleg` | 每个负责组件检查过且限制成立，或一个被委托、负责、检查过的后续组件的限制成立 |
| `SrcWF` | `src m j' j` 且 `j' < msgs (S m)` ⇒ `j < msgs m` |
| `RespCoverL` | `RespCover`，且责任见证是有效消息 |
| `R6c Must Deleg` | `RespCoverL` ∧ `CheckDuty Must` ∧ `AuthDel Deleg` |

`CheckDuty` 与 `R6c` 的定义中没有 `R3sem`、`allowed`、`p_st`、`R3dec_live`、`R3dec_strict` 或 `Gated`；检查脚本核对这一点。

## 2. 定理

| 定理 | 内容 | 性质 |
| --- | --- | --- |
| `duty_violation` | SD290：遗漏强制检查 ⇒ ¬`CheckDuty` | 一般 |
| `duty_live_delchk` | SD290：`CheckDuty`（`Must` = `Resp`）∧ `R3dec_live` ∧ 守卫可靠 ∧ `RenewDeleg` ⇒ `AuthDelChk` | 一般 |
| `duty_strict_chk2` | SD290：`CheckDuty` ∧ `R3dec_strict` ∧ 守卫可靠 ⇒ `AuthChk2` | 一般 |
| `backed_covered` | SD287：`Backed` ⇒ `Covered` | 一般 |
| `chk2_delchk` | SD289：`AuthChk2` ⇒ `AuthDelChk` | 一般 |
| `anc_start_live`、`cover_live` | SD293：`SrcWF` 下来源是有效消息；`RespCover` ⇒ `RespCoverL` | 一般 |
| `hx_wf` | SD293：联合运行满足 `SrcWF` | 一般（联合运行） |
| `gated_duty` | SD295：前端对每个目的 `Gated` ⇒ 前端强制的 `CheckDuty` | 一般 |
| `r6c_parts` | SD295：`R6c` ⇒ `RespCover` ∧ `CheckDuty` ∧ `AuthDel` | 一般 |
| `covered_not_backed` | SD287：`Covered` ∧ ¬`Backed` | HTTP 视图见证 |
| `delchk_not_covered` | SD287：`AuthDelChk` ∧ ¬`Covered` | HTTP 视图见证 |
| `result_without_checks` | SD288：授权结果成立，强制检查未执行 | HTTP 视图见证 |
| `own_unchecked` | SD289：`AuthDelChk` ∧ ¬`AuthChk2` | HTTP 视图见证 |
| `u0_one_check`、`u0_no_repeat` | SD291、SD292：`u0` 上只要求前端检查时 `CheckDuty` 成立，要求后端重复时不成立 | 联合运行实例 |
| `u0_r6c` | SD295：`u0` 上 `R6c` 成立 | 联合运行实例 |
| `cover_bad_src` | SD293：`RespCover` ∧ ¬`SrcWF` | 抽象见证 |

## 3. R6 各项违反的安全含义（SD294）

| 违反 | 独立含义 | 依据 |
| --- | --- | --- |
| ¬`RespCoverL` | 某项义务没有任何负责组件：策略没有为它指定责任，授权结果对它无意义 | `SHAuth.resp_empty` |
| ¬`CheckDuty` | 一个强制检查没有执行，即使对象恰好被授权 | `duty_violation`、`result_without_checks` |
| ¬`AuthDel`（或 ¬`AuthCum`） | 最终对象不满足负责组件的限制，也没有合法委托者授权 | `SHAuth.lost_cum_violation`、`SHAuth.lost_del_violation` |
| ¬`Gated`（原 R6） | 前端有一个目的没有为每个转发的请求检查；只有该目的对每个请求都强制时才是违反 | `gated_duty`、`SFAuth.auth_not_gated` |
| ¬`R3dec_live` | 旧决定失效；只在累积授权且限制完备、或没有委托时推出授权违反 | SD-II-H 第 0 节 |

## 4. 可复用引理登记

`SHAuth.h1_live`：$H1Exec(u)\land R3int(P_1,e)\Rightarrow R3dec_{\mathrm{live}}(P_1,e)$。适用范围：SD-II-D 的 HTTP/1.1 联合执行（`H1Joint.hxe`），组件之间是恒等步骤 `HIHttp.hid`；不覆盖有语义改写的执行。它不需要 `Covered` 作为前提。登记在 `evidence/sd-ii-i/duty.json` 的 `reusable_lemmas` 中，供 HS 研究线恢复时引用。

## 5. 局限与 SD295 建议

SD295 记为部分完成：以下是实施者的建议，裁决留给评审。

- **保留** `CheckDuty Must` 作为 R6 的检查义务部分，`Must` 由策略给出；原来的全局 `Gated` 是它在“前端对每个目的强制”时的特例，不再作为通用要求。
- **保留** 授权结果部分为 `AuthDel`（无委托时即 `AuthCum`），与 `RespCoverL` 一起使用。
- **拆分** “原责任组件自己是否必须检查”：需要时用 `AuthChk2`，或把该组件列入 `Must`；`AuthChk2` 与 `CheckDuty`（`Must` ⊇ `Resp`）∧ `AuthDel` 的关系没有证明。
- **放弃** 把 `R3dec_live` 作为 R6 的组成部分：它在 `duty_live_delchk` 中是推出授权结果的一个充分条件。
- `R6c` 用的是 `AuthDel`，没有要求被委托者实际检查；如果委托必须伴随检查，应把被委托者列入 `Must`，或改用 `AuthDelChk`。
- `ExposedF` 的多跳限制与 `RenewDeleg` 偏强（SD-II-H 复核记下的边界）仍未处理。
- `Must`、`Resp`、`AllowK`、`Deleg` 都是策略的输入，是否与真实部署一致不在本轮。
