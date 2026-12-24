# SD-II-I：授权结果与检查义务，R6 候选（SD286–SD295，闭合稿）

SD-II-H 复核（版本 80aea6f）确认了授权许可与实际检查可以分离（`SHAuth.AuthDelChk` ⇒ `SHAuth.AuthDel`，反之不成立）。本轮的问题是：

> 一个请求符合所有授权策略，但系统没有实际执行应当执行的检查，是否构成独立安全保证的违反？

交付目标是一个能够进入 HTTP/1.1 联合安全性质的 R6 候选。本轮不扩展通用授权理论，不引入新的评价框架。

定义与证明：`theories/SIChk.v`。登记：`evidence/sd-ii-i/duty.json`；检查：`make check-sd-ii-i`。

**基线。** 本分支在 main 上（SD-II-H 已合入）。首轮评审（c695943）接受 `R6c` 为 R6 候选 v0.1（第 6 节），F55–F59 在 95ea090 整改（第 7 节），复核通过，SD-II-I 闭合。首轮草稿，判断由实施 agent 一人作出，没有第二人复核。除联合运行 `u0` 外，执行都是视图见证。没有在任何实现或真实环境中复现任何行为。

## 0. 结论

1. **两项独立陈述（SD286）。** 授权结果正确性：`SHAuth.AuthCum` 或 `SHAuth.AuthDel`，与 `SHAuth.RespCover` 一起使用。检查义务 `CheckDuty Must`：策略指定组件 `k` 必须为目的 `q` 检查（`Must q k`，与 `Resp` 一样由策略给出）时，在每个有效、被处理、有义务的对象的路上，`k` 对这个对象做过一次通过的 `q` 检查。`chk` 是执行中的检查通过记录；记录与组件自身视图及守卫是否一致，仍依赖执行语义或 `R3int`。

   **路径内与必经（F55）。** `CheckDuty` 是路径内强制检查：对象经过该组件时必须检查；强制组件不在对象的来源路径上时它平凡成立。必经检查 `ThroughDuty` 另要求对象从该组件的一个有效消息来，并在那里被检查。`duty_not_through`：组件 1 的消息没有来源，前端强制，`CheckDuty` 成立而 `ThroughDuty` 不成立。联合运行上后端处理的每个对象都经过前端（`SFAuth.anc_read`），前端强制时 `CheckDuty` ⇒ `ThroughDuty`（`hx_through`）；当前联合执行两种都适用，`R6c` 用的是路径内的一种。
2. **是独立违反（SD288、SD290）。** `result_without_checks`：前端负责，它的限制在被处理对象上成立，但没有任何检查。`AuthCum`、`RespCoverL`、`AuthDelChk` 都成立；前端必须检查时 `CheckDuty` 不成立；没有强制检查时 `CheckDuty` 成立。`duty_violation`：遗漏一次强制检查就违反 `CheckDuty`，与授权结果无关。回答是：在策略把检查定为强制的前提下，是；它违反的是检查义务，不是授权结果。哪些检查强制由 `Must` 决定，不由执行决定。
3. **各性质保证什么（SD287）。** `Covered`：每项义务路上有检查，不说检查的守卫在最终对象上成立。`Backed`：有一次检查的守卫在最终对象上成立；`Backed` ⇒ `Covered`（`backed_covered`），反之不成立（`covered_not_backed`）。`AuthDelChk`：每个负责组件的限制成立，或一个被委托者检查过；它不要求任何检查（`delchk_not_covered`：没有负责组件时它平凡成立）。
4. **原责任组件自己的检查（SD289、F56）。** `AuthDelChk` 在负责组件自己的限制成立时不要求它检查（`own_unchecked`）。`AuthChk2` 把这一分支也改为“检查过且限制成立”；`AuthChk2` ⇒ `AuthDelChk`（`chk2_delchk`）。`CheckDuty Must` ∧ (`Resp` ⊆ `Must`) ∧ `AuthDel` ⇒ `AuthChk2`（`duty_del_chk2`，不需要 `R3dec_strict`）；反方向不成立（`chk2_not_duty`）。“组件始终必须检查”（列入 `Must`）与“只有依赖其替代授权时才必须检查”（`AuthDelChk`）不同：`deleg_duty_differ` 中前端检查过且自身限制成立，后端没有检查，`AuthDelChk` 成立，把后端列入 `Must` 的义务不成立。后一类需求用 `AuthDelChk` 表达。
5. **与决定条款的联系（SD290，F59 补全前提）。** `duty_live_delchk`：`CheckDuty Must` ∧ (`Must` ⇔ `Resp`) ∧ `R3dec_live` ∧ 守卫对各组件限制可靠 ∧ 能重新检查的组件负责 ∧ `RenewDeleg` ⇒ `AuthDelChk`。`duty_strict_chk2`：`CheckDuty Must` ∧ (`Resp` ⇒ `Must`) ∧ `R3dec_strict` ∧ 守卫可靠 ⇒ `AuthChk2`。
6. **无需重复检查的正常对照（SD291、SD292）。** SD-II-D 的联合运行 `u0`：前端检查它写出的 GET，后端读取处理，不再检查。只要求前端检查时 `CheckDuty` 成立（`u0_one_check`）；要求后端也检查时不成立（`u0_no_repeat`）。重复检查是策略的选择。
7. **来源有效性（SD293）。** `SrcWF`：每条来源边指向一个存在的消息。在它之下，`RespCover` 的责任见证是有效消息（`cover_live`，经 `anc_start_live`）。联合运行满足 `SrcWF`（`hx_wf`，经 `H1Joint.back_le`）。来源不良构时责任见证可以不是消息（`cover_bad_src`）。
8. **R6 候选（SD295）。** `R6c Must Deleg` := `RespCoverL` ∧ `CheckDuty Must` ∧ `AuthDel Deleg`（`r6c_parts` 给出它的三部分）。`u0` 上，前端负责、只有前端必须检查、累积授权、无委托时 `R6c` 成立（`u0_r6c`）。`gated_duty` 只证明一个方向，并带前提：前端对每个目的 `Gated`、`Must` 只含前端、被处理对象都在组件 0 之后，则 `CheckDuty` 成立（F57）。两者量化范围不同：`Gated` 关注所有严格后继，`CheckDuty` 只关注有效、被处理、有义务的对象。联合运行上，每个目的都适用于后端处理的对象且只在前端强制时，两者等价（`hx_gated_duty`）。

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
| `duty_live_delchk` | SD290：`CheckDuty`（`Must` ⇔ `Resp`）∧ `R3dec_live` ∧ 守卫可靠 ∧ 重新检查者负责 ∧ `RenewDeleg` ⇒ `AuthDelChk` | 一般 |
| `duty_strict_chk2` | SD290：`CheckDuty` ∧ (`Resp` ⇒ `Must`) ∧ `R3dec_strict` ∧ 守卫可靠 ⇒ `AuthChk2` | 一般 |
| `backed_covered` | SD287：`Backed` ⇒ `Covered` | 一般 |
| `chk2_delchk` | SD289：`AuthChk2` ⇒ `AuthDelChk` | 一般 |
| `anc_start_live`、`cover_live` | SD293：`SrcWF` 下来源是有效消息；`RespCover` ⇒ `RespCoverL` | 一般 |
| `hx_wf` | SD293：联合运行满足 `SrcWF` | 一般（联合运行） |
| `gated_duty` | SD295：前端对每个目的 `Gated` ∧ `Must` 只含前端 ∧ 被处理对象在组件 0 之后 ⇒ `CheckDuty`（单向） | 一般 |
| `hx_gated_duty` | F57：联合运行上 (∀q, `Gated` q 0) ⇔ `CheckDuty`（义务适用于后端处理的对象，只在前端强制） | 一般（联合运行） |
| `duty_not_through`、`hx_through` | F55：`CheckDuty` ∧ ¬`ThroughDuty`；联合运行上前端强制时 `CheckDuty` ⇒ `ThroughDuty` | 抽象见证；一般（联合运行） |
| `duty_del_chk2`、`chk2_not_duty` | F56：`CheckDuty` ∧ `Resp` ⊆ `Must` ∧ `AuthDel` ⇒ `AuthChk2`；反方向不成立 | 一般；HTTP 视图见证 |
| `deleg_duty_differ` | F56：`AuthDelChk` ∧ ¬`CheckDuty`（后端列入 `Must`）∧ `CheckDuty`（只有前端） | HTTP 视图见证 |
| `missing_duty`、`noresp_cover`、`unauth_del` | F58：三项违反事实分别推出对应组成部分不成立 | 一般 |
| `duty_iff` | F58：检查记录可判定时 `CheckDuty` ⇔ ¬`MissingCheck` | 一般 |
| `cover_not_live` | F58：指定了负责组件，但来源不是有效消息：`RespCover` ∧ ¬`RespCoverL` | 抽象见证 |
| `r6c_parts` | SD295：`R6c` ⇒ `RespCover` ∧ `CheckDuty` ∧ `AuthDel` | 一般 |
| `covered_not_backed` | SD287：`Covered` ∧ ¬`Backed` | HTTP 视图见证 |
| `delchk_not_covered` | SD287：`AuthDelChk` ∧ ¬`Covered` | HTTP 视图见证 |
| `result_without_checks` | SD288：授权结果成立，强制检查未执行 | HTTP 视图见证 |
| `own_unchecked` | SD289：`AuthDelChk` ∧ ¬`AuthChk2` | HTTP 视图见证 |
| `u0_one_check`、`u0_no_repeat` | SD291、SD292：`u0` 上只要求前端检查时 `CheckDuty` 成立，要求后端重复时不成立 | 联合运行实例 |
| `u0_r6c` | SD295：`u0` 上 `R6c` 成立 | 联合运行实例 |
| `cover_bad_src` | SD293：`RespCover` ∧ ¬`SrcWF` | 抽象见证 |

## 3. R6 各项违反的安全含义（SD294，F58）

| 组成部分 | 违反事实 | 违反事实 ⇒ 不成立 | 不成立 ⇒ 违反事实 |
| --- | --- | --- | --- |
| `RespCoverL` | `NoLiveResp`：某个有效被处理对象的某项义务，路上没有任何有效消息起始的负责组件 | `noresp_cover` | 未证明；需要经典逻辑，或有限执行上的可判定性 |
| `CheckDuty` | `MissingCheck`：某个强制组件在对象路上没有检查 | `missing_duty` | 检查记录可判定时得到 ¬¬`MissingCheck`（`duty_iff`）；提取见证本身需要经典逻辑或有限执行上的搜索 |
| `AuthDel` | `Unauthorized`：某个负责组件的限制在对象上不成立，路上也没有被它委托、负责、限制成立的后续组件 | `unauth_del` | 未证明；同上 |

¬`RespCoverL` 不只表示策略没有指定负责组件，也可能是指定了负责组件，但对象路上的来源不是有效消息（`cover_not_live`）。

| 其他违反 | 独立含义 | 依据 |
| --- | --- | --- |
| ¬`Gated`（原 R6） | 前端有一个目的没有为每个转发的请求检查；只有该目的对每个请求都强制时才是违反 | `gated_duty`、`hx_gated_duty`、`SFAuth.auth_not_gated` |
| ¬`R3dec_live` | 旧决定失效；只在累积授权且限制完备、或没有委托时推出授权违反 | SD-II-H 第 0 节 |

## 4. 可复用引理登记

`SHAuth.h1_live`：$H1Exec(u)\land R3int(P_1,e)\Rightarrow R3dec_{\mathrm{live}}(P_1,e)$。适用范围：SD-II-D 的 HTTP/1.1 联合执行（`H1Joint.hxe`），组件之间是恒等步骤 `HIHttp.hid`；不覆盖有语义改写的执行。它不需要 `Covered` 作为前提。登记在 `evidence/sd-ii-i/duty.json` 的 `reusable_lemmas` 中，供 HS 研究线恢复时引用。同样登记 `SIChk.hx_wf`：$H1Exec(u)\Rightarrow SrcWF(hxe(u))$，即联合执行上来源有效性由协议语义给出，无需额外假设。

## 5. 局限

- `ThroughDuty` 只在联合运行上与 `CheckDuty` 对照过；一般执行上 `R6c` 是否应改用必经检查，由策略决定。
- 违反方向的见证提取（第 3 节）没有引入新公理。
- `ExposedF` 的多跳限制与 `RenewDeleg` 偏强（SD-II-H 复核记下的边界）仍未处理。
- `Must`、`Resp`、`AllowK`、`Deleg` 都是策略的输入，是否与真实部署一致不在本轮。
- `u0` 只是一个联合执行上的成立性结果；整个协议执行域是否满足 R6 留给 HS，真实实现对应留给 IV。

## 6. SD295 裁决（评审 c695943，复核 95ea090 维持）

接受 `R6c` = `RespCoverL` ∧ `CheckDuty Must` ∧ `AuthDel Deleg` 为 R6 候选 v0.1：

| 组成部分 | 独立安全意义 | 裁决 |
| --- | --- | --- |
| `RespCoverL` | 每项适用的授权义务都有有效责任来源 | 保留 |
| `CheckDuty` | 所有适用的强制检查均已执行 | 保留 |
| `AuthDel` | 最终处理对象符合责任及委托策略 | 保留 |

| 性质 | 裁决 |
| --- | --- |
| `AuthCum` | 保留为无委托时的特例 |
| `AuthInd` | 保留为独立授权策略的专门形式 |
| `AuthDelChk` | 保留为要求委托者实际检查的加强版本 |
| `AuthChk2` | 保留为要求授权具有检查依据的加强版本 |
| `Covered`、`Backed` | 保留为中间证明性质 |
| `Gated` | 退出通用 R6，保留既有适用域 |
| `R3dec_live`、`R3dec_strict` | 退出 R6 的定义，保留为条件性证明工具 |

复核记下以下边界，随 R6 v0.1 一起登记，不阻塞合入：违反见证没有全部构造性提取（`duty_iff` 只给出双重否定形式）；`ThroughDuty` 在多来源执行中只要求一个有效且检查过的来源，不能视为所有路径内检查义务都成立；`MissingCheck` 表示缺少检查通过记录，不区分没有执行检查与执行后未通过；协议普遍安全性开放（`u0_r6c` 只是一个非空联合执行上的成立性）。

F55–F59 完成后不再为 R6 单独开设研究阶段；下一阶段 SD-II-J 进入 HTTP/1.1 联合安全性质的收敛。

## 7. 整改记录

| 编号 | 处理 |
| --- | --- |
| F55 | `ThroughDuty`；`duty_not_through`；联合运行上 `hx_through`；第 0 节第 1 条 |
| F56 | `duty_del_chk2`、`chk2_not_duty`、`deleg_duty_differ`；第 0 节第 4 条 |
| F57 | `gated_duty` 表述为单向；联合运行上的受限等价 `hx_gated_duty` |
| F58 | `MissingCheck`、`NoLiveResp`、`Unauthorized` 及 `missing_duty`、`noresp_cover`、`unauth_del`、`duty_iff`、`cover_not_live`；第 3 节 |
| F59 | 第 0 节第 1、5 条补全前提（重新检查者负责、`Resp` ⇒ `Must`、`chk` 记录与视图的一致性依赖 `R3int`）；`duty.json` 同步 |
