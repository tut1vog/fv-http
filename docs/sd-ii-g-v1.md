# SD-II-G：R3 违反的可靠性（SD261–SD275，第二轮草稿）

SD-II-F 闭合时的裁决（版本 3ae67f3 复核）把下一步定为 R3 的违反可靠性：

$$\neg R3sem(e)\Rightarrow\neg S_{\mathrm{semantic}}(e)\;?$$

首轮（SD261–SD265，版本 ab3e882）评审为有条件通过，提出 SDII-F38–F43，并批准第二轮 SD266–SD275。第二轮的问题是：

$$\neg DecPreserve(e)\Rightarrow\neg S_{\mathrm{decision}}(e)\;?\qquad \neg R3dec_{\mathrm{live}}(e)\Rightarrow\neg S_{\mathrm{authorization}}(e)\;?$$

定义与证明：`theories/SGSem.v`。登记：`evidence/sd-ii-g/semantic.json`；检查：`make check-sd-ii-g`。

**基线。** 本分支在 main 上（SD-II-F 已合入）。判断由实施 agent 一人作出，没有第二人复核。所有执行都是两个组件、一个消息的视图见证（见第 5 节），没有在任何实现或真实环境中复现任何行为。SD 1.0 与 HISem 的定义没有修改。

## 0. 结论

1. **命题 G 的回答限定为（F38）：全面语义一致性不是当前已建模的检查输入保持性质的必要条件**（`sem_not_needed`：¬`R3sem` ∧ `DecPreserve` ∧ `R3int` ∧ `R3dec_strict`）。这没有证明全面语义一致性对 HTTP 安全不必要：`DecPreserve` 不覆盖未建模的决定（路由、缓存资源身份、字段可信来源）和应当执行却没有执行的检查。
2. **`DecPreserve` 比决定有效性强（F40，SD266）。** 情形 B（检查输入不同、结果相同）有正式见证：`http_pct_kept`（前端 `/a%3Fb`、后端 `/a?b`，规范路径 `/a` 同样不是 `/admin`）与 `rewrite_kept`（被授予 `HPath` 的网关把 `/app/x` 改写为 `/x`）。两者都有 ¬`DecPreserve` ∧ `R3int` ∧ `R3dec_strict` ∧ `AuthOK`。
3. **¬`DecPreserve` ⇒ ¬授权保证不成立（SD269）**，同一组见证。**条件性成立：** 守卫固定其读取的方面（`Pinned`，身份型要求）且接受全部被授权对象时，被处理对象在读取方面上与被检查视图不同就违反授权保证（`pinned_auth_violation`，一般）；这时 `R3int` ∧ `R3dec_live` ⇒ `DecPreserve`（`pinned_live_dec`），两者等价。见证 `http_pct_pinned`。
4. **授权保证（SD268）与 `R3dec_live`（SD270）。** `AuthOK` 从安全策略（`Need`、`Allow`）和被处理对象出发陈述，不提检查。`R3dec_live` ∧ `Covered`（每个适用目的在路上被检查过）⇒ `Backed`（`live_backed`）；`GuardSound` ∧ `Backed` ⇒ `AuthOK`（`backed_auth`）。在 SD-II-D 的联合运行上，`R3dec_live` ∧ 前端覆盖所需检查 ∧ 后端不检查 ⇒ `SFAuth.AuthSafe`（`live_authsafe`）；反方向不成立，`R3dec_live` 也计入没有目的要求的检查（`backed_not_live`）。
5. **`relevant_violation` 是定义的直接推论（F39）**，不建立独立的安全后果；独立后果只在第 3 条的条件下证明。
6. **`p_dom` 是声明的充分依赖集合（F41，SD267）。** `Reads` 要求它足以决定守卫，不要求每个方面必要（`reads_mono`）。同一守卫、同一执行，加入 `x-user` 字段的依赖集合使 `DecPreserve` 从成立变为不成立（`dom_redundant`）；空集不充分（`reads_underreport`）：`R3int` 排除漏报，不排除冗余。

## 1. 独立标准

**`DecPreserve`（SD261，检查输入保持）：**

$$\mathrm{DecPreserve}\iff\forall\ \mathrm{chk}(k,i,v,q),\ \forall (m,j)\ \text{下游且被依赖},\ \bigl(\forall x\in p\_dom(q,k),\ nf_x(\mathrm{view}_{m,j})=nf_x(v)\bigr)\lor \mathrm{Superseded}(k,i,q,m,j)$$

**`AuthOK`（SD268，授权保证）：** 策略给出 `Need q m j`（目的 `q` 适用于组件 `m` 的消息 `j`）和 `Allow q`（目的 `q` 授权的对象），两者都随策略给出，不从检查记录读出。

$$\mathrm{AuthOK}\iff\forall (m,j)\ \text{被处理（used）},\ \forall q,\ Need(q,m,j)\Rightarrow Allow(q,\mathrm{view}_{m,j})$$

它不提检查、`p_dom` 或步骤；检查脚本核对两个定义中没有 `R3sem`、`allowed`、`p_st` 或 `R3`。

辅助概念：`Covered`（每个适用目的在路上被检查过）、`Backed`（某个这样的检查的守卫在被处理对象上成立，即 `SFAuth.AuthSafe` 的形状）、`GuardSound`（通过守卫即被授权）、`Pinned`（同时通过守卫的两个视图在守卫读取的方面上相同）。

## 2. 定理

| 定理 | 内容 | 性质 |
| --- | --- | --- |
| `sem_not_needed` | SD262：¬`R3sem` ∧ `DecPreserve` ∧ `R3int` ∧ `R3dec_strict` | 见证（情形 A） |
| `relevant_violation` | SD263：检查读取的方面上的分歧（被依赖、未被重新检查）⇒ ¬`DecPreserve` | 一般；定义的直接推论 |
| `target_differs` | ¬`R3sem` ∧ ¬`DecPreserve` ∧ `R3int` ∧ ¬`R3dec_strict` | 见证（情形 C） |
| `sem_dec_preserve` | SD264（F42）：`Authorized` ∧ `R3sem` ∧ `R3int` ∧ 检查到后代之间 `Untouched` ⇒ `DecPreserve` | 一般 |
| `sem_dec_preserve_live` | 同上，被依赖的后代上 `Untouched` 或 `Superseded` | 一般 |
| `dec_preserve_live` | `R3int` ∧ `DecPreserve` ⇒ `R3dec_live` | 一般 |
| `pinned_live_dec` | SD271：`R3int` ∧ `Pinned` ∧ `R3dec_live` ⇒ `DecPreserve` | 一般 |
| `live_backed` | SD270：`R3dec_live` ∧ `Covered` ⇒ `Backed` | 一般 |
| `backed_auth` | `GuardSound` ∧ `Backed` ⇒ `AuthOK` | 一般 |
| `pinned_auth_violation` | SD269：`R3int` ∧ `Pinned` ∧ 守卫接受全部被授权对象 ∧ 被处理对象在读取方面上不同 ⇒ ¬`AuthOK` | 一般，条件性 |
| `reads_mono` | F41：`Reads` 对依赖集合向上封闭 | 一般 |
| `live_authsafe` | SD270：联合运行上 `R3dec_live` ∧ 前端覆盖 ∧ 后端不检查 ⇒ `SFAuth.AuthSafe` | 一般（联合运行） |
| `backed_not_live` | `Backed`（`Need` 为空）∧ ¬`R3dec_live` | 见证 |
| `http_field_only` | SD265：未检查的字段不同：¬`R3sem` ∧ `DecPreserve` ∧ `R3int` | HTTP 视图见证 |
| `http_pct_path` | SD265：`/a%3Fb` 对 `/a?b`：¬`R3sem` ∧ ¬`DecPreserve` ∧ `R3int` | HTTP 视图见证 |
| `http_bytes_only` | SD265：`/%7Ea` 对 `/~a`：字节不同，`R3sem` ∧ `DecPreserve` ∧ `R3int` | HTTP 视图见证（情形 A） |
| `http_pct_kept` | SD266：同 `http_pct_path` 的执行，另有 `R3dec_strict` ∧ `R3dec_live` ∧ `AuthOK` | HTTP 视图见证（情形 B） |
| `rewrite_kept` | SD272：授权的改写，不重新检查：`Authorized` ∧ `R3sem` ∧ `R3int` ∧ ¬`DecPreserve` ∧ `R3dec_strict` ∧ `AuthOK` | HTTP 视图见证（情形 B） |
| `http_pct_admin` | `/admin%3Fx` 对 `/admin?x`：¬`DecPreserve` ∧ `R3int` ∧ ¬`R3dec_strict` ∧ ¬`R3dec_live` ∧ ¬`AuthOK` | HTTP 视图见证（情形 C） |
| `http_pct_pinned` | SD271：身份型守卫，同 `http_pct_kept` 的执行：`Pinned` ∧ `R3int` ∧ ¬`DecPreserve` ∧ ¬`R3dec_live` ∧ ¬`AuthOK` | HTTP 视图见证 |
| `dom_redundant` | SD267：同守卫同执行，依赖集合 `dp` 下 `DecPreserve` 成立，`dp2` 下不成立，`R3int` 在两者下都成立 | HTTP 视图见证 |
| `reads_underreport` | 空依赖集合不足以决定 `gp` | HTTP 视图事实 |

HTTP 实例的策略：`Ph` 是 `HIHttp.hpol`，恒等步骤 `hid`，守卫 `gp` 是“规范路径不是 /admin”，依赖集合 `dp` 只有 `HPath`；授权保证取 `needh`（组件 1 处理的对象）与 `allowh`（即 `gp`，所以 `GuardSound` 以等式成立）。`Pi` 的守卫 `gi` 是“规范路径等于前端检查的那一条”。`Pr` 用 `HIHttp` 的网关步骤 `prefix_step`。

## 3. 三种情形（F40）

| 情形 | 检查输入 | 检查结果 | 见证 |
| --- | --- | --- | --- |
| A | 相同 | 相同 | `http_bytes_only`、`sem_not_needed`、`http_field_only` |
| B | 不同 | 相同 | `http_pct_kept`、`rewrite_kept` |
| C | 不同 | 不同 | `http_pct_admin`、`target_differs`、`http_pct_pinned` |

情形 B 的两个见证说明 `DecPreserve` 判为违反的执行里，最终处理对象仍满足明确的授权要求。`rewrite_kept` 是带明确授权要求的非平凡正常对照：每一步都被授权、`R3sem` 成立，改写合法，后端不必重新检查。

## 4. 只要求决定有效与必须保持身份（SD271、SD274）

`Pinned` 把两类策略分开。结果型策略（`gp`：一个允许集合，有多个等价类）在情形 B 中保持决定有效，`DecPreserve` 过强。身份型策略（`gi`：允许集合在读取方面上只有一个值）下 `DecPreserve` 与 `R3dec_live` 等价，违反就是授权失效。身份型要求下合法改写需要重新授权，`HIHttp.recheck_safe` 与 `HIHttp.recheck_needed` 是这一对照。

SD274 的历史事实对照只做了下表的初步分类，是判断，没有形式化，状态记为部分完成：

| 对象 | 初步分类 | 依据 |
| --- | --- | --- |
| 请求边界（SD 1.0） | 身份 | 两端必须对同一字节区间作出处理，SD-II-F 的 `consumption_iff` |
| 路径访问控制 | 多数为结果型 | 本轮 `http_pct_kept`、`rewrite_kept` |
| 虚拟主机与路由目标 | 可能为身份型 | 路由决定没有建模为检查，未证明 |
| 缓存键 | 可能为身份型 | 缓存资源身份不在 `DecPreserve` 或 `AuthOK` 的范围内，未证明 |
| 转发者添加的可信字段 | 来源型 | 字段可信来源不是语义方面，本轮没有覆盖 |

## 5. 适用域与可达性（F43、SD273）

本轮所有 HTTP 实例都是 **HTTP 视图见证**：`exh` 与 `HIHttp.gw` 直接给出两个组件的 `fview`。它们说明在这些视图组合上各性质的真假，没有证明这些组合能从给定的 HTTP 写出、读取与转换执行产生。`Ph` 与 `Pi` 声明恒等步骤，所以视图不同的执行不在 SD-II-C 的合规执行域内；`rewrite_kept` 的改写是 `Pr` 声明并授予的步骤，`R3sem` 成立。

| 见证 | 视图来源 | 步骤 | 是否在 SD-II-C 的合规执行域内 | HTTP 可达 |
| --- | --- | --- | --- | --- |
| `http_field_only` | 直接构造 | 恒等 | 否（`R3sem` 不成立） | 未证明 |
| `http_pct_path`、`http_pct_kept`、`http_pct_pinned` | 直接构造 | 恒等 | 否 | 未证明 |
| `http_pct_admin` | 直接构造 | 恒等 | 否 | 未证明 |
| `http_bytes_only` | 直接构造 | 恒等 | `R3sem` 成立 | 未证明 |
| `dom_redundant` | 直接构造（同 `http_field_only`） | 恒等 | 否 | 未证明 |
| `rewrite_kept` | `HIHttp.gw_in`、`gw_out` | `prefix_step`（授予 `HPath`） | `R3sem` 成立 | 未证明 |
| `live_authsafe` | SD-II-D 联合运行 | 恒等 | 一般定理，前提成立时适用 | 由联合运行给出 |

## 6. 定位建议（SD275）

以下是实施者的建议，裁决留给评审：

| 性质 | 建议定位 |
| --- | --- |
| `R3sem` | 全面语义转换正确性，保留；不是检查输入保持或授权保证的必要条件 |
| `R3int` | 检查依据一致性，保留；排除依赖漏报，不排除冗余 |
| `R3dec_strict` | 严格决定有效性，保留 |
| `R3dec_live` | 决定有效性的候选；配合 `Covered` 与 `GuardSound` 推出 `AuthOK` |
| `DecPreserve` | 检查输入保持；对身份型策略与 `R3dec_live` 等价，对结果型策略过强；建议只作为身份型策略的义务 |
| `AuthOK` | 基于最终处理对象的授权保证，候选；依赖策略给出的 `Need` 与 `Allow` |

SD274 与 SD275 记为部分完成：分类与定位都是判断，没有形式化的依据说明哪些 HTTP 对象需要身份保持。

## 7. 整改记录

| 编号 | 处理 |
| --- | --- |
| F38 | 第 0 节第 1 条限定结论，不宣称全面语义一致性对 HTTP 安全不必要 |
| F39 | `relevant_violation` 标为定义的直接推论；独立后果见 `pinned_auth_violation` 及其条件 |
| F40 | 情形 B 的见证 `http_pct_kept`、`rewrite_kept`，第 3 节对照表 |
| F41 | `p_dom` 描述为声明的充分依赖集合；`reads_mono`、`dom_redundant`、`reads_underreport` |
| F42 | `sem_dec_preserve` 的前提改为 `HISem.Untouched`（只约束检查到后代之间的步骤），另加 `sem_dec_preserve_live` |
| F43 | 第 5 节区分 HTTP 视图见证与 HTTP 可达执行 |

## 8. 局限

- `DecPreserve` 与 `AuthOK` 都依赖策略的输入（`p_dom`；`Need` 与 `Allow`）。`AuthOK` 是否就是正确的授权标准，没有证明。
- 只考虑了被记录的检查与被处理对象的授权。路由、缓存资源身份和字段可信来源没有建模。
- 所有 HTTP 实例都是视图见证，HTTP 可达性没有证明。
- `hnf` 本身是否与实现的解析一致不在本轮。
