# SD-II-H：哪个组件的授权使最终处理合法（SD276–SD285，首轮整改稿）

SD-II-G 最终复核（版本 ab21a4d）发现 `SGSem.backed_nontrivial` 已经回答了原定 SD-II-H 的核心存在性命题：在抽象执行与 HTTP 视图见证上，¬`R3dec_live` ⇏ ¬`AuthOK`。评审据此把 SD-II-H 改为回答：

> 当不同组件拥有不同的安全决策权限时，哪一个组件的授权能够使请求的最终处理合法？

并区分三种授权关系：独立授权（后端具有独立授权即可处理）、累积授权（前端和后端的适用限制必须同时满足）、委托授权（后端只有获得相应委托，才能替代前端决定）。本轮限定在 HTTP 组件之间已经出现的具体安全职责，不建立通用授权理论。

定义与证明：`theories/SHAuth.v`（`AuthOK`、`Covered`、`Backed`、`GuardSound`、`Live` 沿用 `theories/SGSem.v`）。登记：`evidence/sd-ii-h/authorization.json`；检查：`make check-sd-ii-h`。

**基线。** 本分支在 main 上（SD-II-G 已合入）。首轮评审（492dafd）通过研究方向并裁决 SD285（第 6 节），F50–F54 与调整后的 SD283 在本版整改（第 7 节）。首轮草稿，判断由实施 agent 一人作出，没有第二人复核。除联合运行外，HTTP 执行都是视图见证，HTTP 可达性没有证明。没有在任何实现或真实环境中复现任何行为。

## 0. 结论

1. **继承的否定结果（SD276）。** `SGSem.backed_nontrivial`：Covered ∧ Backed ∧ GuardSound ∧ AuthOK ∧ R3int ∧ ¬R3dec_live，有实际被处理对象与授权义务。第二个见证 `decision_lost_auth_kept` 用 `HIHttp` 的网关做被授权的改写（`R3sem` 成立），但它的被处理对象没有检查依据（`decision_lost_not_backed`，F53）：

   | 见证 | AuthOK | R3dec_live | Backed |
   | --- | --- | --- | --- |
   | `backed_nontrivial` | 成立 | 不成立 | 成立 |
   | `decision_lost_auth_kept` | 成立 | 不成立 | 不成立 |

   后者的授权只来自策略（被处理对象恰好在允许集合内），不来自任何检查。两者都是视图见证。
2. **三种授权关系（SD277、SD278）。** 策略给出每个组件对目的 `q` 的责任 `Resp q k`、它的限制 `AllowK q k`，以及委托关系 `Deleg q k k'`。在有效、被处理、有义务的对象上：
   - `AuthInd`：处理它的组件自己的限制成立；
   - `AuthCum`：上游每个负责组件的限制都成立；
   - `AuthDel`：每个这样的限制成立，或者路上一个被它委托、同样负责的后续组件授权了这个对象。

   `AuthCum` ⇒ `AuthDel`（任意委托，`cum_del`）；没有委托时 `AuthDel` ⇒ `AuthCum`（`del_none_cum`）；处理组件负责时 `AuthCum` ⇒ `AuthInd`（`cum_ind`）。`AuthInd` 不用 `Resp`；`SGSem.AuthOK` 是 `AllowK` 不区分组件时的 `AuthInd`（F54）。

   **责任覆盖（F50）。** 没有任何负责组件时 `AuthCum` 与 `AuthDel` 平凡成立：`resp_empty` 中被处理对象是 `/admin`，¬`AuthInd` ∧ `AuthCum` ∧ `AuthDel`。独立条件 `RespCover` 要求每个有效被处理对象上的每项义务路上至少有一个负责组件；它不要求处理组件本身负责（只有前端负责也合法）。在它之下 `AuthCum` 给出至少一个负责组件的限制成立（`cum_cover`）。`AuthCum`、`AuthDel` 作为安全标准时都应与 `RespCover` 一起使用；`cum_ind` 的前提（处理组件负责）蕴含它；`live_deleg`、`live_deleg_pair` 与 `lost_*` 不需要它。
3. **`backed_nontrivial` 在三种关系下（SD279，`backed_three`）。** 前端限制是它的守卫（路径为 `/a%3Fb`），后端限制是“不是 /admin”，两者都负责。独立授权下合法，累积授权下不合法，没有委托的委托授权下不合法，前端委托给后端时合法。同一个执行合法与否取决于策略选哪种关系；“旧决定失效是否违规”不是执行本身的性质。
4. **`p_renews` 与委托（SD280、F51）。** 把委托读作“后续组件有资格重新检查”（`Deleg q k k' := p_renews q k'`，忽略原责任组件）时，`R3dec_live` ∧ 每个负责组件都检查过 ∧ 守卫对各自限制可靠 ∧ 能重新检查的组件负责 ⇒ `AuthDel`（`live_deleg`）。但 `p_renews` 只说后续组件能否替代，不说替代谁：`renews_coarser` 中按重新检查读的 `AuthDel` 成立，按两两委托读的不成立。

   **逐对委托下的可靠性（F51）。** `RenewDeleg`：一个组件只在它之前的每个负责组件都委托给它时才能重新检查。加上这一条，`R3dec_live` 推出逐对委托授权，而且替代者确实做了检查（`live_deleg_pair`，结论是 `AuthDelChk`）。`AuthDel` 只表达“策略允许该组件授权最终对象”；`AuthDelChk` 另要求“该组件实际执行了相应检查”。`AuthDelChk` ⇒ `AuthDel`（`delchk_del`），反之不成立：`deleg_unchecked` 中前端委托给后端、后端的限制在对象上成立，但后端没有检查。委托不默认传递，也不默认允许再委托（第 6 节）。
5. **旧决定失效何时必然违规（SD281）。** 累积授权下，限制完备（被限制允许即通过守卫）时，负责组件的决定在有效被处理对象上失效就违反 `AuthCum`（`lost_cum_violation`）。委托授权下还要求它没有委托给任何组件（`lost_del_violation`）。
6. **合法重新授权（SD282，`renewed_three`）。** `HIHttp.recheck_safe` 的执行：网关把 `/app/x` 改写为 `/x`，后端重新检查。按重新检查读的委托授权下合法；累积授权禁止这次改写，因为 `/x` 不满足前端的 `/app/` 限制；没有委托时也不合法（`renewed_no_deleg`，由 `del_none_cum` 得到）。独立授权下合法。
7. **联合运行（SD283，按评审调整）。** 在恒等传输的联合执行域中，`H1Exec(u)` ∧ `R3int` ⇒ `R3dec_live`（`h1_live`，由 `HIHttp.twohop_r3plus` 与 `HISem.strict_live` 得到）。所以在这个域内保留 `R3int` 而构造 ¬`R3dec_live` 的见证是不可能的。非空正常对照 `auth_control_live`：SD-II-F 的路径授权运行 `u0`，前端检查它写出的 GET，后端读取并处理，义务适用，`R3dec_live`、`AuthOK`、`GuardComplete` 与修正后的 `ExposedF` 同时成立。前端负责时 `SFAuth.AuthSafe` 推出累积授权（`authsafe_cum`、`auth_control_cum`）。具有真实语义改写的联合执行等 HF 提供语义后再研究。
8. **`Exposed` 的适用性（F52）。** 原来的 `Exposed` 要求检查下游每个被依赖的视图都被处理；`anc` 自反、`relied` 包括转发，而 `HIHttp.hx` 中只有后端被处理，所以正常的“前端检查并转发”执行满足不了它，`auth_live` 用不上。`ExposedF` 区分检查点自身（由 `R3int` 与 `Reads` 处理）与其余被依赖视图（必须是有效、被处理、有义务的对象）；`auth_live_f`：`AuthOK` ∧ `GuardComplete` ∧ `R3int` ∧ `ExposedF` ⇒ `R3dec_live`。`auth_control_live` 说明这些前提在正常联合执行上可以同时满足。两组件执行中没有中间转发对象；多跳执行中中间转发对象仍须被处理，这一限制没有去掉。

## 1. 定理

| 定理 | 内容 | 性质 |
| --- | --- | --- |
| `cum_del`、`del_none_cum`、`cum_ind` | SD278：三种关系之间的蕴含 | 一般 |
| `live_renewed` | `R3dec_live` 的展开：决定成立，或路上一个能重新检查的组件重新检查且其守卫成立 | 一般 |
| `live_deleg` | SD280：`R3dec_live` ∧ 负责组件都检查过 ∧ 守卫可靠 ∧ 重新检查者负责 ⇒ `AuthDel`（按重新检查读） | 一般 |
| `lost_cum_violation` | SD281：限制完备 ∧ 负责组件的决定在有效被处理对象上失效 ⇒ ¬`AuthCum` | 一般 |
| `lost_del_violation` | SD281：同上，且该组件没有委托 ⇒ ¬`AuthDel` | 一般 |
| `backed_three` | SD279：`backed_nontrivial` 的执行：`AuthInd` ∧ ¬`AuthCum` ∧ ¬`AuthDel`（无委托）∧ `AuthDel`（前端委托后端） | HTTP 视图见证 |
| `renews_coarser` | SD280：`R3dec_live` ∧ `AuthDel`（按重新检查读）∧ ¬`AuthDel`（两两委托） | 抽象见证（三个组件） |
| `renewed_three` | SD282：`AuthDel`（按重新检查读）∧ ¬`AuthCum` ∧ `AuthInd` | HTTP 视图见证 |
| `authsafe_cum`、`auth_control_cum` | SD283：联合运行上 `AuthSafe` ⇒ `AuthCum`（前端负责） | 一般（联合运行）、实例 |
| `decision_lost_auth_kept` | SD276：被授权的改写，`R3sem` 成立，¬`R3dec_live` ∧ `Covered` ∧ `GuardSound` ∧ `AuthOK` | HTTP 视图见证 |
| `decision_lost_not_backed` | F53：上一条的执行 ¬`Backed` | HTTP 视图见证 |
| `cum_cover`、`resp_empty` | F50：`RespCover` 下 `AuthCum` 给出负责组件的限制；责任为空时 ¬`AuthInd` ∧ `AuthCum` ∧ `AuthDel` ∧ ¬`RespCover` | 一般；HTTP 视图见证 |
| `live_deleg_pair`、`delchk_del` | F51：`R3dec_live` ∧ 覆盖 ∧ 守卫可靠 ∧ `RenewDeleg` ⇒ `AuthDelChk`；`AuthDelChk` ⇒ `AuthDel` | 一般 |
| `deleg_unchecked` | F51：`AuthDel` ∧ ¬`AuthDelChk`（被委托者没有检查） | HTTP 视图见证 |
| `auth_live_f` | F52：`AuthOK` ∧ `GuardComplete` ∧ `R3int` ∧ `ExposedF` ⇒ `R3dec_live` | 一般 |
| `h1_live` | SD283：联合运行上 `H1Exec` ∧ `R3int` ⇒ `R3dec_live` | 一般（联合运行） |
| `auth_control_live` | SD283：`u0` 上前端检查、后端处理，`R3dec_live` ∧ `AuthOK` ∧ `GuardComplete` ∧ `ExposedF` | 联合运行实例 |
| `renewed_no_deleg` | F54：`renewed_three` 的执行在无委托下 ¬`AuthDel` | HTTP 视图见证 |
| `live_violation_auth` | 守卫完备 ∧ 决定在有效被处理对象上失效 ⇒ ¬`AuthOK`；不需要 `Pinned`（对照 `SGSem.pinned_auth_violation`：从 `DecPreserve` 违反出发才需要） | 一般 |
| `auth_live` | `AuthOK` ∧ `GuardComplete` ∧ `Exposed` ⇒ `R3dec_live`；`Exposed` 过强，见 `auth_live_f` | 一般 |
| `not_all_three` | ¬`AuthOK` ⇒ ¬(`R3dec_live` ∧ `Covered` ∧ `GuardSound`) | 一般 |
| `coverage_missing` | `R3dec_live` ∧ `GuardSound` ∧ ¬`Covered` ∧ ¬`AuthOK` | HTTP 视图见证 |
| `complete_not_sound` | `R3dec_live` ∧ `Covered` ∧ `GuardComplete` ∧ ¬`GuardSound` ∧ ¬`AuthOK` | HTTP 视图见证 |
| `renewed_auth` | 重新授权：`R3dec_live` ∧ ¬`R3dec_strict` ∧ `Covered` ∧ `GuardSound` ∧ `AuthOK` | HTTP 视图见证 |
| `pct_admin_covered` | `SGSem.http_pct_admin` 的执行满足 `Covered` | HTTP 视图见证 |
| `authsafe_authok`、`auth_control_authok` | 联合运行上 `AuthSafe` ∧ `GuardSound` ⇒ `AuthOK` | 一般（联合运行）、实例 |

## 2. 组件的安全决策责任（SD277）

`Resp q k` 是策略的输入：它说组件 `k` 对目的 `q` 负责，不从检查记录读出。检查记录只说明一个组件做过检查，责任说明它的限制是否约束最终处理。`backed_three` 与 `renewed_three` 都取“两个组件都负责”；`authsafe_cum` 取“只有前端负责”。

## 3. 三种关系下的已有见证

| 执行 | `AuthInd` | `AuthCum` | `AuthDel`（无委托） | `AuthDel`（委托或重新检查） | `R3dec_live` |
| --- | --- | --- | --- | --- | --- |
| `backed_nontrivial`（`backed_three`） | 成立 | 不成立 | 不成立 | 成立（前端委托后端） | 不成立 |
| `recheck_safe`（`renewed_three`、`renewed_no_deleg`） | 成立 | 不成立 | 不成立 | 成立（按重新检查） | 成立 |
| 三个组件（`renews_coarser`） | 未证明 | 未证明 | 未证明 | 按重新检查成立，两两委托不成立 | 成立 |

`R3dec_live` 与哪种关系对应：在 `live_deleg` 的条件下，它是按重新检查读的委托授权的充分条件；`renews_coarser` 说明这一读法比逐对委托宽。

## 4. 历史事实的授权责任（SD284，条件性历史解释）

只做条件性解释，沿用 SD-II-G 第 4 节的登记，没有新的历史事实。历史材料没有明确授权职责，下表的授权关系都是“若策略如此划分职责”的假设，不推定任何单元的授权关系：

| 单元 | 可能的授权关系 | 说明 |
| --- | --- | --- |
| PH-13 重复 Host | 累积或委托 | 前端按主机选择虚拟主机或缓存键时，后端对主机的另一种理解不应替代前端的选择，除非策略委托 |
| PH-15 路径去掉 @ | 独立或累积 | 若前端的访问规则只是“不是受限资源”，后端独立授权即可；若前端限制必须保留，是累积 |
| PH-16 缓存键与后端路径 | 不是授权关系 | 缓存对象身份是独立于授权的义务，三种关系都不覆盖 |
| PH-24 降级后内容起点 | 不是授权关系 | 字段可信来源是独立义务 |

## 5. 局限与未完成

- SD283 按评审调整为恒等传输域上的肯定结果（`h1_live`、`auth_control_live`）；具有真实语义改写的联合执行等 HF 的语义。
- SD284 是条件性历史解释（第 4 节）。
- `Resp`、`AllowK`、`Deleg` 都是策略的输入；它们是否与真实部署的职责划分一致，不在本轮。
- `ExposedF` 仍要求多跳执行中的中间转发对象被处理。

## 6. SD285 裁决（评审 492dafd）

| 性质 | 裁决 | 定位 |
| --- | --- | --- |
| `AuthOK` | 保留 | 不区分组件权限的简化授权性质 |
| `AuthInd` | 保留 | 最终处理组件拥有独立授权权力的策略 |
| `AuthCum` | 保留 | 各责任组件的限制必须共同满足 |
| `AuthDel` | 优先发展 | 显式责任与逐对委托下的授权标准 |
| `R3dec_live` | 限制适用范围 | 特定重新检查策略下的充分条件 |
| `Backed` | 保留 | 连接实际检查记录与授权结论的中间性质 |
| `p_renews` | 限制适用范围 | 无法区分委托来源的简化模型 |

另作三项决定：`Resp`、`AllowK`、`Deleg` 必须由独立策略预先确定；不默认委托具有传递性，也不默认允许再次委托；暂不把 `AuthDel` 冻结为 SD 2.0 的最终组成部分，先完成其语义可靠性审查。暂定的研究目标（尚未成为数学定义）：对每个被实际处理且具有授权义务的 HTTP 对象，所有适用的授权责任均由相应责任组件，或获得合法委托的组件履行。

## 7. 整改记录

| 编号 | 处理 |
| --- | --- |
| F50 | `RespCover`、`cum_cover`、`resp_empty`；第 0 节第 2 条说明哪些结论需要它 |
| F51 | `RenewDeleg`、`live_deleg_pair`、`AuthDelChk`、`delchk_del`、`deleg_unchecked` |
| F52 | `ExposedF`、`auth_live_f`；正常联合执行 `auth_control_live` |
| F53 | `decision_lost_not_backed`，第 0 节第 1 条的对照表 |
| F54 | `AuthOK` 与 `AuthInd` 的关系改为“`AllowK` 不区分组件”；`renewed_no_deleg`；SD284 改为条件性历史解释 |
| SD283 | 改为恒等传输域上的肯定结果 `h1_live`，非空对照 `auth_control_live` |
