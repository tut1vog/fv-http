# SD-II-H：哪个组件的授权使最终处理合法（SD276–SD285，首轮草稿）

SD-II-G 最终复核（版本 ab21a4d）发现 `SGSem.backed_nontrivial` 已经回答了原定 SD-II-H 的核心存在性命题：在抽象执行与 HTTP 视图见证上，¬`R3dec_live` ⇏ ¬`AuthOK`。评审据此把 SD-II-H 改为回答：

> 当不同组件拥有不同的安全决策权限时，哪一个组件的授权能够使请求的最终处理合法？

并区分三种授权关系：独立授权（后端具有独立授权即可处理）、累积授权（前端和后端的适用限制必须同时满足）、委托授权（后端只有获得相应委托，才能替代前端决定）。本轮限定在 HTTP 组件之间已经出现的具体安全职责，不建立通用授权理论。

定义与证明：`theories/SHAuth.v`（`AuthOK`、`Covered`、`Backed`、`GuardSound`、`Live` 沿用 `theories/SGSem.v`）。登记：`evidence/sd-ii-h/authorization.json`；检查：`make check-sd-ii-h`。

**基线。** 本分支叠在 PR #640（SD-II-G）之上。首轮草稿，判断由实施 agent 一人作出，没有第二人复核。除联合运行外，HTTP 执行都是视图见证，HTTP 可达性没有证明。没有在任何实现或真实环境中复现任何行为。

## 0. 结论

1. **继承的否定结果（SD276）。** `SGSem.backed_nontrivial`：Covered ∧ Backed ∧ GuardSound ∧ AuthOK ∧ R3int ∧ ¬R3dec_live，有实际被处理对象与授权义务。第二个见证 `decision_lost_auth_kept` 用 `HIHttp` 的网关做被授权的改写（`R3sem` 成立），结论相同。两者都是视图见证；联合执行与实现上的对应开放。
2. **三种授权关系（SD277、SD278）。** 策略给出每个组件对目的 `q` 的责任 `Resp q k`、它的限制 `AllowK q k`，以及委托关系 `Deleg q k k'`。在有效、被处理、有义务的对象上：
   - `AuthInd`：处理它的组件自己的限制成立；
   - `AuthCum`：上游每个负责组件的限制都成立；
   - `AuthDel`：每个这样的限制成立，或者路上一个被它委托、同样负责的后续组件授权了这个对象。

   `AuthCum` ⇒ `AuthDel`（任意委托，`cum_del`）；没有委托时 `AuthDel` ⇒ `AuthCum`（`del_none_cum`）；处理组件负责时 `AuthCum` ⇒ `AuthInd`（`cum_ind`）。
3. **`backed_nontrivial` 在三种关系下（SD279，`backed_three`）。** 前端限制是它的守卫（路径为 `/a%3Fb`），后端限制是“不是 /admin”，两者都负责。独立授权下合法，累积授权下不合法，没有委托的委托授权下不合法，前端委托给后端时合法。同一个执行合法与否取决于策略选哪种关系；“旧决定失效是否违规”不是执行本身的性质。
4. **`p_renews` 与委托（SD280）。** 把委托读作“后续组件有资格重新检查”（`Deleg q k k' := p_renews q k'`）时，`R3dec_live` ∧ 每个负责组件都检查过 ∧ 守卫对各自限制可靠 ∧ 能重新检查的组件负责 ⇒ `AuthDel`（`live_deleg`）。但 `p_renews` 只说后续组件能否替代，不说替代谁：三个组件的 `renews_coarser` 中，组件 2 有资格重新检查，组件 0 委托给它，组件 1 没有。`R3dec_live` 与按重新检查读的 `AuthDel` 成立，按两两委托读的 `AuthDel` 不成立。`p_renews` 不足以表达逐对的委托。
5. **旧决定失效何时必然违规（SD281）。** 累积授权下，限制完备（被限制允许即通过守卫）时，负责组件的决定在有效被处理对象上失效就违反 `AuthCum`（`lost_cum_violation`）。委托授权下还要求它没有委托给任何组件（`lost_del_violation`）。
6. **合法重新授权（SD282，`renewed_three`）。** `HIHttp.recheck_safe` 的执行：网关把 `/app/x` 改写为 `/x`，后端重新检查。按重新检查读的委托授权下合法；累积授权禁止这次改写，因为 `/x` 不满足前端的 `/app/` 限制。独立授权下合法。
7. **联合运行（SD283）。** 前端负责时，`SFAuth.AuthSafe` 加上前端守卫对其限制可靠，推出累积授权（`authsafe_cum`）；SD-II-F 的路径授权运行 `u0` 满足它（`auth_control_cum`）。联合运行上“旧决定失效而独立授权成立”的执行没有构造（OPEN）。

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
| `live_violation_auth` | 守卫完备 ∧ 决定在有效被处理对象上失效 ⇒ ¬`AuthOK`；不需要 `Pinned`（对照 `SGSem.pinned_auth_violation`：从 `DecPreserve` 违反出发才需要） | 一般 |
| `auth_live` | `AuthOK` ∧ `GuardComplete` ∧ `Exposed` ⇒ `R3dec_live` | 一般 |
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
| `recheck_safe`（`renewed_three`） | 成立 | 不成立 | 未证明 | 成立（按重新检查） | 成立 |
| 三个组件（`renews_coarser`） | 未证明 | 未证明 | 未证明 | 按重新检查成立，两两委托不成立 | 成立 |

`R3dec_live` 与哪种关系对应：在 `live_deleg` 的条件下，它是按重新检查读的委托授权的充分条件；`renews_coarser` 说明这一读法比逐对委托宽。

## 4. 历史事实的授权责任（SD284，部分）

只做判断，沿用 SD-II-G 第 4 节的登记，没有新的历史事实：

| 单元 | 可能的授权关系 | 说明 |
| --- | --- | --- |
| PH-13 重复 Host | 累积或委托 | 前端按主机选择虚拟主机或缓存键时，后端对主机的另一种理解不应替代前端的选择，除非策略委托 |
| PH-15 路径去掉 @ | 独立或累积 | 若前端的访问规则只是“不是受限资源”，后端独立授权即可；若前端限制必须保留，是累积 |
| PH-16 缓存键与后端路径 | 不是授权关系 | 缓存对象身份是独立于授权的义务，三种关系都不覆盖 |
| PH-24 降级后内容起点 | 不是授权关系 | 字段可信来源是独立义务 |

## 5. 局限与未完成

- SD283 部分完成：联合运行上只有累积授权的充分方向；“旧决定失效而独立授权成立”的联合运行没有构造。
- SD284 部分完成：第 4 节是判断，没有形式化。
- SD285 部分完成，以下是实施者的建议，裁决留给评审：
  - `AuthOK` 是 `AuthInd` 在只有处理组件负责时的特例，本身不说明哪个组件的授权有效。
  - 最终保留的授权标准应当带有显式的责任与委托（`AuthCum` 或 `AuthDel`），由策略选择。
  - `R3dec_live` 保留为按重新检查读的委托授权的充分条件，不作为通用必要条件；`p_renews` 应当细化为逐对委托。
  - `Backed` 保留为中间性质。
- `Resp`、`AllowK`、`Deleg` 都是策略的输入；它们是否与真实部署的职责划分一致，不在本轮。
