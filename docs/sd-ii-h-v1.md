# SD-II-H：授权违反的语义可靠性（SD276–SD285，首轮草稿）

SD-II-G 第二轮评审（版本 52833c6）裁决：¬`DecPreserve` ⇒ ¬`AuthOK` 已否定，下一阶段回答

$$\neg R3dec_{\mathrm{live}}(e)\Rightarrow\neg AuthOK(e)\;?$$

并特别关注

$$\exists e,\ \neg R3dec_{\mathrm{live}}(e)\land AuthOK(e)\land Covered(e)\land GuardSound(e)$$

要求至少有一个实际处理对象和一项适用的授权义务，守卫有非平凡的接受与拒绝范围。

定义与证明：`theories/SHAuth.v`（`AuthOK`、`Covered`、`Backed`、`GuardSound`、`Live` 沿用 `theories/SGSem.v`）。登记：`evidence/sd-ii-h/authorization.json`；检查：`make check-sd-ii-h`。

**基线。** 本分支叠在 PR #640（SD-II-G）之上。首轮草稿，判断由实施 agent 一人作出，没有第二人复核。除联合运行外，HTTP 执行都是视图见证（`HIHttp.gw`、`exn`、`SGSem.exh`），HTTP 可达性没有证明。没有在任何实现或真实环境中复现任何行为。

## 0. 结论

1. **不成立**（SD278，`decision_lost_auth_kept`）。`HIHttp` 的网关把 `/app/x` 改写为 `/x`，这一步被授予 `HPath`，`Authorized` 与 `R3sem` 都成立。前端守卫只接受 `/app/` 前缀，它接受 `/app/x`、拒绝 `/x`。没有组件重新检查，所以前端的决定在改写后失效，`R3dec_live` 不成立。策略授权一切不是 `/admin` 的路径，后端处理的 `/x` 是有效对象，带一项授权义务。`Covered`、`GuardSound`、`AuthOK` 都成立。即使覆盖完整、守卫可靠，已有决定失效也不一定意味着最终授权失效。
2. **违反方向的条件**（SD280、SD281）。充分方向用的是 `GuardSound`（通过即被授权）。违反方向用的是它的反方向 `GuardComplete`（被授权即通过）：失效的决定落在一个有效、被处理、有义务的对象上时，¬`AuthOK`（`live_violation_auth`）。两者都成立，即授权策略与守卫相等时，决定失效就是授权失效。只有包含关系（守卫比授权严格）时，结论 1 说明两者可以分离。`GuardComplete` 也不能替代 `GuardSound`：`complete_not_sound` 中 `R3dec_live`、`Covered` 成立，`AuthOK` 不成立。
3. **双向关系**（SD277）。`R3dec_live` ⇏ `AuthOK`：缺少覆盖时就会这样（`coverage_missing`）。`AuthOK` ⇏ `R3dec_live` 即结论 1。条件性的反方向：`AuthOK` ∧ `GuardComplete` ∧ `Exposed` ⇒ `R3dec_live`（`auth_live`），其中 `Exposed` 要求检查下游每个被依赖的视图都是有效、被处理、有义务的对象。
4. **三种失效分开**（SD279）。缺覆盖：`R3dec_live`、`GuardSound` 成立，`Covered`、`AuthOK` 不成立（`coverage_missing`）。决定失效而授权保持：结论 1。覆盖完整而决定与授权都失效：`pct_admin_covered` 与 `SGSem.http_pct_admin`。`not_all_three`：¬`AuthOK` 排除三项前提同时成立。
5. **重新授权**（SD281，`renewed_auth`）：后端重新检查且有资格替代时，`R3dec_live` 与 `AuthOK` 都成立，`R3dec_strict` 不成立。
6. **固定身份守卫**（SD282）。从 `DecPreserve` 违反推出守卫失败需要 `Pinned`（`SGSem.pinned_auth_violation`）；从 `R3dec_live` 违反推出 ¬`AuthOK` 只需 `GuardComplete`，不需要 `Pinned`（`live_violation_auth`）。
7. **联合运行**（SD283、SD284）：`SFAuth.AuthSafe` ∧ `GuardSound` ⇒ `AuthOK`（`authsafe_authok`）；SD-II-F 的路径授权运行 `u0` 满足 `AuthOK`（`auth_control_authok`）。联合运行上结论 1 的对应（¬`R3dec_live` ∧ `AuthOK` ∧ `Covered` ∧ `GuardSound`）没有构造，登记为 OPEN。

## 1. 定义（SD276）

`Need q m j` 与 `Allow q` 随策略给出，不从检查记录读出；只有 `Live(m,j)`（`m ≤ p_last`、`j < msgs(m)`）的对象承担义务。本轮 HTTP 见证统一取 `needh`（组件 1 处理的对象）与 `allowh`（规范路径不是 `/admin`），SD280 另取 `allow2`（既不是 `/admin` 也不是 `/a`）。

新增两个条件：

- `GuardComplete`：$\forall q\,k\,w,\ Allow(q,w)\Rightarrow Guard(q,k,w)$。它与 `GuardSound` 方向相反。
- `Exposed`：检查下游每个被依赖的视图都是有效、被处理、对该目的有义务的对象。

## 2. 定理

| 定理 | 内容 | 性质 |
| --- | --- | --- |
| `live_violation_auth` | SD281：`GuardComplete` ∧ 失效的决定落在有效、被处理、有义务的对象上 ⇒ ¬`AuthOK` | 一般 |
| `auth_live` | SD277：`AuthOK` ∧ `GuardComplete` ∧ `Exposed` ⇒ `R3dec_live` | 一般 |
| `not_all_three` | SD279：¬`AuthOK` ⇒ ¬(`R3dec_live` ∧ `Covered` ∧ `GuardSound`) | 一般 |
| `decision_lost_auth_kept` | SD278：守卫非平凡，有实际义务，`Authorized` ∧ `R3sem` ∧ `R3int` ∧ `Covered` ∧ `GuardSound` ∧ `AuthOK` ∧ ¬`R3dec_live` | HTTP 视图见证 |
| `coverage_missing` | SD279：`R3dec_live` ∧ `GuardSound` ∧ ¬`Covered` ∧ ¬`AuthOK` | HTTP 视图见证 |
| `pct_admin_covered` | SD279：`SGSem.http_pct_admin` 的执行满足 `Covered` | HTTP 视图见证 |
| `complete_not_sound` | SD280：`R3dec_live` ∧ `Covered` ∧ `GuardComplete` ∧ ¬`GuardSound` ∧ ¬`AuthOK` | HTTP 视图见证 |
| `renewed_auth` | SD281：`R3dec_live` ∧ ¬`R3dec_strict` ∧ `Covered` ∧ `GuardSound` ∧ `AuthOK` | HTTP 视图见证（`HIHttp.recheck_safe` 的执行） |
| `authsafe_authok` | SD283：联合运行上 `SFAuth.AuthSafe` ∧ `GuardSound` ⇒ `AuthOK` | 一般（联合运行） |
| `auth_control_authok` | SD284：`SFAuth.auth_control` 的运行满足 `AuthOK` | 联合运行实例 |

## 3. 授权策略相等、包含与重新授权（SD281）

| 关系 | 决定失效是否推出授权失效 | 依据 |
| --- | --- | --- |
| 守卫与授权相等（`GuardSound` ∧ `GuardComplete`） | 是，失效落在有效被处理对象上时 | `live_violation_auth` |
| 守卫包含于授权（只有 `GuardSound`） | 否 | `decision_lost_auth_kept` |
| 有效重新授权 | 决定不算失效 | `renewed_auth` |

## 4. 适用域与可达性

| 见证 | 视图来源 | 步骤 | HTTP 可达 |
| --- | --- | --- | --- |
| `decision_lost_auth_kept`、`renewed_auth` | `HIHttp.gw_in`、`gw_out` | `prefix_step`（授予 `HPath`），`R3sem` 成立 | 未证明 |
| `coverage_missing` | 直接构造（`exn`） | 恒等 | 未证明 |
| `pct_admin_covered`、`complete_not_sound` | 直接构造（`SGSem.exh`） | 恒等 | 未证明 |
| `authsafe_authok`、`auth_control_authok` | SD-II-D 联合运行 | 恒等 | 由联合运行给出 |

## 5. 局限与未完成（SD283–SD285）

- SD283 部分完成：联合运行上只证明了充分方向；结论 1 在联合运行上的对应没有构造（OPEN）。联合运行的组件之间是恒等步骤，构造它需要一个前端检查严于授权、且后端看到的视图让前端守卫失败的运行。
- SD284 部分完成：只检验了 SD-II-F 的路径授权运行。历史单元（PH-13、PH-15、PH-16、PH-24）沿用 SD-II-G 第 4 节的未决登记，本轮没有新的历史事实。
- SD285 部分完成：以下是实施者的建议，裁决留给评审。
  - `AuthOK`：作为独立安全标准，违反方向本轮没有发现反例。
  - `R3dec_live`：不作为授权安全的必要条件（结论 1）。在守卫与授权相等时，它的违反可以作为授权失效的判定依据（`live_violation_auth`）。
  - `Covered`：单独不是必要条件；它是充分方向的前提，在缺少覆盖时 `AuthOK` 可能失效（`coverage_missing`）。
  - `Backed`：它是 `R3dec_live` ∧ `Covered` 与 `AuthOK` 之间的中间性质，保留。
  - `GuardSound` 与 `GuardComplete`：两者都是外部证明义务，分别承担充分方向与违反方向。
- `AuthOK` 是否就是正确的授权标准，没有证明；资源身份、响应归属与字段可信来源不在本轮。
