# SD-II-G：R3 违反的可靠性（SD261–SD275，闭合稿）

SD-II-F 闭合时的裁决（版本 3ae67f3 复核）把下一步定为 R3 的违反可靠性：

$$\neg R3sem(e)\Rightarrow\neg S_{\mathrm{semantic}}(e)\;?$$

首轮（SD261–SD265，版本 ab3e882）评审为有条件通过，提出 SDII-F38–F43，并批准第二轮 SD266–SD275。第二轮（版本 52833c6）评审为有条件通过：F38–F43 通过，SD275 的分层定位已裁决（第 6 节），F44–F47 在本版整改（第 7 节）。第二轮的问题是：

$$\neg DecPreserve(e)\Rightarrow\neg S_{\mathrm{decision}}(e)\;?\qquad \neg R3dec_{\mathrm{live}}(e)\Rightarrow\neg S_{\mathrm{authorization}}(e)\;?$$

定义与证明：`theories/SGSem.v`。登记：`evidence/sd-ii-g/semantic.json`；检查：`make check-sd-ii-g`。

**基线。** 本分支在 main 上（SD-II-F 已合入）。判断由实施 agent 一人作出，没有第二人复核。所有执行都是两个组件、一个消息的视图见证（见第 5 节），没有在任何实现或真实环境中复现任何行为。SD 1.0 与 HISem 的定义没有修改。

## 0. 结论

1. **命题 G 的回答限定为（F38）：全面语义一致性不是当前已建模的检查输入保持性质的必要条件**（`sem_not_needed`：¬`R3sem` ∧ `DecPreserve` ∧ `R3int` ∧ `R3dec_strict`）。这没有证明全面语义一致性对 HTTP 安全不必要：`DecPreserve` 不覆盖未建模的决定（路由、缓存资源身份、字段可信来源）和应当执行却没有执行的检查。
2. **`DecPreserve` 比决定有效性强（F40，SD266）。** 情形 B（检查输入不同、结果相同）有正式见证：`http_pct_kept`（前端 `/a%3Fb`、后端 `/a?b`，规范路径 `/a` 同样不是 `/admin`）与 `rewrite_kept`（被授予 `HPath` 的网关把 `/app/x` 改写为 `/x`）。两者都有 ¬`DecPreserve` ∧ `R3int` ∧ `R3dec_strict` ∧ `AuthOK`。
3. **¬`DecPreserve` ⇒ ¬授权保证不成立（SD269）**，同一组见证。固定身份守卫（`Pinned`：同一守卫接受的所有对象在依赖方面上规范值相同）下有两个不同的结论（F44）：
   - **等价：** `R3int` ∧ `Pinned` ⇒ (`DecPreserve` ⇔ `R3dec_live`)（`dec_preserve_live`、`pinned_live_dec`）。
   - **授权失效需要更多前提**（`pinned_auth_violation`）：`R3int`、`Pinned`、守卫接受全部被授权对象（`Allow(q,w) ⇒ Guard(q,k,w)`，与 `GuardSound` 方向相反）、存在检查记录、对象是有效的被处理对象、对它有相应的授权义务、差异在检查的依赖集合内。`Pinned` 单独不是违反判定可靠性的充分条件。见证 `http_pct_pinned`。
4. **授权保证（SD268）与 `R3dec_live`（SD270）。** `AuthOK` 从安全策略（`Need`、`Allow`）和被处理对象出发陈述，不提检查。`R3dec_live` ∧ `Covered`（每个适用目的在路上被检查过）⇒ `Backed`（`live_backed`）；`GuardSound` ∧ `Backed` ⇒ `AuthOK`（`backed_auth`）。在 SD-II-D 的联合运行上，`R3dec_live` ∧ 前端覆盖所需检查 ∧ 后端不检查 ⇒ `SFAuth.AuthSafe`（`live_authsafe`）。`Backed` ⇏ `R3dec_live`：`backed_not_live`（授权义务为空）和非平凡对照 `backed_nontrivial`（有一项实际义务，后端自己的检查支撑被处理对象，前端的决定失效）。两者都在抽象或视图执行上；联合运行上 `SFAuth.AuthSafe` ⇏ `R3dec_live` 是否成立仍是开放问题（F46）。
5. **`relevant_violation` 是定义的直接推论（F39）**，不建立独立的安全后果；独立后果只在第 3 条的条件下证明。
6. **`p_dom` 是声明的充分依赖集合（F41，SD267）。** `Reads` 要求它足以决定守卫，不要求每个方面必要（`reads_mono`）。同一守卫、同一执行，加入 `x-user` 字段的依赖集合使 `DecPreserve` 从成立变为不成立（`dom_redundant`）；空集不充分（`reads_underreport`）：`R3int` 排除漏报，不排除冗余。

## 1. 独立标准

**`DecPreserve`（SD261，检查输入保持）：**

$$\mathrm{DecPreserve}\iff\forall\ \mathrm{chk}(k,i,v,q),\ \forall (m,j)\ \text{下游且被依赖},\ \bigl(\forall x\in p\_dom(q,k),\ nf_x(\mathrm{view}_{m,j})=nf_x(v)\bigr)\lor \mathrm{Superseded}(k,i,q,m,j)$$

**`AuthOK`（SD268，授权保证）：** 只约束有效对象 `Live(m,j)`：`m ≤ p_last` 且 `j < msgs(m)`（F45；`Covered`、`Backed` 同样）。策略给出 `Need q m j`（目的 `q` 适用于组件 `m` 的消息 `j`）和 `Allow q`（目的 `q` 授权的对象），两者都随策略给出，不从检查记录读出。

$$\mathrm{AuthOK}\iff\forall (m,j)\ \text{有效且被处理（used）},\ \forall q,\ Need(q,m,j)\Rightarrow Allow(q,\mathrm{view}_{m,j})$$

它不提检查、`p_dom` 或步骤；检查脚本核对两个定义中没有 `R3sem`、`allowed`、`p_st` 或 `R3`。

辅助概念：`Covered`（每个适用目的在路上被检查过）、`Backed`（某个这样的检查的守卫在被处理对象上成立，即 `SFAuth.AuthSafe` 的形状）、`GuardSound`（通过守卫即被授权）、`Pinned`（固定身份守卫：同时通过守卫的两个视图在守卫读取的方面上相同；比一般的资源身份保持更严格）。见证执行 `ex2`、`exh` 的 `used` 只标记组件 1 的消息 0；`HIHttp.gw` 标记组件 1 的所有索引，由 `Live` 限制。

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
| `pinned_auth_violation` | SD269：`R3int` ∧ `Pinned` ∧ 守卫接受全部被授权对象 ∧ 检查记录 ∧ 有效被处理对象 ∧ 授权义务 ∧ 依赖方面上不同 ⇒ ¬`AuthOK` | 一般，条件性 |
| `authok_ext` | F45：执行在有效对象上相同（消息数、被处理标记、视图）时 `AuthOK` 传递 | 一般 |
| `oob_ignored` | F45：组件 1 的越界索引被标为处理、视图是 `/admin`，`AuthOK` 仍成立 | 回归见证 |
| `backed_nontrivial` | F46：有实际授权义务，`Covered` ∧ `Backed` ∧ `GuardSound` ∧ `AuthOK` ∧ `R3int` ∧ ¬`R3dec_live` | HTTP 视图见证 |
| `reads_mono` | F41：`Reads` 对依赖集合向上封闭 | 一般 |
| `live_authsafe` | SD270：联合运行上 `R3dec_live` ∧ 前端覆盖 ∧ 后端不检查 ⇒ `SFAuth.AuthSafe` | 一般（联合运行） |
| `backed_not_live` | `Backed`（`Need` 为空）∧ ¬`R3dec_live` | 见证（义务为空） |
| `http_field_only` | SD265：未检查的字段不同：¬`R3sem` ∧ `DecPreserve` ∧ `R3int` | HTTP 视图见证 |
| `http_pct_path` | SD265：`/a%3Fb` 对 `/a?b`：¬`R3sem` ∧ ¬`DecPreserve` ∧ `R3int` | HTTP 视图见证 |
| `http_bytes_only` | SD265：`/%7Ea` 对 `/~a`：字节不同，`R3sem` ∧ `DecPreserve` ∧ `R3int` | HTTP 视图见证（情形 A） |
| `http_pct_kept` | SD266：同 `http_pct_path` 的执行，另有 `R3dec_strict` ∧ `R3dec_live` ∧ `AuthOK` | HTTP 视图见证（情形 B） |
| `rewrite_kept` | SD272：授权的改写，不重新检查：`Authorized` ∧ `R3sem` ∧ `R3int` ∧ ¬`DecPreserve` ∧ `R3dec_strict` ∧ `AuthOK` | HTTP 视图见证（情形 B） |
| `http_pct_admin` | `/admin%3Fx` 对 `/admin?x`：¬`DecPreserve` ∧ `R3int` ∧ ¬`R3dec_strict` ∧ ¬`R3dec_live` ∧ ¬`AuthOK` | HTTP 视图见证（情形 C） |
| `http_pct_pinned` | SD271：固定身份守卫，同 `http_pct_kept` 的执行：`Pinned` ∧ `R3int` ∧ ¬`DecPreserve` ∧ ¬`R3dec_live` ∧ ¬`AuthOK` | HTTP 视图见证 |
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

## 4. 只要求决定有效与固定身份守卫（SD271、SD274）

`Pinned` 把两类守卫分开。结果型守卫（`gp`：一个允许集合，有多个等价类）在情形 B 中保持决定有效，`DecPreserve` 过强。固定身份守卫（`gi`：守卫接受的对象在读取方面上只有一个值）下，`R3int` 成立时 `DecPreserve` 与 `R3dec_live` 等价；要从 `DecPreserve` 违反推出授权失效，还需要第 0 节第 3 条列出的其余前提，尤其是守卫接受全部被授权对象。固定身份守卫下合法改写需要重新授权，`HIHttp.recheck_safe` 与 `HIHttp.recheck_needed` 是这一对照。

SD274 的历史对应（F47）复用 SD-II-A 至 SD-II-C 的既有登记（`docs/sd-ii-a-v1.md`、`docs/sd-ii-b-v1.md`、`docs/sd-ii-c-v1.md`），不新建评价基准，也不补建路由、缓存或字段来源模型。四个单元都未决：

| 单元 | 历史材料确认了什么 | 是否有独立于授权结果的安全义务 | 当前候选能否表达 | 尚缺的事实 |
| --- | --- | --- | --- | --- |
| PH-13 重复 Host | 两方对主机的理解可能不同；缓存键依赖主机（SD-II-B `CONDITIONAL`）；声明读 `HField host` 时 `R3plus` 成立，`R3int` 识别不了（`HIAdmit.ph13_r3plus`），只有 `R3canon` 能识别（`HIAdmit.ph13_canon`） | 可能有：目标主机的选择是身份型义务（选中的虚拟主机必须是被检查的那一个），未证明 | `AuthOK` 只能表达“选中的主机属于允许集合”；身份要求需要固定身份守卫或 `R3canon`，路由决定没有建模为检查 | 主机选择是否被策略要求为身份；后果（缓存或路由）未确认 |
| PH-15 路径去掉 @ | 两方收到同一目标字节时 `hnf` 相同、`R3sem` 成立，差异在后端对目标的解释（SD-II-C 复核，要 `CanonInterp`） | 未定：若访问规则是结果型（如“不是 /admin”），只要后端资源仍在允许集合内就没有违反 | 结果型规则可由 `AuthOK` 表达；但差异在解释而不在视图，`hnf` 看不到，`AuthOK` 需要后端解释后的资源作为被处理对象 | 后端解释后的资源模型；访问规则是结果型还是身份型 |
| PH-16 缓存键与后端路径 | 缓存键与后端的资源解析至少有一方不是规范解释（SD-II-C，`P-CANON`）；`CacheKey.key_sound_origin` 只给出键可靠时的保证 | 有可能：缓存对象身份（键对应的响应来自键所指的资源）独立于访问授权 | 不能：`AuthOK` 与 `DecPreserve` 都不涉及响应与键的对应 | 缓存的响应归属模型；本轮不建 |
| PH-24 降级后内容起点不同 | 前端写出的内部字段在后端落入内容（SD-II-C `VIOLATED`，F-036）；Wire 一跳没有授权（`HIAdmit.wire_differs`） | 有：字段与内容的区分（字段可信来源）不能仅靠授权结果解释，落入内容的字节即使“被授权”，来源也已改变 | `R3sem` 能识别；`AuthOK` 不能，因为授权集合不区分字节是字段还是内容 | 字段可信来源的独立陈述；与 SD-II-F 消费来源的衔接 |

这四项都只是对既有登记的重新阅读；“是否有独立义务”一栏是判断，没有形式化。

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

## 6. SD275 裁决（评审 52833c6）

第二轮评审批准分层方向，正式定位如下：

| 性质 | 正式定位 | 是否作为 SD 2.0 通用必要条件 |
| --- | --- | --- |
| `R3sem` | 全面语义转换正确性 | 暂不批准 |
| `R3int` | 检查依据一致性 | 保留候选 |
| `R3dec_strict` | 不允许替代的决定有效性 | 特定策略 |
| `R3dec_live` | 允许重新授权的决定有效性 | 优先候选 |
| `DecPreserve` | 检查输入保持 | 仅特定义务 |
| `Pinned` | 固定身份守卫条件 | 策略条件 |
| `Covered` | 适用检查覆盖 | 保留候选 |
| `Backed` | 处理对象具有检查依据 | 保留候选 |
| `GuardSound` | 检查策略与授权策略之间的可靠性 | 外部证明义务 |
| `AuthOK` | 最终对象授权保证 | 优先独立安全标准 |

SD 2.0 不再默认要求所有安全相关语义方面保持完全相等；哪些语义必须保持，由具体安全义务提供依据。SD 2.0 也不收缩为单纯的授权安全：资源身份、响应归属与字段可信来源可能有独立于授权结果的要求（第 4 节 PH-16、PH-24）。

充分性方向：`R3dec_live` ∧ `Covered` ∧ `GuardSound` ⇒ `AuthOK`。违反方向已被 `backed_nontrivial` 否定（F48，评审 ab21a4d）：

| 命题 | 状态 | 依据 |
| --- | --- | --- |
| 抽象执行上 ¬`R3dec_live` ⇒ ¬`AuthOK` | REFUTED | `backed_nontrivial` |
| HTTP 视图见证上存在有效授权但旧决定失效 | HOLDS | `backed_nontrivial`（`Covered` ∧ `Backed` ∧ `GuardSound` ∧ `AuthOK` ∧ `R3int` ∧ ¬`R3dec_live`，有实际被处理对象与授权义务） |
| HTTP/1.1 联合执行上的对应关系 | OPEN | — |
| 真实实现上的对应关系 | OPEN | 本项目不在实现上复现 |

反例的原因：前端用固定身份守卫，后端用范围更宽的授权守卫，后端检查独立支持最终对象的授权，策略没有授予后端替代前端决定的资格。

**SD275 补充裁决（ab21a4d）。** `R3dec_live` 的定位改为“历史安全决定或其合法替代关系的保持”，暂不批准为最终对象授权安全的通用必要条件，也不删除：前端决定是否允许被后端替代，本身可能是一项独立的安全策略。其余定位：`R3sem` 全面语义转换正确性，`DecPreserve` 检查输入保持，`R3int` 检查依据一致性，`Covered` 适用检查覆盖，`Backed` 最终对象具有有效检查依据，`GuardSound` 守卫与独立授权策略之间的可靠性，`AuthOK` 最终对象授权保证候选。

## 7. 整改记录

| 编号 | 处理 |
| --- | --- |
| F38 | 第 0 节第 1 条限定结论，不宣称全面语义一致性对 HTTP 安全不必要 |
| F39 | `relevant_violation` 标为定义的直接推论；独立后果见 `pinned_auth_violation` 及其条件 |
| F40 | 情形 B 的见证 `http_pct_kept`、`rewrite_kept`，第 3 节对照表 |
| F41 | `p_dom` 描述为声明的充分依赖集合；`reads_mono`、`dom_redundant`、`reads_underreport` |
| F42 | `sem_dec_preserve` 的前提改为 `HISem.Untouched`（只约束检查到后代之间的步骤），另加 `sem_dec_preserve_live` |
| F43 | 第 5 节区分 HTTP 视图见证与 HTTP 可达执行 |
| F44 | 第 0、4 节把 `Pinned` 下的等价与授权失效分成两个结论，列出后者的全部前提；登记 `Hdec.conditional` 补全前提；改称固定身份守卫 |
| F45 | `AuthOK`、`Covered`、`Backed` 只约束 `Live` 对象；`ex2`、`exh` 的 `used` 只标记消息 0；`authok_ext`、`oob_ignored` |
| F46 | 保留 `backed_not_live`；加有实际义务的 `backed_nontrivial`；联合运行上的反向结论登记为 OPEN |
| F47 | 第 4 节 PH-13、PH-15、PH-16、PH-24 的历史对应，四项未决 |
| F48 | 第 6 节登记 ¬`R3dec_live` ⇒ ¬`AuthOK` 已被 `backed_nontrivial` 否定，联合执行与实现上开放；SD275 补充裁决 |
| F49 | 入口摘要引用 `pinned_auth_violation` 的完整前提 |

## 8. 局限

- `DecPreserve` 与 `AuthOK` 都依赖策略的输入（`p_dom`；`Need` 与 `Allow`）。`AuthOK` 是否就是正确的授权标准，没有证明。
- 只考虑了被记录的检查与被处理对象的授权。路由、缓存资源身份和字段可信来源没有建模。
- 所有 HTTP 实例都是视图见证，HTTP 可达性没有证明。
- 联合运行上 `SFAuth.AuthSafe` ⇏ `R3dec_live` 是否成立是开放问题；¬`R3dec_live` ⇒ ¬`AuthOK` 在抽象执行上已否定（第 6 节），联合执行与实现上的对应开放；哪个组件的授权使最终处理合法留给 SD-II-H。
- `hnf` 本身是否与实现的解析一致不在本轮。
