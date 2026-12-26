# SD-II-RC-A：DCore v0.3 的 Rocq 定义与同一执行上的见证

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 #718 评审的 RC-A 安排完成 RC01 至 RC18。定义在 `theories/RCCore.v`，见证在 `theories/RCWit.v`，登记在 `evidence/sd-ii-rc/rc-a.json`。两份文件中的定理都闭合于全局上下文（不含公理）。

## 五个问题

1. **本轮使统一的 DCore v0.3 向前推进了什么？** DCore v0.3 现在是一个 Rocq 谓词：`RCCore.DCore03 cx P u`，作用于一条统一执行 `u`。三个条款读取的最终状态、服务器事件轨迹、联合标签和安全观察 α 都是 `u` 的函数，所以三个条款必然取自同一次执行（O-RC-1 完成）。违反（`RCCore.Viol03`）、可判断范围（`RCCore.Judged`）和三种裁决（`RCCore.Safe03`、`Viol03`、`RCCore.Gap03`）都已定义。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** 执行准入与协议合规分开了。DCore v0.3 的执行域是 HF 的联合运行，不要求两端遵守 HF 对合规端的规定；违反见证中的客户端就不遵守 `Should`。谓词同时有观察层形式 `RCCore.ODCore`，可以直接作用于实现或历史事实给出的观察（第 6 节）。目标身份不可判断的情形已经接入 `SNTarget.TargetJudged`（O-RC-2 完成）。
3. **本轮新增或保留了哪些严格历史解释？** 没有新增；旧基线保持不变。违反见证用的是 HS274 的运行（第 5 节）。它本身不是历史单元，但给出了一个在同一执行上只有响应归属失败的具体执行。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** RC-A 没有剩余的阻塞项。RC-B 需要完成：21 个单元逐项回归；判断跨组响应边界是否需要独立条款；把多跳观察对应写成正式定义，或者明确登记为限制（第 7 节）。
5. **下一轮是否可以进入下一个阶段？** 可以进入 RC-B（回归与冻结）。

各项所在位置：RC01 见第 1 节；RC02、RC03、RC04 见第 2 节；RC05、RC06 见第 3 节；RC07（`CReq`）、RC08（`CSem`）、RC09（`CResp`）、RC10（可判断范围）、RC11（目标身份）、RC12（关闭与未完成组）、RC13（`DCore03`）、RC14（`Viol03`）见第 4 节；RC15、RC16 见第 5 节；RC17 见第 6 节；RC18 见第 7 节。

## 1. RC01：候选范围

首版候选只覆盖一条 HTTP/1.1 连接：一个 HF 客户端和一个 HF 服务器（`HFConn.JStep`）。代理和多跳运行不在首版的 Rocq 定义里，依赖它们的历史现象仍然留在 47 项分母中（第 7 节）。

## 2. RC02–RC04：统一执行

| 名称 | 内容 |
| --- | --- |
| `RCCore.UTr c d u b` | 统一执行：每一步标明是哪一端动作（`RCCore.side`），并记录前后两个状态；合法性由 `RCCore.ULegal` 给出，正好是 `HFConn.J_client`、`HFConn.J_server` 的条件 |
| `RCCore.ufin u` | 最终状态是 `u` 的函数：`RCCore.utr_fin` |
| `RCCore.ulj u` | 联合标签：`RCCore.utr_jtr` 证明 `SOFour.JTr c d (ulj u) (map snd u) b` |
| `RCCore.uls u` | 服务器事件轨迹（只取服务器的步骤）：`RCCore.utr_trun` 证明 `SOEvent.TRun d sfresh (uls u) s` |
| `RCCore.utr_jrun`、`RCCore.jrun_utr` | 统一执行就是 HF 联合运行，每条 HF 联合运行都有统一执行 |
| `RCCore.utr_runs` | 两端各自的运行（`KRun`、`SRun`） |

F124 的要求（“只是最终状态相同的两条运行不能视作同一次执行”）由构造满足：`ls` 和 `lj` 不是另外选出来的见证，而是同一个 `u` 的投影。执行域不加 `Steady`、`Keeps` 或 `BodyAgrees`。

## 3. RC05–RC06：安全观察 α 与上下文

`RCCore.alpha u = RCCore.aexec k ls` 是一个两组件的 `HISem.exec`：

| 组件 | 消息 | 视图 |
| --- | --- | --- |
| 0（客户端） | 已登记的请求 `c_sent k` | `SNField.fview_of` |
| 1（服务器） | 服务器轨迹中被 `Took` 的请求（`RCCore.tooks`），连同起点 | `SNField.fview_of` |

来源关系 `RCCore.asrc`：服务器第 $j$ 条消息来自客户端第 $i$ 条消息，当且仅当它的起点等于客户端已确定文本中第 $i$ 个区间的起点（`SOWrite.WSpans`）。这个关系只由两个区间观察构造，不以 `JR1e` 成立为前提（F124）。请求来源违反时，α 仍然存在。

上下文在运行之前固定（RC06）：
- 角色 `RCCore.wire`：一条线路跳。
- 每个组件的入站形式 `cx`。
- 两组件的授权策略 `P`（`RCCore.pol`）。直接连接上什么都不授权（`RCWit.P0`）。授权策略是评价的前提，不是评价的结论。

## 4. RC07–RC14：条款、可判断范围、DCore03 与违反

| 条款 | 定义 | 可判断范围 |
| --- | --- | --- |
| `RCCore.CReq u` | `SOWrite.JR1e (fst (ufin u)) (uls u)` | 总是可判断 |
| `RCCore.CSem u` | `SNField.R3h cx wire P (alpha u)` | 拆成两部分（`RCCore.r3h_split`）：`RCCore.SemCore`（来源、方法、字段、内容）总是可判断；目标部分 `SNTarget.TargetIntegrity` 只在 `SNTarget.TargetJudged` 时可判断（RC11） |
| `RCCore.CResp u` | `InstAttribRV k s (ulj u)` | 只在 `reads k` 时可判断（`RCCore.JudgedA`）；它只约束在 `c_owner` 之前完成、由自身定界的组。未完成组、以关闭定界的组、客户端关闭之后的状态都不判断（RC12） |

- **RC13：** `RCCore.DCore03 cx P u = CReq u ∧ CSem u ∧ CResp u`。
- **RC14：** `RCCore.Viol03` 成立，当且仅当某个可判断的条款失败：`¬CReq`，或 `¬SemCore`，或（`JudgedT` 且目标保持失败），或（`JudgedA` 且 `¬CResp`）。

三种裁决：

| 裁决 | 定义 | 已证明的关系 |
| --- | --- | --- |
| 安全 `RCCore.Safe03` | `DCore03 ∧ Judged` | `RCCore.safe_not_viol` |
| 违反 `RCCore.Viol03` | 某个可判断的条款失败 | `RCCore.viol_not_dcore` |
| 缺口 `RCCore.Gap03` | 没有可判断的条款失败，但有条款不可判断 | `RCCore.gap_not_safe`、`RCCore.gap_not_viol` |

两个补充结论：
- `RCCore.judged_dichotomy`：在全部条款都可判断的执行上，没有违反就不可能不满足 DCore03（双重否定形式，不用经典公理）。
- `RCCore.untargeted_still_judged`（F123）：目标身份不可判断时，其他条款的失败照常构成违反。

`SNTarget.IdentT`（身份可确定）和 `SNTarget.Compliant`（符合规范形式）保持区分：可判断性只看 `IdentT`。

## 5. RC15–RC16：同一执行上的见证

| 见证 | 执行 | 结论 |
| --- | --- | --- |
| `RCWit.rc_normal` | `RCWit.pipe_u`：客户端流水线发出两个 GET，服务器读取两个请求，各回一个 200，客户端读完。它是 HF 联合运行（`RCWit.pipe_utr`，14 步） | `Safe03 cx0 P0 pipe_u`：三个条款全部可判断并且成立 |
| `RCWit.rc_violation` | `RCWit.lax_u m`：HS274 的运行。服务器为空闲连接写出自己的 408；`Must` 级客户端丢掉 408 的头部，登记一个 GET，再把剩余部分当作 200 读取。它是 HF 联合运行（`RCWit.lax_utr`，9 步） | 对任意 `cx`、`P`：`Viol03`、`Judged`、`CReq`、`CSem` 都成立，`¬CResp` |

正常见证里的计算事实：
- `RCWit.pipe_tooks`：服务器取走两个 GET，起点分别是 0 和 `|gu|`。
- `RCWit.pipe_msgs`：消息区间等于客户端区间。
- `CResp` 由 `SOResp.inst_attrib_rv` 在 `RCCore.utr_strun` 上得到。

违反见证里的计算事实：
- `RCWit.lax_tooks`、`RCWit.lax_msgs`：服务器没有取走任何请求，所以 `CSem` 对任何上下文都成立且可判断（`RCWit.lax_alpha_empty`）。
- `CReq` 成立：服务器处理的消息为空，不越出客户端的区间。
- `CResp` 失败：由 `RCWit.lax_recs` 和 `RCCore.rv_recs`，归到 `SOResp.lax_not_rv`。

所以这一违反只来自响应归属。

**对评审问题的回答**（“如果某个历史现象恰好违反 HF 规定的协议行为，是否仍然能在 DCore v0.3 上评价它？”）：可以，在两个层次上。
- **HF 运行层：** 执行域只要求 HF 联合运行，不要求两端合规。违反见证的客户端配置是 `Must` 级（`HSIdle.cl_lax`），不遵守 `Should`（`HSIdle.head_known_not_attrib` 中的 `~ obeys (c_lv c) Should`），DCore v0.3 照样给出裁决。
- **观察层：** HF 的端模型不能产生的行为（例如实现按 HF 不允许的方式分帧），用 `RCCore.ODCore` 在观察上评价（第 6 节）。

## 6. RC17：HS 与 IV 可引用的接口

| 名称 | 结论 | 前提 |
| --- | --- | --- |
| `RCCore.creq_iff` | `CReq u ↔ SOEvent.R1e w (uls u)` | `UTr`、`WSpans 0 (c_sent k) (ctext k) w` |
| `RCCore.cresp_guarantee` | `CResp u` | `UTr`、每步 `SOFour.StepKeeps`、`HSIdle.BodyAgrees`、`reads` |
| `RCCore.cresp_violation_drift` | `¬CResp u` ⇒ ¬¬ 存在一步漂移的客户端步骤 | `UTr`、`BodyAgrees`、`reads` |
| `RCCore.utr_jtr`、`RCCore.utr_trun`、`RCCore.utr_jrun`、`RCCore.jrun_utr` | 统一执行与 HF 已有运行形式的对应 | 无 |
| `RCCore.dcore_obs`、`RCCore.viol_obs`、`RCCore.judged_obs` | `DCore03`、`Viol03`、`Judged` 等于观察层的 `RCCore.ODCore`、`RCCore.OViol`、`RCCore.OJudged` 在 `RCCore.obs_of u` 上的取值 | 无 |
| `RCCore.U_cli`、`RCCore.U_srv` | 逐步构造统一执行 | 一步 HF 客户端或服务器转换 |

- **HS 要陈述的协议定理：** 对每条 HF 统一执行，在 `Keeps`、`BodyAgrees` 等协议义务下得到 `Safe03` 或 `Gap03`，不出现 `Viol03`。请求侧还需要 O-O1-1（`CReq` 在每条运行上成立）。
- **IV 需要的证据：** 一个观察元组 `RCCore.obs`，包括：
  - 客户端一侧：已登记请求、已确定文本、记录；
  - 服务器一侧：日志、已决定的组、写出字节；
  - 服务器事件轨迹和客户端记录标签。

  IV 不需要证明实现是 HF 运行。

## 7. RC18：每项违反的独立含义与证明状态

| 违反 | 独立的 HTTP 含义 | 证明状态 |
| --- | --- | --- |
| `¬CReq` | 服务器处理的某条消息的边界与客户端已确定的消息区间不一致：起点不对，或越过结尾 | 定义已接入；HF 单连接上的违反见证未构造。HS 主张 HF 运行上不出现（O-O1-1） |
| `¬SemCore` | 服务器读到的请求没有来源，或者方法、未授权字段、内容与来源不同 | 定义已接入；单连接 HF 上的违反见证未构造 |
| `JudgedT ∧ ¬TargetIntegrity` | 输入目标身份可确定时，目标身份在未授权的分量上改变 | 定义已接入；违反见证未构造 |
| `JudgedA ∧ ¬CResp` | 客户端仍在读取时，某个完整组的记录与登记请求对应的响应实例不一致 | 违反见证 `RCWit.rc_violation`；条件性解释 `RCCore.cresp_violation_drift` |

多跳需求（初步分类，RC-B 逐项定案）：
- `R1` 与 `R7` 的单元可以在后端连接上评价，前端作为客户端一端。
- `R3` 单元 PH-10、24、29、30 是线路跳上的差异，也可以在后端连接上表达。
- 需要代理自身授权改写或重新生成字段的现象（O-SDIIO-1）需要多跳观察。它们留在分母中，在单连接核心上登记为“缺口”。

## 8. 遗留义务

| 编号 | 内容 | 状态 | 阻塞冻结 |
| --- | --- | --- | --- |
| O-RC-1 | 从同一条 HF 联合执行构造 `(k, s, ls, lj, α)` | DONE（`RCCore.UTr`、`RCCore.obs_of`） | 否 |
| O-RC-2 | 目标身份不可判断 | DONE（`RCCore.JudgedT`、`RCCore.untargeted_still_judged`） | 否 |
| O-RC-3 | 21 个单元在 DCore03 上逐项回归 | OPEN（RC-B） | 是 |
| O-RC-4 | 跨组响应边界是否需要独立条款（含 O-O1-5） | OPEN（RC-B） | 是 |
| O-RC-5 | 多跳观察对应：正式定义或登记为限制（含 O-SDIIO-1） | OPEN（RC-B） | 是 |
| O-RC-6 | `CReq`、`SemCore`、目标保持的违反见证（观察层） | OPEN（RC-B，结合回归单元） | 否 |
| O-O1-1 | `CReq` 在每条 HF 运行上成立（HS 主导） | OPEN | 否 |
