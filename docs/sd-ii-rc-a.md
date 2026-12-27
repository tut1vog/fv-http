# SD-II-RC-A：DCore v0.3 的 Rocq 定义与同一执行上的见证

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 #718 评审的 RC-A 安排完成 RC01 至 RC18，并按 #720 评审完成 F125–F128 的整改。定义在 `theories/RCCore.v`，见证在 `theories/RCWit.v`，判定回归在 `theories/RCReg.v`，登记在 `evidence/sd-ii-rc/rc-a.json`。两份文件中的定理都闭合于全局上下文（不含公理）。

## 五个问题

1. **本轮使统一的 DCore v0.3 向前推进了什么？** DCore v0.3 现在是一个 Rocq 谓词：`RCCore.DCore03 cx P u`，作用于一条统一执行 `u`。三个条款读取的最终状态、服务器事件轨迹、联合标签和安全观察 α 都是 `u` 的函数，所以三个条款必然取自同一次执行（O-RC-1 完成）。谓词先在观察上定义（`RCCore.ODCore`、`RCCore.OViol`、`RCCore.OJudged`），再搬到统一执行上；违反、可判断范围和三个两两互斥的判定谓词（`RCCore.Safe03`、`RCCore.Viol03`、`RCCore.Gap03`）都已定义。评审整改 F125–F128 已经落实到定义中，并附 8 项判定回归（第 4、5a 节）。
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

## 3. RC05–RC06：观察、安全观察 α 与上下文

**观察（`RCCore.obs`）。** 三个条款读取的内容组成一个观察：
- 客户端状态 `o_k`：已登记的请求和记录；
- 服务器状态 `o_s`：日志、已决定的组、写出字节；
- 服务器事件轨迹 `o_ls`；
- 客户端记录标签 `o_lj`；
- 写方区间证据 `o_w`（F128）。

HF 统一执行通过 `RCCore.obs_of` 给出观察，区间证据取客户端已确定文本的 `SOWrite.WSpans`。在每条 HF 运行上，这个证据存在而且唯一（`RCCore.obs_of_spans`）。

外部事实或实现轨迹通过自己的对应给出观察：区间来自独立证据，或者没有区间。`RCCore.dcore_obs` 只说明 HF 投影上是同一个谓词；外部事实的忠实对应仍需另外建立。

**安全观察（`RCCore.oexec o`，`RCCore.alpha u = oexec (obs_of u)`）。** 它是一个两组件的 `HISem.exec`：

| 组件 | 消息 | 视图 |
| --- | --- | --- |
| 0（客户端） | 已登记的请求 `c_sent` | `SNField.fview_of` |
| 1（服务器） | 服务器轨迹中被 `Took` 的请求（`RCCore.tooks`），连同起点 | `SNField.fview_of` |

来源关系 `RCCore.asrc`：服务器第 $j$ 条消息来自客户端第 $i$ 条消息，当且仅当它的起点等于区间证据中第 $i$ 个区间的起点。这个关系只由区间证据构造，不以请求来源成立为前提（F124）。

**上下文（RC06，F125）。** 上下文在运行之前固定，包括：
- 一条线路跳 `RCCore.wire`；
- 每个组件的入站形式 `cx`；
- 这一跳的授权 `t : RCCore.hop`，即它的改写和被授权的方面。

策略总是由 `RCCore.polc t` 构造，组件数固定为两个（`RCCore.polc_last`：`p_last = 1`），因此任何上下文都不能把语义条款变成真空成立。

直接连接上什么都不授权（`RCCore.t0`）。其他授权必须在评价之前固定，不能针对单个案例事后选择；授权成立是评价的前提，不是评价的结论。本阶段不研究授权策略的一般性质。

## 4. RC07–RC14：条款、可判断范围、DCore03 与违反

谓词先在观察上定义，再通过 `obs_of` 搬到统一执行上：`RCCore.CReq`、`RCCore.CSem`、`RCCore.CResp`、`RCCore.DCore03`、`RCCore.Viol03`、`RCCore.Judged`、`RCCore.Safe03`、`RCCore.Gap03` 分别是 `OReq`、`OSem`、`OResp`、`ODCore`、`OViol`、`OJudged`、`OSafe`、`OGap` 在 `obs_of u` 上的取值。

| 条款（观察层） | 定义 | 可判断（`RCCore.OJudged` 的分量） | 违反（`RCCore.OViol` 的分量） |
| --- | --- | --- | --- |
| `RCCore.OReq` | 对每个区间证据 `w`，`SOEvent.R1e w o_ls`。在 HF 上等于 `JR1e`（`RCCore.creq_jr1e`） | `RCCore.ReqJudged`：区间证据存在且唯一 | `RCCore.ReqViol`：存在区间证据 `w`，且 `¬R1e w o_ls`。在 HF 上等价于 `¬JR1e`（`RCCore.reqviol_jr1e`） |
| `RCCore.OSem` | `SNField.R3h cx wire (polc t) (oexec o)`，可拆成 `RCCore.SemCore` 与目标保持（`RCCore.r3h_split`） | `RCCore.SemJudged`：`SNTarget.TargetJudged`，即每条消息的输入目标身份都可确定 | `RCCore.SemViol`：有区间证据，并且 `¬SemCore` 或 `¬SNTarget.TargetIntegrity` |
| `RCCore.OResp` | `InstAttribRV o_k o_s o_lj` | `RCCore.RespJudged`：在 `RCCore.RespScope` 内，并且当前未完成组（`c_owner`）没有记录 | `RCCore.RespViol`：`RespScope ∧ ¬OResp` |

`RCCore.RespScope` 指客户端仍在读取，并且没有看到输入的结束（`c_end = EOpen`）。

各项整改在定义里的落实：
- **RC11、F126，按消息判断目标：** 目标违反直接用 `¬TargetIntegrity`，不再要求 `TargetJudged`。`TargetIntegrity` 对每条消息都以 `SNTarget.IdentT` 为前提，所以身份无法确定的消息不会构成违反，也不会遮蔽另一条已经确定的目标违反（`RCCore.target_failure_viol`）。`TargetJudged` 只用于完整的安全判定。`IdentT`（身份可确定）和 `SNTarget.Compliant`（符合规范形式）仍然分开。
- **RC12、F127，未完成组与关闭定界：** 当前未完成组已经有消费记录时，该观察不算完全可判断，其他条款都没有违反时记为缺口。完整组上的确定违反照常构成违反，与是否存在未完成组无关（`RCCore.complete_failure_viol`）。没有任何响应记录的流水线前缀仍然可以判为安全，不会因为“还在等待最终响应”变成缺口。客户端看到输入结束（`EFin` 或 `ELost`）之后的状态不在 `RespScope` 内，以关闭定界的组因此不会被判为违反。“`RespScope` 内不会出现以关闭定界的完整组”在 HF 运行语义上还没有一般证明，已登记为 O-RC-7。
- **F128，区间证据缺失：** 缺少写方区间证据时，请求来源和依赖来源的语义条款不能独立产生违反，也不能获得整体安全判定；响应归属的确定违反仍然有效（`RCCore.no_spans_no_req`；F130 措辞，RC-B 起证据还须唯一并与登记请求一一对应，见 [`sd-ii-rc-b.md`](sd-ii-rc-b.md)）。区间缺失不会被解释为来源完整；服务器消息因此没有来源时，也不会被计为语义违反。

**RC13、RC14：** `ODCore = OReq ∧ OSem ∧ OResp`；`OViol = ReqViol ∨ SemViol ∨ RespViol`。所有已经确定的失败都计为违反，与观察中的其他缺口无关。

已建立三个两两互斥的判定谓词：

| 判定 | 定义 | 已证明 |
| --- | --- | --- |
| 安全 `RCCore.OSafe` | `ODCore ∧ OJudged` | `RCCore.osafe_not_viol` |
| 违反 `RCCore.OViol` | 某个条款在其可判断范围内失败 | `RCCore.oviol_not_dcore` |
| 缺口 `RCCore.OGap` | 没有违反，且不是完全可判断 | `RCCore.ogap_not_safe`、`RCCore.ogap_not_viol` |

补充说明：
- `RCCore.ojudged_dichotomy`：完全可判断且没有违反时，`ODCore` 不可能不成立（双重否定形式，不用经典公理）。
- 本报告不宣称已经建立可计算的三值判定程序。
- 历史评价用 `Viol03`、`OViol` 表达安全违反。$\neg DCore03 \not\Rightarrow Viol03$：存在观察缺口时，仅证明 `DCore03` 不成立，不能算作成功解释了历史安全违反。

## 5. RC15–RC16：同一执行上的见证

| 见证 | 执行 | 结论 |
| --- | --- | --- |
| `RCWit.rc_normal` | `RCWit.pipe_u`：客户端流水线发出两个 GET，服务器读取两个请求，各回一个 200，客户端读完。它是 HF 联合运行（`RCWit.pipe_utr`，14 步） | `Safe03 cx0 t0 pipe_u`：三个条款全部可判断并且成立 |
| `RCWit.rc_violation` | `RCWit.lax_u m`：HS274 的运行。服务器为空闲连接写出自己的 408；`Must` 级客户端丢掉 408 的头部，登记一个 GET，再把剩余部分当作 200 读取。它是 HF 联合运行（`RCWit.lax_utr`，9 步） | 对任意 `cx`、`t`：`Viol03`、`Judged`、`CReq`、`CSem` 都成立，`¬CResp` |

正常见证里的计算事实：
- `RCWit.pipe_tooks`：服务器取走两个 GET，起点分别是 0 和 `|gu|`。
- `RCWit.pipe_msgs`：消息区间等于客户端区间。
- `CResp` 由 `SOResp.inst_attrib_rv` 在 `RCCore.utr_strun` 上得到。

违反见证里的计算事实：
- `RCWit.lax_tooks`、`RCWit.lax_msgs`：服务器没有取走任何请求，所以 `CSem` 对任何上下文都成立且可判断。这一点是真空成立：这个见证足以说明请求方向的两个条款推不出响应归属，但不说明在复杂请求语义处理下的独立性。
- `CReq` 成立：服务器处理的消息为空，不越出客户端的区间。
- `CResp` 失败：由 `RCWit.lax_recs` 和 `RCCore.rv_recs`，归到 `SOResp.lax_not_rv`。

所以这一违反只来自响应归属。

**对评审问题的回答**（“如果某个历史现象恰好违反 HF 规定的协议行为，是否仍然能在 DCore v0.3 上评价它？”）：可以，在两个层次上。
- **HF 运行层：** 执行域只要求 HF 联合运行，不要求两端合规。违反见证的客户端配置是 `Must` 级（`HSIdle.cl_lax`），不遵守 `Should`（`HSIdle.head_known_not_attrib` 中的 `~ obeys (c_lv c) Should`），DCore v0.3 照样给出裁决。
- **观察层：** HF 的端模型不能产生的行为（例如实现按 HF 不允许的方式分帧），用 `RCCore.ODCore` 在观察上评价（第 6 节）。

## 5a. 判定回归（F126–F128，`theories/RCReg.v`）

这些回归都是手工构造的观察，不要求是 HF 可达执行（评审允许）。每个观察两个方向各有两条请求；除非另有说明，响应部分都是“没有记录、没有完整组”，因而可判断且成立。

| 回归 | 情形 | 判定 |
| --- | --- | --- |
| `RCReg.reg_t_safe` | 两个目标都可判断且保持 | `OSafe` |
| `RCReg.reg_t_gap` | 一个目标身份未知，其余保持 | `OGap` |
| `RCReg.reg_t_viol` | 一个目标身份未知，另一个目标的路径确定改变 | `OViol`，并且 `¬SemJudged` |
| `RCReg.reg_f_viol` | 一个目标身份未知，另一条请求的字段确定改变 | `OViol`，并且 `¬SemJudged` |
| `RCReg.reg_t_safe`（F127-a） | 没有任何响应记录的流水线前缀 | `OSafe` |
| `RCReg.reg_open_gap` | 当前未完成组已有一条记录，其他都成立 | `OGap` |
| `RCReg.reg_open_viol` | HS274 的完整组违反，同时还有一条未完成组的记录 | `OViol`，并且 `¬RespJudged` |
| `RCReg.reg_nospans` | 没有写方区间证据 | `OReq` 真空成立，但 `¬ReqJudged`，判定为 `OGap` |

## 6. RC17：HS 与 IV 可引用的接口

| 名称 | 结论 | 前提 |
| --- | --- | --- |
| `RCCore.creq_iff` | `CReq u ↔ SOEvent.R1e w (uls u)` | `UTr`、`WSpans 0 (c_sent k) (ctext k) w` |
| `RCCore.cresp_guarantee` | `CResp u` | `UTr`、每步 `SOFour.StepKeeps`、`HSIdle.BodyAgrees`、`reads` |
| `RCCore.cresp_violation_drift` | `¬CResp u` ⇒ ¬¬ 存在一步漂移的客户端步骤 | `UTr`、`BodyAgrees`、`reads` |
| `RCCore.utr_jtr`、`RCCore.utr_trun`、`RCCore.utr_jrun`、`RCCore.jrun_utr` | 统一执行与 HF 已有运行形式的对应 | 无 |
| `RCCore.dcore_obs` | `DCore03` 等于观察层 `RCCore.ODCore` 在 `RCCore.obs_of u` 上的取值（HF 投影一致性；外部事实的忠实对应需另行建立） | 无 |
| `RCCore.obs_of_spans`、`RCCore.reqviol_jr1e` | HF 运行上区间证据存在且唯一；请求违反等价于 `¬JR1e` | `UTr` |
| `RCCore.U_cli`、`RCCore.U_srv` | 逐步构造统一执行 | 一步 HF 客户端或服务器转换 |
| `RCCore.creq_jr1e`、`RCCore.cresp_rv`、`RCCore.obs_of_fin` | 统一执行上的条款展开成 `JR1e`、`InstAttribRV`；已知最终状态时观察的具体形式 | 无 |

- **HS 要陈述的协议定理：** 对每条 HF 统一执行，在 `Keeps`、`BodyAgrees` 等协议义务下得到 `Safe03` 或 `Gap03`，不出现 `Viol03`。请求侧还需要 O-O1-1（`CReq` 在每条运行上成立）。
- **IV 需要的证据：** 一个观察 `RCCore.obs`，包括：
  - 写方区间的独立证据 `o_w`；没有就明确登记缺失，此时请求与依赖来源的语义条款不产生违反、不能判为安全，响应归属的确定违反仍然有效；
  - 客户端一侧：已登记请求、记录；
  - 服务器一侧：日志、已决定的组、写出字节；
  - 服务器事件轨迹和客户端记录标签。

  IV 不需要证明实现是 HF 运行。

## 7. RC18：每项违反的独立含义与证明状态

| 违反 | 独立的 HTTP 含义 | 证明状态 |
| --- | --- | --- |
| `ReqViol`（HF 上即 `¬CReq`） | 服务器处理的某条消息的边界与客户端已确定的消息区间不一致：起点不对，或越过结尾 | 定义已接入；HF 单连接上的违反见证未构造。HS 主张 HF 运行上不出现（O-O1-1） |
| `SemViol` 中的 `¬SemCore` | 在有区间证据时，服务器读到的请求没有来源，或者方法、未授权字段、内容与来源不同 | 定义已接入；观察层回归 `RCReg.reg_f_viol`（字段）；单连接 HF 上的违反见证未构造 |
| `SemViol` 中的 `¬TargetIntegrity` | 某条输入目标身份可确定的消息，其目标身份在未授权的分量上改变 | 观察层回归 `RCReg.reg_t_viol`；HF 上的违反见证未构造 |
| `RespViol` | 客户端仍在读取且没有看到输入结束时，某个完整组的记录与登记请求对应的响应实例不一致 | 违反见证 `RCWit.rc_violation`；条件性解释 `RCCore.cresp_violation_drift` |

多跳需求（初步分类，RC-B 逐项定案）：
- `R1` 与 `R7` 的单元可以在后端连接上评价，前端作为客户端一端。
- `R3` 单元 PH-10、24、29、30 是线路跳上的差异，也可以在后端连接上表达。
- 需要代理自身授权改写或重新生成字段的现象（O-SDIIO-1）需要多跳观察。它们留在分母中，在单连接核心上登记为“缺口”。

## 8. 遗留义务

| 编号 | 内容 | 状态 | 阻塞冻结 |
| --- | --- | --- | --- |
| O-RC-1 | 从同一条 HF 联合执行构造 `(k, s, ls, lj, α)` | DONE（`RCCore.UTr`、`RCCore.obs_of`） | 否 |
| O-RC-2 | 目标身份不可判断 | DONE（`RCCore.SemJudged`、`RCCore.target_failure_viol`、`RCCore.untargeted_still_judged`） | 否 |
| F125 | 策略固定为两组件 | DONE（`RCCore.polc`、`RCCore.polc_last`） | 否 |
| F126 | 目标违反按消息判断 | DONE（`RCCore.SemViol`；回归 `RCReg.reg_t_viol`、`RCReg.reg_f_viol`） | 否 |
| F127 | 未完成组与关闭定界进入缺口 | DONE（`RCCore.RespJudged`、`RCCore.RespScope`；回归 `RCReg.reg_open_gap`、`RCReg.reg_open_viol`） | 否 |
| F128 | 写方区间证据 | DONE（`RCCore.o_w`、`RCCore.no_spans_no_req`；回归 `RCReg.reg_nospans`） | 否 |
| O-RC-7 | HF 运行上：`RespScope` 内不会出现以关闭定界的完整组（一般证明） | OPEN（RC-B） | 否 |
| O-RC-3 | 21 个单元在 DCore03 上逐项回归 | OPEN（RC-B） | 是 |
| O-RC-4 | 跨组响应边界是否需要独立条款（含 O-O1-5） | OPEN（RC-B） | 是 |
| O-RC-5 | 多跳观察对应：正式定义或登记为限制（含 O-SDIIO-1） | OPEN（RC-B） | 是 |
| O-RC-6 | 请求来源违反的观察层见证，以及语义违反在 HF 可达执行上的见证 | PARTIAL（字段与目标已有观察层回归） | 否 |
| O-O1-1 | `CReq` 在每条 HF 运行上成立（HS 主导） | OPEN | 否 |
