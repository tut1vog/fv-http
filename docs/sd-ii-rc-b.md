# SD-II-RC-B：DCore v0.3 的回归与冻结

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 #720 复审完成 RC-B，并按 #722 评审整改 F131–F133。新结果放在 `theories/RCB.v`，F129 的整改在 `theories/RCCore.v`，新增回归在 `theories/RCReg.v`，登记在 `evidence/sd-ii-rc/rc-b.json`。所有新定理都闭合于全局上下文（不依赖公理）。

历史回归的目标是 $F_h \Rightarrow OViol$，不再是 $F_h \Rightarrow \neg DCore$。旧证明没有直接继承，每个单元都重新检查过。

## 五个问题

1. **本轮使统一的 DCore v0.3 向前推进了什么？** 21 个历史单元全部按 $F_h \Rightarrow OViol$ 重新检查。PH-01、PH-09、PH-23 的严格对应迁移到了 `OViol`。PH-40 的严格对应撤回（F131），登记为关闭定界观察上的缺口；PH-42 的旧条件性证据保留，但没有迁移到 v0.3（F132）。跨组响应边界已经由 `CResp` 覆盖（`RCB.cross_group_03`），不需要第四条款。DCore v0.3 的定义按第 8 节冻结。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** F129：外部区间证据缺失或相互冲突时，不再产生请求违反，也不再从默认区间建立虚假来源。F130：整改后的措辞与 `reg_open_viol` 的行为一致。
3. **本轮新增或保留了哪些严格历史解释？** v0.3 上：严格对应 3 项（PH-01、PH-09、PH-23），已建立的条件性对应 0 项，定义层面 16 项；PH-40 是历史前提与新版适用范围之间的缺口，PH-42 的旧条件性对应尚未迁移。v0.2 上的统计是 4、1、16。历史解释能力的下降如实登记，没有为保住数字修改 `RespScope`。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** 没有阻塞冻结的项。保留的非阻塞限制见第 7 节：多跳观察对应、O-RC-6、O-RC-7、PH-40 的缺口、PH-42 未迁移、请求来源在每条 HF 运行上成立（O-O1-1）。
5. **下一轮是否可以进入下一个阶段？** 可以冻结 DCore v0.3，进入 SD-II-P-I（Kettle 的 24 个历史现象）。

## 1. F129、F130（RC19–RC22）

`RCCore.SpansOK o w` 要求同时满足三条：
- 区间证据 `w` 存在；
- 证据唯一：每个满足 `o_w` 的区间都等于 `w`；
- 每条登记请求恰好对应一个区间。

规则如下：
- 请求条款可判断（`RCCore.ReqJudged`）、请求违反（`RCCore.ReqViol`）和语义违反（`RCCore.SemViol`）都以 `SpansOK` 为前提。
- 来源关系 `RCCore.asrc` 改为用 `nth_error` 读区间，不再使用默认值 `(0, 0)`。
- 证据相互冲突时（`RCCore.conflicting_spans`），不存在可用证据，于是由 `RCCore.no_spans_no_req` 得出：请求条款和依赖来源的语义条款既不产生违反，也不能得到安全判定。

F130 的统一表述：**缺少可用的写方区间证据时（缺失或冲突），请求来源和依赖来源的语义条款不能独立产生违反，也不能获得整体安全判定；响应归属的确定违反仍然有效。**

| 写方证据 | 响应归属 | 整体判定 | 依据 |
| --- | --- | --- | --- |
| 缺失 | 没有确定违反 | Gap | `RCReg.reg_nospans` |
| 冲突 | 没有确定违反 | Gap | `RCReg.reg_conflict` |
| 缺失 | 确定违反 | Viol | `RCReg.reg_open_viol`（它的观察没有区间证据：`RCReg.reg_open_viol_nospans`） |
| 缺失或冲突 | 任意 | 不可能 Safe | `RCCore.no_spans_no_req` |

HF 运行上的结论不受影响：`RCCore.obs_of_spans` 现在给出 `SpansOK` 所需的唯一性和长度（`SOWrite.wspans_len`）。

## 2. 21 个历史单元的逐项回归（RC26–RC31）

| 单元 | v0.2 条款 | v0.3 的形式化（$F_h \Rightarrow OViol$） | 前提 | 级别 |
| --- | --- | --- | --- | --- |
| PH-01 | R1t（请求） | `RCB.ph01_03`：`StartInside w (msgs ls)` ⇒ `OViol`；HF 形式为 `RCB.ph01_03_hf` | `SpansOK o w` | 严格（保持） |
| PH-09、PH-23 | R1t（请求） | `RCB.ph09_03`：`TwoInOne` ⇒ `OViol` | `SpansOK o w` | 严格（保持） |
| PH-03、PH-04、PH-05、PH-07、PH-08、PH-18、PH-19、PH-20、PH-21、PH-32、PH-33 | R1t（请求，第二种：起点不对） | `RCB.boundary_03`，`StartInside` 分支 | `SpansOK`、区间互斥且非空（HF 上由 `SOWrite.wspans_contig`、`SOWrite.wspans_nonempty` 给出） | 定义层面（保持） |
| PH-06 | R1t（请求，第三种：越过结尾） | `RCB.boundary_03`，`Straddles` 分支 | 同上 | 定义层面（保持） |
| PH-29 | R3keep（方法） | `RCB.method_differs_03` | `SpansOK`、服务器至少一条消息、方法未授权 | 定义层面（保持） |
| PH-24 | R3keep（内容） | `RCB.content_differs_03` | 同上，内容未授权 | 定义层面（保持） |
| PH-10、PH-30 | R3keep（线路跳上 Host 以外的字段） | `RCB.wire_field_differs_03` | 同上，字段未授权 | 定义层面（保持） |
| PH-40 | R1t（响应） | 数学命题 `RCB.ph40_03`：`RespScope ∧ RCB.OneOverTwoO` ⇒ `OViol`（`OneOverTwoO` 指一条记录覆盖某个完整组写出文本中的两个响应）。它不是 PH-40 的历史对应，见下文 | 冻结事实没有给出 `RespScope`、同一完整组与组文本位置 | 缺口（v0.2 为严格；F131 撤回） |
| PH-42 | R7p | 没有迁移到 `OViol`：`Inversion` ⇒ 旧候选违反已有定理（v0.1 `SLHist.ph42_core`，v0.2 `SMCore.ph42_02`、`SMCore.ph42_02t`），`Inversion` ⇒ `OViol` 未证明 | 冻结事实对 `Inversion` 的支持仍是条件性的 | 未迁移（v0.2 为条件性；F132） |

统计（F132）：

| 指标 | DCore v0.2 | DCore v0.3 RC-B |
| --- | ---: | ---: |
| 本次回归单元 | 21 | 21 |
| 限定事实表示下的严格对应 | 4 | 3 |
| 已建立的条件性历史对应 | 1 | 0 |
| 定义层面对应 | 16 | 16 |
| 历史前提与新版适用范围存在缺口 | — | 1（PH-40） |
| 旧版条件性对应尚未迁移 | — | 1（PH-42） |

没有为保持数字而放宽证据要求：外部观察上的每一项都要求 `SpansOK`；PH-40、PH-42 按迁移状态登记，不继承旧等级。

**PH-40 的退化（F131）。** SD-II-L 接受的 PH-40 事实（F-119、F-120）是：前端把 100-continue 当作以关闭定界的响应，一直读到连接关闭。v0.3 的命题 `RCB.ph40_03` 要求的前提与这项事实对不上：

| 比较项 | 冻结的历史事实 | `ph40_03` 的要求 |
| --- | --- | --- |
| 一次读取涵盖两条响应 | 有依据（`SLHist.OneOverTwo`） | 要求 |
| 客户端仍在读取（`reads`） | 未建立 | 要求 |
| 客户端输入仍开放（`EOpen`） | 与“读到关闭”冲突 | 要求 |
| 两条响应属于同一完整组 | 未充分建立 | 要求 |
| 对应实际组文本与位置 | 未建立映射 | 要求 |

所以 `ph40_03` 是一个新的条件性数学命题，不是 PH-40 的历史对应。三件事分开登记：
- 组内覆盖排除：`RCB.ph40_03`（`RespScope` 内，完整组的一条记录不能覆盖组内两条响应）；
- 跨组覆盖排除：`RCB.cross_group_03`（第 4 节）；
- 历史事实对应：PH-40 的事实落在以关闭定界的观察上，在 `RespScope` 之外，登记为缺口，留待 SD-II-P 重新评价。

只有给出忠实的执行表示，证明历史事实在某个合法观察位置满足这些前提，才能恢复严格等级。

## 3. SD-II-M、N、O 正常对照（RC23–RC25）

| 对照 | v0.3 的结论 | 依据 |
| --- | --- | --- |
| 流水线（O） | 统一执行上判为 `Safe03` | `RCWit.rc_normal` |
| 所有 steady 且分帧一致的 HF 运行（M、O 中这一类的正常对照） | 响应条款成立，不会重新引入响应误判 | `RCB.steady_no_resp_viol`（每条 steady 运行都是统一执行：`RCB.steady_utr`） |
| 排出、拒绝、空闲 408（O） | 服务器没有取走请求时，语义条款成立并且可判断 | `RCB.no_took_sem`；请求侧的 `R1e` 在各自轨迹上成立（`SOCtl.ctl_drain`、`SOCtl.ctl_early`、`SOCtl.ctl_idle`） |
| 对齐读取 | 不构成请求违反 | `RCB.req_aligned` |
| 消息语义（N）：Host 与连接选项、授权改写 | `CSem` 就是 SD-II-N 的 `R3h`，误判修正原样保留 | `SNField.R3h`；目标身份不可判断的情形见 `RCReg.reg_t_gap` |

限制：排出、提前关闭和空闲 408 对照只有条款层面的证据，还没有逐个构造成统一执行。

## 4. 跨组响应边界（RC32）

裁决：**不增加第四条款。** `RCB.cross_group_03` 证明（事件谓词 `RCB.CrossGroupO`），在 `RespScope` 内，完整组的一条记录的终点越过该组写出文本的结尾，就构成 `OViol`。`CrossGroupO` 的直接事实只是越过所属组文本末尾，并不要求下一组实际存在；`CResp` 已经把每条记录限制在所属组之内（`SOResp.piece_within`）。组内一条记录覆盖两个响应的情形由 `RCB.ph40_03` 排除。O-O1-5 与 O-RC-4 以此闭合（#722 评审批准）。这两个定理都是 `RespScope` 内的数学结论，不提供 PH-40 的历史对应（第 2 节）。

## 5. 请求来源与消息语义的违反对照（RC34）

| 对照 | 判定 | 依据 |
| --- | --- | --- |
| 服务器第二条消息从客户端第一条中间开始 | 请求条款失败，构成 `OViol`，且请求可判断；语义条款没有证明成立 | `RCB.req_start_inside` |
| 服务器两条消息都落在客户端第一条之内 | 同上 | `RCB.req_two_in_one` |
| 对齐读取 | 不构成请求违反 | `RCB.req_aligned` |
| 一个目标未知，另一个目标改变 | 语义条款构成违反；请求条款成立（`RCReg.sp2_req`） | `RCReg.reg_t_viol` |
| 一个目标未知，字段改变 | 同上 | `RCReg.reg_f_viol` |
| HS274 | 只有响应条款构成违反 | `RCWit.rc_violation` |

结论（F133）：
- 请求来源违反已有独立的推导路径（`RCCore.ReqViol`）和观察见证。
- 这些见证可能同时违反语义条款中的 `SourceExists`：在 `req_start_inside` 中，服务器第二条消息起点为 1，而客户端消息的起点是 0 和 2，按 `RCCore.asrc` 它没有来源。即使双方的字段、方法和内容完全相同，来源条件也不成立。
- 只有响应条款有“其余两个条款都成立”的见证（`RCWit.rc_violation`）。请求条款相对于其他条款的逻辑独立性尚未建立。本轮不研究条款的最小性或冗余，这不影响三条款结构的冻结。

## 6. 多跳观察、适用范围与接口（RC33、RC35、RC36）

**多跳（RC33）：** 首版冻结的是单连接核心。多跳观察对应（O-SDIIO-1、O-RC-5）登记为限制，不做形式化。处理方式：
- 需要代理授权改写或重新生成字段的现象，在单连接核心上判为缺口，不计为违反，也不从分母中删除。
- 线路跳上的差异（PH-10、24、29、30）在后端连接上评价，前端作为客户端一端。

**适用范围（RC35）：**
- HF 正式执行：所有条款都可直接评价，区间证据由 `RCCore.obs_of_spans` 保证。
- 外部观察：需要可用的区间证据（`SpansOK`），以及与登记请求序列对应的服务器轨迹和客户端记录；`RCCore.dcore_obs` 只说明 HF 投影一致，忠实对应要单独建立。

**HS、IV 最终接口（RC36）：**
- RC-A 的接口：`RCCore.creq_iff`、`RCCore.cresp_guarantee`、`RCCore.cresp_violation_drift`、`RCCore.obs_of_spans`、`RCCore.reqviol_jr1e`。
- 本轮新增：`RCB.steady_no_resp_viol`、`RCB.no_took_sem`、`RCB.boundary_03`、`RCB.method_differs_03`、`RCB.content_differs_03`、`RCB.wire_field_differs_03`、`RCB.ph40_03`、`RCB.cross_group_03`。

## 7. 保留的限制（不阻塞冻结，#722 评审裁决）

| 编号 | 内容 |
| --- | --- |
| O-RC-5 | 多跳观察对应没有形式化；依赖代理改写的现象判为缺口 |
| O-RC-7 | HF 运行上 `RespScope` 内不出现以关闭定界的完整组，没有一般证明。目前只能说已排除客户端看到输入结束之后的状态；PH-40 的退化由此而来 |
| O-O1-1 | `CReq` 在每条 HF 运行上成立（HS 主导） |
| PH-40 | 历史事实（读到连接关闭）落在 `RespScope` 之外，v0.3 上登记为缺口（F131），留待 SD-II-P 重新评价 |
| PH-42 | 旧条件性证据保留；`Inversion` ⇒ `OViol` 未迁移（F132） |
| O-RC-6 | HF 可达执行上的请求违反和语义违反见证未构造（观察层已有）；协议域可能排除某些违反，交由 HS 判断 |
| RC23-25 | 排出、提前关闭、空闲 408 对照只有条款层面的证据 |

## 8. 冻结（RC37、RC38）

DCore v0.3 冻结为以下定义：
- `RCCore.DCore03`、`RCCore.Viol03`、`RCCore.Safe03`、`RCCore.Gap03`；
- 它们的观察层形式 `RCCore.ODCore`、`RCCore.OViol`、`RCCore.OSafe`、`RCCore.OGap`；
- 上下文由 `RCCore.polc`（两组件）、`RCCore.t0`（直接连接）、`RCCore.wire` 固定。

依赖的已有定义：`SOWrite.JR1e`、`SOEvent.R1e`、`SNField.R3h`、`SNTarget.TargetIntegrity`、`SNTarget.TargetJudged`、`SOResp.InstAttribRV`、`HFConn.JStep`。

冻结的提交是本 PR 合入 main 的提交。冻结之后，DCore v0.3 的定义只在发现直接影响判定可信度的根本缺陷时修改；历史评价统计 `OViol`，不统计 $\neg DCore03$。

## 9. RC19–RC38 的状态

| 项 | 内容 | 状态 |
| --- | --- | --- |
| RC19、RC20、RC21、RC22 | F125–F128（#720），F129、F130（本轮） | DONE |
| RC23、RC24、RC25 | SD-II-M、N、O 正常对照 | DONE（排出、提前关闭、空闲 408 只有条款层面的证据） |
| RC26、RC27、RC28、RC29 | 21 个单元 | DONE |
| RC30 | PH-01、09、23、40 的严格对应 | DONE（PH-01、09、23 保持；PH-40 撤回，登记为缺口） |
| RC31 | PH-42 | DONE（旧条件性证据保留，v0.3 未迁移） |
| RC32 | 跨组边界 | DONE（不增加第四条款） |
| RC33 | 多跳 | PARTIAL（登记为限制 O-RC-5） |
| RC34 | 请求与语义违反对照 | DONE（请求条款的独立性未建立，F133） |
| RC35 | 历史观察与 HF 的适用范围 | DONE |
| RC36 | HS、IV 最终接口 | DONE |
| RC37 | 定义与依赖冻结 | DONE |
| RC38 | 冻结报告 | DONE（本文） |
