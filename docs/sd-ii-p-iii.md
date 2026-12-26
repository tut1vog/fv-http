# SD-II-P-III：冻结候选 DCore v0.3 的 47 项汇总评价

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

**评价锚点。** 冻结提交 `1915812dfedd118acce46729529300ff8c9f02be`（#722）。本轮汇总 SD-II-P-I（`evidence/sd-ii-p/kettle24.json`）与 SD-II-P-II（`evidence/sd-ii-p/rest23.json`）。比较的三个版本是：SD 1.0（`evidence/sd-ii-k/history.json` 的 `sd10_definition`）、DCore v0.2（`evidence/sd-ii-m/core.json`）、DCore v0.3。v0.1（`SKHist.DCore`）只作补充比较。本轮不新增安全定义，不修改冻结版本，不开展新的元理论研究，也不实施任何方向建议。汇总登记在 `evidence/sd-ii-p/summary47.json`，检查脚本是 `scripts/check-sd-ii-p-iii.py`。

## 五个问题

1. **本轮使统一的 DCore v0.3 向前推进了什么？** 完成了冻结候选的最终评价：47 项逐项比较三个版本，说明版本变化的原因，并审查 17 个只到定义层面的单元离严格对应还缺什么。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** v0.3 相对 SD 1.0 的净增长只有 5 项（PH-10、PH-24、PH-29、PH-30、PH-39），全部在 Kettle 子集。其余研究来源仍是 4/23。没有解释的现象集中在五类语义上（第 4 节），其中多数不是请求边界失步。
3. **本轮新增或保留了哪些严格历史解释？** 没有新增。严格对应仍是 3 项（PH-01、PH-09、PH-23）。17 个定义层面单元中，8 个是优先审查的候选单元：已有可直接使用的一般定理，只缺事实表示的审查（第 3 节）。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** 没有。冻结候选的评价到此完成。
5. **下一轮是否可以进入下一个阶段？** 可以进行方向裁决。第 3 节的审查表明，提高现有定义证明深度的路线成本低、范围清楚；第 4 节的五类缺口都需要先裁决是否属于 Desync 核心。是否启动 DCore v0.4 由评审决定。

## 1. 三版本完整比较（P-III-1）

列的含义（F143）：限定历史对应分两步，$F_h \Rightarrow P_h \Rightarrow OViol$。
- 事件谓词 $P_h$：`StartInside`、`Straddles`、`TwoInOne`、`CrossGroupO`，或消息语义条款中某一项的失败。
- $F_h \Rightarrow P_h$：冻结历史事实到事件谓词的对应。“SD-II-L 审查通过”的只有 PH-01、PH-09、PH-23。其余单元都是“待事实表示审查”，即只有读法，历史对应没有完成。
- $P_h \Rightarrow OViol$：Rocq 定理，前提（`SpansOK`、`RespScope` 等）见 SD-II-P-I、P-II。只有两步都完成，才是完整的限定历史对应。
- 独立含义：反方向的已知结论，分为结构事实、已证明失效的独立保证和未证明的进一步后果（F144）。能构造一个区分两个值的函数，不等于证明某项预先确定的安全决策发生变化。
- 未完成：对已解释的单元，是来源事实中尚未确定的部分（`evidence/sd-ii/coverage.json`）；对未解释的单元，是判定原因。

例如 PH-05：冻结历史事实 ⇒ `StartInside` 待事实表示审查；`SpansOK ∧ StartInside ⇒ OViol` 已有 Rocq 定理；完整的限定历史对应尚未完成。

| 单元 | 来源 | SD 1.0 | v0.2 | v0.3 | 条款 | 事件谓词 $P_h$ | $F_h \Rightarrow P_h$（历史事实对应） | $P_h \Rightarrow OViol$ | 独立含义（结构、保证、未证明） | 未完成 | 变化原因 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| PH-01 | CRLF2026、HINDAWI2022、K2019、K2022、K2025、TOPCUOGLU2025、TREQS | ENTAILED | R1t（请求），严格 | 严格 | CReq | `StartInside` | SD-II-L 审查通过 | `RCB.ph01_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 多数案例没有给出完整的字节与后端实际取走的内容；EB-II 中这些单元的结论尚未得到充分性复核 | 不变 |
| PH-02 | GARDEN、HINDAWI2022、K2019、TREQS、WATCHFIRE2005 | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 来源事实不足以确定 StartInside 或 Straddles | 不变 |
| PH-03 | CWE444、GARDEN、HINDAWI2022、K2019、KLEIN2020、WATCHFIRE2005 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 多数案例没有给出完整的字节与后端实际取走的内容；EB-II 中这些单元的结论尚未得到充分性复核 | 不变 |
| PH-04 | GARDEN、HDHUNTER | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | HDHunter 只给出两方结果，没有完整字节；EB 未编码 | 不变 |
| PH-05 | GUDIFU、K2022、K2025、TOPCUOGLU2025、TREQS | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 后端在哪些端点忽略内容、连接上随后是否有他人的请求，来源只给出例子 | 不变 |
| PH-06 | CRLF2026、K2025、KLEIN2020、WATCHFIRE2005 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `Straddles` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 提前响应的时机与后端实际取走的字节只在一个被测系统上报告；EB-II-C2 中两名编码者对 Q-END 有分歧（DSP-01） | 不变 |
| PH-07 | HDHUNTER、WATCHFIRE2005 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 多数案例没有给出完整的字节与后端实际取走的内容；EB-II 中这些单元的结论尚未得到充分性复核 | 不变 |
| PH-08 | K2022、KLEIN2020 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | EB-II-B 按 RQ-26 把 Q-CROSS 改为未决：来源只断言具名组件会这样，没有报告实际执行 | 不变 |
| PH-09 | CRLF2026 | ENTAILED | R1t（请求），严格 | 严格 | CReq | `TwoInOne` | SD-II-L 审查通过 | `RCB.ph09_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 下游实际收到的完整字节只在个别例子中给出 | 不变 |
| PH-10 | GARDEN、K2025 | OPEN | R3keep，定义层面 | 定义层面 | CSem | 非 Host 字段差异（`FieldIntegrity` 不成立） | 待事实表示审查 | `RCB.wire_field_differs_03`（Rocq） | 结构：非 Host 未授权字段的值改变；保证：该字段保持（`SNField.field_decision`，限标准列表字段且非存在性字段）；未证明：预先确定的安全决策改变 | 被遮蔽的字段是否影响分帧（例如遮蔽 Content-Length）来源没有说明；若影响分帧，同时落入 R1 | 新增（相对 SD 1.0）：消息语义条款；只覆盖非 Host 变体 |
| PH-11 | K2022 | REFUTED | 未覆盖 | 核心范围外 | — | — | — | — | — | 已确认的主要机制属于连接上下文授权检查，按 SD-II-K 的范围裁决不纳入 Desync 核心；SKHist.u2_first_only 说明这类违反可与核心性质共存；未在历史执行上建立 OSafe | 不变 |
| PH-12 | K2022 | OPEN | 未覆盖 | 后果未定 | — | — | — | — | — | 没有已确认的安全后果 | 不变 |
| PH-13 | TOPCUOGLU2025 | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 规范化：两方字节与 hnf 视图相同，CSem 成立 | 不变 |
| PH-14 | TOPCUOGLU2025 | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 规范化：需要 HIAdmit.R3canon | 不变 |
| PH-15 | GUDIFU | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 规范化 | 不变 |
| PH-16 | GARDEN、GUDIFU | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 规范化 | 不变 |
| PH-17 | WAFFLED | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 应用解释：冻结策略 polc 固定 hnf，没有外部参数位置 | 条件性路径消失：冻结策略固定 `hnf` |
| PH-18 | CF-PINGORA、CVE-2025-4366 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 连接上下一条请求的来源（攻击者自己还是其他访问者）来源只给出结果 | 不变 |
| PH-19 | K2021 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 降级写出的完整字节多数没有给出 | 不变 |
| PH-20 | K2021、K2022 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 降级写出的完整字节多数没有给出 | 不变 |
| PH-21 | K2022、K2025 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 降级写出的完整字节多数没有给出 | 不变 |
| PH-22 | FRAMESHIFTER | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 单一来源；后续请求未得到独立处理，并有将其解释为内容的事实描述；尚未建立足以判断提交来源违反的完整读取区间及处理状态，无法区分纯活性问题与同时存在的边界失步（F140） | 不变 |
| PH-23 | FRAMESHIFTER、K2021 | ENTAILED | R1t（请求），严格 | 严格 | CReq | `TwoInOne` | SD-II-L 审查通过 | `RCB.ph09_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 下游实际收到的完整字节只在个别例子中给出 | 不变 |
| PH-24 | K2021 | OPEN | R3keep，定义层面 | 定义层面 | CSem | 内容差异（`ContentIntegrity` 不成立） | 待事实表示审查 | `RCB.content_differs_03`（Rocq） | 结构：消息内容改变；保证：内容保持（`SNField.content_decision` 只说差异可被某个读取内容的判定观察到）；未证明：同上 | 后端读取的内容是否恰好在写方报文末尾结束（若提前结束，剩余字节同时构成 R1 违反） | 新增：消息语义条款 |
| PH-25 | K2021 | OPEN | 未覆盖 | 后果未定 | — | — | — | — | — | 没有已确认的安全后果 | 不变 |
| PH-26 | K2021 | OPEN | 未覆盖 | 后果未定 | — | — | — | — | — | 没有已确认的安全后果 | 不变 |
| PH-27 | K2021 | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 协议转换步骤，单连接核心之外（O-RC-5） | 不变 |
| PH-28 | K2021 | OPEN | 未覆盖 | 后果未定 | — | — | — | — | — | 没有已确认的安全后果 | 不变 |
| PH-29 | K2021 | OPEN | R3keep，定义层面 | 定义层面 | CSem | 方法差异（`MethodKept` 不成立） | 待事实表示审查 | `RCB.method_differs_03`（Rocq） | 结构：`MethodKept` 不成立；保证：未授权的方法保持（由 `RCCore.SemCore` 的定义）；没有方法的判定定理，内容或字段判定定理不适用；未证明：同上 | 降级写出的请求行与后端读出的完整字节 | 新增：消息语义条款 |
| PH-30 | K2021 | OPEN | R3keep，定义层面 | 定义层面 | CSem | 非 Host 字段差异（`FieldIntegrity` 不成立） | 待事实表示审查 | `RCB.wire_field_differs_03`（Rocq） | 结构：非 Host 字段在后端消失（成为续行）；保证：非 Host 字段的解释与保持（`SNField.field_decision` 的范围）；未证明：同上 | 降级写出的完整字节 | 新增：消息语义条款；只覆盖非 Host 变体 |
| PH-31 | FRAMESHIFTER | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 单连接：协议转换与缓存语义（O-RC-5） | 不变 |
| PH-32 | K2022 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 浏览器复用连接的策略来自源码阅读（TS-BROWSER 的低一档依据） | 不变 |
| PH-33 | K2022 | ENTAILED | R1t（请求），定义层面 | 定义层面 | CReq | `StartInside` | 待事实表示审查 | `RCB.boundary_03`（Rocq） | 结构：`SMCore.r1p_violation`；保证：`SMCore.R1p` 失败，良构时为 `StartInside` 或 `Straddles`（`SNSource.r1p_boundary`）；未证明：跨用户后果 | 引用的事实来自服务器侧的同一案例（F-073）；浏览器侧的实际执行没有单独报告 | 不变 |
| PH-34 | CVE-2022-32213、NODE-2022-07 | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 单方解析器公告 | 不变 |
| PH-35 | CVE-2022-32215、NODE-2022-07、NODE-2022-09 | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 单方解析器公告 | 不变 |
| PH-36 | CVE-2022-32214、CVE-2022-35256、NODE-2022-07、NODE-2022-09 | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 单方解析器公告 | 不变 |
| PH-37 | NODE-2022-09 | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 单方解析器公告；下游读法未说明 | 不变 |
| PH-38 | HDHUNTER | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 单连接：服务器到应用的接口 | 不变 |
| PH-39 | K2021、K2025 | PARTIAL | 未覆盖 | 定义层面 | CResp | `CrossGroupO` | 待事实表示审查 | `RCB.cross_group_03`（Rocq） | 结构：记录越过所属组文本末尾（`RCB.CrossGroupO`）；保证：`SOResp.InstAttribRV` 失败（`SOResp.rv_one_over_two` 的逆否）；未证明：字节属于另一用户的响应 | EB-II-B 保留了 Q-CROSS、Q-END（实际执行），但充分性判为 INSUFFICIENT；EB-II-C2 两人都未决 | 新增：`CrossGroupO` 不要求下一组存在；只依据 F-033 |
| PH-40 | CRLF2026、K2025 | PARTIAL | R1t（响应），严格 | 缺口 | — | — | — | — | — | Kettle 2025 F-100 属于响应字段处理语义（候选语义覆盖缺口，是否属于 Desync 核心待裁决）；CRLF2026 F-119/F-120 是关闭定界观察（RespScope 之外，O-RC-7） | 退化：严格对应的事实与 `RespScope` 冲突（F131）；Kettle 事实 F-100 属于响应字段处理（F135） |
| PH-41 | CRLF2026 | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 越界读取是作者推测（F-114） | 不变 |
| PH-42 | HDHUNTER | REFUTED | R7p，条件性 | 未迁移 | — | — | — | — | — | Inversion ⇒ OViol 未证明（F132）；特定记录交换对照 SOResp.swap_not_r、SOResp.eswap_not_rv 违反相关候选，不是历史蕴含；生产次序有证据缺口（F141） | 退化：`Inversion` ⇒ `OViol` 未迁移（F132），生产次序有证据缺口（F141） |
| PH-43 | HDHUNTER | OPEN | 未覆盖 | 证据未决 | — | — | — | — | — | 下游取走剩余内容只是条件陈述 | 不变 |
| PH-44 | CRLF2026 | OPEN | 未覆盖 | 后果未定 | — | — | — | — | — | F-126：通常被阻断 | 不变 |
| PH-46 | CRLF2026 | OPEN | 未覆盖 | 后果未定 | — | — | — | — | — | 接收方读出的字段与后果未给出；响应字段语义不在 CResp 内 | 不变 |
| PH-53 | TOPCUOGLU2025 | OPEN | 未覆盖 | 缺口 | — | — | — | — | — | 应用解释 | 条件性路径消失：冻结策略固定 `hnf` |
| PH-54 | TOPCUOGLU2025 | OPEN | 未覆盖 | 后果未定 | — | — | — | — | — | 没有已确认的安全后果 | 不变 |

| 指标 | SD 1.0 | v0.1 | v0.2 | v0.3 |
| --- | ---: | ---: | ---: | ---: |
| 全部 47 项中推出违反 | 15 | 21 | 21 | 20 |
| Kettle 24 项 | 11 | 16 | 16 | 16 |
| 其余 23 项 | 4 | 5 | 5 | 4 |
| 严格历史对应 | — | — | 4 | 3 |
| 条件性历史对应 | — | — | 1 | 0 |

## 2. 版本变化的解释（P-III-2）

**（1）相对 SD 1.0，新增与丢失。** 新增 5 项，没有丢失。SD 1.0 推出的 15 项（PH-01、03、04、05、06、07、08、09、18、19、20、21、23、32、33）都是请求边界现象，v0.3 全部由 `CReq` 保留。新增的 5 项中：
- PH-10、PH-24、PH-29、PH-30 来自消息语义条款 `CSem`。PH-10、PH-30 只覆盖非 Host 变体；
- PH-39 来自响应归属条款 `CResp`（`RCB.cross_group_03`），只依据 F-033。

SD 1.0 对 PH-11、PH-42 有反例（REFUTED），对 PH-39、PH-40 部分推出（PARTIAL）。v0.3 中 PH-11 在核心范围外，PH-42 未迁移，PH-40 是缺口。

**（2）相对 v0.2，来自更严格证据要求的退化。**
- PH-40：v0.2 的严格对应依据 `SLHist.OneOverTwo` 与 CRLF2026 的 F-119。v0.3 不允许把相似结构的证明继承为历史对应，而冻结事实（读到连接关闭）与 `RespScope` 冲突（F131）。按来源拆分后，Kettle 子集中 PH-40 的事实是 F-100，属于响应字段处理（F135）。
- PH-42：v0.2 有条件性对应（`SMCore.ph42_02`、`SMCore.ph42_02t`）。v0.3 不接受用构造的交换运行代替历史蕴含（F132、F141）。
- 所有请求侧单元都新增了外部区间证据唯一且一一对应的前提（`RCCore.SpansOK`，F129）。没有单元因此退化，但每项定义层面读法都多了一项需要事实支持的前提。

**（3）来自候选定义自身观察范围的退化。**
- 响应观察范围 `RCCore.RespScope` 排除客户端看到输入结束之后的状态，所以以关闭定界的响应无法评价（PH-40 的 CRLF2026 事实，O-RC-7）。
- 策略固定为 `RCCore.polc`（`HIHttp.hnf` 视图，F125），v0.1 对 PH-17、PH-53 的条件性路径（外部解释参数）不再存在。
- 单连接核心：协议转换与多跳步骤（PH-27、PH-31）以及服务器到应用的接口（PH-38）不在执行内。HTTP/2 相关的已解释单元都只在后端连接上成立。

**（4）正常行为兼容性的改善换来的覆盖代价。**

| 改善 | 依据 | 代价 |
| --- | --- | --- |
| 统一执行与 HF 协议语义：两个流水线请求的见证判为安全；steady、分帧一致（`Framings`）且客户端仍在读取（`reads`）的 HF 运行，存在一条统一执行使 `CResp` 成立（存在性形式） | `RCWit.rc_normal`、`RCB.steady_no_resp_viol` | 历史事实必须映射到 HF 观察；只到读法的单元停在定义层面 |
| 未完成组、关闭后的状态记为缺口，不误判正在等待的流水线 | `RCCore.RespJudged`、`RCCore.RespScope`（F127） | PH-40 的关闭定界事实不可评价 |
| 策略结构固定：`RCCore.polc` 固定两组件结构与 `HIHttp.hnf` 规范化，授权策略 `t` 仍是参数；直接连接上的无授权保证来自 `RCCore.t0` | `RCCore.polc`、`RCCore.t0`（F125） | PH-17、PH-53 的条件性路径消失 |
| 区间证据缺失或冲突时不产生请求违反 | `RCCore.SpansOK`（F129） | 所有请求侧单元都需要区间证据的事实支持 |
| 目标身份不可判断时不掩盖其他目标的违反，也不误判 | `SNTarget.TargetJudged`（F126） | PH-10、PH-30 的 Host 变体只有条件性对应 |

净结果：相对 v0.2 少 1 项（失去 PH-40、PH-42，新增 PH-39）。现有正常行为对照及已声明适用域内没有发现新的误判；完整正常协议执行域的兼容性尚未证明（F142）。

## 3. 17 个定义层面单元的审查（P-III-3）

审查的五个问题：
- **事实**：冻结事实是否已经充分？
- **定理**：是否已有直接可用的一般 Rocq 定理？
- **映射**：是否只缺忠实的观察映射？
- **前提**：是否需要补充独立的范围前提？
- **可行**：能否从现有历史材料完成严格对应？

PH-01 的严格对应依据 SD-II-L 对核心事实的审查（`SLHist.StartInside`，可信基础第 1–4 项）。它的 `unknown` 与很多定义层面单元相同（没有完整字节），因此“没有完整字节”本身不阻止严格对应。

| 单元 | 事实 | 定理 | 映射 | 前提 | 可行 | 分类 |
| --- | --- | --- | --- | --- | --- | --- |
| PH-03 | 可能充分（F-002、F-149，与 PH-01 同类） | `RCB.ph01_03` | 缺 `StartInside` 的事实谓词审查 | `SpansOK` | 可能 | A：只缺事实表示 |
| PH-04 | 可能充分（F-242 说其余部分成为新请求） | `RCB.ph01_03` | 同上 | `SpansOK` | 可能 | A |
| PH-05 | 可能充分（F-058、F-210、F-228，只有例子） | `RCB.ph01_03` | 同上 | `SpansOK` | 可能 | A |
| PH-07 | 可能充分（F-151、F-153：同一输入解析为两个请求） | `RCB.ph01_03` | 同上 | `SpansOK` | 可能 | A |
| PH-18 | 可能充分（F-143：被走私的内容成为下一请求的开头） | `RCB.ph01_03` | 同上 | `SpansOK` | 可能 | A |
| PH-19 | 可能充分（F-018、F-019） | `RCB.ph01_03` | 同上 | 后端连接投影（O-RC-5） | 可能，限后端连接 | B：缺事实表示与范围前提 |
| PH-20 | 可能充分（F-022、F-023） | `RCB.ph01_03` | 同上 | 同上 | 可能，限后端连接 | B |
| PH-21 | 可能充分（F-062、F-063） | `RCB.ph01_03` | 同上 | 同上 | 可能，限后端连接 | B |
| PH-32 | 依据较弱：浏览器复用连接的策略来自源码阅读 | `RCB.ph01_03` | 同上 | 浏览器作为客户端一端 | 不确定 | C：事实不足 |
| PH-33 | 不足：浏览器侧的实际执行没有单独报告（F-073） | `RCB.ph01_03` | 同上 | 暂停与超时（R5） | 不确定 | C |
| PH-08 | 不足：来源只断言具名组件会这样，没有报告实际执行（F-073、F-232） | `RCB.ph01_03` | 同上 | 超时（R5） | 现有材料不能 | C |
| PH-06 | 有争议：两名编码者对 Q-END 有分歧（F-095、F-103、F-121） | `RCB.boundary_03`（`Straddles` 分支）；没有 `Straddles` 的单元定理 | 缺 `Straddles` 的事实谓词与审查 | `Excl`、`NonEmptyReads` | 不确定 | D：缺事实谓词 |
| PH-10 | 部分：是否遮蔽分帧字段未说明（F-090） | `RCB.wire_field_differs_03` | 缺“前端写出与后端解析”的视图映射（`RCCore.aview`） | 非 Host 变体；字段未授权 | 不确定 | E：缺语义事实谓词 |
| PH-24 | 部分：后端读取是否恰在写方报文末尾结束未说明（F-035、F-036） | `RCB.content_differs_03` | 同上 | 后端连接投影；内容未授权 | 不确定 | E |
| PH-29 | 不足：请求行与后端读出的完整字节未给出（F-043） | `RCB.method_differs_03` | 同上 | 同上 | 现有材料不能 | E |
| PH-30 | 不足：降级写出的完整字节未给出（F-045） | `RCB.wire_field_differs_03` | 同上 | 非 Host 变体；后端连接投影 | 现有材料不能 | E |
| PH-39 | 不足：EB-II-B 判为 INSUFFICIENT（F-033） | `RCB.cross_group_03` | 缺客户端侧完成位置的映射 | `RespScope` | 现有材料不能 | F：缺观察前提 |

分类汇总：

| 分类 | 单元 | 数量 | 下一步所需 |
| --- | --- | ---: | --- |
| A：优先审查的候选单元（只缺事实表示） | PH-03、04、05、07、18 | 5 | 对核心事实做 SD-II-L 式的事实谓词审查；`RCB.ph01_03` 直接适用，不需要新定理 |
| B：优先审查的候选单元（另缺范围前提） | PH-19、20、21 | 3 | 同 A，另加后端连接投影的显式前提 |
| C：事实不足 | PH-08、32、33 | 3 | 现有材料无法完成；需要新的历史事实或保持定义层面 |
| D：缺事实谓词 | PH-06 | 1 | 需要 `Straddles` 的事实谓词与对应的单元定理（`RCB.boundary_03` 已覆盖数学部分） |
| E：缺语义事实谓词 | PH-10、24、29、30 | 4 | 需要消息语义方向的事实谓词与视图映射，SD-II-L 没有先例 |
| F：缺观察前提 | PH-39 | 1 | 需要客户端侧完成位置与 `RespScope` 的事实对应；现有材料不足 |

结论：A、B 两类共 8 项是优先审查的候选单元。它们不需要修改定义，也不需要新的一般定理，只缺事实表示的审查。11 项只是严格对应在理论上的数量上限，不是预期交付指标：“同一输入被解析为两个请求”并不保证某次读取严格开始于一条写出消息的内部，审查可能得出条件性或无法确认（F143）。C、F 两类共 4 项，受历史材料限制。D、E 两类共 5 项，需要新的事实谓词，但不需要修改 v0.3。所以提高证明深度的路线，在不修改定义的前提下就有明确的工作量。

## 4. 后续研究方向建议（P-III-4）

以下只是建议，本轮不实施。

| 方向 | 相关单元 | 是否属于 Desync 核心 | 当前缺失的语义 | 解决后可改善的对应 | 是否值得修改冻结候选 |
| --- | --- | --- | --- | --- | --- |
| 目标规范化与组件解释 | PH-13、PH-14、PH-15、PH-16（以及后果确认后的 PH-54） | 部分属于：同一消息被不同组件赋予不同含义，是语义层面的失步，但不是边界失步。其中缓存键（PH-16）更接近缓存策略 | 各组件对同一字节的解释函数：Host 选择、路径分隔、规范化、缓存键。`CSem` 只在一个固定视图上比较写出与解析 | PH-13 至 PH-16 由缺口变为可评价 | 暂不修改。先裁决“解释一致性”是核心条款，还是策略可接纳性条件（`HIAdmit.R3canon`，SD-II-K 报告第 6 节设计建议第 3 条） |
| 响应生命周期及关闭定界 | PH-39、PH-40、PH-41 | 属于：响应边界失步 | 以关闭定界的完整组的评价（O-RC-7）；客户端侧完成位置的事实对应 | PH-40 的 CRLF2026 事实；PH-39 的观察假设；PH-41 在证据确认后 | 有条件值得：需要改变 `RespScope`，属于定义修改；但 Kettle 子集里 PH-40 的事实是 F-100，收益主要在非 Kettle 来源 |
| 响应字段处理 | PH-40（F-100、F-123）、PH-46 | 不确定：删除敏感响应字段失败是响应消息的语义处理，形式上接近 `CSem` 的响应方向版本 | 响应方向的字段保持与删除策略；当前 `CResp` 只判断记录属于哪个写出实例 | PH-40 的 Kettle 事实；PH-46 在后果确认后 | 待裁决：可能是扩展现有条款而不是新增条款，需要先确定范围 |
| 协议转换与多跳观察 | PH-27、PH-31（以及 PH-25、PH-26、PH-28；已解释的 PH-19、20、21、23、24、29、30） | 属于：降级失步是 Kettle 2021 的核心内容 | HTTP/2 到 HTTP/1.1 的转换关系；多跳观察对应（O-RC-5） | PH-27、PH-31 由缺口变为可评价；已解释的 7 项去掉“只在后端连接上”的限制 | 值得，但工作量大；主要是扩展执行域，不一定需要新条款 |
| 应用解释和连接上下文安全 | PH-11、PH-17、PH-38、PH-53 | 不属于：分别是逐请求授权、应用的内容与路径解释、服务器到应用的接口 | 应用解释函数；逐请求授权策略；服务器到应用的接口语义 | 这些单元可作为独立性质评价，不提高 DCore 的覆盖 | 不值得修改 DCore；建议作为与核心并列的独立性质，沿用 SD-II-K 对 PH-11 的拆分 |

## 5. 限制

| 编号 | 内容 |
| --- | --- |
| P-III-1 | 第 3 节的“可能充分”是审查判断，不是事实谓词审查的结果 |
| P-III-2 | v0.2 的逐项判定取自 `evidence/sd-ii-m/core.json` 的 21 项；其余 26 项在 v0.2 下未覆盖，原因沿用 v0.1 |
| P-III-3 | 第 4 节的方向建议没有实施，也没有估计证明工作量 |

## 6. 整改记录（#738 评审）

| 编号 | 内容 | 处理 |
| --- | --- | --- |
| F142 | 正常行为兼容性的结论过度 | 第 2 节（4）按定理前提改写 `steady_no_resp_viol` 与 `polc` 两行，总结改为“已声明适用域内没有发现新的误判，完整域的兼容性尚未证明” |
| F143 | 数学蕴含与历史事实映射混在一起 | 第 1 节大表拆成 $F_h \Rightarrow P_h$ 与 $P_h \Rightarrow OViol$ 两列；第 3 节 A、B 类改称优先审查的候选单元，11 项只作理论上限 |
| F144 | 消息语义条款的独立含义 | 第 1 节 PH-10、24、29、30 分别写出结构事实、独立保证与未证明的后果；PH-29 不引用内容或字段判定定理 |
