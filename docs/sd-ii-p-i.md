# SD-II-P-I：冻结的 DCore v0.3 对 Kettle 24 个现象的评价

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

**评价锚点。** DCore v0.3 冻结于 main 的合并提交 `1915812dfedd118acce46729529300ff8c9f02be`（#722）。本文只使用这个提交里的定义和定理，不修改任何定义：`RCCore.DCore03 = CReq ∧ CSem ∧ CResp`，判定用 `RCCore.OViol`、`RCCore.OSafe`、`RCCore.OGap`。历史评价统计 $F_h \Rightarrow OViol$，不统计 $\neg DCore03$。

**范围。** Kettle 四篇主论文（SRC-K2019、SRC-K2021、SRC-K2022、SRC-K2025）来源的 24 个现象，取自 SD-II-K 的冻结登记 `evidence/sd-ii-k/history.json`（`summary.kettle_main = 24`）。逐项登记在 `evidence/sd-ii-p/kettle24.json`，检查脚本是 `scripts/check-sd-ii-p-i.py`。本轮没有新的 Rocq 定理，没有新增公理，也不复现任何现象。

## 五个问题

1. **本轮使统一的 DCore v0.3 向前推进了什么？** 冻结的 v0.3 第一次在固定提交上对 Kettle 的 24 个现象逐项给出判定和理由。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** 本轮回答了 v0.3 在 Kettle 子集上能解释什么、不能解释什么。不能解释的项分成四类原因：观察范围、单连接范围、证据不足、不属于 Desync。PH-39（HEAD 响应越界读取）不再需要“后续字节属于另一个写出”这一事实条件，因为 `RCB.cross_group_03` 只要求记录越过所属组文本的末尾。
3. **本轮新增或保留了哪些严格历史解释？** 严格 2 项（PH-01、PH-23），定义层面 14 项（RC-B 迁移的 13 项，加上 PH-39）。另有缺口 2 项（PH-40、PH-27）、证据未决 1 项（PH-02）、后果未定 4 项（PH-12、PH-25、PH-26、PH-28）、不属于 Desync 1 项（PH-11）。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** 没有。第 4 节列出的差异来源是评价结果，不是缺陷。
5. **下一轮是否可以进入下一个阶段？** 可以。建议下一阶段（SD-II-P-II）先处理两个最有价值的缺口：关闭定界观察（PH-40，O-RC-7）和 HTTP/2 降级的多跳表示（PH-27，O-RC-5）。前者决定 v0.3 能否严格解释 Kettle 2022 的 100-continue 现象，后者决定 HTTP/2 降级是否仍然只能在后端连接上评价。

## 1. 判定等级

| 等级 | 含义 |
| --- | --- |
| 严格 | 冻结的历史事实有忠实的事件表示（SD-II-L 接受的事实），并且该表示在 v0.3 观察上推出 `OViol` |
| 定义层面 | 已确认的违反可以读作 v0.3 的某个违反条件，并且那个条件推出 `OViol`；这种读法没有逐字节的历史事实表示 |
| 缺口 | 已确认的违反落在 v0.3 的观察范围之外（关闭定界、多跳），不计为违反，也不计为安全 |
| 证据未决 | 来源事实不足以确定 v0.3 需要的边界 |
| 后果未定 | 没有已确认的安全后果，v0.3 和 SD 1.0 一样不作判定 |
| 不属于 Desync | 现象是连接上下文的授权问题；v0.3 的三个条款都成立，按设计不解释它 |

每一项都要求 `RCCore.SpansOK`（请求侧）或 `RCCore.RespScope`（响应侧），不放宽证据要求。

## 2. 逐项结果

| 单元 | 现象 | v0.1 核心 | v0.3 判定 | 依据 | 前提或原因 |
| --- | --- | --- | --- | --- | --- |
| PH-01 | CL.TE | ENTAILED | 严格 | `RCB.ph01_03` | `SpansOK`；事件谓词 `SLHist.StartInside` |
| PH-23 | H2 降级后的请求拆分 | ENTAILED | 严格 | `RCB.ph09_03` | `SpansOK`；事件谓词 `TwoInOne`；在后端连接上评价，前端为客户端一端 |
| PH-03 | CL.CL | ENTAILED | 定义层面 | `RCB.boundary_03` | 读作 `StartInside` |
| PH-05 | CL.0 | ENTAILED | 定义层面 | `RCB.boundary_03` | 读作 `StartInside` |
| PH-06 | 0.CL | ENTAILED | 定义层面 | `RCB.boundary_03` | 读作 `Straddles` |
| PH-08 | 服务器超时后把剩余内容当作新请求 | ENTAILED | 定义层面 | `RCB.boundary_03` | 读作 `StartInside` |
| PH-32 | 客户端侧 desync | ENTAILED | 定义层面 | `RCB.boundary_03` | 读作 `StartInside`；浏览器为客户端一端 |
| PH-33 | 客户端侧暂停 desync | ENTAILED | 定义层面 | `RCB.boundary_03` | 读作 `StartInside` |
| PH-19 | H2.CL | ENTAILED | 定义层面 | `RCB.boundary_03` | 读作 `StartInside`；在后端连接上评价 |
| PH-20 | H2.TE | ENTAILED | 定义层面 | `RCB.boundary_03` | 同上 |
| PH-21 | H2.0 | ENTAILED | 定义层面 | `RCB.boundary_03` | 同上 |
| PH-10 | 字段对前端不可见、对后端可见 | ENTAILED | 定义层面 | `RCB.wire_field_differs_03` | `SpansOK`；字段未授权 |
| PH-24 | 降级后内容起点不同 | ENTAILED | 定义层面 | `RCB.content_differs_03` | 同上，内容未授权；在后端连接上评价 |
| PH-29 | `:method` 中的空格注入请求行 | ENTAILED | 定义层面 | `RCB.method_differs_03` | 同上，方法未授权 |
| PH-30 | 以空格开头的字段名在降级后成为续行 | ENTAILED | 定义层面 | `RCB.wire_field_differs_03` | 同上，字段未授权 |
| PH-39 | 前端按 HEAD 响应的 Content-Length 读取不存在的内容 | CONDITIONAL_FACT | 定义层面 | `RCB.cross_group_03` | 见第 3 节 |
| PH-40 | 前端把 100 Continue 当作最终响应 | ENTAILED | 缺口 | — | 冻结事实是读到连接关闭，落在 `RespScope` 之外（F131、O-RC-7）；`RCB.ph40_03` 不是它的历史对应 |
| PH-27 | `:scheme` 被用于拼接 URL | OPEN | 缺口 | — | 差异产生在 HTTP/2 到 HTTP/1.1 的转换步骤，单连接核心看不到这一步（O-RC-5） |
| PH-02 | TE.CL | OPEN | 证据未决 | — | 来源事实不足以确定 `StartInside` 或 `Straddles`；一旦确定，`RCB.boundary_03` 直接适用 |
| PH-12 | 按连接上第一个请求的 Host 路由 | UNDETERMINED | 后果未定 | — | 没有已确认的安全后果 |
| PH-25 | 重复的 `:path` 伪字段 | UNDETERMINED | 后果未定 | — | 同上；也需要多跳表示 |
| PH-26 | `:authority` 与 `host` 同时出现 | UNDETERMINED | 后果未定 | — | 同上 |
| PH-28 | 降级时含冒号的字段名被拆开 | UNDETERMINED | 后果未定 | — | 同上 |
| PH-11 | 只对连接上的第一个请求做 Host 校验 | NOT_EXPLAINED | 不属于 Desync | — | 后端读取对齐，字段保持不变，响应归属正确：三个条款都成立。问题在于逐请求的授权检查（SD-II-K 的 `SKHist.u2_first_only`），属于连接上下文安全 |

## 3. PH-39 的定义层面读法

SD-II-K 把 PH-39 登记为 `CONDITIONAL_FACT`，因为当时的条款 `R1resp` 需要确认越界读到的字节属于另一个写出。v0.3 的事件谓词 `RCB.CrossGroupO` 只要求以下条件：
- 完整组 i 下有一条客户端记录；
- 该记录的终点越过组 i 写出文本的末尾；
- 不要求下一组存在。

已确认的违反是：前端为 HEAD 请求按 Content-Length 继续读取，把 HEAD 响应之后的字节算进这条响应。它读作 `CrossGroupO`，前提有三条：
- `RespScope`：前端仍在读取，输入没有结束。按 Content-Length 读取时连接仍然打开，这与 PH-40 不同；
- 组 i 完整：HEAD 响应已经全部写出；
- 前端完成了这条记录。

在这些前提下，`RCB.cross_group_03` 推出 `OViol`。

这是新的读法，不继承 SD-II-K 的等级。它是定义层面，不是严格：冻结事实没有逐字节表示，所以前端完成记录的位置只是读法，不是已建立的事实对应。

## 4. 差异来源：为什么 v0.3 解释得比 v0.1 少

| 来源 | 单元 | 说明 |
| --- | --- | --- |
| 观察范围 | PH-40 | `RespScope` 排除了客户端看到输入结束之后的状态，因此以关闭定界的历史事实无法评价。v0.1 的 `OneOverTwo` 没有这个限制，但也没有把“读到关闭”纳入执行。这是更忠实的执行语义带来的退化，不是遗漏的 Desync |
| 单连接范围 | PH-27；PH-25、PH-26、PH-28 的后续评价 | 差异产生在协议转换步骤。v0.3 只能在后端连接上比较前端写出的内容和后端解析的内容，转换本身不在执行里 |
| 证据 | PH-02、PH-12、PH-25、PH-26、PH-28 | 与 SD 1.0、v0.1 相同。v0.3 不会用更宽松的映射填补 |
| 安全性质的划分 | PH-11 | DCore 有意不包括授权检查（SD-II-K 的拆分）；v0.3 的三个条款在这个现象上都成立 |
| 新增 | PH-39 | `CrossGroupO` 去掉了“后续字节属于另一个写出”的要求，所以从 `CONDITIONAL_FACT` 变成定义层面 |

统计：

| 指标 | v0.1 核心（SD-II-K） | v0.3（本轮） |
| --- | ---: | ---: |
| 推出违反（任何等级） | 16 | 16 |
| 其中严格 | — | 2 |
| 其中定义层面 | — | 14 |
| 缺口 | — | 2 |
| 证据未决或后果未定 | 6 | 5 |
| 条件性事实 | 1 | 0 |
| 不属于 Desync 或未解释 | 1 | 1 |

v0.1 的 16 项中，PH-40 退化为缺口；PH-39 由条件性事实变为定义层面。总数相同，但组成不同。这里不把 v0.1 的 `ENTAILED` 当作严格：SD-II-L 之后，严格只指有忠实事件表示的项。

## 5. 对安全专家的线索

下面列的是定义层面上 v0.3 判为违反、但还没有严格事实表示的位置，可以作为寻找问题的方向。本项目不复现：
- 响应侧：客户端在 HEAD、`204`、`304` 等没有内容的响应上按 Content-Length 继续读取（PH-39 的模式），以及以关闭定界的中间响应（PH-40，目前不可评价）；
- 请求侧：前端写出的边界与后端读取的起点不一致的所有组合（`RCB.boundary_03` 的两个分支）；
- 降级：在后端连接上可见的方法、内容和字段差异（`RCB.method_differs_03`、`RCB.content_differs_03`、`RCB.wire_field_differs_03`）。转换步骤自身产生的差异（PH-27）在单连接核心中看不到。

## 6. 限制

| 编号 | 内容 |
| --- | --- |
| P-I-1 | 定义层面的 14 项都没有逐字节的历史事实表示 |
| P-I-2 | HTTP/2 相关的单元都在后端连接上评价，前端写出的 HTTP/1.1 文本作为客户端一端的发送记录（O-RC-5） |
| P-I-3 | PH-40 的缺口取决于 O-RC-7 和关闭定界观察的表示 |
