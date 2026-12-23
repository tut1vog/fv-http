# TD-Σ v0.5：实际组件的语义对应（进行中）

本轮任务 TDS71–TDS80，从 TD-Σ v0.4（PR #586）的分支开始。目标是完成至少一条从独立组件语义出发、经过形式化对应、进入候选判断的证明链；判断仍可以未决，但要分清哪些结论来自独立实现证明、哪些前提尚未建立。不扩大通用评价框架，不新增成员。

| 编号 | 任务 | 状态 |
|---|---|---|
| TDS71 | 固定 IV 接口版本，选一个已有独立组件语义作为首个正式对应对象 | 未开始 |
| TDS72 | 把 Leaves、Settled 等接口定理与 TSIV 机械化连接 | 未开始 |
| TDS73 | 核对接受记录与原输入字节的连续消费对应 | 未开始 |
| TDS74 | 写明完整消费、部分消费、拒绝与关闭的适用范围 | 未开始 |
| TDS75 | 对实际组件的独立语义证据建立候选可接受的证明对象 | 未开始 |
| TDS76 | 审查写方边界证据来源；MI-3 单独评估，缺失时保持 UNKNOWN | 未开始 |
| TDS77 | 一份由具体组件证据产生的候选输入，或写明缺失原因的未决记录 | 未开始 |
| TDS78 | 四项已有模型解释在候选接口中的表达损失：缺输入、输出还是对应证明 | 未开始 |
| TDS79 | 整理并回应 JD/JDC 对 ET-VERDICT-0.4 的预审意见 | 等待预审 |
| TDS80 | 重答 TD-Q1–Q3，判断是否具备首项实现级条件解释 | 未开始 |

IV 方面：IV-V-A 研究 MI-1（每次接受严格消耗）与 MI-2（nginx 的 Settled，只做唯一性部分）；MI-3 单独立项评估，暂不实施；MI-4 暂不启动。

待办（来自 MI-3 可行性评估，PR #588）：

- 按 #588 的 E01 重新审查 v0.4 的 RA-7：nginx 组装请求的 C 函数已有带前提的证明，“没有实现符合性证明”的说法要改。
- TDS76 的登记要写清哪条候选定理要用写方边界、需要到哪一级，供用户决定 MI-3 是否立项。

IV-V-A 的结果（PR #590，分支 claude/iv-mi-consumption，docs/iv-v-a.md，未合入）：

- MI-1：`IVConsume.ngx_consumes`（带头部的请求，无前提）；`IVConsume.hap_consumes`（一般 Reports，需 IncOk 与撤销规则）；`hap_quiet_consumes`（只需 IncOk）。
- MI-2：`IVSettled.ngx_settled`（形式即 IVBoth.Settled，前提 Calls）；`ngx_settled_models` 对任意配置成立；`accepted_reading`、`reading_fun` 给出流决定的读法。
- 边界：HTTP/0.9 不在 ngx_accepts 内，是否算接受由 TD 规定；唯一性不说明存在完整读取，接受对拒绝或等待没有结论；HAProxy 的 Settled 仍只覆盖 QuietReports；“下一个请求从剩余字节读起”不是 IV 定理，是 TSIV.Reads 自己的假设；IV 不导入 TSIV、JDDomain。
- RA-7：nginx 默认配置下 `ngx_http_proxy_create_request` 已有 VST 证明（Verif_pcr_main.body_pcr，模型 SpecProxyRequest.v）；没有证明的是发送到上游连接与连接复用。
