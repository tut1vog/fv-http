# TD-Σ v0.5：实际组件的语义对应（进行中）

本轮任务 TDS71–TDS80，从 TD-Σ v0.4（PR #586）的分支开始。目标是完成至少一条从独立组件语义出发、经过形式化对应、进入候选判断的证明链；判断仍可以未决，但要分清哪些结论来自独立实现证明、哪些前提尚未建立。不扩大通用评价框架，不新增成员。

| 编号 | 任务 | 状态 |
|---|---|---|
| TDS71 | 固定 IV 接口版本，选一个已有独立组件语义作为首个正式对应对象 | 未开始 |
| TDS72 | 把 Leaves、Settled 等接口定理与 TSIV 机械化连接 | 未开始 |
| TDS73 | 核对接受记录与原输入字节的连续消费对应 | 未开始 |
| TDS74 | 写明完整消费、部分消费、拒绝与关闭的适用范围 | 未开始 |
| TDS75 | 对实际组件的独立语义证据建立候选可接受的证明对象 | 未开始 |
| TDS76 | 审查写方边界证据来源；MI-3 单独评估，缺失时保持 UNKNOWN | 初步回答（见下文），待登记与检查 |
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

## TDS76 初步回答：候选需要什么写方证据（供 S0 决策）

**1. 哪条候选定理需要写方证据？** 三处，都只用写方报文的边界 `wr`：

- `TSIV.reads_legal`、`TSIV.reads_explained` 的前提 `Writes (length w) wr`：写方的报文首尾相接，从 0 开始，正好写完读方读到的整条字节流。
- `TSET.exec_verdict`：合法执行上的判断是 `t1_judge q (t1_obs e)`，`t1_obs e = (wr e, 读的 (s, m))`。Q-CROSS、Q-END 的答案由 `wr` 与读的 (s, m) 一起决定。
- `TSIV.one_two_messages` 与 `TSIV.one_one_message` 说明，读记录相同而 `wr` 不同时答案相反，所以缺了 `wr` 判断只能未决（DX-1）。

**2. W1 是否够用？** 对 EF-D1 的 Q-CROSS、Q-END 够用。D1 的执行只有写方区间 [a, b) 与读方的 (s, m, c)；`JDDomain.QCross`、`JDDomain.QEnd` 不看报文内容，也不看声明长度。所以 W2（声明长度与正文一致）和 W3（前端收到的与转发的对应）都不进入这两条定理。W1 需要给出两件事：一次连接上写出的字节序列，以及其中每段报文的边界；而且这条序列就是读方 `Reads` 读的输入 `w`（首尾相接，没有缺漏或插入）。

**3. 保留发送过程的可信前提后，候选能多得出什么？** 设 S0 给出：nginx 的请求组装（`body_pcr`、SpecProxyRequest）产生的报文边界，并在可信前提下把"一次连接上实际写出的字节就是这些报文依次拼接"当作前提（按 MI3-F01，组装完成、发送尝试与实际写出分开登记，失败、重试、部分写入不在前提之内）。再加上 IV-V-A 对读方的 `ngx_consumes`、`ngx_settled`（或 HAProxy 的 `hap_consumes`、QuietReports 下的 `hap_settled`），候选第一次能在一个具体组合上给出**确定的** Q-CROSS、Q-END 判断，而不是 DX-1 那样的未决：给定这条连接的字节与写方边界，读方的完整记录唯一，判断就是 `t1_judge` 的值，并由 `explain_correct` 保证等于目标。这个判断是条件性的：它依赖发送过程的可信前提、读方在这条输入上存在完整的读取记录（`reads_scope`、`reads_unique` 都以已有的 `Reads` 为前提，S0 也不提供它的存在性，需要另有独立证据）、"下一个请求从剩余字节读起"这条 TSIV 自己的假设，以及 IV 的可信前提。没有 S0 时，这些结论都要以写方边界为参数，结果保持未决。

S0 不能给出的：连接复用与多条连接、发送失败与重试、上游实际收到的字节（需要 S1）。这些情形下候选仍然未决。

RA-7 更正：nginx 的请求组装已有机器证明（`Verif_pcr_main.body_pcr`，模型 SpecProxyRequest.v，桥接 BridgeProxyRequest.v，带前提）；缺的是发送到上游连接与连接复用。v0.5 的登记将按此改写 RA-7。

## 证据登记更新（IV-V-A 验收后，PR #590 @9ddcad7）

v0.4 的 RA-4（每次接受消耗字节）不再是 UNKNOWN；RA-3（nginx 的 Settled）改为有条件证明。v0.5 的正式登记按下表写，并保留每条的前提。

| 独立证据 | nginx | HAProxy | 前提（适配层保留） |
|---|---|---|---|
| `Leaves` | 已证明（`ngx_leaves`） | 有条件（`hap_leaves`，QuietReports） | IV 的可信前提；QuietReports 的全部条件 |
| `Consumes`（MI-1） | 已证明（`ngx_consumes`，带头部的请求） | 已证明（`hap_consumes`：IncOk、UNDO；`hap_quiet_consumes`：IncOk） | HTTP/0.9（`ngx_line09`）不在 `ngx_accepts` 内，TD 不把它当作接受 |
| `Settled`（MI-2） | 已证明（`ngx_settled`：Calls；`ngx_settled_models`：RunTable，对任意固定配置） | 已证明，限 QuietReports（`hap_settled`） | 不推出不同配置之间行为相同；只比较两次接受 |
| 完整多请求运行的存在性 | 未证明 | 未证明 | IV 只描述一个请求；“下一个请求从剩余字节读起”是 `TSIV.Reads` 自己的假设，不是 IV 定理 |
| 写方边界（MI-3） | 待 TDS76 与用户决定 S0 | 待决定 | 保持 UNKNOWN |
| 跳过字节的读（MI-4） | 未建立 | 未建立 | 保持 UNSUPPORTED |

`accepted_reading` 需要 Calls，且延长后的输入仍由字节组成；它给出的是延长后输入上的 `Reading` 关系，不推出那里存在新的接受运行，TSIV 不这样使用它。`ngx_settled` 的两次接受用同一个固定配置。

用户决定（2026-12-23）：批准 MI-3 S0（IV-V-B，nginx 1.31.10 请求组装与条件性写方语义，W1）；S1 未批准。修正 TDS76：即使 S0 完成，完整读取的存在性仍需独立证据，v0.5 的登记把它作为条件保留，不把条件性定理写成真实部署上的无条件结论。

## MI-3 S0 的结果（IV-V-B，PR #594，未评审；引用清单见 docs/iv-v-b.md 的 IV180）

| IV 定理 | 给出 | 在 TD 中用于 |
|---|---|---|
| `SpecUpstream.w1_bounds` | 区间从 0 开始、首尾相接、每段非空；末尾至多一个未写完的请求 | `TSIV.Writes` 的 `WChain 0` 部分 |
| `SpecUpstream.w1_all` | 每次尝试都写完时恰好覆盖整条流 | `TSIV.Writes` 的 `wend wr = length w` 部分 |
| `Verif_pcr_writer.body_pcr_writer` | 组装到达 C 函数体 | 写方边界的来源 |

适配层保留的条件：Made（每个组装结果来自一次成功的组装）；Sends（MI3-P1 的三部分，C 程序是否满足是可信前提）；`w1_all` 还要每次尝试都写完；连接末尾有未写完的请求时得不到 `Writes`，TD 把这种情形登记为未决，不补末段；写方写出的字节等于读方的输入要另有传输前提；`Reads` 的存在性 S0 不提供，仍是条件。适配写在 TD 一侧，IV 不导入 TSIV、JDDomain。

用户对 S0 的评审（2026-12-23，#594 @d565168）：MI-3 S0 的状态登记为 CONDITIONAL。

| 证据 | 状态 |
|---|---|
| nginx 请求组装 | 机器证明，有条件 |
| 组装结果非空 | 机器证明 |
| W1 分段 | 机器证明，依赖 MI3-P1 |
| 抽象发送机器满足 MI3-P1 | 机器证明 |
| 真实 C 发送过程满足 MI3-P1 | 未证明 |
| 对端收到相同字节 | 未证明 |
| W2、W3 | 未覆盖 |

v0.5 引用时保留三项前提：发送过程（MI3-P1 由真实 C 程序满足）、传输对应（对端收到相同字节）、完整读取的存在性。`body_pcr_writer` 以 IV-F53 修正后的版本为准（正文字节范围条件）。S1 未启动。
