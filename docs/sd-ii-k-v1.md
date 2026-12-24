# SD-II-K：历史安全语义对应（SD306–SD315，首轮草稿）

> **长期指导原则（研究负责人，2026-12-24）。** fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。SH1 是目前的候选答案。它是否值得成为 SD 2.0，最终必须回到这个目标上接受检验。

**最终验收的三个命题**（同为最高优先级）：历史覆盖性 $HistoricalViolation(e)\Rightarrow\neg SD(e)$；违反可靠性 $\neg SD(e)\Rightarrow SecurityViolation(e)$；正常行为兼容性 $Legitimate(e)\Rightarrow SD(e)$（正常行为还应满足预先声明的安全策略）。

**新增安全性质必须回答的五个问题**：(1) 它解释了哪一种已经独立确认的安全现象；(2) 现有定义为什么不能提供相应保证；(3) 它的违反能够推出什么独立安全事实；(4) 它是否会错误排除合法 HTTP 行为；(5) 它是否确实属于 HTTP Desync 的研究范围。只能解释普通应用授权错误的性质，应考虑移出走私核心定义，保留为辅助安全规约。第 5 节按这五个问题审查 SH1 的每一项。

本轮回到冻结的历史集合（`eval-benchmark-v1`，SD-II-A 的 54 个单元），对照评价 SD 1.0 与 SH1 v0.1。

- 登记：`evidence/sd-ii-k/history.json`；检查：`make check-sd-ii-k`。
- 联合运行上的对照：`theories/SKHist.v`。

**基线。** 本分支叠在 PR #652（SD-II-J）之上。不新增历史单元，不改动冻结数据；SD 1.0 的状态逐项取自 `evidence/sd-ii/coverage.json`，来源由冻结的主张重新计算，检查程序核对。SH1 的判断是**定义层面**的：把来源确认的违反事实当作给定，看能否推出 ¬SH1；不是复现，也没有在任何实现或真实环境中复现任何行为。判断由实施 agent 一人作出，没有第二人复核。新定理没有引入新公理（`SKHist.v` 的 9 个定理 Print Assumptions 均为 Closed under the global context）。

## 0. 结论：SD315 的四个问题

1. **SD 1.0 能解释多少？** 研究范围内 47 个现象，SD 1.0 在定义层面推出违反的 15 个、部分推出 2 个、有反例 2 个、未决 28 个（SD-II-A，未改动）。其中以 Kettle 四篇主论文为来源的 24 个：推出 11 个、部分 2 个、反例 1 个（PH-11）、未决 10 个。
2. **SH1 新增解释了哪些已确认的事实？** 定义层面推出 ¬SH1 的有 21 个，比 SD 1.0 多 6 个：PH-10、PH-24、PH-29、PH-30（R3sem：线路一跳上同一字节的写方视图与读方视图不同），PH-40（R7j：把中间响应当作最终响应），PH-42（R7j：响应次序被打乱；SD 1.0 有反例）。SD 1.0 推出的 15 个，SH1 全部推出（`H1Exact.r1exact_sd10`：`R1o` 推出 SD 1.0 的区间形式）。另有 8 个在附加策略条件下推出（PH-11、PH-13–17、PH-39、PH-53）。Kettle 来源的 24 个中，SH1 推出 16 个（SD 1.0 为 11 个），新增的是 PH-10、PH-24、PH-29、PH-30、PH-40。
3. **SH1 中哪些要求超出 Desync 的范围？** `R6c`（`RespCoverL`、`CheckDuty`、`AuthDel`）与 `R3int`。证据：前端什么都不检查的运行（`SJJoint.sh1_unchecked`、`u2_unchecked`）违反 SH1，但两方的边界、来源、语义与归属都一致，这是普通的授权错误，不是 Desync（第 4 节）。历史集合中只有 PH-11 依赖 `R6c`，而它在 SD 1.0 下就有反例：两方解析完全一致。
4. **能否提取更简洁的 Desync 定义？** 可以给出一个候选，提交裁决：`DCore` = `R1o` ∧ `Authorized` ∧ `R3sem` ∧ `R7j` ∧ `Bind`，`SH1` ⇔ `DCore` ∧ `R3int` ∧ `R6c`（`sh1_split`）。在历史集合上，`DCore` 与 SH1 推出相同的 21 个，只少解释 PH-11；两个普通授权错误的对照都满足 `DCore`（`controls_core`）；`split_binding` 的对象错位仍违反 `DCore`（`split_not_core`）；联合运行域内 `DCore` 总成立（`core_h1`）。是否把 PH-11 这类连接状态攻击留在 Desync 核心内，需要研究负责人裁决（第 6 节）。

**三类执行的判定（本轮特别要求）：**

| 执行类型 | 期望 | SH1 | `DCore` |
| --- | --- | --- | --- |
| 已独立确认的历史 Desync | 违反 | 21 个推出，8 个有条件，18 个未决或证据不足 | 同左，PH-11 不解释 |
| 满足策略的合法行为 | 安全 | PH-49 成立（`u2_sh1`）；PH-51 只有传输层；PH-50、PH-52 不在执行域内 | 同左 |
| 与语义失步无关的普通授权错误 | 不应仅因此判为 Desync | **违反**（`sh1_unchecked`、`u2_unchecked`） | 成立 |

所以 SH1 v0.1 作为 Desync 定义会过度判定第三类；作为“HTTP/1.1 联合安全规约”它的判定是对的（检查确实缺失）。

## 1. Kettle 公开研究与历史单元的对应（SD306）

逐一读取了 PortSwigger Research 的原始页面（2026-12-24，作者与日期取自页面的结构化数据）。

| 研究 | 日期 | 在冻结基准中 | 对应单元 |
| --- | --- | --- | --- |
| HTTP Desync Attacks: Request Smuggling Reborn | 2019-08-07 | 是（K2019） | PH-01、PH-02、PH-03 |
| HTTP/2: The Sequel is Always Worse | 2021-08-05 | 是（K2021） | PH-19、PH-20、PH-23–30、PH-39、PH-49 |
| Browser-Powered Desync Attacks | 2022-08-10 | 是（K2022） | PH-01、PH-05、PH-08、PH-11、PH-12、PH-20、PH-21、PH-32、PH-33、PH-49–51 |
| HTTP/1.1 must die: the desync endgame | 2025-08-06 | 是（K2025） | PH-01、PH-05、PH-06、PH-10、PH-21、PH-39、PH-40、PH-45 |
| HTTP Desync Attacks: what happened next | 2019-10-03 | 否 | 后续说明 |
| Making HTTP header injection critical via response queue poisoning | 2022-09-22 | 否（只作为背景来源） | 与 PH-44 相关 |
| HTTP/3 connection contamination: an upcoming threat? | 2022-10-19 | 否（只作为背景来源） | 与 PH-12 相关（首请求路由） |
| How to distinguish HTTP pipelining from request smuggling | 2025-08-19 | 否 | 与对照 PH-49 相关 |
| Can AI do novel security research? Meet the HTTP Terminator | 2026-08-05 | 否（冻结之后发表） | 见第 2 节 |

Kettle 在 2026 年的文章中把自己的 desync 研究概括为前四篇主论文；它们都在冻结基准中。不涉及请求边界或连接的研究（Web Cache Entanglement、Smashing the state machine、Listen to the whispers）不计入。

## 2. 历史集合的完整性与证据边界（SD307）

- **作者归属。** `SRC-CRLF2026`（CRLF-Powered Desync Attacks）的作者是 Tom Stacey，不是 Kettle；冻结基准把它与 Kettle 的研究一样标为 PortSwigger Research。本轮按直接来源把它计为非 Kettle 来源（PH-09、PH-41、PH-44、PH-46 因此不计入 Kettle 子集）。
- **登记错误。** `evidence/eval/sources.json` 中背景来源 `SRC-B-KETTLE-RQP` 的 URL 指向 CRLF 那篇、日期只写 2022；`SRC-B-H3CONTAM` 的 URL 指向 HTTP/1.1 must die、日期写成 2023。正确值登记在 `history.json`。冻结数据没有改动，是否更正由研究负责人决定。
- **冻结之后的直接来源。** 2026-08-05 的 HTTP Terminator 文章报告了新的 desync 触发方式、“双重匹配的 Content-Length”这一新的 desync 形态、dangling-byte 武器化技术、证据不足的“响应分叉”，以及 Shared-Parser Confusion。它们不在冻结集合中，本轮不新增单元，作为留出材料登记（EVAL 的 RQ-12 要求冻结之后的留出案例）。
- **直接来源与二次归纳。** 47 个现象中 24 个有 Kettle 主论文的主张，23 个只来自其他来源（论文、厂商公告、CVE）。`merge_log` 中的合并（例如 PH-01 合并了 K2019 的 TE 混淆与 K2025 的 H-V 差异）是基准的二次归纳，按 EVAL 协议第 3 节执行。
- **证据边界不变。** 编码与评分仍由同一评价者完成，对照只有 4 个（EVAL-FINAL 第 2 节）。

## 3. 违反事实与两种定义的覆盖（SD308–SD311）

SD308：每个单元的已确认违反事实沿用 SD-II-A 的 `facts.confirmed` 与 `by_requirement`（只取外部判断中直接陈述的事实），本轮不重新编码。

| 定义层面 | SD 1.0（47） | SH1（47） | `DCore`（47） | SD 1.0（Kettle 24） | SH1（Kettle 24） |
| --- | --- | --- | --- | --- | --- |
| 推出违反 | 15 | 21 | 21 | 11 | 16 |
| 有条件 / 部分 | 2（部分） | 8 | 7 | 2 | 2 |
| 反例（成立而违反发生） | 2 | 0 | 0 | 1 | 0 |
| 未决 | 28 | 4 | 4 | 10 | 2 |
| 证据不足 | — | 14 | 14 | — | 4 |
| 不解释 | — | — | 1（PH-11） | — | — |

SH1 没有推出的现象按原因拆开（SD311）。SD 1.0 的 28 个未决中，SH1 推出 4 个，其余 24 个分属下表（PH-11 与 PH-39 来自 SD 1.0 的反例与部分推出）：

| 不足的种类 | 单元 | 说明 |
| --- | --- | --- |
| 定义不足 | PH-11、PH-13–17、PH-53 | 需要 SH1 之外的策略条件：PH-13–16 需要 `HIAdmit.R3canon`（目标决定只读目标方面）或规范解释；PH-17、PH-53 的解释由应用决定（OQ-3）；PH-11 需要策略把逐请求 Host 校验列为强制检查 |
| 执行域不足 | PH-27、PH-31 | HTTP/2 到 HTTP/1.1 的转换步骤不在联合执行域内 |
| 协议语义不足 | PH-38 | 服务器到应用的接口不是 HTTP 连接 |
| 证据不足 | PH-02、PH-22、PH-39（有条件）、PH-12、PH-25、PH-26、PH-28、PH-54、PH-34–37、PH-41、PH-43、PH-44、PH-46 | 来源没有给出边界、后果或响应方向的执行证据 |

另外，所有“推出”都在定义层面：违反需要非 RFC 的读取或转换，不在 `H1Exec` 之内（`SJJoint.sh1_h1`：域内传输部分总成立）。SH1 推出 SD 1.0 推出的全部现象，依据是 `R1o` 推出 SD 1.0 的区间形式；把 PAIR 执行上的事实映射到联合执行的区间，仍是 SD-II-A 的条件 C-MAP。

## 4. 正常行为与普通授权错误（SD313）

`theories/SKHist.v` 的运行 `u2`：一条连接上两个相同的 GET，RFC 后端按次序回答（`u2_exec`）。

| 定理 | 运行 | SH1 | `DCore` | `PosDep` | 解读 |
| --- | --- | --- | --- | --- | --- |
| `u2_sh1` | 前端逐个检查 | 成立 | 成立 | 不成立 | PH-49：流水线不是走私，两个请求、两个对象 |
| `u2_first_only` | 只检查第一个请求 | 不成立（只因 `CheckDuty`） | 成立 | 成立 | PH-11 的形态（`TwoHop.first_request_validation_bypass`） |
| `u2_unchecked` | 都不检查 | 不成立 | 成立 | 不成立 | 普通授权错误 |
| `SJJoint.sh1_unchecked` | `u0` 上不检查 | 不成立 | 成立 | — | 普通授权错误（SD-II-J 的对照） |

`PosDep`：前端对同一连接上内容相同的两个请求作出不同的检查决定；`unchecked_uniform`：不检查的前端没有这种位置依赖。`PosDep` 是本轮用来区分 PH-11 与普通授权错误的分类器，不是安全性质。证据范围：三个运行都在联合运行域内，都是真实的 `H1Exec` 成员，但都只有一个或两个 GET，前端的检查是 `chk_of` 给出的布尔决定，不是任何实现的模型。

对照 PH-50（提前响应）与 PH-52（前端改写）不在联合执行域内，过度判定没有在它们上检验；SD313 记为 PARTIAL。

## 5. SH1 各项的独立 Desync 依据（SD312）

| 条款 | 解释的已确认现象 | 现有定义为何不足 | 违反推出的独立事实 | 是否排除合法行为 | 属于 Desync |
| --- | --- | --- | --- | --- | --- |
| `R1o` | PH-01–09、18–23、32、33（请求边界），PH-39（响应边界） | — | 读取与写出的区间不同（SD-II-D、SD-II-F） | 否（`sh1_h1`：域内总成立；PH-51 只有传输层） | 是，核心 |
| `R3sem`（含 `Authorized`） | PH-10、PH-24、PH-29、PH-30 | SD 1.0 不比较视图 | 同一字节在两方的规范形不同（`HIAdmit.wire_differs`） | 否（域内总成立） | 是：Kettle 2025 的解析差异与 2021 的降级注入 |
| `R3int` | 无单独的历史现象 | — | 检查记录不在检查者自己的视图上 | — | 否，检查规约 |
| `R6c` | PH-11（有条件） | `Gated` 要求全部检查（SD-II-I） | 强制检查缺失、授权不成立 | 否 | 待裁决：PH-11 属于 Kettle 的连接状态攻击，但两方边界与语义一致；普通授权错误同样违反 |
| `R7j` | PH-40、PH-42 | SD 1.0 只看请求方向 | 响应归给它没有回答的请求 | 否（PH-49 成立） | 是，核心 |
| `Bind` | 无单独的历史现象；`split_binding` | 四项并列推不出联合性质 | 两层对象对应不一致 | 否（域内总成立） | 结构条件，核心 |

## 6. 覆盖差异与提交裁决的事项（SD314、SD315）

**差异汇总。** SH1 相比 SD 1.0：新增推出 6 个（PH-10、PH-24、PH-29、PH-30、PH-40、PH-42），消除 2 个反例（PH-11 变为有条件，PH-42 变为推出），把 SD 1.0 的 28 个未决拆开：SH1 推出 4 个（PH-10、PH-24、PH-29、PH-30），定义不足 6 个，执行域不足 2 个，协议语义不足 1 个，证据不足 15 个。没有对照被 SH1 判为违反；但第三类执行被判为违反。

**提交裁决：**

1. SH1 v0.1 是否 **拆分**：Desync 核心候选 `DCore`（`R1o`、`Authorized`、`R3sem`、`R7j`、`Bind`）加辅助规约（`R3int`、`R6c`）。建议拆分：核心保留全部 21 个推出，排除两个普通授权错误对照。
2. PH-11（只校验连接上第一个请求）归入哪一边：留在核心内需要一个连接状态条款（例如以 `PosDep` 为原型的“同一连接上对相同内容的决定一致”），归入辅助规约则核心不解释它。建议归入辅助规约，并在核心的适用说明中登记为连接状态攻击。
3. 冻结之后的 HTTP Terminator 文章是否作为留出材料进入下一轮评价；`SRC-CRLF2026` 的作者归属与两条背景来源的登记错误是否更正。
4. PH-13–16 依赖的 `R3canon` 是否进入核心：它限制的是策略（目标决定只读目标方面），不是执行；建议保留为策略可接纳性条件。

## 7. 逐单元表

“SD 1.0”列是 SD-II-A 的综合状态 / 定义层面。依据列只列出给出判断的定理或定义；空白的依据是来源事实本身。

| 单元 | 现象 | Kettle 来源 | SD 1.0 | SH1 | `DCore` | 条款 | 依据 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| PH-01 | CL.TE：前端按 Content-Length、后端按 chunked | K2019、K2022、K2025 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-02 | TE.CL：前端按 chunked、后端不按 chunked | K2019 | CONDITIONAL / OPEN | OPEN | OPEN | R1o | `r1exact_sd10` |
| PH-03 | CL.CL：两方从 Content-Length 得出不同长度 | K2019 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-04 | TE.TE：两方都按 chunked，块边界不同 | — | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-05 | CL.0：前端按 Content-Length、后端忽略请求内容 | K2022、K2025 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-06 | 0.CL：前端认为没有请求内容、后端按 Content-Length 等待 | K2025 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-07 | 头部块结束位置不同 | — | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-08 | 超时后把剩余内容当作新请求（服务器侧） | K2022 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-09 | 请求拆分：上游的一个请求在下游成为两个完整请求（H1） | — | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `j_extra_read`、`r1exact_sd10` |
| PH-10 | 字段对前端不可见、对后端可见（H1） | K2025 | GAP / OPEN | ENTAILED | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-11 | 只对连接上的第一个请求做 Host 校验 | K2022 | GAP / REFUTED | CONDITIONAL | NOT_EXPLAINED | R6c | `u2_first_only`、`first_request_validation_bypass` |
| PH-12 | 按连接上第一个请求的 Host 路由 | K2022 | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | — | — |
| PH-13 | 重复 Host 字段取首个或末个 | — | GAP / OPEN | CONDITIONAL | CONDITIONAL | R3s | `R3canon` |
| PH-14 | 路径分隔符的识别不同（编码的问号） | — | GAP / OPEN | CONDITIONAL | CONDITIONAL | R3s | `R3canon` |
| PH-15 | 路径规范化不同导致访问控制绕过 | — | GAP / OPEN | CONDITIONAL | CONDITIONAL | R3s | `R3canon` |
| PH-16 | 缓存键与后端路径不同导致错误响应被缓存 | — | GAP / OPEN | CONDITIONAL | CONDITIONAL | R3s | `R3canon` |
| PH-17 | 防火墙与应用对请求内容格式的解析不同 | — | GAP / OPEN | CONDITIONAL | CONDITIONAL | R3s | — |
| PH-18 | 缓存命中时不读完请求内容 | — | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-19 | H2.CL：前端按 HTTP/2 帧长度、后端按 Content-Length | K2021 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-20 | H2.TE：前端按 HTTP/2 帧长度、后端按 chunked | K2021、K2022 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-21 | H2.0：前端按 HTTP/2 帧长度、后端忽略请求内容 | K2022、K2025 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-22 | 降级生成的请求声明的长度大于实际内容 | — | CONDITIONAL / OPEN | OPEN | OPEN | R1o | `r1exact_sd10` |
| PH-23 | 请求拆分：上游的一个请求在下游成为两个完整请求（H2 降级） | K2021 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `j_extra_read`、`r1exact_sd10` |
| PH-24 | 降级后内容起点不同 | K2021 | GAP / OPEN | ENTAILED | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-25 | 重复的 :path 伪字段 | K2021 | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | — | — |
| PH-26 | :authority 与 host 同时出现 | K2021 | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | — | — |
| PH-27 | :scheme 被用于拼接 URL | K2021 | GAP / OPEN | OPEN | OPEN | R3s | — |
| PH-28 | 降级时含冒号的字段名被拆开 | K2021 | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | — | — |
| PH-29 | :method 中的空格注入请求行 | K2021 | GAP / OPEN | ENTAILED | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-30 | 以空格开头的字段名在降级后成为续行 | K2021 | GAP / OPEN | ENTAILED | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-31 | 降级后的请求在源站出错，错误响应被缓存 | — | GAP / OPEN | OPEN | OPEN | R3s | — |
| PH-32 | 客户端侧 desync：服务器忽略浏览器请求的 Content-Length | K2022 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-33 | 客户端侧暂停 desync（借助延迟数据包） | K2022 | CONDITIONAL / ENTAILED | ENTAILED | ENTAILED | R1o | `r1exact_sd10` |
| PH-34 | Node.js llhttp 的 Transfer-Encoding 解析与校验缺陷 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-35 | Node.js llhttp 的多行 Transfer-Encoding 处理缺陷 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-36 | Node.js llhttp 接受不以 CRLF 结束的行 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-37 | Node.js 作为代理时续行使 Transfer-Encoding 被当作 chunked 并转发非法值 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-38 | 服务器的 Content-Length 与应用实际读取的内容不一致 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | — | — |
| PH-39 | 前端按 HEAD 响应的 Content-Length 读取不存在的内容 | K2021、K2025 | PARTIAL / PARTIAL | CONDITIONAL | CONDITIONAL | R1o | — |
| PH-40 | 前端把 100 Continue 当作最终响应 | K2025 | PARTIAL / PARTIAL | ENTAILED | ENTAILED | R7j | `j_interim_as_final` |
| PH-41 | 前端读取越过响应结尾并转发多余字节 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-42 | 流水线请求的响应次序被打乱 | — | GAP / REFUTED | ENTAILED | ENTAILED | R7j | `j_swapped` |
| PH-43 | 网关转发应用响应时不按其分帧 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-44 | 反向 desync：注入的 Content-Length 使一个响应被读作两个 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-45 | Expect 使服务器在响应中泄露内存内容 | K2025 | OUT_OF_SCOPE / — | OUT_OF_SCOPE | OUT_OF_SCOPE | — | — |
| PH-46 | 响应头注入 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | R1o | — |
| PH-47 | 负数长度使单个服务器陷入循环 | — | OUT_OF_SCOPE / — | OUT_OF_SCOPE | OUT_OF_SCOPE | — | — |
| PH-48 | 转换后的请求使代理失去响应 | — | OUT_OF_SCOPE / — | OUT_OF_SCOPE | OUT_OF_SCOPE | — | — |
| PH-49 | 对照：流水线请求与走私的表象相同 | K2021、K2022 | CONTROL / — | HOLDS | HOLDS | — | `u2_sh1` |
| PH-50 | 对照：服务器提前响应但仍读取内容 | K2022 | CONTROL / — | OUTSIDE | OUTSIDE | — | — |
| PH-51 | 对照：服务器在出错或响应后关闭连接 | K2022 | CONTROL / — | PARTIAL | PARTIAL | — | `sh1_h1` |
| PH-52 | 对照：前端改写有歧义的请求后转发 | — | CONTROL / — | OUTSIDE | OUTSIDE | — | — |
| PH-53 | 路径参数的识别不同（缓存欺骗） | — | GAP / OPEN | CONDITIONAL | CONDITIONAL | R3s | — |
| PH-54 | 绝对形式请求目标与 Host 字段的取舍不同 | — | UNDETERMINED / OPEN | UNDETERMINED | UNDETERMINED | — | — |
## 8. 任务状态

| 编号 | 状态 | 说明 |
| --- | --- | --- |
| SD306 | DONE | 第 1 节 |
| SD307 | DONE | 第 2 节；登记错误与作者归属提交裁决 |
| SD308 | DONE | 沿用 SD-II-A 的已确认事实 |
| SD309 | DONE | 第 3 节（SD 1.0 未改动） |
| SD310 | DONE | 第 3 节、第 7 节 |
| SD311 | DONE | 第 3 节 |
| SD312 | DONE | 第 5 节 |
| SD313 | PARTIAL | 第 4 节；PH-50、PH-52 不在联合执行域内 |
| SD314 | DONE | 第 6 节 |
| SD315 | DONE | 第 0 节、第 6 节，提交裁决 |
