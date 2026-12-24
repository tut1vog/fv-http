# SD-II-K：历史安全语义对应（SD306–SD320，首轮整改稿）

> **长期指导原则（研究负责人，2026-12-24）。** fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。SH1 是目前的候选答案。它是否值得成为 SD 2.0，最终必须回到这个目标上接受检验。

**最终验收的三个命题**（同为最高优先级）：历史覆盖性 $HistoricalViolation(e)\Rightarrow\neg SD(e)$；违反可靠性 $\neg SD(e)\Rightarrow SecurityViolation(e)$；正常行为兼容性 $Legitimate(e)\Rightarrow SD(e)$（正常行为还应满足预先声明的安全策略）。

**新增安全性质必须回答的五个问题**：(1) 它解释了哪一种已经独立确认的安全现象；(2) 现有定义为什么不能提供相应保证；(3) 它的违反能够推出什么独立安全事实；(4) 它是否会错误排除合法 HTTP 行为；(5) 它是否确实属于 HTTP Desync 的研究范围。只能解释普通应用授权错误的性质，应考虑移出走私核心定义，保留为辅助安全规约。第 5 节按这五个问题审查 SH1 的每一项。

本轮回到冻结的历史集合（`eval-benchmark-v1`，SD-II-A 的 54 个单元），对照评价 SD 1.0 与 SH1 v0.1。

- 登记：`evidence/sd-ii-k/history.json`；检查：`make check-sd-ii-k`。
- 联合运行上的对照：`theories/SKHist.v`。

**基线。** 本分支在 main 上（SD-II-J 已合入）。首轮评审（744409f）有条件通过：批准拆分 SH1，批准 `DCore` 为下一代 Desync 核心候选（DCore v0.1 candidate，不发布为 SD 2.0），并裁决 PH-11 与来源问题（第 8 节）；F66–F70 与 SD316–SD320 在本版完成（第 9 节）。不新增历史单元，不改动冻结数据；SD 1.0 的状态逐项取自 `evidence/sd-ii/coverage.json`，来源由冻结的主张重新计算，检查程序核对。SH1 的判断是**定义层面**的：把来源确认的违反事实当作给定，在指定的事实解释下由定义判断 ¬SH1。证据分三层（F68）：定义层判断、形式化见证（存在具有相应结构的已证明执行）、历史蕴含（已证明历史事实及忠实表示足以推出违反）；本轮没有任何一项达到历史蕴含。不是复现，也没有在任何实现或真实环境中复现任何行为。判断由实施 agent 一人作出，没有第二人复核。新定理没有引入新公理（`SKHist.v` 的 9 个定理 Print Assumptions 均为 Closed under the global context）。

## 0. 结论：SD315 的四个问题（SD316 重新统计）

| 历史集合 | SD 1.0 | SH1 | `DCore` |
| --- | ---: | ---: | ---: |
| 研究范围内 47 个现象，定义层面推出违反 | 15 | 21 | 21 |
| 其中有形式化见证 | — | 4 | 4 |
| 历史蕴含 | 0 | 0 | 0 |
| Kettle 四篇主论文来源的 24 个，定义层面推出 | 11 | 16 | 16 |

1. **SD 1.0 能解释多少？** 47 个中定义层面推出 15 个，部分推出 2 个，有反例 2 个，未决 28 个（SD-II-A，未改动）；Kettle 子集 24 个中推出 11 个。
2. **SH1 新增了什么？** 定义层面多推出 6 个：PH-10（字段语义）、PH-24（内容起点）、PH-29（请求方法与请求行）、PH-30（字段解释）依靠 `R3sem`；PH-40（中间与最终响应）、PH-42（响应次序）依靠 `R7j`，这两个另有形式化见证。SD 1.0 推出的 15 个 SH1 都推出（`R1o` 推出 SD 1.0 的区间形式）。这 21 项是定义层判断，**不是 21 个已经完成形式化验证的历史漏洞**：每项的前提见第 3 节与第 7 节。
3. **哪些要求超出 Desync？** `R3int` 与 `R6c`：普通漏检（`SJJoint.sh1_unchecked`、`u2_unchecked`）违反 SH1，而两方的边界、语义与归属一致。历史集合中依赖 `R6c` 的只有 PH-11，它是条件性解释（需要策略参数）。
4. **能否提取更简洁的定义？** `DCore` = `R1o` ∧ `Authorized` ∧ `R3sem` ∧ `R7j` ∧ `Bind`（`sh1_split`：`SH1` ⇔ `DCore` ∧ `R3int` ∧ `R6c`）。它保留全部 21 项直接覆盖；PH-11 的损失在条件性覆盖中（SH1 有条件 4 项，`DCore` 3 项）；普通漏检对照满足 `DCore`（`controls_core`）；联合运行域内 `DCore` 总成立（`core_h1`）。`DCore` 的违反可靠性没有独立成立（第 5 节），所以它是候选，不是最终定义。

**仍未解释。** Kettle 子集 24 个中 8 个没有直接解释，研究范围 47 个中 26 个没有直接解释。我们还不能声称已经建立了能够统一解释历史 HTTP Desync 研究的安全定义。

**三类执行的判定：**

| 执行类型 | 期望 | SH1 | `DCore` |
| --- | --- | --- | --- |
| 已独立确认的历史 Desync | 违反 | 21 个定义层推出，4 个有条件，4 个定义缺口，18 个未决或证据不足 | 21 个推出，3 个有条件，PH-11 不解释 |
| 满足策略的合法行为 | 安全 | PH-49 成立（`u2_sh1`）；PH-51 只有传输层；PH-50、PH-52 不在执行域内 | 同左 |
| 与语义失步无关的普通授权错误 | 不应仅因此判为 Desync | **违反**（`sh1_unchecked`、`u2_unchecked`） | 成立 |

## 1. Kettle 公开研究与历史单元的对应（SD306）

逐一读取了 PortSwigger Research 的原始页面（2026-12-24，作者与日期取自页面的结构化数据）。

| 研究 | 发表 | 在冻结基准中 | 对应单元 |
| --- | --- | --- | --- |
| HTTP Desync Attacks: Request Smuggling Reborn | 2019-08-07 | 是（K2019） | PH-01、PH-02、PH-03 |
| HTTP/2: The Sequel is Always Worse | 2021-08-05 | 是（K2021） | PH-19、PH-20、PH-23–30、PH-39、PH-49 |
| Browser-Powered Desync Attacks | 2022-08-10 | 是（K2022） | PH-01、PH-05、PH-08、PH-11、PH-12、PH-20、PH-21、PH-32、PH-33、PH-49–51 |
| HTTP/1.1 must die: the desync endgame | 2025-08-06 | 是（K2025） | PH-01、PH-05、PH-06、PH-10、PH-21、PH-39、PH-40、PH-45 |
| HTTP Desync Attacks: what happened next | 2019-10-03 | 否 | 后续说明 |
| Making HTTP header injection critical via response queue poisoning | 2022-09-22 | 否（背景来源） | 与 PH-44 相关 |
| HTTP/3 connection contamination: an upcoming threat? | 2022-10-19 | 否（背景来源） | 与 PH-12 相关 |
| How to distinguish HTTP pipelining from request smuggling | 2025-08-19 | 否 | 与对照 PH-49 相关 |
| Can AI do novel security research? Meet the HTTP Terminator | 2026-08-05（更新 2026-10-06） | 否：冻结前遗漏的补充材料 | 第 2 节、SD318 |

不涉及请求边界或连接的研究（Web Cache Entanglement、Smashing the state machine、Listen to the whispers）不计入。

## 2. 历史集合的完整性与证据边界（SD307、SD318，F66、F67）

- **CRLF2026 的作者（F67）。** 作者是 Tom Stacey 与 TurtleSec 的 Tobia Righi，不是 Kettle；冻结的 `sources.json` 作者列表已经正确。本轮按非 Kettle 来源计（PH-09、PH-41、PH-44、PH-46 不计入 Kettle 子集）。
- **勘误（F67，已批准）。** 冻结文件不变，勘误单独登记在 `history.json` 的 `errata`：`SRC-B-KETTLE-RQP` 正确的 URL 是 response queue poisoning 那篇，发表 2022-09-22；`SRC-B-H3CONTAM` 正确的 URL 是 http-3-connection-contamination，发表 2022-10-19。
- **待核实的书目异常。** `SRC-B-BOBROV`、`SRC-B-KLEIN2004` 的 URL 同样指向 CRLF2026 页面，登记在 `bibliographic_anomalies`，本轮不扩大评价范围。
- **2026 年 Kettle 文章（F66、SD318）。** 原始发表 2026-08-05，更新 2026-10-06，早于 EVAL 协议 v4 的冻结（2026-12-22）；冻结集合已经含同日发表的 CRLF2026。所以它是**冻结之前已存在、但未纳入原始基准的补充材料**，不是候选冻结之后才产生的时间留出材料；EVAL 的 RQ-12 没有解决。本轮已经阅读并使用了它的内容，也不能再作为盲测材料。它报告的候选（新的 desync 触发方式、dual-matching CL headers、dangling-byte 技术、未在实际环境证明的 response forking、Shared-Parser Confusion）登记在 `supplementary_2026`，不新增单元，不修改原基准。
- **直接来源与二次归纳。** 47 个现象中 24 个有 Kettle 主论文的主张，23 个只来自其他来源。`merge_log` 中的合并是基准的二次归纳。
- **证据边界不变。** 编码与评分由同一评价者完成，对照只有 4 个（EVAL-FINAL 第 2 节）。

## 3. 覆盖与证据等级（SD308–SD311、SD316，F68、F69）

SD308：每个单元的已确认违反事实沿用 SD-II-A 的 `facts.confirmed` 与 `by_requirement`，本轮不重新编码。

| 定义层面 | SD 1.0（47） | SH1（47） | `DCore`（47） | SD 1.0（Kettle 24） | SH1（Kettle 24） | `DCore`（Kettle 24） |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 推出违反（ENTAILED） | 15 | 21 | 21 | 11 | 16 | 16 |
| 缺少必要事实（CONDITIONAL_FACT） | — | 1 | 1 | — | 1 | 1 |
| 需要固定合法参数（CONDITIONAL_PARAM） | — | 3 | 2 | — | 1 | 0 |
| 定义覆盖缺口（DEF_GAP） | — | 4 | 4 | — | 0 | 0 |
| 部分推出 / 反例 | 2 / 2 | — | — | 2 / 1 | — | — |
| 未决（OPEN） | 28 | 4 | 4 | 10 | 2 | 2 |
| 证据不足（UNDETERMINED） | — | 14 | 14 | — | 4 | 4 |
| 不解释（PH-11） | — | — | 1 | — | — | 1 |

**21 项推出的依据（F68）。** 逐项前提见第 7 节与 `history.json` 的 `premises`。

| 依据 | 单元 | 证据等级 | 前提 |
| --- | --- | --- | --- |
| `R1o`（请求边界） | PH-01、03–08、18–21、32、33 | 定义层 | 违反事实表示为读取区间与写出区间不同；PAIR 执行到联合执行区间的映射是 SD-II-A 的条件 C-MAP |
| `R1o` 与 `j_extra_read` | PH-09、PH-23 | 形式化见证 | 存在多出读取的事件层执行违反 `R1req` |
| `R3sem` 与 `HIAdmit.wire_differs` | PH-10 | 定义层 | `wire_differs` 的前提：`Admissible roles P`、存在相应的传输步骤、该步骤属于 `Wire`、后端有读取对象、所有对应来源在指定语义方面上与读取视图不同；历史事实与这些前提的对应是解释 |
| 同上 | PH-24、PH-29、PH-30 | 定义层 | 同上；违反在 HTTP/2 降级之后的 HTTP/1.1 一跳上，降级转换本身不在 `H1Exec` 中 |
| `R7j` 与 `H1Joint.j_interim_as_final` | PH-40 | 形式化见证 | 证明存在相应结构的执行违反 `R7j`，不推出所有符合历史描述的执行都违反 |
| `R7j` 与 `H1Joint.j_swapped` | PH-42 | 形式化见证 | 同上 |

（PH-02、PH-22 在 SD 1.0 下就未决，SH1 同样未决。）

**条件性与缺口的复核（F69）。** 必须增加 SH1 中不存在的安全条款才能识别的违反，得到的是 $HistoricalFact\Rightarrow\neg(SH1\land R3canon)$，不是 $\Rightarrow\neg SH1$，登记为定义覆盖缺口，不计为条件性成功。

| 单元 | 复核 | 分类 |
| --- | --- | --- |
| PH-13、PH-14、PH-15、PH-16 | 同一目标字节，两方视图相同，`R3sem` 成立；识别违反需要 `HIAdmit.R3canon`（目标决定只读目标方面）或 `CanonInterp`，都是 SH1 之外的条款 | DEF_GAP |
| PH-17 | `R3sem` 适用，需要固定媒体类型的解释函数（OQ-3 的外部参数） | CONDITIONAL_PARAM |
| PH-53 | `R3sem` 适用，需要固定应用的路径参数解释（OQ-3） | CONDITIONAL_PARAM |
| PH-11 | `R6c` 适用，需要策略把逐请求 Host 校验列为前端强制检查（`Must` 是策略输入） | CONDITIONAL_PARAM（`DCore` 不解释） |
| PH-39 | `R1o` 适用，需要确认越过 HEAD 响应读到的字节属于另一个写出 | CONDITIONAL_FACT |

**没有解释的现象按原因（SD311）：** 定义缺口 PH-13–16；执行域不足 PH-27、PH-31（HTTP/2 到 HTTP/1.1 的转换不在联合执行域内）；协议语义不足 PH-38（服务器到应用的接口）；证据不足 PH-02、PH-12、PH-22、PH-25、PH-26、PH-28、PH-34–37、PH-41、PH-43、PH-44、PH-46、PH-54。

## 4. 正常行为与普通授权错误（SD313）

`theories/SKHist.v` 的运行 `u2`：一条连接上两个相同的 GET，RFC 后端按次序回答（`u2_exec`）。

| 定理 | 运行 | SH1 | `DCore` | `PosDep` | 解读 |
| --- | --- | --- | --- | --- | --- |
| `u2_sh1` | 前端逐个检查 | 成立 | 成立 | 不成立 | PH-49：流水线不是走私 |
| `u2_first_only` | 只检查第一个请求 | 不成立（只因 `CheckDuty`） | 成立 | 成立 | PH-11 的形态（`TwoHop.first_request_validation_bypass`） |
| `u2_unchecked` | 都不检查 | 不成立 | 成立 | 不成立 | 普通授权错误 |
| `SJJoint.sh1_unchecked` | `u0` 上不检查 | 不成立 | 成立 | — | 普通授权错误 |

`PosDep`：前端对同一连接上内容相同的两个请求作出不同的检查决定；`unchecked_uniform`：不检查的前端没有这种位置依赖。它在这些具体对照中有区分能力，但位置依赖本身不必然违反安全要求：预先声明的连接级策略可以允许不同位置的请求有不同处理。按裁决，`PosDep` 不加入 `DCore`。证据范围：运行都是 `H1Exec` 的成员，只有一个或两个 GET，前端的检查是 `chk_of` 给出的布尔决定，不是任何实现的模型。PH-50、PH-52 不在联合执行域内，SD313 记为 PARTIAL。

## 5. 各项的独立 Desync 依据与 `DCore` 违反的含义（SD312、SD319，F70）

| 条款 | 解释的已确认现象 | 违反推出的独立事实 | 违反可能并非安全违反的情形 | 属于 |
| --- | --- | --- | --- | --- |
| `R1o` | 请求边界类 15 项（其中 PH-09、PH-23 有见证），PH-39（有条件） | 读取与写出的区间不同 | 仍使用较强的区间前缀要求（`R1Exact`）；SD 1.0 允许最后一次读取提前结束（SD-II-E `early_stop`） | `DCore` |
| `Authorized` | 无单独现象 | 某一步改写了未被授予的方面 | 可能因策略声明本身不满足 `Framed` 而失败，与执行无关 | `DCore` |
| `R3sem` | PH-10、24、29、30（定义层） | 同一字节在两方的规范形不同 | 可能拒绝对独立安全保证无影响的语义差异（SD-II-G `sem_not_needed` 等） | `DCore` |
| `R7j` | PH-40、PH-42（见证） | 响应归给它没有回答的请求 | — | `DCore` |
| `Bind` | 无单独现象；`split_binding` | 两层对象对应不一致 | 可能来自执行表示不一致（SD-II-J 第 3 节，F65） | `DCore` |
| `R3int` | 无单独现象 | 检查记录不在检查者的视图上 | — | 辅助规约 |
| `R6c` | PH-11（有条件） | 强制检查缺失、授权不成立 | 普通授权错误同样违反 | 辅助规约；PH-11 单列为连接上下文安全 |

**已证明与未证明的方向（SD319）。** 已证明：`sh1_split`（定义分解）、`core_h1`（`H1Exec` 域内 `DCore` 总成立）、`controls_core`、`split_not_core`。未证明：$\neg DCore(e)\Rightarrow IndependentDesyncViolation(e)$。上表最后一列之前的限制说明，`DCore` 的某些违反可能只是策略声明、观察一致性或区间约定的问题；这不妨碍它作为候选，但妨碍它直接冻结为最终安全定义。

## 6. `DCore` v0.1 的适用范围与设计建议（SD314、SD320）

**适用范围。** 一条 HTTP/1.1 连接上的两个组件；`R1o`、`R7j` 在事件层，`Authorized`、`R3sem` 在视图层，`Bind` 连接两层。联合运行域（`H1Exec`）内它总成立，所以历史违反都需要该域之外的读取或转换；HTTP/2 降级、多跳、被授权的改写、提前响应都不在域内。

**差异汇总（SD314）。** SH1 相比 SD 1.0：定义层面新增推出 6 项，消除 2 个反例（PH-11 变为条件性，PH-42 变为推出）；`DCore` 保留全部 21 项，条件性覆盖少 PH-11。没有对照被判为违反，第三类执行被 SH1 判为违反、被 `DCore` 判为成立。

**设计建议（提交决定）：**

1. 以 `DCore` v0.1 candidate 进入下一阶段，优先处理第 5 节的违反可靠性：对 `Authorized`、`R3sem`、`Bind`、`R1o` 分别区分执行中的违反与策略、观察、约定上的违反。
2. 把 4 项形式化见证与 17 项定义层判断中证据最强的，提升到历史蕴含：给出历史事实到形式化前提的忠实表示（例如 PH-10 的 `wire_differs` 前提逐项对应）。
3. 定义缺口 PH-13–16 需要决定：`R3canon` 是作为 `DCore` 的新条款，还是保留为策略可接纳性条件；按五个问题审查后再定。
4. 连接上下文安全（PH-11）单独登记，`DCore` 不要求拒绝 `u2_first_only`。

## 7. 逐单元表

“SD 1.0”列是 SD-II-A 的综合状态 / 定义层面；“证据”列只对推出的单元给出证据等级。

| 单元 | 现象 | Kettle 来源 | SD 1.0 | SH1 | 证据 | `DCore` | 条款 | 依据 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| PH-01 | CL.TE：前端按 Content-Length、后端按 chunked | K2019、K2022、K2025 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-02 | TE.CL：前端按 chunked、后端不按 chunked | K2019 | CONDITIONAL / OPEN | OPEN | — | OPEN | R1o | `r1exact_sd10` |
| PH-03 | CL.CL：两方从 Content-Length 得出不同长度 | K2019 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-04 | TE.TE：两方都按 chunked，块边界不同 | — | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-05 | CL.0：前端按 Content-Length、后端忽略请求内容 | K2022、K2025 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-06 | 0.CL：前端认为没有请求内容、后端按 Content-Length 等待 | K2025 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-07 | 头部块结束位置不同 | — | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-08 | 超时后把剩余内容当作新请求（服务器侧） | K2022 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-09 | 请求拆分：上游的一个请求在下游成为两个完整请求（H1） | — | CONDITIONAL / ENTAILED | ENTAILED | 见证 | ENTAILED | R1o | `j_extra_read`、`r1exact_sd10` |
| PH-10 | 字段对前端不可见、对后端可见（H1） | K2025 | GAP / OPEN | ENTAILED | 定义层 | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-11 | 只对连接上的第一个请求做 Host 校验 | K2022 | GAP / REFUTED | CONDITIONAL_PARAM | — | NOT_EXPLAINED | R6c | `u2_first_only`、`first_request_validation_bypass` |
| PH-12 | 按连接上第一个请求的 Host 路由 | K2022 | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | — | — |
| PH-13 | 重复 Host 字段取首个或末个 | — | GAP / OPEN | DEF_GAP | — | DEF_GAP | R3s | `R3canon` |
| PH-14 | 路径分隔符的识别不同（编码的问号） | — | GAP / OPEN | DEF_GAP | — | DEF_GAP | R3s | `R3canon` |
| PH-15 | 路径规范化不同导致访问控制绕过 | — | GAP / OPEN | DEF_GAP | — | DEF_GAP | R3s | `R3canon` |
| PH-16 | 缓存键与后端路径不同导致错误响应被缓存 | — | GAP / OPEN | DEF_GAP | — | DEF_GAP | R3s | `R3canon` |
| PH-17 | 防火墙与应用对请求内容格式的解析不同 | — | GAP / OPEN | CONDITIONAL_PARAM | — | CONDITIONAL_PARAM | R3s | — |
| PH-18 | 缓存命中时不读完请求内容 | — | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-19 | H2.CL：前端按 HTTP/2 帧长度、后端按 Content-Length | K2021 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-20 | H2.TE：前端按 HTTP/2 帧长度、后端按 chunked | K2021、K2022 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-21 | H2.0：前端按 HTTP/2 帧长度、后端忽略请求内容 | K2022、K2025 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-22 | 降级生成的请求声明的长度大于实际内容 | — | CONDITIONAL / OPEN | OPEN | — | OPEN | R1o | `r1exact_sd10` |
| PH-23 | 请求拆分：上游的一个请求在下游成为两个完整请求（H2 降级） | K2021 | CONDITIONAL / ENTAILED | ENTAILED | 见证 | ENTAILED | R1o | `j_extra_read`、`r1exact_sd10` |
| PH-24 | 降级后内容起点不同 | K2021 | GAP / OPEN | ENTAILED | 定义层 | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-25 | 重复的 :path 伪字段 | K2021 | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | — | — |
| PH-26 | :authority 与 host 同时出现 | K2021 | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | — | — |
| PH-27 | :scheme 被用于拼接 URL | K2021 | GAP / OPEN | OPEN | — | OPEN | R3s | — |
| PH-28 | 降级时含冒号的字段名被拆开 | K2021 | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | — | — |
| PH-29 | :method 中的空格注入请求行 | K2021 | GAP / OPEN | ENTAILED | 定义层 | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-30 | 以空格开头的字段名在降级后成为续行 | K2021 | GAP / OPEN | ENTAILED | 定义层 | ENTAILED | R3s | `wire_differs`、`hnf` |
| PH-31 | 降级后的请求在源站出错，错误响应被缓存 | — | GAP / OPEN | OPEN | — | OPEN | R3s | — |
| PH-32 | 客户端侧 desync：服务器忽略浏览器请求的 Content-Length | K2022 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-33 | 客户端侧暂停 desync（借助延迟数据包） | K2022 | CONDITIONAL / ENTAILED | ENTAILED | 定义层 | ENTAILED | R1o | `r1exact_sd10` |
| PH-34 | Node.js llhttp 的 Transfer-Encoding 解析与校验缺陷 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-35 | Node.js llhttp 的多行 Transfer-Encoding 处理缺陷 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-36 | Node.js llhttp 接受不以 CRLF 结束的行 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-37 | Node.js 作为代理时续行使 Transfer-Encoding 被当作 chunked 并转发非法值 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-38 | 服务器的 Content-Length 与应用实际读取的内容不一致 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | — | — |
| PH-39 | 前端按 HEAD 响应的 Content-Length 读取不存在的内容 | K2021、K2025 | PARTIAL / PARTIAL | CONDITIONAL_FACT | — | CONDITIONAL_FACT | R1o | — |
| PH-40 | 前端把 100 Continue 当作最终响应 | K2025 | PARTIAL / PARTIAL | ENTAILED | 见证 | ENTAILED | R7j | `j_interim_as_final` |
| PH-41 | 前端读取越过响应结尾并转发多余字节 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-42 | 流水线请求的响应次序被打乱 | — | GAP / REFUTED | ENTAILED | 见证 | ENTAILED | R7j | `j_swapped` |
| PH-43 | 网关转发应用响应时不按其分帧 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-44 | 反向 desync：注入的 Content-Length 使一个响应被读作两个 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-45 | Expect 使服务器在响应中泄露内存内容 | K2025 | OUT_OF_SCOPE / — | OUT_OF_SCOPE | — | OUT_OF_SCOPE | — | — |
| PH-46 | 响应头注入 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | R1o | — |
| PH-47 | 负数长度使单个服务器陷入循环 | — | OUT_OF_SCOPE / — | OUT_OF_SCOPE | — | OUT_OF_SCOPE | — | — |
| PH-48 | 转换后的请求使代理失去响应 | — | OUT_OF_SCOPE / — | OUT_OF_SCOPE | — | OUT_OF_SCOPE | — | — |
| PH-49 | 对照：流水线请求与走私的表象相同 | K2021、K2022 | CONTROL / — | HOLDS | — | HOLDS | — | `u2_sh1` |
| PH-50 | 对照：服务器提前响应但仍读取内容 | K2022 | CONTROL / — | OUTSIDE | — | OUTSIDE | — | — |
| PH-51 | 对照：服务器在出错或响应后关闭连接 | K2022 | CONTROL / — | PARTIAL | — | PARTIAL | — | `sh1_h1` |
| PH-52 | 对照：前端改写有歧义的请求后转发 | — | CONTROL / — | OUTSIDE | — | OUTSIDE | — | — |
| PH-53 | 路径参数的识别不同（缓存欺骗） | — | GAP / OPEN | CONDITIONAL_PARAM | — | CONDITIONAL_PARAM | R3s | — |
| PH-54 | 绝对形式请求目标与 Host 字段的取舍不同 | — | UNDETERMINED / OPEN | UNDETERMINED | — | UNDETERMINED | — | — |

## 8. SD315 裁决（评审 744409f）

| 事项 | 裁决 |
| --- | --- |
| SH1 是否拆分 | 批准拆分，保留 SH1 作为完整联合规约 |
| `DCore` | 批准为下一代 Desync 核心候选，名称 DCore v0.1 candidate，不发布为 SD 2.0 |
| PH-11 | 不从历史集合移除；继续计入 Kettle 覆盖评价；是 `R6c` 的条件性解释对象；登记为连接上下文安全问题，Desync 核心归属待定；不要求 `DCore` 拒绝 `u2_first_only`；不把 `PosDep` 加入 `DCore`；保留独立的连接上下文安全义务 |
| CRLF2026 | 非 Kettle 来源，保留两位共同作者 |
| 两条背景来源 | 批准通过勘误记录修正，冻结文件不变 |
| Kettle 2026-08 文章 | 批准作为补充评价材料，不认定为冻结后的留出案例 |

## 9. 整改记录（评审 744409f）

| 编号 | 处理 |
| --- | --- |
| F66 | 2026 年文章改为冻结前遗漏的补充材料，不是留出案例，RQ-12 未解决，已读过不是盲测；检查程序拒绝把冻结前发表的来源标为留出 |
| F67 | CRLF2026 登记两位共同作者；两条勘误单独登记；`SRC-B-BOBROV`、`SRC-B-KLEIN2004` 登记为待核实的书目异常 |
| F68 | 每项推出都登记证据等级（定义层 17、形式化见证 4、历史蕴含 0）与前提；检查程序要求推出带证据等级与前提，并拒绝本轮声称历史蕴含 |
| F69 | PH-13–16 改为定义覆盖缺口；PH-17、PH-53、PH-11 为需要固定合法参数；PH-39 为缺少必要事实 |
| F70 | 第 5 节登记 `DCore` 各部分违反可能并非安全违反的情形与未证明的方向 |

## 10. 任务状态

| 编号 | 状态 | 说明 |
| --- | --- | --- |
| SD306 | DONE | 第 1 节 |
| SD307 | DONE | 第 2 节 |
| SD308 | DONE | 沿用 SD-II-A 的已确认事实 |
| SD309 | DONE | 第 3 节（SD 1.0 未改动） |
| SD310 | DONE | 第 3 节、第 7 节 |
| SD311 | DONE | 第 3 节 |
| SD312 | DONE | 第 5 节 |
| SD313 | PARTIAL | 第 4 节；PH-50、PH-52 不在联合执行域内 |
| SD314 | DONE | 第 6 节 |
| SD315 | DONE | 第 0 节，裁决见第 8 节 |
| SD316 | DONE | 第 0 节、第 3 节：按证据等级重新统计 |
| SD317 | DONE | 第 3 节的 Kettle 列；未直接解释的 8 个：PH-02、PH-11、PH-12、PH-25、PH-26、PH-27、PH-28、PH-39 |
| SD318 | DONE | 第 2 节；`supplementary_2026` |
| SD319 | DONE | 第 5 节 |
| SD320 | DONE | 第 6 节，提交决定 |
