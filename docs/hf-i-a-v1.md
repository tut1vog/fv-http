# HTTP 协议形式化 HF-I-A（HF01–HF10）：RFC 9110 请求处理与响应决策的统一语义

HF（HTTP Formalization）把 HTTP 核心协议的规范性语义写成 Rocq 定义，回答一个问题：协议允许什么行为。HF 不研究安全性，也不依赖任何安全结论。本轮处理 RFC 9110 §13（条件请求）、§14（范围请求）与 §15 中 200、206、304、412、416 的相关部分，把仓库中已有的条件、范围、生成规则合成一个规范关系。

Rocq 文件是新增的 `theories/HFContext.v`、`theories/HFConditional.v`、`theories/HFProcessing.v`、`theories/HFRegress.v`，共 119 条定理、引理、推论与例子，全部闭合、不含公理（`scripts/check-hf.sh` 对每条逐一 `Print Assumptions`）。

评审结论是有条件通过，整改项 HF-F01 到 HF-F06 已在本版完成，对照见第 9 节。其中 HF-F02 直接修正了 `Conditional.v`、`CacheMore.v` 和 `AuditFixes.v` 中的旧定义，仓库里只保留一套协议定义。

RFC 原文取自 httpwg/http-core 仓库的编辑稿 XML（与 [`rfc-requirements.md`](rfc-requirements.md) 同一来源），不是 rfc-editor.org 的发布文本；两者没有逐字比对。

## 0. 结论

1. **规范关系已建立。** `HFProcessing.Processing lv x q o` 表示在上下文 `x` 中，按本轮对 RFC 的形式化，允许对请求 `q` 给出结果 `o`。`AllowedProcessing` 是 MUST 级，`RecommendedProcessing` 是 SHOULD 级，`LaxProcessing` 是对缓存义务的宽松读法。三者依次包含：SHOULD ⊆ MUST ⊆ 宽松（`recommended_allowed`、`allowed_lax`）。
2. **参考算法可靠。** `exec` 由已有的 `eval_pre`、`range_decision`、`gen_304`、`resp_206_parts` 组合而成。上下文良构、且所给的基础响应至多有一个 Content-Type 时，它的结果落在 SHOULD 级与 MUST 级关系之内（`exec_recommended`、`exec_sound`）。
3. **关系在同样的前提下非空**（`processing_nonempty`）：上下文良构（`wf`），并且 `x_base` 中的每个响应至多有一个 Content-Type。缺少这两个前提时没有非空性结论。
4. **关系不是函数，这是有意的。** 同一请求可以得到 200 或 206（`allowed_not_unique`）；即使遵守全部 SHOULD，条件失败时仍可以是 412 或 2xx（`recommended_not_unique`）。只在 RFC 确实唯一规定时才证明唯一：例如源服务器上 If-None-Match 为假的 GET 只能得到 304（`inm_false_only_304`）。
5. **旧定义有四处偏差（HF-D1 到 HF-D4），已修正**（第 6 节）。修正后，`precondition`、`cache_eval`、`cache_range` 三个公开入口与规范关系一致，不再需要附加条件（`eval_pre_sound`、`precondition_admission`、`cache_entries_sound`）。

### 三类结论要分开读

| 层次 | 内容 | 状态 |
| --- | --- | --- |
| (a) `Prec` 与 `eval_pre` | 对给定的上下文与请求，两者的裁决完全对应 | 已证，双向（`prec_should_iff`、`hf_eval_verdict`；MUST 级多出的裁决见 `prec_must_char`） |
| (b) `exec` 与 `Processing` | 参考算法的结果都被规范关系允许 | 已证，单向（`exec_sound`）；`exec` 有意不覆盖全部允许的行为 |
| (c) `Processing` 与 RFC 文字 | 规范关系是否忠实、是否完整地表达了 RFC | **不是定理。** 依据是第 7 节的逐条追溯与人工评审，仍有未覆盖的条目，后续轮次继续推进 |

「双向对应」只指 (a)，不表示规范关系已经完整地表达了 RFC。

## 1. HF01：现有语义盘点

| 模块 | 已有内容 | HF 的用法 | 重复或缺口 |
| --- | --- | --- | --- |
| `Conditional.v` | HTTP-date、实体标签、§13.2.2 的函数 `eval_pre`、字段读取 `parse_conds` | 复用日期与标签的语法；`eval_pre` 作为参考算法，另立独立的关系 | 准入以两个布尔参数给出；没有 2xx 例外；HF-D1、HF-D2、HF-D4（已修正） |
| `Range.v` | ranges-specifier 解析、`resolve`、`range_decision`、Content-Range | 复用解析；`resolve` 与按字节位置定义的语义对应（`resolve_bytes`、`resolve_unsat`） | 决策是单一选择；不能合并或只发一部分；不能拒绝无效或过多的范围 |
| `Origin.v` | `gen_304`、`resp_206_parts`、Date 与验证器的生成 | 证明落在关系内（`gen_304_ok`、`resp_206_ok`） | 是具体的生成函数，不说明还允许什么 |
| `AuditFixes.v` | `range_answer`：范围决策与响应生成的组合 | 证明落在 MUST 级关系内（`range_answer_allowed`） | 仓库中唯一的已有组合；不含条件求值；原来不检查基础状态，现在只在 200 上应用 Range（`range_only_on_200`）；有 If-Range 时仍发送全部表示字段，不符合一条 SHOULD NOT |
| `Cache.v` | 存储、新鲜度、`reuse` | 缓存的角色由 `reuse` 推出（`cache_role`） | 完整的缓存语义留给 HF-IV |
| `CacheMore.v` | `cache_eval`、`cache_range`、`stored_rep`、If-None-Match 合并 | 证明两个入口与 SHOULD 级裁决一致（`cache_entries_sound`） | HF-D1、HF-D2、HF-D3（已修正） |

除 `range_answer` 外，仓库中没有把条件求值与范围求值接起来的定义：`eval_pre` 的结果如何传给 `range_decision` 只写在注释里。

## 2. HF02：处理上下文

`HFContext.ctx` 列出 RFC 引用、但请求中没有的事实。良构条件 `wf` 只要求这些事实彼此一致。

| 字段 | 含义 | 来源 |
| --- | --- | --- |
| `x_role` | 源服务器、可命中的缓存、无可用响应的缓存、中间代理 | 协议状态；缓存的角色由 `Cache.reuse` 推出（`cache_role`） |
| `x_rep` | 所选表示：是否存在、ETag、与日期条件比较的时间，以及该时间是不是强验证器（§8.8.2.2） | 源服务器为协议状态。缓存由存储的响应推出（`CacheMore.stored_rep`）：缺 Last-Modified 时用 Date 比较（RFC 9111 §4.3.2），但它不算强验证器（`cache_missing_lm_not_strong`）；强度由 Date 与 Last-Modified 之差推出，只剩「同一时钟」是环境 |
| `x_selects` | 扩展方法是否选择或修改表示 | 环境（扩展方法的定义）；RFC 9110 自己的方法由 `selects` 直接判定 |
| `x_pre` | 不带条件时、处理内容之前的状态码 | 应用层 |
| `x_base` | 不带条件与 Range 时可能的响应，是一个集合 | 应用层；允许不确定 |
| `x_data` | 所选表示的数据 | 应用层 |
| `x_applied` | 所请求的变更看来已经完成 | 应用层判断 |
| `x_range`、`x_bytes` | 是否支持 Range、是否支持 bytes 单位 | RFC 允许的策略选择（§14：OPTIONAL） |
| `x_other` | 其他范围单位是否理解、是否有效 | 环境（扩展） |
| `x_small`、`x_gap` | 「许多小范围」与「一个部分的开销」 | RFC 未量化，作为策略参数 |
| `x_uri` | 目标 URI | 请求 |
| `x_store` | 缓存中针对该目标的完整 200 响应，转发时可以加入它们的验证器 | 协议状态；`wf_store` 要求每个都是 200 且 URI 相同；存储的 206 留给 HF-IV |

`origin_ctx_wf`、`cache_ctx_wf` 证明两种具体上下文良构；`cache_evaluates_only_hit` 证明缓存只在可直接使用的 200 上求值。

### 已有布尔参数的语义来源

| 参数 | 回答 |
| --- | --- |
| `precondition` 的 `evaluates` | 可推导：`evaluator x`，由角色决定（`precondition_admission`） |
| `precondition` 的 `base_ok` | 可推导：`pre_ok x`，由 `x_pre` 是 2xx 或 412 决定（同上） |
| `range_decision` 的 `honor` | 可推导：前置条件与 If-Range 的裁决（`step5_spec`、`RangeOpen`） |
| `range_decision` 的 `supports` | 策略选择：`x_range && x_bytes` |
| `resp_206` 的 `if_range` | 可推导：请求是否带 If-Range；`range_answer` 固定取 `false` 是早期简化 |
| `eval_pre` 中 If-Range 日期的强度 | 原为早期简化，现在是 `rep` 的字段 `r_lm_strong`（HF-D2） |
| `etag_gen` 的 `strong_ok`、`lm_gen` 的 `has_clock` 与 `assigned` | 环境 |
| `request_content_range` 的 `partial_put` | 策略选择；本轮没有接入 |

## 3. HF03–HF05：条件求值

**准入（HF03）。** `Admit x q` 是三个条件的合取：由源服务器或可命中的缓存求值；不带条件的响应会是 2xx 或 412；方法选择或修改表示。不准入时按原响应回答（`early_answer_wins`）。中间代理从不使用条件字段：它原样转发，或给出自己的响应（`relay_never_evaluates`）。

**顺序（HF04）。** `Prec` 逐步写出 §13.2.2，每条构造子是一步的一种走法，不提到 `eval_pre`。各条件的真假是关于字段与表示的命题：`IM_true`、`INM_false`、`IUS_applies`、`IMS_applies`、`IR_true`。

**例外（HF05）。** 裁决 `VFail true` 表示失败的是 If-Match 或 If-Unmodified-Since，这时服务器可以答 412，也可以在变更看来已完成时答 2xx（`OAlready`）。`VFail false` 表示失败的是 If-None-Match，没有这个例外。`allowed_already` 证明例外只出现在源服务器、改变状态的方法、且上述两个条件之一为假时。

### RFC 明说的自由与研究者的解释

下列自由由 RFC 直接给出，不涉及解释：Range 是可选功能，服务器可以忽略它（§14.2）；If-Match、If-Unmodified-Since 失败时，若变更看来已完成，可以答 2xx（§13.1.1、§13.1.4）；可以拒绝或忽略过多、重叠的范围（§14.2）；206 可以只发一部分、可以合并（§15.3.7）。

下表则是 RFC 文字不一致或没有说明之处。所选的读法是**研究者的解释**，不是唯一正确的读法，也不构成「义务冲突时取较弱一方」的一般原则。

| 编号 | 问题 | 选择 |
| --- | --- | --- |
| HF-Q1 | §13.2.1 说 MUST 求值前置条件，§13.2.2 说此时答 304；§13.1.3 对 If-Modified-Since 只说源服务器 SHOULD 答 304 | 一种解释：求值是必须的，按结果答 304 在源服务器上是 SHOULD（`P4_perform`）。MUST 级采用它，SHOULD 级不采用。按更严的读法，这里 MUST 级也只能答 304；两种读法的差别恰好是 `prec_must_char` 的第二项 |
| HF-Q2 | §13.2.1 对缓存说 MUST 求值；RFC 9111 §4.3.2 说 SHOULD | 有争议，两种读法都保留。`AllowedProcessing` 取严格读法，缓存的裁决唯一（`prec_must_cache`）；`LaxProcessing` 允许缓存不求值第 3、4 步（`P3_cache`）。已证严格包含于宽松（`allowed_lax`），差别由 `prec_lax_char` 刻画 |
| HF-Q3 | If-Range 的值既不是实体标签也不是日期 | 条件为假，与 `Conditional.v` 相同 |
| HF-Q4 | If-None-Match 的值不是有效列表 | 字段存在、条件为真、If-Modified-Since 仍被忽略。依据是 §13.1.2 的 "Otherwise, the condition is true" 与 §13.1.3 的 "if the request contains" |
| HF-Q5 | 「多于两个重叠的范围」没有精确定义 | 至少三个范围各自与集合中另一个重叠（`overlapping`） |
| HF-Q6 | 拒绝无效 Range 时用什么状态码 | RFC 没有指定。结果记为抽象的 `OReject`，不带响应；待 HF-I-B 给出状态码语义后再细化 |
| HF-Q7 | 多行 Range 字段 | 视为无效，或先合并再读，两者都允许（`Reading`） |

## 4. HF06–HF08：Range 与统一关系

Range 只有在以下条件同时成立时才起作用（`RangeOpen`、`RangeGate`）：方法是 GET；If-Range 不存在或为真；不带 Range 的响应是 200；服务器支持 Range。

结果与适用条件：

| 结果 | 状态 | 允许的条件 | 定理 |
| --- | --- | --- | --- |
| `OPerform` | 原响应 | 不准入；或条件通过。MUST 级总可以忽略 Range；SHOULD 级要求 `MayIgnore` | `early_answer_wins` |
| `ONotModified` | 304 | GET 或 HEAD，且 If-None-Match 为假，或没有它而 If-Modified-Since 为假；若带 Content-Length，见下 | `allowed_304`、`allowed_304_length` |
| `OFailed` | 412 | 前三类条件之一为假（If-None-Match 时方法不是 GET、HEAD） | `allowed_412` |
| `OAlready` | 2xx | HF05 的例外 | `allowed_already` |
| `OPartial` | 206 | Range 起作用，规格有效且支持 bytes | `allowed_206` |
| `OUnsat` | 416 | 单位理解但不支持、全部不可满足、或范围过多 | `allowed_416` |
| `OReject` | 未指定 | 规格无效 | `reject_only_invalid` |
| `OForward` | — | 缓存或中间代理转发 | `relay_never_evaluates`、`cache_forward_tags` |

If-Match 为假时，源服务器在任何情况下都不执行方法（`im_false_not_performed`）。不理解的范围单位总被忽略（`unknown_unit_ignored`）。

**拒绝 Range 的三种情形**（HF-F03）分开表达：

1. RFC 指定了状态：范围全部不可满足、单位不支持或范围过多时答 416（§14.2、§15.5.17），即 `OUnsat`。
2. RFC 允许拒绝但没有指定状态：ranges-specifier 无效，即 `OReject`。它不带响应，因此不会把任意 4xx 说成 RFC 的规定。
3. 其他独立原因造成的错误（认证、长度限制等）：是不带 Range 时的响应，由 `x_base` 给出，即 `OPerform`。

**304 的 Content-Length**（HF-F04，§8.6）。可以不发；若发，值必须等于同一请求得到 200 时内容的长度（`Length304`）。HEAD 的响应没有内容，因此取所选表示的长度。`gen_304` 去掉 Content-Length，满足该条件（`gen_304_ok`）。基础响应是 200 时，任何允许的 304 上的 Content-Length 都等于所选表示的长度（`allowed_304_length`）。

**缓存转发时加入的验证器**（HF-F05，RFC 9111 §4.3.1、§4.3.2）。适用范围是缓存中针对同一目标的完整 200 响应（`x_store`）。加入 If-None-Match 的标签必须取自其中某个响应；加入的 If-Modified-Since 必须是其中某个响应的 Last-Modified、Date 或接收时间，且只在客户端没有发送该字段时加入（`FwdCache`）。`cache_forward_tags` 证明：转发出去的每个标签，或者来自客户端，或者来自这样的响应。已有的 `CacheMore.inm_union` 只加入这样的标签（`inm_union_own`）。仓库的 `stored` 类型不能表示「被截断的 200」，所以完整性由上下文保证；存储的 206 留给 HF-IV。

**206 的自由度**（`Gen206`、`PartOK`）：可以只发一部分；可以合并重叠或间隔小的范围；多个范围被请求而只剩一个部分时，单部分与 multipart 都可以；请求单个范围时不得用 multipart。SHOULD 级要求按请求顺序排列（`OrderOK`）。

**零长度表示。** §14.1.2 规定非零的 suffix-range 对空表示可满足，`Range.resolve` 判为不可满足（`resolve_empty`）。这不影响任何结果：`range_decision` 在长度为零时忽略 Range，RFC 明确允许。

## 5. HF09：正确性与覆盖

| 性质 | 定理 | 范围 |
| --- | --- | --- |
| 可靠性（SHOULD 级、MUST 级） | `exec_recommended`、`exec_sound` | 上下文良构；所给的基础响应至多一个 Content-Type；SHOULD 级还要求边界串合用（`Chosen`，HF-I-D 增加） |
| 非空性 | `processing_nonempty` | 上下文良构；`x_base` 中每个响应至多一个 Content-Type |
| 三级包含 | `processing_obeys`、`recommended_allowed`、`allowed_lax` | 无 |
| 条件裁决的双向对应 | `prec_should_iff`、`prec_iff`、`prec_must_char`、`prec_lax_char` | 无 |
| `Conditional` 入口的可靠性 | `eval_pre_sound`、`precondition_admission` | 源服务器 |
| `CacheMore` 入口的可靠性 | `cache_entries_sound` | 可命中的缓存上下文 `cache_ctx` |
| `range_answer` 的可靠性 | `range_answer_allowed` | MUST 级；已准入，条件裁决已给出，边界串合用 |
| 非唯一性 | `allowed_not_unique`、`recommended_not_unique` | 见证 |

**`exec` 的完备性。** 条件裁决层与 `eval_pre` 双向对应。整个关系上 `exec` 有意不完备，它从不选择：在变更已完成时答 2xx、合并范围、只发部分范围、拒绝无效或过多的范围、丢弃 Range 后转发、忽略可满足的 Range。

## 6. 旧定义的偏差与修正

四处偏差都已在原模块中修正（HF-F02）。`theories/HFRegress.v` 以局部定义保留旧读法和出错的请求，只作历史与回归用；同一条定理还证明修正后的公开入口在该请求上给出正确结果。

| 编号 | 原偏差 | 修正 | 一般性定理 | 回归 |
| --- | --- | --- | --- | --- |
| HF-D1 | `parse_conds` 把无效的 If-None-Match 读成不存在，于是仍求值 If-Modified-Since 并可能答 304，违反 §13.1.3 的 MUST | 新的 `inm_field`：字段存在但不匹配任何标签；`tags_field` 删除 | `Conditional.ims_ignored_with_inm_field` | `hf_d1` |
| HF-D2 | If-Range 的日期不是强验证器时条件应为假，原来只比较是否相等 | `rep` 增加字段 `r_lm_strong`，`if_range_true` 要求它为真 | `Conditional.ir_weak_date_false` | `hf_d2` |
| HF-D3 | 缓存缺 Last-Modified 时，把 Date 也用于 If-Range；RFC 9111 §4.3.2 只对 If-Modified-Since 允许 | `stored_rep` 的强度由 `cache_lm_strong` 推出，缺 Last-Modified 时为假；`cache_range` 增加「同一时钟」参数 | `CacheMore.cache_if_range_no_lm` | `hf_d3` |
| HF-D4 | `base_ok = false` 时 `precondition` 仍返回「应用 Range」，单独使用会对 404 等响应应用 Range | 不求值时返回「不应用」；`range_answer` 增加基础状态参数，只在 200 上应用 | `Conditional.no_range_without_base`、`AuditFixes.range_only_on_200` | `hf_d4` |

HF-I-D 又发现两处偏差 HF-D5、HF-D6，见 [`hf-i-d-v1.md`](hf-i-d-v1.md) 第 6 节。

`AuditFixes` 中关于 416 的两条定理相应增加了前提「基础状态不是 416」。抽取程序的回归用例（`tests/run.ml`）增加了这四种输入。

## 7. HF10：RFC 追溯

编号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的条目号。「覆盖」指该义务由规范关系或其前提直接表达。「部分」与「未覆盖」的条目都是待完成的工作，最后一列写明由哪一轮负责；七份核心 RFC 的每一条规范要求都得到明确处理之前，HF 不算完成。

| 条目 | § | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- | --- |
| 258–261 | 13.1.1 | 覆盖 | `StrongEq`、`IM_true`、`P1_true`、`P1_false`、`im_false_not_performed` | — |
| 262 | 13.1.1 | 覆盖（原为范围外） | `AP_already`、`allowed_already` | — |
| 263、283 | 13.1.1、13.1.4 | 覆盖（HF-I-D） | `may_prefer_412` | — |
| 264、284 | 13.1.1、13.1.4 | 覆盖 | `P1_skip`、`P2_skip` | — |
| 265、267、268 | 13.1.2 | 覆盖 | `WeakEq`、`INM_false`、`P3_*`、`inm_false_only_304` | — |
| 266 | 13.1.2 | 覆盖（HF-I-D） | `Revalidates` | — |
| 269–271 | 13.1.3 | 覆盖 | `P3_skip`、`IMS_applies`、`DateIs`、`prec_304_inm` | — |
| 272、278 | 13.1.3、13.1.4 | 部分：时间是同一数轴上的数，时钟偏差没有建模 | `r_lm`、`x_year` | HF-IV（时钟偏差与缓存新鲜度一起处理） |
| 273、274 | 13.1.3 | 覆盖，两级分开 | `P4_false`、`P4_perform` | — |
| 275–277、279–281 | 13.1.4 | 覆盖 | `P1_skip`、`IUS_applies`、`P2_*` | — |
| 282 | 13.1.4 | 覆盖（原为范围外） | `AP_already` | — |
| 285、288、289 | 13.1.5 | 覆盖（HF-I-D） | `IfRangeOk` | — |
| 286、287、290–292 | 13.1.5 | 覆盖 | `RangeOpen`、`IR_true`、`RangeGate`、`MayIgnore` | — |
| 293 | 13.2.1 | 覆盖（HF-I-D） | `Admit`、`pre_ok`、`Check`、`PreFrom` | — |
| 294–297 | 13.2.1、13.2.2 | 覆盖 | `pre_ok`、`FwdKeeps`、`no_rep_method`、`Prec` | — |
| 298、300–302 | 14、14.2 | 覆盖 | `x_range`、`AP_perform`、`RangeOpen`、`unknown_unit_ignored` | — |
| 299 | 14.1.2 | 覆盖（沿用 `Range.v`，数字无上限） | `Range.read_pos` | — |
| 303 | 14.2 | 覆盖（原为有意近似） | `FwdKeeps` | — |
| 304 | 14.2 | 覆盖（原为有意近似）；无效范围被拒绝时的状态码未指定 | `excessive`、`AP_reject`、`Refusable` | — |
| 305、307 | 14.2 | 覆盖（HF-I-D） | `RangeAsk` | — |
| 306、308、309 | 14.2 | 覆盖 | `MayIgnore`、`AP_206`、`AP_416` | — |
| 310–313 | 14.3 | 覆盖（HF-I-D），313 除外 | `RangeAsk`、`Learns`、`Origin.accept_ranges` | HF-III（313：trailer） |
| 314、315、318 | 14.4 | 覆盖（HF-I-D） | `placed`、`Kept`、`fr_fields` | — |
| 316、320 | 14.4、14.5 | 覆盖（HF-I-C） | `put_kind`、`partial_put_unsupported` | — |
| 317 | 14.4 | 覆盖（HF-I-D）：完整长度已知时 SHOULD 写明 | `Gen206` | HF-III（长度未知的流式响应） |
| 319、388 | 14.4、15.5.17 | 覆盖 | `Gen416` | — |
| 331–334、336–338 | 15.3.7 | 覆盖 | `Gen206`、`resp_206_ok` | — |
| 335 | 15.3.7.2 | 部分：边界串的要求已补上（HF-I-D）；multipart 正文仍只取一种规范写法 | `Gen206`、`boundary_ok` | HF-II |
| 339、341 | 15.3.7.2 | 覆盖（原为有意近似） | `PartOK`、`Gen206` | — |
| 340、343 | 15.3.7.2 | 覆盖 | `Gen206`、`OrderOK` | — |
| 330、342、344–348 | 15.3.7 | 覆盖（HF-I-D） | `Holds206`、`RangeAsk`、`Combined` | — |
| §8.6 中关于 304 的 Content-Length | 8.6 | 覆盖 | `Length304`、`allowed_304_length` | — |
| 362、363 | 15.4.5 | 覆盖 | `Gen304`、`gen_304_ok` | — |
| 364 | 15.4.5 | 覆盖（HF-I-D）：不带缓存的代理 | `FwdResp` | HF-IV（带缓存的代理） |

`rfc-requirements.md` 是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

RFC 9111 §4.3.2 只覆盖了准入、If-None-Match 与 If-Modified-Since 的求值、Date 的替代和标签合并的来源条件（`cache_role`、`FwdCache`、`cache_forward_tags`）。由存储的 206 回答请求没有建模，`cache_ctx` 只用存储的 200。

### 已知限制

- bytes 以外的范围单位只能忽略或拒绝，不能产生 206。
- 相同字段的「会在 200 中发送」写成字段值相等，因此不允许为 304、206 重新生成一个不同的 Date。
- 响应的分帧（Content-Length、Transfer-Encoding）属于 RFC 9112，这里只要求 206 若带 Content-Length 则等于自身正文长度，304 若带则满足 §8.6。
- 其他规范定义的前置条件（例如 WebDAV 的 If）没有建模。
- 日期沿用 `Conditional.http_date`，大小写敏感。

## 8. 独立性

HF 的定义不使用 `HopSI`、`StructIntegrity`、`ChainSmuggling`、SD 1.0、TD 结论或 Profile v1–v3。`scripts/hf-imports.py` 检查所有 HF 文件的**整个导入闭包**都在 RFC 层白名单内，白名单之外的模块会连同导入路径一起报出。

## 9. 评审整改对照

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| HF-F01 | 不把「取较弱一方」当作一般原则；保留缓存义务的两种读法 | 第 3 节分开列出 RFC 给出的自由与研究者的解释；`P3_cache` 移到 `LaxProcessing`，并证明严格包含于宽松 |
| HF-F02 | 立即修正 HF-D1 到 HF-D4 | 第 6 节 |
| HF-F03 | 收紧 `AP_reject` | 第 4 节「拒绝 Range 的三种情形」 |
| HF-F04 | `Gen304` 约束 Content-Length | 第 4 节「304 的 Content-Length」 |
| HF-F05 | `FwdCache` 新增标签要有来源条件 | 第 4 节「缓存转发时加入的验证器」 |
| HF-F06 | 区分三类结论，写明非空性的前提 | 第 0 节 |

下一轮 [HF-I-B](hf-i-b-v1.md)（HF11–HF20）处理请求方法（§9）与响应状态码（§15），使 `x_pre`、`x_base` 受协议约束，并细化 `OReject`。
