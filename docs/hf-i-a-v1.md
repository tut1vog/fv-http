# HTTP 协议形式化 HF-I-A（HF01–HF10）：RFC 9110 请求处理与响应决策的统一语义

HF（HTTP Formalization）把 HTTP 核心协议的规范性语义写成 Rocq 定义，回答一个问题：协议允许什么行为。HF 不研究安全性，也不依赖任何安全结论。本轮处理 RFC 9110 §13（条件请求）、§14（范围请求）与 §15 中 200、206、304、412、416 的相关部分，把仓库中已有的条件、范围、生成规则合成一个规范关系。

Rocq 文件是新增的 `theories/HFContext.v`、`theories/HFConditional.v`、`theories/HFProcessing.v`<!-- hf-count: HFConditional HFContext HFProcessing = 99 -->，共 99 条定理、引理、推论与例子，全部闭合、不含公理（`scripts/check-hf.sh` 对每条逐一 `Print Assumptions`）。已有的定义与证明都没有修改。

RFC 原文取自 httpwg/http-core 仓库的编辑稿 XML（与 [`rfc-requirements.md`](rfc-requirements.md) 同一来源），不是 rfc-editor.org 的发布文本；两者没有逐字比对。

## 0. 结论

1. **规范关系已建立。** `HFProcessing.Processing lv x q o` 表示在上下文 `x` 中，RFC 允许对请求 `q` 给出结果 `o`。`AllowedProcessing` 是 MUST 级（只排除 MUST、MUST NOT 排除的行为），`RecommendedProcessing` 是 SHOULD 级。后者包含于前者（`recommended_allowed`）。
2. **参考算法可靠，关系处处非空。** `exec` 由已有的 `eval_pre`、`range_decision`、`gen_304`、`resp_206_parts` 组合而成，在良构上下文中落在两级关系之内（`exec_recommended`、`exec_sound`），所以两级关系都非空（`processing_nonempty`）。
3. **关系不是函数，这是有意的。** 同一请求可以得到 200 或 206（`allowed_not_unique`）；即使遵守全部 SHOULD，条件失败时仍可以是 412 或 2xx（`recommended_not_unique`）。只在 RFC 确实唯一规定时才证明唯一：例如源服务器上 If-None-Match 为假的 GET 只能得到 304（`inm_false_only_304`）。
4. **`eval_pre` 的求值顺序与 RFC 一致，它的输入读法不完全一致。** 在修正后的输入 `hf_conds` 上，`eval_pre` 恰好算出 SHOULD 级关系的唯一裁决（`prec_should_iff`、`hf_eval_verdict`）；MUST 级多出的裁决也有完整刻画（`prec_must_char`）。
5. **发现旧定义有四处与 RFC 不符或不完整**（HF-D1 到 HF-D4，第 6 节），每处都有机器检查的见证。其中 HF-D1 是新发现的真实偏差：无效的 If-None-Match 被当作不存在，于是违反 §13.1.3 的 MUST，给出 304。

## 1. HF01：现有语义盘点

| 模块 | 已有内容 | HF 的用法 | 重复或缺口 |
| --- | --- | --- | --- |
| `Conditional.v` | HTTP-date、实体标签、§13.2.2 的函数 `eval_pre`、字段读取 `parse_conds` | 复用日期与标签的语法；`eval_pre` 作为参考算法，另立独立的关系 | 准入以两个布尔参数给出；没有 2xx 例外；HF-D1、HF-D2 |
| `Range.v` | ranges-specifier 解析、`resolve`、`range_decision`、Content-Range | 复用解析；`resolve` 与按字节位置定义的语义对应（`resolve_bytes`、`resolve_unsat`） | 决策是单一选择；不能合并或只发一部分；不能拒绝无效或过多的范围 |
| `Origin.v` | `gen_304`、`resp_206_parts`、Date 与验证器的生成 | 证明落在关系内（`gen_304_ok`、`resp_206_ok`） | 是具体的生成函数，不说明还允许什么 |
| `AuditFixes.v` | `range_answer`：范围决策与响应生成的组合 | 证明落在 MUST 级关系内（`range_answer_allowed`） | 仓库中唯一的已有组合；不含条件求值，不检查基础状态；有 If-Range 时仍发送全部表示字段，不符合一条 SHOULD NOT |
| `Cache.v` | 存储、新鲜度、`reuse` | 缓存的角色由 `reuse` 推出（`cache_role`） | 完整的缓存语义留给 HF-IV |
| `CacheMore.v` | `cache_eval`、`cache_range`、`stored_rep`、If-None-Match 合并 | 证明 `cache_conds` 与 HF 输入一致的条件（`cache_conds_old`） | HF-D1、HF-D2、HF-D3 |

除 `range_answer` 外，仓库中没有把条件求值与范围求值接起来的定义：`eval_pre` 的结果如何传给 `range_decision` 只写在注释里。

## 2. HF02：处理上下文

`HFContext.ctx` 列出 RFC 引用、但请求中没有的事实。良构条件 `wf` 只要求这些事实彼此一致。

| 字段 | 含义 | 来源 |
| --- | --- | --- |
| `x_role` | 源服务器、可命中的缓存、无可用响应的缓存、中间代理 | 协议状态；缓存的角色由 `Cache.reuse` 推出（`cache_role`） |
| `x_rep` | 所选表示：是否存在、ETag、Last-Modified | 协议状态 |
| `x_ims_date` | 与日期条件比较的时间 | 推出：源服务器就是 Last-Modified；缓存缺 Last-Modified 时用 Date（RFC 9111 §4.3.2） |
| `x_lm_strong` | Last-Modified 是强验证器（§8.8.2.2） | 源服务器为环境；缓存由 Date 与 Last-Modified 之差推出，只剩「同一时钟」是环境（`cache_lm_strong`） |
| `x_selects` | 扩展方法是否选择或修改表示 | 环境（扩展方法的定义）；RFC 9110 自己的方法由 `selects` 直接判定 |
| `x_pre` | 不带条件时、处理内容之前的状态码 | 应用层 |
| `x_base` | 不带条件与 Range 时可能的响应，是一个集合 | 应用层；允许不确定 |
| `x_data` | 所选表示的数据 | 应用层 |
| `x_applied` | 所请求的变更看来已经完成 | 应用层判断 |
| `x_range`、`x_bytes` | 是否支持 Range、是否支持 bytes 单位 | RFC 允许的策略选择（§14：OPTIONAL） |
| `x_other` | 其他范围单位是否理解、是否有效 | 环境（扩展） |
| `x_small`、`x_gap` | 「许多小范围」与「一个部分的开销」 | RFC 未量化，作为策略参数 |
| `x_tags` | 缓存可以并入 If-None-Match 的标签 | 协议状态（HF-IV 细化） |

`origin_ctx_wf`、`cache_ctx_wf` 证明两种具体上下文良构；`cache_evaluates_only_hit` 证明缓存只在可直接使用的 200 上求值。

### 已有布尔参数的语义来源

| 参数 | 回答 |
| --- | --- |
| `precondition` 的 `evaluates` | 可推导：`evaluator x`，由角色决定（`precondition_admission`） |
| `precondition` 的 `base_ok` | 可推导：`pre_ok x`，由 `x_pre` 是 2xx 或 412 决定（同上） |
| `range_decision` 的 `honor` | 可推导：前置条件与 If-Range 的裁决（`step5_spec`、`RangeOpen`） |
| `range_decision` 的 `supports` | 策略选择：`x_range && x_bytes` |
| `resp_206` 的 `if_range` | 可推导：请求是否带 If-Range；`range_answer` 固定取 `false` 是早期简化 |
| `eval_pre` 中 If-Range 日期的强度 | 早期简化：没有参数，按精确相等近似（HF-D2） |
| `etag_gen` 的 `strong_ok`、`lm_gen` 的 `has_clock` 与 `assigned` | 环境 |
| `request_content_range` 的 `partial_put` | 策略选择；本轮没有接入 |

## 3. HF03–HF05：条件求值

**准入（HF03）。** `Admit x q` 是三个条件的合取：由源服务器或可命中的缓存求值；不带条件的响应会是 2xx 或 412；方法选择或修改表示。不准入时按原响应回答（`early_answer_wins`）。中间代理从不使用条件字段：它原样转发，或给出自己的响应（`relay_never_evaluates`）。

**顺序（HF04）。** `Prec` 逐步写出 §13.2.2，每条构造子是一步的一种走法，不提到 `eval_pre`。各条件的真假是关于字段与表示的命题：`IM_true`、`INM_false`、`IUS_applies`、`IMS_applies`、`IR_true`。

**例外（HF05）。** 裁决 `VFail true` 表示失败的是 If-Match 或 If-Unmodified-Since，这时服务器可以答 412，也可以在变更看来已完成时答 2xx（`OAlready`）。`VFail false` 表示失败的是 If-None-Match，没有这个例外。`allowed_already` 证明例外只出现在源服务器、改变状态的方法、且上述两个条件之一为假时。

### 解释决定

RFC 的几处文字不一致或没有说明。下表是本轮的选择，请重点评审。

| 编号 | 问题 | 选择 |
| --- | --- | --- |
| HF-Q1 | §13.2.1 说 MUST 求值前置条件；§13.1.3 对 If-Modified-Since 只说 SHOULD 求值、SHOULD 答 304 | MUST 级采用较弱而更具体的 §13.1.3：允许不答 304 而执行方法（`P4_perform`）；SHOULD 级不允许 |
| HF-Q2 | §13.2.1 对缓存说 MUST 求值；RFC 9111 §4.3.2 说 SHOULD | 同上：MUST 级允许缓存不求值第 3、4 步（`P3_cache`），If-Range 仍须求值 |
| HF-Q3 | If-Range 的值既不是实体标签也不是日期 | 条件为假，与 `Conditional.v` 相同 |
| HF-Q4 | If-None-Match 的值不是有效列表 | 字段存在、条件为真、If-Modified-Since 仍被忽略。依据是 §13.1.2 的 "Otherwise, the condition is true" 与 §13.1.3 的 "if the request contains" |
| HF-Q5 | 「多于两个重叠的范围」没有精确定义 | 至少三个范围各自与集合中另一个重叠（`overlapping`） |
| HF-Q6 | 拒绝无效 Range 时用什么状态码 | RFC 没有指定，允许任意 4xx（`OReject`） |
| HF-Q7 | 多行 Range 字段 | 视为无效，或先合并再读，两者都允许（`Reading`） |

## 4. HF06–HF08：Range 与统一关系

Range 只有在以下条件同时成立时才起作用（`RangeOpen`、`RangeGate`）：方法是 GET；If-Range 不存在或为真；不带 Range 的响应是 200；服务器支持 Range。

结果与适用条件：

| 结果 | 状态 | 允许的条件 | 定理 |
| --- | --- | --- | --- |
| `OPerform` | 原响应 | 不准入；或条件通过。MUST 级总可以忽略 Range；SHOULD 级要求 `MayIgnore` | `early_answer_wins` |
| `ONotModified` | 304 | GET 或 HEAD，且 If-None-Match 为假，或没有它而 If-Modified-Since 为假 | `allowed_304` |
| `OFailed` | 412 | 前三类条件之一为假（If-None-Match 时方法不是 GET、HEAD） | `allowed_412` |
| `OAlready` | 2xx | HF05 的例外 | `allowed_already` |
| `OPartial` | 206 | Range 起作用，规格有效且支持 bytes | `allowed_206` |
| `OUnsat` | 416 | 单位理解但不支持、全部不可满足、或范围过多 | `allowed_416` |
| `OReject` | 4xx | 规格无效或范围过多 | 构造子 `AP_reject` |
| `OForward` | — | 缓存或中间代理转发 | `relay_never_evaluates` |

If-Match 为假时，源服务器在任何情况下都不执行方法（`im_false_not_performed`）。不理解的范围单位总被忽略（`unknown_unit_ignored`）。

**206 的自由度**（`Gen206`、`PartOK`）：可以只发一部分；可以合并重叠或间隔小的范围；多个范围被请求而只剩一个部分时，单部分与 multipart 都可以；请求单个范围时不得用 multipart。SHOULD 级要求按请求顺序排列（`OrderOK`）。

**零长度表示。** §14.1.2 规定非零的 suffix-range 对空表示可满足，`Range.resolve` 判为不可满足（`resolve_empty`）。这不影响任何结果：`range_decision` 在长度为零时忽略 Range，RFC 明确允许。

## 5. HF09：正确性与覆盖

| 性质 | 定理 | 范围 |
| --- | --- | --- |
| 可靠性（SHOULD 级、MUST 级） | `exec_recommended`、`exec_sound` | 任意良构上下文与请求；基础响应至多一个 Content-Type |
| 非空性 | `processing_nonempty` | 同上 |
| 条件裁决的双向对应 | `prec_should_iff`、`prec_iff`、`prec_must_char` | 任意良构上下文 |
| 旧 `eval_pre` 的可靠性 | `eval_pre_sound` | 源服务器；If-None-Match 可读；If-Range 日期是强验证器 |
| 旧 `range_answer` 的可靠性 | `range_answer_allowed` | MUST 级；基础响应是 200 |
| 非唯一性 | `allowed_not_unique`、`recommended_not_unique` | 见证 |

**完备性。** 条件裁决层是双向的，因此完备。整个关系上 `exec` 有意不完备，它从不选择：在变更已完成时答 2xx、合并范围、只发部分范围、拒绝无效或过多的范围、丢弃 Range 后转发、忽略可满足的 Range。

## 6. 旧定义与 RFC 的偏差

| 编号 | 偏差 | 见证 | 影响范围 | 建议 |
| --- | --- | --- | --- | --- |
| HF-D1 | `parse_conds` 把无效的 If-None-Match 读成不存在，于是仍求值 If-Modified-Since 并可能答 304，违反 §13.1.3 的 MUST | `hf_d1` | `eval_pre` 的字段入口、`cache_eval`、`cache_range`。`ims_ignored_with_inm` 本身成立，但前提是字段已被成功解析 | 按 `im_field` 的做法改 `tags_field`，见下 |
| HF-D2 | If-Range 的日期不是强验证器时条件应为假；`eval_pre` 只比较是否相等，源码注释已写明是近似 | `hf_d2` | `eval_pre`、`cache_range` | 用 `ir_strong` 的输入代替 |
| HF-D3 | 缓存缺 Last-Modified 时，`stored_rep` 把 Date 也用于 If-Range；RFC 9111 §4.3.2 只对 If-Modified-Since 允许这样做 | `hf_d3` | `cache_range` | 同上 |
| HF-D4 | `base_ok = false` 时 `precondition` 仍返回「应用 Range」；单独使用会对 404 等响应应用 Range | `hf_d4` | 接口不完整：调用方必须自己检查 200。仓库中没有这样的调用 | 由 `Processing` 取代 |

这四处都没有修改旧定义，HF 的规范关系也不受影响。除上述模块外，仓库中没有其他证明使用这些字段入口；但它们被抽取成程序并有回归用例（`extraction/Extract.v`、`tests/run.ml`），修正时要一并核对。建议单独提交。

## 7. HF10：RFC 追溯

编号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的条目号。「覆盖」指该义务由规范关系或其前提直接表达。

| 条目 | § | 状态 | Rocq 定义 |
| --- | --- | --- | --- |
| 258–261 | 13.1.1 | 覆盖 | `StrongEq`、`IM_true`、`P1_true`、`P1_false`、`im_false_not_performed` |
| 262 | 13.1.1 | 覆盖（原为范围外） | `AP_already`、`allowed_already` |
| 263、283 | 13.1.1、13.1.4 | 未覆盖：客户端的选择 | — |
| 264、284 | 13.1.1、13.1.4 | 覆盖 | `P1_skip`、`P2_skip` |
| 265、267、268 | 13.1.2 | 覆盖 | `WeakEq`、`INM_false`、`P3_*`、`inm_false_only_304` |
| 266 | 13.1.2 | 未覆盖：客户端生成（已有 `CacheMore.validation_fields`） | — |
| 269–271 | 13.1.3 | 覆盖 | `P3_skip`、`IMS_applies`、`DateIs`、`prec_304_inm` |
| 272、278 | 13.1.3、13.1.4 | 部分：时间是同一数轴上的数，时钟偏差没有建模 | `x_ims_date`、`x_year` |
| 273、274 | 13.1.3 | 覆盖，两级分开 | `P4_false`、`P4_perform` |
| 275–277、279–281 | 13.1.4 | 覆盖 | `P1_skip`、`IUS_applies`、`P2_*` |
| 282 | 13.1.4 | 覆盖（原为范围外） | `AP_already` |
| 285、288、289 | 13.1.5 | 未覆盖：客户端生成（已有 `Origin.client_if_range`，289 仍待做） | — |
| 286、287、290–292 | 13.1.5 | 覆盖 | `RangeOpen`、`IR_true`、`RangeGate`、`MayIgnore` |
| 293 | 13.2.1 | 部分：「通过正常检查之后」由 `x_pre` 概括，检查本身没有建模 | `Admit`、`pre_ok` |
| 294–297 | 13.2.1、13.2.2 | 覆盖 | `pre_ok`、`FwdKeeps`、`no_rep_method`、`Prec` |
| 298、300–302 | 14、14.2 | 覆盖 | `x_range`、`AP_perform`、`RangeOpen`、`unknown_unit_ignored` |
| 299 | 14.1.2 | 覆盖（沿用 `Range.v`，数字无上限） | `Range.read_pos` |
| 303 | 14.2 | 覆盖（原为有意近似） | `FwdKeeps` |
| 304 | 14.2 | 覆盖（原为有意近似） | `excessive`、`AP_reject`、`Refusable` |
| 305、307 | 14.2 | 未覆盖：客户端生成 | — |
| 306、308、309 | 14.2 | 覆盖 | `MayIgnore`、`AP_206`、`AP_416` |
| 310–313 | 14.3 | 未覆盖：Accept-Ranges 没有接入（已有 `Origin.accept_ranges`） | — |
| 314、315、318 | 14.4 | 未覆盖：接收方重组（已有 `Origin.recombine_ok`） | — |
| 316、320 | 14.4、14.5 | 未覆盖：属于执行方法之前的检查（已有 `Origin.request_content_range`） | — |
| 317 | 14.4 | 部分：完整长度未知的形式只在 MUST 级、单部分响应中允许 | `Gen206` |
| 319、388 | 14.4、15.5.17 | 覆盖 | `Gen416` |
| 331–334、336–338 | 15.3.7 | 覆盖 | `Gen206`、`resp_206_ok` |
| 335 | 15.3.7.2 | 部分：multipart 正文取 `multipart_body` 的规范写法；其他合法排版、边界串不得出现在数据中的要求没有表达 | `Gen206` |
| 339、341 | 15.3.7.2 | 覆盖（原为有意近似） | `PartOK`、`Gen206` |
| 340、343 | 15.3.7.2 | 覆盖 | `Gen206`、`OrderOK` |
| 330、342、344–348 | 15.3.7 | 未覆盖：客户端读取与合并（346–348 已有 `Client206.v`） | — |
| 362、363 | 15.4.5 | 覆盖 | `Gen304`、`gen_304_ok` |
| 364 | 15.4.5 | 未覆盖：代理转发 304 | — |

`rfc-requirements.md` 是 S0 基线，由脚本生成，本轮没有改动它的状态栏；上表中「原为」的条目可以在评审通过后同步。

RFC 9111 §4.3.2 只覆盖了准入、If-None-Match 与 If-Modified-Since 的求值、Date 的替代和标签合并（`cache_role`、`FwdCache`）。由存储的 206 回答请求没有建模，`cache_ctx` 只用存储的 200。

### 已知限制

- bytes 以外的范围单位只能忽略或拒绝，不能产生 206。
- 相同字段的「会在 200 中发送」写成字段值相等，因此不允许为 304、206 重新生成一个不同的 Date。
- 响应的分帧（Content-Length、Transfer-Encoding）属于 RFC 9112，这里只要求 206 若带 Content-Length 则等于自身正文长度。
- 其他规范定义的前置条件（例如 WebDAV 的 If）没有建模。
- 日期沿用 `Conditional.http_date`，大小写敏感。

## 8. 独立性

HF 的定义不使用 `HopSI`、`StructIntegrity`、`ChainSmuggling`、SD 1.0、TD 结论或 Profile v1–v3。`scripts/hf-imports.py` 检查三个文件的**整个导入闭包**都在 RFC 层白名单内，白名单之外的模块会连同导入路径一起报出。

## 9. 请评审的问题

1. HF-Q1、HF-Q2：同一义务一处是 MUST、一处是 SHOULD 时，MUST 级取较弱的一方，是否同意？
2. HF-D1 到 HF-D3：是否现在就修正旧定义？
3. 下一轮建议：把请求方法的语义（§9）与响应状态码的其余部分接到 `x_pre`、`x_base` 上，使它们不再是纯环境参数。
