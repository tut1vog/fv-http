<!-- HTTP 协议形式化 HF：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1300 -->
- **HTTP 协议形式化 HF-I-A（HF01–HF10）。** HF 把 HTTP 核心协议的规范性语义写成 Rocq 定义，独立于请求走私研究。第一轮把 RFC 9110 的条件请求、范围请求与 200、206、304、412、416 的生成规则合成一个规范关系 `HFProcessing.Processing`，分 MUST 与 SHOULD 两级（另有对缓存义务的宽松读法），保留 RFC 允许的多种行为。由已有定义组合成的参考算法在两级上都可靠（`HFProcessing.exec_recommended`、`HFProcessing.exec_sound`）；上下文良构、基础响应至多一个 Content-Type 时关系非空，且关系不是函数。`Conditional.eval_pre` 的裁决与独立写出的 §13.2.2 双向对应。过程中发现旧定义有四处与 RFC 不符，已在原模块修正。规范关系对 RFC 文字的忠实性由逐条追溯和评审支持，不是定理。见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

<!-- entry results-main 1310 -->
- **HTTP 协议形式化 HF-I-B（HF11–HF20）。** 请求方法（RFC 9110 §9）与状态码（§15）的规范语义。应用的状态是抽象的，方法语义是关系 `HFMethod.MethodSem`；请求所要求的变化与副作用分开，Safe 与 Idempotent 只约束前者。每个标准错误状态有适用情形与响应义务。两部分接入 HF-I-A 后，不带条件的响应不再是自由参数，合并后的关系 `HFExchange.Exchange` 同时给出响应与资源状态；If-Match 不成立时资源不变（`HFExchange.if_match_protects`）；任何路径给出的最终响应都满足分帧约束（`HFExchange.exchange_framed`）。4xx 本身不表示资源不变，只有定义上表明请求未被执行的状态码才有这一结论。见 [`hf-i-b-v1.md`](hf-i-b-v1.md)。

<!-- entry results-main 1320 -->
- **HTTP 协议形式化 HF-I-C（HF21–HF30）。** 请求一侧：客户端可以发送的请求 `HFClient.ClientReq`，客户端与代理各自的自动重试规则，以及 PUT、OPTIONS、TRACE 的其余义务。在所要求的变化这一层，幂等请求的丢失尝试不论没有执行还是完整执行，再执行一次都与只执行一次相同（`HFClient.retry_as_asked`）。请求生成、读取与回答合并为一次往返 `HFTurn.Turn`，客户端可以发送的请求都有遵守全部 SHOULD 的回答（`HFTurn.turn_nonempty`，前提见报告）。见 [`hf-i-c-v1.md`](hf-i-c-v1.md)。

<!-- entry results-proved 1500 -->
- HF01–HF10（HF-I-A）：RFC 9110 §13–§15 请求处理的规范关系；条件裁决与 `eval_pre` 的双向对应（`HFConditional.prec_should_iff`、`HFConditional.prec_must_char`）；参考算法的可靠性与关系的非空性；各响应的适用条件；旧定义四处偏差的修正与回归。全部不含公理，导入闭包只含 RFC 层。

<!-- entry results-proved 1510 -->
- HF11–HF20（HF-I-B）：方法分类表的准确性；各方法成功响应的必要条件；HEAD 与 GET 的对应；状态码的类、分帧、重定向与错误义务；方法语义与 HF-I-A 关系的合并及其非空性（前提见报告第 6 节）。全部不含公理。

<!-- entry results-proved 1520 -->
- HF21–HF30（HF-I-C）：客户端请求关系及其非空性；GET、DELETE 的成功与正文无关；PUT 的约束、部分 PUT 与重定向；OPTIONS、TRACE；重试规则与重试的无害性；双向往返。全部不含公理。

<!-- entry roadmap-done 2100 -->
| HTTP 协议形式化 HF-I-A（HF01–HF10） | RFC 9110 §13–§15 的请求处理与响应决策：处理上下文、条件求值准入与顺序、2xx 例外、Range 适用性、统一规范关系、参考算法的可靠性与非空性、逐条追溯；`scripts/check-hf.sh`。后续：HF-II（RFC 9110 其余语义）至 HF-VIII（组合、覆盖审计与冻结） | [`hf-i-a-v1.md`](hf-i-a-v1.md) |

<!-- entry roadmap-done 2110 -->
| HTTP 协议形式化 HF-I-B（HF11–HF20） | RFC 9110 §9 与 §15：方法分类、各方法的状态变化与回答、状态码的适用情形与义务、重定向、模式切换接口、与 HF-I-A 的合并、逐条追溯 | [`hf-i-b-v1.md`](hf-i-b-v1.md) |

<!-- entry roadmap-done 2120 -->
| HTTP 协议形式化 HF-I-C（HF21–HF30） | RFC 9110 §9 的请求一侧：请求生成、正文限制、安全方法、自动重试、PUT 约束与部分 PUT、OPTIONS、TRACE、双向合并、逐条追溯 | [`hf-i-c-v1.md`](hf-i-c-v1.md) |

<!-- entry theorems-lines 3700 -->

## HTTP 协议形式化 HF-I-A（HF01–HF10）

见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFProcessing.recommended_allowed` | 遵守 SHOULD 的行为都是 MUST 级允许的行为 | 无 |
| `HFProcessing.allowed_lax` | 对缓存求值义务的严格读法包含于宽松读法 | 无 |
| `HFProcessing.exec_recommended`、`HFProcessing.exec_sound` | 参考算法的结果在两级规范关系之内 | 良构上下文；基础响应至多一个 Content-Type |
| `HFProcessing.processing_nonempty` | 总有一种允许的行为 | 良构上下文；每个可能的基础响应至多一个 Content-Type |
| `HFProcessing.allowed_not_unique`、`HFProcessing.recommended_not_unique` | 两级关系都不是函数 | 具体见证 |
| `HFConditional.prec_should_iff`、`HFConditional.hf_eval_verdict` | SHOULD 级裁决唯一，由 `eval_pre` 在 `hf_conds` 上算出 | 无 |
| `HFConditional.prec_must_char`、`HFConditional.prec_lax_char` | MUST 级与宽松读法各自多出的裁决的完整刻画 | 无 |
| `HFConditional.eval_pre_sound`、`HFConditional.cache_entries_sound` | `Conditional` 与 `CacheMore` 的入口与规范关系一致 | 源服务器；缓存上下文 |
| `HFProcessing.range_answer_allowed` | `AuditFixes.range_answer` 的结果是 MUST 级允许的 | 已准入，且条件裁决已给出 |
| `HFProcessing.allowed_304`、`HFProcessing.allowed_412`、`HFProcessing.allowed_206`、`HFProcessing.allowed_416`、`HFProcessing.allowed_already` | 各响应的必要条件 | 无 |
| `HFProcessing.allowed_304_length` | 304 上的 Content-Length 等于所选表示的长度 | 良构上下文；基础响应是 200 |
| `HFProcessing.cache_forward_tags` | 缓存转发的 If-None-Match 中，每个标签来自客户端或同一目标的已存 200 | 良构上下文 |
| `HFProcessing.im_false_not_performed`、`HFProcessing.inm_false_only_304` | If-Match 为假时不执行方法；If-None-Match 为假的 GET、HEAD 只能得到 304 | 源服务器、已准入 |
| `HFProcessing.relay_never_evaluates`、`HFProcessing.early_answer_wins` | 中间代理不使用条件字段；重定向与早期错误优先于条件 | 相应角色 |
| `HFRegress.hf_d1`、`HFRegress.hf_d2`、`HFRegress.hf_d3`、`HFRegress.hf_d4` | 旧读法离开规范关系的四处，以及修正后的入口在同一请求上正确 | 具体见证 |

<!-- entry theorems-lines 3710 -->

## HTTP 协议形式化 HF-I-B（HF11–HF20）

见 [`hf-i-b-v1.md`](hf-i-b-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFMethod.standard_safe`、`HFMethod.standard_idempotent` | 分类表中的方法在任何应用上安全、幂等 | 无 |
| `HFMethod.unsafe_exact`、`HFMethod.not_idempotent_exact` | 表外的方法在一个应用上不安全、不幂等 | 具体应用 |
| `HFMethod.idempotent_repeat` | 重复任意次与一次的效果相同 | 方法幂等 |
| `HFMethod.safe_effect` | 安全方法的回答不改变资源；副作用不受约束 | 无 |
| `HFMethod.get_200`、`HFMethod.head_like_get`、`HFMethod.put_success`、`HFMethod.delete_success`、`HFMethod.connect_success`、`HFMethod.post_exceptions` | 各方法的响应与资源状态的关系 | 见各定理 |
| `HFMethod.not_applied_same`、`HFMethod.error_may_leave_traces` | 定义上表明请求未执行的错误码保持资源不变；其他 4xx 可能留下部分变化 | 状态码在 `not_applied` 中；具体见证 |
| `HFMethod.success_done`、`HFMethod.done_as_asked`、`HFMethod.done_idempotent`、`HFMethod.unstable_put` | 成功的 PUT、DELETE 实际做了什么，与所要求的变化何时一致、何时实际幂等 | 见各定理 |
| `HFExchange.exchange_framed`、`HFExchange.exchange_required` | 所有最终响应正确分帧，并带有状态码要求的字段 | 无 |
| `HFMethod.effect_nonempty` | 总有遵守全部 SHOULD 的回答 | `AppOk` |
| `HFStatus.interpret_class`、`HFStatus.interpret_interim` | 接收方不认识的状态码不改变类别与临时性 | 后者要求认识 101 |
| `HFStatus.follow_keeps_method`、`HFStatus.follow_changes_post`、`HFStatus.follow_safe` | 重定向时方法的变化 | 见各定理 |
| `HFStatus.server_ok_replies` | `Server.server_ok` 的响应序列满足 HF 的要求 | 无 |
| `HFExchange.method_ctx_wf` | 由方法语义构造的上下文良构 | `AppOk`、`PreOk` |
| `HFExchange.processing_realized`、`HFExchange.exchange_nonempty` | HF-I-A 允许的结果都能实现；总有回答 | 副作用关系是全的；后者还要求 `AppOk`、`PreOk` |
| `HFExchange.if_match_protects`、`HFExchange.if_none_match_protects` | 条件不成立时方法不改变资源 | 请求已准入；后者见定理 |

<!-- entry theorems-lines 3720 -->

## HTTP 协议形式化 HF-I-C（HF21–HF30）

见 [`hf-i-c-v1.md`](hf-i-c-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFClient.retry_as_asked` | 任意次丢失的尝试之后再执行一次，所要求的变化与只执行一次相同 | 标准的幂等方法；每次丢失的尝试或者没有执行，或者完整执行 |
| `HFClient.retry_post_proxy`、`HFClient.retry_post_client`、`HFClient.no_retry_of_retry` | 代理与客户端各自能否自动重试 | 后两条是 SHOULD 级 |
| `HFClient.retry_post_doubles` | 重试的 POST 可能执行两次 | 具体见证 |
| `HFClient.client_no_content`、`HFTarget.content_no_meaning` | GET、HEAD、DELETE 的正文：不经中间方发送；不影响成功的回答 | 见各定理 |
| `HFTarget.partial_put_success`、`HFTarget.moved_keeps_put` | 部分 PUT 的成功完成了所要求的替换；跟随 PUT 的重定向会重复 PUT | 应用契约 `PartialPut`；适当的重定向 |
| `HFTarget.put_fits`、`HFTarget.put_moved_redirects`、`HFTarget.partial_put_unsupported` | PUT 成功时表示符合约束；改到别处时重定向；不支持部分 PUT 时答 400 | 见各定理 |
| `HFTarget.trace_hides` | TRACE 的回答不透露敏感字段 | SHOULD 级 |
| `HFTurn.turn_nonempty` | 客户端可以发送的请求都能完成往返 | `AppOk`、`PreOk`、副作用关系是全的 |
| `HFTurn.retried_turn` | DELETE 或稳定的 PUT 重试后资源不再变化 | 副作用不改变资源；见报告第 5 节 |

<!-- entry limitations-scope 3600 -->
- **HTTP 协议形式化（HF-I-A）**：只覆盖 RFC 9110 §13、§14 与 §15 中 200、206、304、412、416 的服务器侧义务。bytes 以外的范围单位不能产生 206；multipart 正文只取一种规范写法；缓存只处理存储的 200。转发时只有完整的 200 可以提供验证器。规范关系对 RFC 文字的忠实性与完整性没有证明，依据是逐条追溯。RFC 有几处文字冲突，所作的解释列为 HF-Q1 到 HF-Q7。见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

<!-- entry limitations-scope 3610 -->
- **HTTP 协议形式化（HF-I-B）**：只构造源服务器的上下文，缓存与代理的状态变化未建模。Expect 的时机、代理转发 1xx 未覆盖；响应正文只检查是否存在。是否拒绝请求的多数理由由应用给出。解释决定列为 HF-Q8 到 HF-Q12。见 [`hf-i-b-v1.md`](hf-i-b-v1.md)。

<!-- entry limitations-scope 3620 -->
- **HTTP 协议形式化（HF-I-C）**：往返只覆盖客户端与服务器直接连接、用 Content-Length 定界的 HTTP/1.1 请求。重试定理不考虑其他用户代理的并发修改。请求是否确实没有执行、服务器是否声明过支持正文、哪些字段敏感，都是外部事实。解释决定列为 HF-Q13 到 HF-Q16。见 [`hf-i-c-v1.md`](hf-i-c-v1.md)。

<!-- entry architecture-graph 2700 -->
    HF["HTTP 协议形式化 HF<br/>AllowedProcessing、Exchange（RFC 9110 §9、§13–§15）"]

<!-- entry architecture-relations 7200 -->
| RFC 层的条件、范围、生成函数 ⇄ HF 规范关系（HF-I-A） | 已证：参考算法可靠（`HFProcessing.exec_sound`）；条件裁决双向对应（`HFConditional.prec_should_iff`）；`Conditional`、`CacheMore` 的入口一致（`HFConditional.eval_pre_sound`、`HFConditional.cache_entries_sound`） | `theories/HFConditional.v`、`theories/HFProcessing.v` | 存储的 206（HF-IV） |
| HF 方法与状态码语义 → HF 规范关系（HF-I-B） | 已证：由方法语义构造的上下文良构（`HFExchange.method_ctx_wf`）；允许的结果都能实现（`HFExchange.processing_realized`） | `theories/HFStatus.v`、`theories/HFMethod.v`、`theories/HFExchange.v` | 缓存与代理的状态变化 |
| HF 请求生成 → HF 规范关系（HF-I-C） | 已证：可以发送的请求都能被读懂并得到允许的回答（`HFTurn.turn_nonempty`）；幂等请求的重试与执行一次相同（`HFClient.retry_as_asked`） | `theories/HFClient.v`、`theories/HFTarget.v`、`theories/HFTurn.v` | 经代理转发的往返 |

<!-- entry guide-paths 8600 -->

### HTTP 协议形式化 HF

<!-- entry guide-paths 8610 -->

1. [`hf-i-a-v1.md`](hf-i-a-v1.md)：HF-I-A 报告。第 0 节是结论，第 2 节说明上下文每个字段的来源，第 3 节列出对 RFC 的解释决定，第 6 节是旧定义的偏差与修正，第 7 节是逐条追溯。定义从 `theories/HFContext.v` 的 `ctx` 读起，再读 `theories/HFConditional.v` 的 `Prec` 与 `theories/HFProcessing.v` 的 `Processing`，最后读 `exec` 与 `exec_recommended`。
2. [`hf-i-b-v1.md`](hf-i-b-v1.md)：HF-I-B 报告。先读 `theories/HFMethod.v` 的 `app`、`Asked` 与 `Answers`，再读 `theories/HFStatus.v` 的 `Holds` 与 `ErrorOk`，最后读 `theories/HFExchange.v` 的 `Exchange`。
3. [`hf-i-c-v1.md`](hf-i-c-v1.md)：HF-I-C 报告。先读 `theories/HFClient.v` 的 `ClientReq` 与 `MayRetry`，再读 `theories/HFMethod.v` 的 `rules` 与 `PutAsks`，最后读 `theories/HFTurn.v` 的 `Turn`。
