<!-- HTTP 协议形式化 HF：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1300 -->
- **HTTP 协议形式化 HF-I-A（HF01–HF10）。** HF 把 HTTP 核心协议的规范性语义写成 Rocq 定义，独立于请求走私研究。第一轮把 RFC 9110 的条件请求、范围请求与 200、206、304、412、416 的生成规则合成一个规范关系 `HFProcessing.Processing`，分 MUST 与 SHOULD 两级（另有对缓存义务的宽松读法），保留 RFC 允许的多种行为。由已有定义组合成的参考算法在两级上都可靠（`HFProcessing.exec_recommended`、`HFProcessing.exec_sound`）；上下文良构、基础响应至多一个 Content-Type 时关系非空，且关系不是函数。`Conditional.eval_pre` 的裁决与独立写出的 §13.2.2 双向对应。过程中发现旧定义有四处与 RFC 不符，已在原模块修正。规范关系对 RFC 文字的忠实性由逐条追溯和评审支持，不是定理。见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

<!-- entry results-proved 1500 -->
- HF01–HF10（HF-I-A）：RFC 9110 §13–§15 请求处理的规范关系；条件裁决与 `eval_pre` 的双向对应（`HFConditional.prec_should_iff`、`HFConditional.prec_must_char`）；参考算法的可靠性与关系的非空性；各响应的适用条件；旧定义四处偏差的修正与回归。全部不含公理，导入闭包只含 RFC 层。

<!-- entry roadmap-done 2100 -->
| HTTP 协议形式化 HF-I-A（HF01–HF10） | RFC 9110 §13–§15 的请求处理与响应决策：处理上下文、条件求值准入与顺序、2xx 例外、Range 适用性、统一规范关系、参考算法的可靠性与非空性、逐条追溯；`scripts/check-hf.sh`。后续：HF-II（RFC 9110 其余语义）至 HF-VIII（组合、覆盖审计与冻结） | [`hf-i-a-v1.md`](hf-i-a-v1.md) |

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

<!-- entry limitations-scope 3600 -->
- **HTTP 协议形式化（HF-I-A）**：只覆盖 RFC 9110 §13、§14 与 §15 中 200、206、304、412、416 的服务器侧义务。不带条件时的状态码与响应是上下文参数，方法语义（§9）未接入。bytes 以外的范围单位不能产生 206；multipart 正文只取一种规范写法；缓存只处理存储的 200。转发时只有完整的 200 可以提供验证器。规范关系对 RFC 文字的忠实性与完整性没有证明，依据是逐条追溯。RFC 有几处文字冲突，所作的解释列为 HF-Q1 到 HF-Q7。见 [`hf-i-a-v1.md`](hf-i-a-v1.md)。

<!-- entry architecture-graph 2700 -->
    HF["HTTP 协议形式化 HF<br/>AllowedProcessing（RFC 9110 §13–§15）"]

<!-- entry architecture-relations 7200 -->
| RFC 层的条件、范围、生成函数 ⇄ HF 规范关系（HF-I-A） | 已证：参考算法可靠（`HFProcessing.exec_sound`）；条件裁决双向对应（`HFConditional.prec_should_iff`）；`Conditional`、`CacheMore` 的入口一致（`HFConditional.eval_pre_sound`、`HFConditional.cache_entries_sound`） | `theories/HFConditional.v`、`theories/HFProcessing.v` | 方法语义与其余状态码；存储的 206（HF-IV） |

<!-- entry guide-paths 8600 -->

### HTTP 协议形式化 HF

<!-- entry guide-paths 8610 -->

1. [`hf-i-a-v1.md`](hf-i-a-v1.md)：HF-I-A 报告。第 0 节是结论，第 2 节说明上下文每个字段的来源，第 3 节列出对 RFC 的解释决定，第 6 节是旧定义的偏差与修正，第 7 节是逐条追溯。定义从 `theories/HFContext.v` 的 `ctx` 读起，再读 `theories/HFConditional.v` 的 `Prec` 与 `theories/HFProcessing.v` 的 `Processing`，最后读 `exec` 与 `exec_recommended`。
