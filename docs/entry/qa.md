<!-- 语义适用性审查 QA：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1498 -->
- **语义适用性审查 QA-I：现有执行语义保留了什么、丢了什么。** 对任意代理程序、任意交错与任意前缀，两跳 HTTP/1.1 的观察判为 Safe 时，没有八位组被交付给错误的请求；这一性质只用执行陈述，不引用判定器（`QASound.safe_sound`、`QASound.safe_prefixes`）。反方向不成立：观察不记录写出了多少，所以没有任何判定能等价于错误交付（`QABlind.no_judge`），`Viol` 也可能早于任何写出（`QABlind.viol_early`）。HF-X 的连接规则使两端对请求边界的看法必然相同（`QAFrame.takes_whole`），因此读错边界的实现没有对应的执行（`QAFrame.no_cover`），差分必须换掉连接规则。见 [`qa-i.md`](qa-i.md)。

<!-- entry roadmap-done 2299 -->
| 语义适用性审查 QA-I | 审计完成，待用户裁决：QA01–QA10、QA-F01–F03；不建议重构 HF 与 HF-X；QA-II 及以后未启动 | `theories/QAFrame.v`、`theories/QAFinal.v`、`theories/QAStage.v`、`theories/QACross.v`、`theories/QABlind.v`、`theories/QASound.v`、`theories/QASync.v`、[`qa-i.md`](qa-i.md) |

<!-- entry limitations-scope 3798 -->

- **语义适用性审查 QA-I**：`QASound.safe_sound` 只涉及响应内容的错误交付，不涉及请求边界、响应结束与内容改写；两跳都是 HTTP/1.1，用 HCC-X v0.1 的两跳判定，每次只取 0 号上游连接。审计查明的缺口：连接的读取规则没有参数，读错请求边界的实现无法表达；HF-X 没有正文内的读取位置；观察不记录写出量与到达量。见 [`qa-i.md`](qa-i.md#remaining)。

<!-- entry architecture-relations 7358 -->
| HF-X 的代理执行 → HCC-X v0.1 的两跳观察 → 错误交付（QA） | 已证单向：判为 Safe 时任意时刻都没有错误交付（`QASound.safe_sound`、`QASound.safe_prefixes`）；双向已否定（`QABlind.no_judge`） | `theories/QASound.v`、`theories/QACross.v`、`theories/QABlind.v` | 两跳都是 HTTP/1.1；任意代理程序与交错 |
| 读错请求边界的执行 → HF-X（QA） | 已否定：保留这一事实的对应不存在（`QAFrame.no_cover`、`QAFrame.no_program`） | `theories/QAFrame.v` | HTTP/1.1；不改连接规则时 |

<!-- entry theorems-lines 3898 -->

## 语义适用性审查 QA

见 [`qa-i.md`](qa-i.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `QAFrame.takes_whole`、`QAFrame.never_misframed` | 服务端取走的每个请求恰好是客户端同一序号的请求的全部八位组 | HF-X 任意 HTTP/1.1 连接执行，任意配置 |
| `QAFrame.no_cover`、`QAFrame.no_program` | 读错边界的执行没有保留这一事实的 HF-X 历史，换代理程序也没有 | 同上 |
| `QAFinal.final_once` | 每个请求至多生成一条最终响应 | HF-X 任意 HTTP/1.1 连接执行 |
| `QAStage.body_atomic` | 读完头部之后，读取位置只随取走整个请求而改变 | 同上 |
| `QAStage.arrival_no_take` | 把已到达的内容当作部分读取会误判协议允许的执行 | 具体执行 |
| `QASound.safe_sound`、`QASound.safe_prefixes` | 观察判为 Safe 时，此刻与此前都没有错误交付 | 两跳 HTTP/1.1，任意代理程序、任意交错 |
| `QABlind.no_judge` | 没有关于两跳观察的判定等价于错误交付 | 具体执行 |
| `QABlind.viol_early`、`QABlind.viol_undone` | `Viol` 可以早于任何写出，也可以在后续执行中不再成立 | 具体执行，HCC-X v0.1 |
| `QASync.six_settled` | `Sync2` 的六项由执行决定，其中五项恒成立（`QASync.five_free`） | SD-TR 首轮两跳域 |
