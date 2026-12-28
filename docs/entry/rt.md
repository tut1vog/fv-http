<!-- 往返执行 RT：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1496 -->
- **往返执行 RT-I：H2 客户端 → 代理 → H1 源站 → 回程的一次完整执行。** 转发关联、响应来源和处置由执行的事件与状态算出（`RTObs.observed_as`），不再手工给出，用冻结的 HCC-X v0.1 裁决。两次执行的字节、连接状态和逐跳观测都相同，裁决却一个是 Safe、一个是 Viol，区别只在代理内部的配对（`RTEx.same_octets`）。在任意执行中，关联冲突必然来自错误配对（`RTGen.assoc_mispaired`），正确配对的代理没有代理关联类冲突（`RTGen.paired_no_assoc`）。正确代理的每次完整执行都判 Safe 尚未证明。见 [`rt-i.md`](rt-i.md)。

<!-- entry roadmap-done 2297 -->
| 往返执行 RT-I | 待用户验收：三方系统，由执行算出的两跳观测，七次具体执行的裁决，对任意执行的配对结论 | `theories/RTSys.v`、`theories/RTObs.v`、`theories/RTEx.v`、`theories/RTGen.v`、[`rt-i.md`](rt-i.md) |

<!-- entry roadmap-coverage 2597 -->
| 往返执行 RT-II | 正确配对的代理的每次完整执行都判 Safe：两端对 HTTP/2 帧的理解一致，每次转换符合 HCC-X 的要求。之后加入中断与 Expect | [`rt-i.md`](rt-i.md) 第六、八节 |

<!-- entry limitations-scope 3796 -->

- **往返执行 RT-I**：一个客户端、一个代理、一条上游连接，连接不中断，没有流重置、1xx、Expect、重试和缓存。对任意执行只排除了代理关联类冲突和 HTTP/1.1 边界冲突，HTTP/2 一跳的一致与转换的合法只在具体执行上由计算确认。代理是模型，不是某个实现的语义。

<!-- entry architecture-relations 7356 -->
| REF 与 HF 的执行 → HCC-X v0.1（RT） | 已证：HTTP/1.1 一跳是 HF 联合机器的运行（`RTSys.exec_h1`），事件符合状态中的数据（`RTSys.exec_facts`），两跳观测是执行的函数（`RTObs.observed_as`），HCC-X v0.1 不变 | `theories/RTSys.v`、`theories/RTObs.v`、`theories/RTGen.v` | 正确代理的一般 Safe 未证 |

<!-- entry theorems-lines 3896 -->

## 往返执行 RT

见 [`rt-i.md`](rt-i.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RTSys.exec_facts` | 事件都符合状态中的数据，每次转发、读取、写出和回答恰好有一个事件 | 任意执行 |
| `RTGen.source_found` | 代理读到的每条响应都有来源，即源站为同号请求写出的实例 | 任意执行 |
| `RTGen.assoc_mispaired`、`RTGen.mispaired_assoc` | 关联冲突来自错误配对；错误配对成为关联冲突 | 任意执行；后者要求响应已写给客户端 |
| `RTGen.paired_no_assoc` | 没有代理关联类冲突 | 代理把每条流自己请求的响应交还给它 |
| `RTEx.right_way_safe`、`RTEx.crossed_viol` | 正确配对判 Safe；响应互换判 Viol，而两跳各自 Safe | 具体执行 |
| `RTEx.same_octets` | 字节、连接状态和逐跳观测都相同的两次执行，裁决相反 | 具体执行 |

<!-- entry guide-paths 8621 -->

### 往返执行

1. [`rt-i.md`](rt-i.md)：RT-I 报告。第三节列出每个证据字段的来源，第六节是限制。
2. 源码从 `theories/RTSys.v` 的 `move`、`event`、`step` 读起，再读 `theories/RTObs.v` 的 `observed_as`，然后是 `theories/RTEx.v` 的 `same_octets` 与 `theories/RTGen.v` 的 `paired_no_assoc`。
