<!-- entry results-main 1508 -->

- **HTTP/3 直连早答**。从同一次执行的输出帧找回生成时的本地决定。两种 POST 正文续接共享早答，生成来源可在相同通信观察下不同。见[报告](hf-y-i.md)。

<!-- entry results-proved 1708 -->
- HTTP/3 早答的可见历史与生成来源分别核验。固定策略时已决定部分不随隐藏后缀变化（`HYDirect3.two_runs`）。双流观察保留原安全判定（`HYStream3.same_extraction`）。

<!-- entry theorems-lines 3908 -->
## HTTP/3 直连早答

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HYDirect3.from_frame` | 从帧恢复决定和本地输入 | 带策略的连接执行 |
| `HFYLocal.suffix_independent` | 两次决定的全部分量相等 | 同环境、策略、目标和本地历史 |
| `HYDirect3.independent_wrong` | 独立早答仍可错源 | 两个已解码请求 |
| `HYStream3.same_extraction` | 生成来源不同，冻结观察相同 | 固定双流次序 |

<!-- entry limitations-scope 3799 -->
- [直连早答](hf-y-i.md)只检查所用流、消息和静态 QPACK 路径。零字节解释分别给出结果，未覆盖完整协商和接收交付。

<!-- entry roadmap-done 2308 -->
| HTTP/3 直连早答 | 带生成决定的 POST 执行和双流来源对照 | [报告](hf-y-i.md) |

<!-- entry architecture-relations 7368 -->
| 本地决定 → HTTP/3 连接 | 擦除策略及应用事件后恢复 G10 | `theories/HYDirect3.v` | 生成来源与安全判定分开 |

<!-- entry guide-paths 8628 -->
- 要从 HTTP/3 输出帧追到服务器当时所知，先读[直连报告](hf-y-i.md)，再看 `HYDirect3.from_frame` 和 `HYDirect3.positions`。

<!-- entry results-main 1509 -->

- **增量请求与早答**。HTTP/1.1 从同一非空发送历史继续或中止，HTTP/2 从同一早答继续发送两种正文。见[报告](hf-y-h12.md)。

<!-- entry results-proved 1709 -->
- HTTP/1.1 正常终止恢复严格请求，已写字节在任意扩展中保留（`HFYUpload.complete_wire`、`HFYUpload.stable`）。HTTP/2 决定投影到原 early 入口（`HFYWire2.early2`）。

<!-- entry theorems-lines 3909 -->
## H1 与 H2 的增量发送和决定

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `HFYUpload.fixed_fork`、`HFYUpload.chunk_fork` | 同一前缀续接不同正文或取消 | 单发送槽位 |
| `HFYHead.head_independent` | H1 早答与操作不变 | 同策略、环境、序号和请求头 |
| `HFYWire2.suffix2` | H2 决定不变 | 同策略、环境、流及已解码消息前缀 |

<!-- entry limitations-scope 3801 -->
- [H1/H2 早答](hf-y-h12.md)使用请求头或保留的消息单元作为策略输入。H1 增量发送只覆盖单请求槽位，未接任意流水线的读取归属。

<!-- entry roadmap-done 2309 -->
| H1 增量发送和 H2 早答 | 分叉、取消与旧域投影 | [报告](hf-y-h12.md) |

<!-- entry architecture-relations 7369 -->
| 发送历史 → 严格请求 | 正常结束重建正文 | `theories/HFYUpload.v` | 取消只保留前缀 |

<!-- entry guide-paths 8629 -->
- 要区分 H1 发送中已经生成的部分与将来正文，读[增量发送报告](hf-y-h12.md)和 `HFYUpload.live_sent`。
