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
