<!-- 可执行 HTTP 参考实现 REF：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1495 -->
- **可执行 HTTP 参考实现 REF。** 连接控制器用 Rocq 写成并提取为 OCaml 程序，提供 HTTP/1.1 源站、客户端、代理和 HTTP/2、HTTP/3 双端。`RefHFConforms.ref_conforms` 证明：在支持域内并满足外部条件时，任意对端输入、切分和中断下的每次执行都满足 HF 对该角色适用的最终入口。支持域之外，程序放弃连接，不再发送（`RefHFConforms.unsupported`）。逐条判定与没有证明的入口见 [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)，手写部分和工具链见[可信边界](../ref/TRUST.md)。

<!-- entry roadmap-done 2295 -->
| 可执行参考实现 REF（REF-F01–REF-F05） | 迁移到 HF 最终入口，代理双连接执行，按角色的合规总定理与入口逐条对照，可信边界，仓库 CI 的 `ref` 检查组。完整的 REF-L4 尚未验收 | [`ref/README.md`](../ref/README.md) |

<!-- entry limitations-scope 3795 -->

- **可执行参考实现 REF**：总定理针对 Rocq 中的连接控制器。提取器、OCaml、Zarith、套接字与 QUIC 适配层没有验证。它只说明已经做过的事合规，不保证任意对端下都能完成交换。没有推出或只部分推出的 HF 入口在[对照表](../ref/CONFORMANCE.md)中标为“未证”“部分”。HTTP/3 端点只接受默认内容的控制流和请求流，对端打开 QPACK 流、使用保留类型或其他设置时关闭连接，因此不能与一般 HTTP/3 实现互通。HTTP/2 不支持 TLS、推送和流复位。

<!-- entry architecture-relations 7355 -->
| HF 最终角色入口 → 可执行参考实现（REF） | 已证：支持域内的执行满足适用的入口（`RefHFConforms.ref_conforms`），反方向 HF 不依赖 REF | `theories/RefHFConforms.v`、`theories/Ref*.v`、`ref/` | 提取与适配层属于可信边界 |

<!-- entry theorems-lines 3895 -->

## 可执行参考实现 REF

见 [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `RefHFConforms.ref_conforms` | 五种执行各自满足 HF 对该角色适用的最终入口 | 支持域，连接通向目标源站，HTTP/3 证书已验证 |
| `RefHFConforms.unsupported` | 放弃连接之后不再有动作，此前发出的内容有序合规 | HTTP/2 或 HTTP/3 执行在支持域之外 |
| `RefConform.server_running`、`RefConform.server_last` | 源站的接收会话、连接执行、每个最终响应和关闭方式 | 任意输入 |
| `RefUserSend.client_exchange` | 客户端与任意服务器之间的等待、提前响应与分段发送 | 单条请求 |
| `RefRelay.relay_runs`、`RefRelay.relayed_origin` | 代理两侧是 HF 的连接执行，每个响应来自对应的上游响应，或者是代理自己的回答 | 任意输入 |
| `RefH2Conform.mux_conforms`、`RefH3Conform.h3_conforms` | 帧、流状态、压缩、流量控制和消息检查 | HTTP/2 要求没有放弃连接，HTTP/3 无条件 |

<!-- entry guide-paths 8620 -->

### 可执行参考实现

1. [`ref/README.md`](../ref/README.md)：怎样构建、运行和复验。
2. [`ref/CONFORMANCE.md`](../ref/CONFORMANCE.md)：总定理的前提和结论，HF 入口的逐条判定。定理从 `theories/RefHFConforms.v` 的 `execution`、`Supported`、`EnvOK`、`HFConforms` 读起。
3. [`ref/TRUST.md`](../ref/TRUST.md)：从定理到进程需要相信的内容，以及适配层的五条约定。
