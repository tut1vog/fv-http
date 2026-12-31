<!-- entry results-main 2021 -->

- **SD 的响应边界承诺（FS-S10-A，方案待用户裁决，冻结定义未改）。** 在 HTTP/1.1 单条连接上，冻结的失步恰好等于“按最终有效边界的失步”，或者一种边缘情形：客户端在服务器写停处结束响应，而生成的文本更长（`FSEnd.run_split`）。自定界的响应都写完时两种判定相同（`FSEnd.finished_same`）。有效边界取实际请求的方法时，只写出响应头的 HEAD 响应不再是失步（`FSEndEx.head8s_calm`），被截断的响应仍是（`FSEndEx.trunc_seen`、`FSEndEx.chop_seen`）；直接取写停处会漏掉后者（`FSEndEx.trunc_missed`）。见[方案与保守性分析](fs-s10-a.md)。

<!-- entry theorems-lines 4519 -->
## 响应的最终有效边界（FS-S10-A）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSEnd.run_split` | 冻结的失步 ⇔ 有效边界下的失步，或 `Edge` | HTTP/1.1 单条连接，读取规则满足 `Solid`，任意完整性判断 |
| `FSEnd.safe_kept` | 冻结定义下没有失步，有效边界下也没有 | 同上 |
| `FSEnd.finished_same` | 自定界的响应都写完时两者相同 | 客户端不读到没有写出的内容 |
| `FSEnd.edge_grows`、`FSEnd.edge_cut` | 再写出一个字节，或关闭而响应属于放弃时，`Edge` 成为失步 | 各见陈述 |
| `FSEnd.unsent_silent` | 关闭之后不再写出，也读不到更多 | 同 `run_split` |
| `FSEnd.effective_stays` | 取实际请求的方法时，失步不会撤销 | 同 `run_split` |
| `FSEndEx.trunc_missed`、`FSEndEx.chop_missed`、`FSEndEx.head8s_server`、`FSEndEx.promise_withdrawn` | 四种其他改法各自的反例 | 具体执行 |
| `FSEnd21.split21`、`FSEnd21.finished21` | SD 2.1 上的对应结论 | `RRun` 的执行 |
| `FSEnd21.head8s_calm21` | 来源与使用登记正确时，`head8s` 在有效边界下没有失步，冻结的 SD 2.1 判失步 | 具体执行 |

<!-- entry limitations-scope 4206 -->
- **响应的最终有效边界（FS-S10-A）**：只是方案，SD 2.0 与 SD 2.1 都没有改动。只覆盖 HTTP/1.1 直连的响应方向，没有给出对应的核心条件，也没有经过代理的版本。没有证明 S₂ 与 H₁-发送合用时没有失步。服务器写停而没有关闭时，边缘情形（`FSEnd.Edge`）还没有定论，不能写作“没有失步”。见 [`fs-s10-a.md`](fs-s10-a.md)。

<!-- entry roadmap-done 2809 -->
| FS-S10-A：响应边界承诺审查 | 原始设计理由、三层表达、保守性定理与四种其他改法的反例；是否开新版本待用户裁决 | [报告](fs-s10-a.md) |

<!-- entry architecture-relations 7839 -->
| SD 的 HTTP/1.1 行为 → 最终有效边界 | 分开生成承诺、发送进度与最终有效边界，并与冻结的失步比较 | `theories/FSEnd.v`、`theories/FSEndEx.v`、`theories/FSEnd21.v` | 不修改 SD 定义 |

<!-- entry guide-paths 9254 -->
- 想知道 SD 为什么把线路一致的 HEAD 响应判为失步、可以怎样改：读 [`fs-s10-a.md`](fs-s10-a.md)，定义在 `theories/FSEnd.v`，反例在 `theories/FSEndEx.v`。
