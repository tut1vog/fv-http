<!-- entry results-main 2070 -->

- **SD 2.2 可以承载多个客户端（FS-S12）。** 任意多个客户端共享上游连接时，复用 `TRMany` 就能得到 SD 2.2 的三种状态与 `Registers22`，不修改定义。联合执行失步，当且仅当某个客户端的视角失步（`FSManyNine.viol_views`）；`Safe`、未定边界与归属结论同样分解。只有一个客户端时与 SD 2.2 完全相同（`FSManyNine.manyF_alone`、`FSManyNine.manyF_all`）。只记录“替哪个客户端发送”不够：每条连接都正常、一个客户端的视角为 `Safe` 时，整体仍可以失步（`FSManyEx.nine_cross22`）。见[报告](fs-s12.md)。

<!-- entry theorems-lines 4570 -->
## SD 2.2 的多客户端组合（FS-S12）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSMany.manyF_lawful`、`FSMany.manyF_wider` | 多客户端的连接满足 `FSFinal` 的全部要求，SD 2.2 与 `Registers22` 的定理由此可用 | 客户端连接满足同样的要求，以及 `TRMany.Steady` |
| `FSMany.many22_is`、`FSMany.many22_views` | 失步的全部来源；失步 ⇔ 某个客户端的视角失步 | `JRun` 与 `Goods`，同 SD 2.2 |
| `FSManyNine.manyF_exact`、`FSManyNine.manyF_stays` | 九种组合：核心成立 ⇔ 没有失步；失步不会撤销 | 同上 |
| `FSManyNine.safe_views`、`FSManyNine.pending_views`、`FSManyNine.attributed_views` | 其余状态与归属结论由各客户端的视角决定 | 同上 |
| `FSManyNine.manyF_source` | 每个客户端使用的字节，来自替它的同一个请求发出的上游请求 | 同上，来源齐全，没有失步 |
| `FSManyNine.manyF_alone`、`FSManyNine.manyF_all` | 单客户端时三种状态与 SD 2.2 相同；SD 2.2 的每个执行都可以这样得到 | 同上 |
| `FSManyNine.manyF_split`、`FSManyNine.manyF_kept` | 与 SD 2.1 多客户端裁决的差异；SD 2.1 没有失步时 SD 2.2 也没有 | 后一条要求客户端不是 HTTP/3 |
| `FSManyNine.many_reg_view`、`FSManyNine.many_reg_safe`、`FSManyNine.many_reg_source` | `Registers22` 可以按客户端分解；登记 `Safe` 推出程序实际没有失步；来源落到具体的客户端与请求 | 程序满足 `FSManyNine.ManyRegisters` |
| `FSManyEx.nine_shared`、`FSManyEx.page_waiting`、`FSManyEx.nine_cross22` | 两个客户端共享一条上游连接的 `Safe` 执行；第二个响应尚未到达的执行；跨客户端错配 | 具体执行 |

<!-- entry limitations-scope 4250 -->
- **SD 2.2 的多客户端组合（FS-S12）**：只证明接口能够承载多客户端的事实。没有为任何实现证明它满足 `FSManyNine.ManyRegisters`（DELTA-O66-B），DELTA-D1-A 的拒绝执行因此还没有 SD 2.2 的裁决。整体的 `ManyRegisters` 推出各客户端的 `Registers22`，反方向没有证明。一个代理；所有客户端使用同一协议版本（混用版本登记为 DELTA-O69）；没有代理串联、推送、隧道与缓存。客户端一侧为 HTTP/3 时，SD 2.1 的多客户端结论不能直接继承。见 [`fs-s12.md`](fs-s12.md)。

<!-- entry roadmap-done 2850 -->
| FS-S12：SD 2.2 的多客户端组合接口 | DELTA-O66-A：复用 `TRMany`，不修改定义；三种状态、提前转交、未定边界与 `Registers22` 按客户端分解；单客户端一致；已评审（A） | [报告](fs-s12.md) |

<!-- entry architecture-relations 7890 -->
| SD 2.2 的单客户端裁决 ↔ 多客户端联合执行的裁决（FS-S12） | 已证：联合执行失步当且仅当某个客户端的视角失步；单客户端时两者相同；`Registers22` 按客户端分解 | `theories/FSMany.v`、`theories/FSManyNine.v`、`theories/FSManyEx.v` | 实现满足多客户端 `Registers22` 的证明由 DELTA 提供（DELTA-O66-B），目前没有 |

<!-- entry guide-paths 9300 -->
- 想知道多个客户端共享上游连接时 SD 2.2 怎样裁决：读 [`fs-s12.md`](fs-s12.md)，一般定理在 `theories/FSMany.v`，九种组合在 `theories/FSManyNine.v`，共享连接与跨客户端错配的执行在 `theories/FSManyEx.v`。
