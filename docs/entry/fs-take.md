<!-- entry results-main 2050 -->

- **SD 2.2 的取材可以保守地多登记（FS-V-C）。** 固定其他事实与时刻，只增加代理登记的取材，失步不会消失（`FSTakeNine.take_viol`）；因此登记覆盖了全部实际取材时，登记为 `Safe` 推出实际为 `Safe`（`FSTakeNine.take_safe`、`FSTakeNine.reg_safe`）。反过来，登记中的失步只有在它指出的错误取材确实发生，或者某条连接自身失步时，才是实际的失步（`FSTake.viol_back`）。取材登记缺失或来源未登记时，`Safe` 可以是错的（`FSTakeEx.nine_takings`）。上游为 HTTP/3 时，取材集合相同而先后不同，裁决可以相反（`FSTakeEx.moment_matters`）。见[报告](fs-v-c.md)。

<!-- entry theorems-lines 4550 -->
## SD 2.2 的实际取材与登记取材（FS-V-C）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSTake.desync_by`、`FSTake.bad_same` | 失步 ⇔ 某条连接自身失步，或登记中有一项错误取材；一项取材是否错误与其他取材无关 | `JRun` 与 `Goods`，同 SD 2.2 |
| `FSTake.mis_wide`、`FSTake.early_wide`、`FSTake.sentf_flips` | 取错来源与提前转交各自保持；`SentF` 不单调 | `Widens`：逐事件相同，只有取材可以更多 |
| `FSTakeNine.take_viol`、`FSTakeNine.take_safe`、`FSTakeNine.open_wide` | 九种组合上，实际失步推出登记失步，登记 `Safe` 推出实际 `Safe`；未定边界不变 | 同上 |
| `FSTakeNine.take_bounds`、`FSTakeNine.take_attributed`、`FSTakeNine.take_always` | 消息边界安全与归属结论同样迁移；每个前缀上都成立 | 归属结论另需实际取材全部明确 |
| `FSTake.viol_back`、`FSTake.viol_extra`、`FSTakeNine.take_same` | 登记中的失步何时是实际失步；只在登记中出现的失步是什么；三种状态何时相同 | 同 `take_viol` |
| `FSTakeNine.reg_safe`、`FSTakeNine.reg_source`、`FSTakeNine.reg_found`、`FSTakeNine.reg_same` | 程序事实与登记满足 `FSTake.Registers22` 时，安全、来源与违反的迁移 | 后两条另需能判断是否发生过提前转交 |
| `FSTakeNine.timeless` | 上游不是 HTTP/3 时，取材发生的先后不影响裁决 | 连接、发送对象相同，取材包含 |
| `FSTakeEx.nine_takings`、`FSTakeEx.moment_matters`、`FSTakeEx.soon_only` | 多登记的额外违反、缺失与未登记的漏报、时刻改变裁决 | 具体执行；后两条两侧为 HTTP/3 |

<!-- entry limitations-scope 4230 -->
- **SD 2.2 的取材对应（FS-V-C）**：只说明取材登记可以更多。“为哪个请求生成”“上游请求替谁发送”仍须准确对应。没有为任何实现证明“实际取材都已登记”；nginx 已有的对应证明满足的是 SD 2.1 的 `TRLinkReal.Registers`，没有迁移到 `FSTake.Registers22`。`TRLink.On_record` 只说明每个字节都有登记，不说明登记覆盖了实际取材。上游为 HTTP/3 时，只有最终的取材集合不够，实现模型还须保留转交与上游请求开始的相对时序。见 [`fs-v-c.md`](fs-v-c.md)。

<!-- entry roadmap-done 2830 -->
| FS-V-C：SD 2.2 的实际取材与登记取材 | 违反单调性、安全反向迁移、违反的核实条件、来源对应接口与九种组合的反向对照；已评审 | [报告](fs-v-c.md) |

<!-- entry architecture-relations 7870 -->
| 程序的实际取材 → SD 2.2 的登记 | 已证：实际取材都已登记时，登记没有失步推出实际没有失步；反方向须核实所指的取材 | `theories/FSTake.v`、`theories/FSTakeNine.v`、`theories/FSTakeEx.v` | 各实现满足 `FSTake.Registers22` 的证明由 DELTA 提供，目前没有 |

<!-- entry guide-paths 9280 -->
- 想知道代理来源登记得不精确时，SD 2.2 的结论还能不能信：读 [`fs-v-c.md`](fs-v-c.md)，定义与一般定理在 `theories/FSTake.v`，反例在 `theories/FSTakeEx.v`。
