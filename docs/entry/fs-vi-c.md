<!-- entry results-main 2090 -->

- **身份冲突不等于失步，也不能因此不作评价（FS-VI-C）。** HTTP/2 同一条流既由客户端请求又被承诺时，判断取决于记录能否区分两个事务：每种解读都出错的，保留违反（`FS23Read.certain_is`）；身份可以恢复的，按实际身份判断（`FS23Read.clear_one`）；记录无法区分的，一种解读安全、另一种失步（`FS23Read.unclear_is`），只能登记为证据不足。同一个 Push ID 承诺了两个不同请求，或者承诺的字段没有登记时，之后的使用同样不能称为安全（`FS23Fields.split3`、`FS23Ex.trust_case`、`FS23Ex.missing_case`）。这不需要第四种状态，也不改变核心。SD 2.3 统一了三个版本与九种代理组合，没有推送时，失步、未定与原始安全判定和 SD 2.2 相同（`FS23Nine.one_same`、`FS23Nine.sd23_kept`）；代理组合的安全定义本身排除了推送（`FS23Nine.Sd23_safe`）。**SD 2.3 已于 2027-01-02 发布，取代 SD 2.2 成为正式版本**，见[发布记录](sd2-3.md)与 [`fs-vi-c.md`](fs-vi-c.md)。

<!-- entry theorems-lines 4590 -->
## SD 2.3 正式版本（FS-VI-C）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FS23Nine.one_same` | 直连时，失步与未定都与 SD 2.2 等价 | SD 2.2 的登记执行；HTTP/3 另需服务器单向流上没有消息帧 |
| `FS23Nine.sd23_exact`、`FS23Nine.sd23_is`、`FS23Nine.sd23_stays` | 九种组合：核心成立 ⇔ 没有失步；失步的四种来源；失步不可撤销 | 登记执行，HTTP/3 连接两端读法一致 |
| `FS23Nine.sd23_kept`、`FS23Nine.sd23_back`、`FS23Nine.transfer` | 历史的失步、未定与原始安全判定保持；没有推送的执行对应 SD 2.2 的执行；SD 2.2 的安全定理可以迁移 | 前者同 `one_same`，不含正式安全结论；后两者要求 `Covered`，迁移还要求对应的旧执行在原定理范围内 |
| `FS23Nine.not_covered`、`FS23Nine.no_blind_draw2`、`FS23Nine.no_blind_draw3` | 有推送的代理执行不能称为安全；代理不在承诺存在之前取用推送字节，除非该字节已被错误使用 | 后两条为登记执行 |
| `FS23H2.exact2p`、`FS23H2.stays2p`、`FS23H2Old.up_viol` | HTTP/2 按使用时刻判定；核心精确，不可撤销；SD 2.2 的违反不因身份冲突消失 | 登记执行，不要求身份唯一 |
| `FS23Read.certain_is`、`FS23Read.unclear_is`、`FS23Read.clear_one` | 只有流编号的记录：何时必然失步，何时证据不足，何时身份可以恢复 | 含推送的登记执行 |
| `FS23Read.send_gap` | 发送时刻比使用时刻多判的，恰好是承诺之前发出、承诺之后使用的字节 | 同上 |
| `FS23Fields.split3`、`FS23Fields.two_lanes`、`FS23Fields.later3` | 承诺字段冲突的三种情形；重复推送流不影响各自的来源；使用之后的承诺不影响已有的使用 | HTTP/3 登记执行 |
| `FS23Trust.trusted_means3`、`FS23Trust.conf_trusted3`、`FS23Trust.old_trusted` | 可以引用的安全结论：使用时承诺存在，字段已登记，并且与响应对应同一组请求字段；合规连接上，没有失步、没有未定即可；SD 2.2 的执行自动满足身份条件 | 见陈述 |
| `FS23Fields.known_is`、`FS23Ex.missing_case` | 字段证据恰好需要什么；字段缺失时原始判定不变，但不能引用为安全 | HTTP/3；前者要求编号已被承诺 |
| `FS23Take.reg23_formal`、`FS23Take.kind_needed` | `Registers22` 可用于 SD 2.3；有推送时，程序须另外记录事务的类型 | 前者要求登记满足 `Covered` |

<!-- entry limitations-scope 4270 -->
- **SD 2.3 正式版本（FS-VI-C）**：SD 2.2 的裁决按[历史兼容范围](sd2-3.md)引用，不自动成为 SD 2.3 的正式安全结论。直连的安全结论须引用 `FS23Trust.Trusted_of`，它不等于真实软件安全；代理组合须引用 `FS23Nine.Sd23_safe`。代理转发、终止或自行创建推送没有安全保证，定义已将其排除；代理提前取用尚无承诺的推送字节没有组合语义，也没有任何结论。只有流编号的记录，在同一编号对应两个事务时可能证据不足。服务器单向流上有消息帧、又没有推送登记的旧 HTTP/3 执行，不主张与 SD 2.2 等价。历史判定保持不等于正式的组合安全，后者另需 `FS23Nine.Covered`。多客户端的完整迁移没有覆盖。推送内容的缓存授权与复用不在范围内。承诺与推送流的发送顺序仍为 Unresolved（D14）。没有为任何实现证明它提供推送所需的证据。

<!-- entry roadmap-done 2870 -->
| FS-VI-C：SD 2.3 整合与发布 | 三个版本与九种代理组合的统一入口；HTTP/2 切换到使用时刻；身份冲突的三种情形（SD23-O1）；历史保守性；推送的适用限制与来源证据要求；SD 2.3 已发布，FS-VI 闭合 | [报告](fs-vi-c.md)、[版本文档](sd2-3.md) |

<!-- entry architecture-relations 7897 -->
| SD 2.2 ↔ SD 2.3 正式版本（FS-VI-C） | 已证：没有推送时三种状态相同，直连与九种代理组合均成立；有推送的代理组合由定义排除 | `theories/FS23Nine.v`、`theories/FS23Kept.v`、`theories/FS23Move.v` | 服务器单向流上有消息帧的旧 HTTP/3 执行；代理推送的安全保证 |

<!-- entry guide-paths 9320 -->
- 想引用当前正式的安全定义：读 [SD 2.3 发布记录](sd2-3.md)。想知道它怎样统一三个版本，以及身份冲突时哪些结论可信：读 [`fs-vi-c.md`](fs-vi-c.md)，入口在 `theories/FS23Nine.v`，HTTP/2 在 `theories/FS23H2.v`，编号冲突在 `theories/FS23Read.v`，承诺字段冲突在 `theories/FS23Fields.v`，可以引用的安全结论在 `theories/FS23Trust.v`，具体执行在 `theories/FS23Ex.v`。
