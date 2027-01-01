<!-- entry results-main 2021 -->

- **SD 的响应边界承诺（FS-S10-A，三层方案已采纳，冻结定义未改）。** 在 HTTP/1.1 单条连接上，冻结的失步恰好等于“按最终有效边界的失步”，或者一种边缘情形：客户端在服务器写停处结束响应，而生成的文本更长（`FSEnd.run_split`）。自定界的响应都写完时两种判定相同（`FSEnd.finished_same`）。有效边界取实际请求的方法时，只写出响应头的 HEAD 响应不再是失步（`FSEndEx.head8s_calm`），被截断的响应仍是（`FSEndEx.trunc_seen`、`FSEndEx.chop_seen`）；直接取写停处会漏掉后者（`FSEndEx.trunc_missed`）。见[方案与保守性分析](fs-s10-a.md)。

<!-- entry results-main 2022 -->

- **SD 2.2 候选定义：HTTP/1.1 单条连接（FS-S10-B，评审通过；SD 2.1 仍是正式版本）。** 响应边界只由写出的字节、连接是否关闭和实际请求的方法确定。核心成立当且仅当没有失步，包括来源与使用（`FSCandSide.exact22`）；失步不会撤销（`FSCandSide.stays22`）；SD 2.1 的失步恰好等于候选的失步或 `Edge`（`FSCandSide.old_new`）。核心成立不等于安全：还没有确定的边界单独报告为 `Pending`（`FSCandState.safe_is`、`FSCandEx.head8r_state`）。见[报告](fs-s10-b.md)。

<!-- entry results-main 2023 -->

- **SD 2.2 的代理组合迁移（FS-S10-C，待发布前评审；SD 2.1 仍是正式版本）。** 九种代理组合上，候选版本的核心成立当且仅当没有失步（`FSJoin.join_exact`）。SD 2.1 的失步恰好等于候选的失步，或某条 HTTP/1.1 连接上有 `Edge`（`FSJoin.join_old_new`）；HTTP/2、HTTP/3 的纯组合不变（`FSJoin.join_pure`）。整体的 `Safe` 等于每条连接 `Safe` 且没有取错来源（`FSJoinState.join_safe_parts`）。标准读取规则下，方法的对应关系不再需要排除空闲 408（`FSJoinAsk.numbered_any`）。发布前审查发现，SD 2.1 在 HTTP/3 上的一类误判被沿用：只收到未知类型的帧时作答，会被判为失步（`FSJoinGap.gap_all`）。见[报告](fs-s10-c.md)。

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

<!-- entry theorems-lines 4520 -->
## SD 2.2 候选定义：HTTP/1.1（FS-S10-B）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSCandSide.exact22` | 候选核心 ⇔ 没有候选失步，包括来源与使用 | `RRun` 的执行，读取规则满足 `Solid` |
| `FSCandSide.stays22`、`FSCandSide.facts22_more` | 执行延长后，失步与事实都保留 | 同上 |
| `FSCandSide.old_new`、`FSCandSide.withdrawn22` | SD 2.1 的失步 ⇔ 候选失步或 `Edge`；撤销的旧判定恰好是 `Edge` 且没有候选失步 | 同上 |
| `FSCandSide.finished22`、`FSCandSide.core_kept` | 响应都写完时判定相同；SD 2.1 的核心成立，则候选核心成立 | 同上 |
| `FSCandSide.lawful22` | 满足 `TRLink.Lawful` 对一条连接的要求 | `Solid`；不含任何代理组合 |
| `FSCandState.safe_is`、`FSCandState.state_apart` | `Safe` ⇔ 核心成立且没有未定边界；三种状态两两互斥 | 同 `exact22` |
| `FSCandState.withdrawn_is` | 撤销的旧判定是 `Pending`，或响应对实际请求的方法完整 | 同上 |
| `FSCandAsk.ask_there` | 响应的编号所指的请求，就是字节生成时所在的请求 | 标准读取规则，不在空闲连接上作答 |
| `FSCandAsk.lenient_none`、`FSCandAsk.cut_any` | 自定界响应的真前缀，宽松文法下完整则严格文法下也完整；放弃的内容在两种文法下都不完整 | 各见陈述 |
| `FSCandEx.past_both`、`FSCandEx.heads_both`、`FSCandEx.idle_both`、`FSCandEx.order_both` | 既有失步见证带完整登记后判定不变 | 具体执行 |
| `FSCandEx.head8s_state`、`FSCandEx.head8r_state` | HEAD 只写响应头：关闭后为 `Safe`，关闭前为 `Pending`；SD 2.1 都判失步 | 具体执行 |

<!-- entry theorems-lines 4521 -->
## SD 2.2 代理组合（FS-S10-C）

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `FSJoin.to22_run`、`FSJoin.to22_all` | SD 2.1 与候选版本的联合执行一一对应 | 两侧读取规则满足 `Solid` |
| `FSJoin.join_exact`、`FSJoin.join_is` | 九种组合上核心 ⇔ 没有失步；失步分解为各条连接的失步与取错来源 | `JRun` 与 `Goods`，同 SD 2.1 |
| `FSJoin.join_stays`、`FSJoin.join_source`、`FSJoin.join_all` | 失步不会撤销；来源正确；任意两侧执行可以组合 | 各见陈述 |
| `FSJoin.join_old_new`、`FSJoin.join_finished`、`FSJoin.join_pure` | 与 SD 2.1 的差别恰好是 `Edge`；响应都写完时相同；HTTP/2、HTTP/3 纯组合不变 | 同上 |
| `FSJoinState.join_safe_parts`、`FSJoinState.join_safe_is` | 整体 `Safe` ⇔ 每条连接 `Safe` 且没有取错来源 ⇔ 核心成立且没有未定边界 | 同上 |
| `FSJoinState.join_some` | 三种状态不可能都不成立，双重否定形式，不是判定程序 | 无 |
| `FSJoinState.same_closed2`、`FSJoinState.same_closed3` | HTTP/2、HTTP/3 上没有未定边界 | 两端一致；HTTP/3 另需 `Prompted` |
| `FSJoinAsk.back_any`、`FSJoinAsk.numbered_any` | 响应编号所指的请求就是生成它时所在的请求，或者它不对应任何请求 | 标准读取规则，包括空闲 408 |
| `FSJoinAsk.no_ill`、`FSJoinAsk.ill_as_close`、`FSJoinAsk.cut_head_unread` | 模型中没有格式无效的响应；只看边界规则会把它当作关闭定界；客户端不在响应头内结束响应 | 各见陈述 |
| `FSJoinAsk.run_audited`、`FSJoinAsk.join_audited` | 标准模型中，报告附加项只剩方法未知一项 | 标准读取规则 |
| `FSJoinEx.nine_same`、`FSJoinEx.nine_record` | 九种组合的七份见证判定不变；来源未登记时 `Safe` 不说明来源正确 | 具体执行 |
| `FSJoinGap.gap_all` | 未知帧先到时的作答，在有 HTTP/3 参与的五种组合上，两个版本都误判为失步 | 具体执行 |
| `FSJoinGap.astray_split`、`FSJoinGap.open_stays`、`FSJoinGap.gap_open` | 请求从流上第一个帧算起时，来源错误与旧定义的差别，以及不会撤销 | `WRun` 的执行；只涉及来源，不是完整的失步定义 |
| `FSJoinEx.carried_one`、`FSJoinEx.changed`、`FSJoinEx.kept_viol` | 单条连接的判定可带到代理任意一侧；改变的与不变的见证 | 标准读取规则的执行 |

<!-- entry limitations-scope 4206 -->
- **响应的最终有效边界（FS-S10-A）**：SD 2.0 与 SD 2.1 都没有改动。只覆盖 HTTP/1.1 直连的响应方向，没有经过代理的版本；对应的核心条件见下一条。没有证明 S₂ 与 H₁-发送合用时没有失步。服务器写停而没有关闭时，边缘情形（`FSEnd.Edge`）还没有定论，不能写作“没有失步”。见 [`fs-s10-a.md`](fs-s10-a.md)。

<!-- entry limitations-scope 4207 -->
- **SD 2.2 候选定义（FS-S10-B）**：评审已通过，SD 2.1 仍是正式版本。这一条只覆盖 HTTP/1.1 单条连接，代理组合见下一条。核心成立时还可能有未定的边界（`Pending`），不能写作安全。取哪个请求的方法，在标准读取规则下已证明（空闲作答的情形见 `FSJoinAsk.numbered_any`）；其他读取规则要另外证明 `FSCandAsk.Numbered`。不属于严格文法的响应文本，与以关闭定界的响应按同一规则处理，与 SD 2.1 相同。见 [`fs-s10-b.md`](fs-s10-b.md)。

<!-- entry limitations-scope 4208 -->
- **SD 2.2 代理组合（FS-S10-C）**：待发布前评审，SD 2.1 仍是正式版本。**有 HTTP/3 参与的五种组合会误报**：请求流上只到达未知类型的帧时，服务器作答被判为失步，而 G-字节 解释允许它（`FSJoinGap.gap_all`）。这样的判定不能当作协议或实现缺陷。修正方案已给出，完整等价尚未证明。只覆盖一个代理，没有代理串联的结论。没有证明任何具体实现满足所需事实（`Numbered`、输出格式有效、来源可区分等，清单 E1–E5）。边界规则本身不检查格式，来源未登记时 `Safe` 也可能成立，所以写 `Safe` 时必须同时给出 `FSJoinAsk.Audited` 的结论与来源登记情况。`Pending` 只覆盖响应边界，三种状态没有判定程序。过去 20 份消息边界见证与 `trunc`、`chop` 使用非标准读取规则，没有带到组合层。见 [`fs-s10-c.md`](fs-s10-c.md)。

<!-- entry roadmap-done 2809 -->
| FS-S10-A：响应边界承诺审查 | 原始设计理由、三层表达、保守性定理与四种其他改法的反例；方案已采纳 | [报告](fs-s10-a.md) |

<!-- entry roadmap-done 2810 -->
| FS-S10-B：SD 2.2 的 HTTP/1.1 候选定义 | 核心等价、不可撤销、保守性、三种判定状态与完整登记下的回归；已批准进入代理组合迁移 | [报告](fs-s10-b.md) |

<!-- entry roadmap-done 2811 -->
| FS-S10-C：SD 2.2 代理组合迁移 | 九种组合的核心等价、组合层三种状态、方法对应与格式的适用条件、版本差异清单与 HTTP/3 误判的核实；是否先修正再发布待用户裁决 | [报告](fs-s10-c.md) |

<!-- entry architecture-relations 7839 -->
| SD 的 HTTP/1.1 行为 → 最终有效边界 | 分开生成承诺、发送进度与最终有效边界，并与冻结的失步比较 | `theories/FSEnd.v`、`theories/FSEndEx.v`、`theories/FSEnd21.v` | 不修改 SD 定义 |

<!-- entry architecture-relations 7840 -->
| SD 2.1 → SD 2.2 候选（HTTP/1.1 单条连接） | 替换响应边界的登记与核心承诺，重新证明等价，并给出未定状态 | `theories/FSCand.v`、`theories/FSCandSide.v`、`theories/FSCandState.v`、`theories/FSCandAsk.v`、`theories/FSCandEx.v` | 候选，不替代 SD 2.1 |

<!-- entry architecture-relations 7841 -->
| SD 2.2 候选 → 九种代理组合 | 证明新旧版本是同一批联合执行，由 `TRLink` 得到核心等价，并给出组合层状态与报告附加项 | `theories/FSJoin.v`、`theories/FSJoinState.v`、`theories/FSJoinAsk.v`、`theories/FSJoinEx.v`、`theories/FSJoinGap.v` | 候选，不替代 SD 2.1；实现须提供的事实另行登记 |

<!-- entry guide-paths 9254 -->
- 想知道 SD 为什么把线路一致的 HEAD 响应判为失步、可以怎样改：读 [`fs-s10-a.md`](fs-s10-a.md)，定义在 `theories/FSEnd.v`，反例在 `theories/FSEndEx.v`。

<!-- entry guide-paths 9255 -->
- 想知道 SD 2.2 候选定义与 SD 2.1 差在哪里：读 [`fs-s10-b.md`](fs-s10-b.md)，核心承诺在 `theories/FSCand.v`，三种判定状态在 `theories/FSCandState.v`。

<!-- entry guide-paths 9256 -->
- 想知道 SD 2.2 经过代理后怎样判定、实现需要提供哪些事实：读 [`fs-s10-c.md`](fs-s10-c.md)，组合等价在 `theories/FSJoin.v`，报告附加项在 `theories/FSJoinAsk.v`。
