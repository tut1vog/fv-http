# PS-III-D1：最弱前置条件（PS81–PS90）

前几个阶段得到的都是「合同 C ⇒ 安全」形式的充分条件。充分不等于必要，也不等于限制最少。PS-III-D1 在给定的关系语义、输入域和后端目标策略下，刻画最弱的充分前置条件，并把它与 PS 已有的策略理论、PS-II-B 的必然像、IL 的最大语言以及 HTTP 的前缀语义连接起来。

最弱自由前置条件（WLP）是成熟的程序验证理论（Dijkstra 的谓词变换；对关系就是 box 模态）。这里重新写出它不是原创贡献；本阶段的内容在于它与 PS 已有对象之间可证明的联系。

| 文件 | 内容 |
| --- | --- |
| `theories/PSWlp.v`（新） | PS82–PS89：`WLP`、`Enabled`、`WP`；`Preserve` 与 `WLP` 的等价；按 `ILCore.greatest` 的最弱性与唯一性；单调性与严格性见证；两跳与有限链复合；非空与进展；四类字段合同与 Host 链的 `WLP`；与 `KeepsOn`、`Establish`、`Inherits`、`PolicyPres`、`PSAdequacy.Box` 的连接 |

计数（`scripts/check-ps.sh` 的规则）：`PSWlp` <!-- ps-count: PSWlp = 42 --> 42 条，本阶段新增 42 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp = 411 --> 411 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数。PS-II 冻结定义与陈述、此前各阶段的 PS 文件都没有改动。

## PS-F17、PS-F18 修正

- **PS-F17：** 策略依赖不等于依赖某个具体的校验机制。`fwd_depends` 比较 `PolicyPres W P Q h` 与 `¬PolicyPres W True Q h`，只证明指定的输入策略假设不能直接删除。统一表述为：在当前模型及输入域下，后端保证依赖指定的输入策略假设。由哪个组件建立该输入策略，需要独立的实现或部署证据。`ps-v8.md` 的 PS76、PS80 已注明 `fwd_depends` 对应的策略（Host 为 `a`）和组件实例（单个 nginx 函数模型转发中继），不推广到任意 Host 策略。入口文档也已同步。
- **PS-F18：** 规范化与固定重写的实例范围。`ps-v8.md` 的 PS80 已写明以下四点，入口文档的定理行也已同步：
  - `host_normalize_establish` 是单个规范化中继，末端读方是 nginx 函数模型。
  - `mixed_last_config` 要求配置中继是链上最后一个中继。
  - 配置中继之后如果还有中继，需要另证它们保持配置值。
  - `host_policy_hfwd` 对 RFC 末端读方只给出 `sq` 下的策略 `Q ∘ map sq`。

## PS81 既有最弱条件理论盘点

| 已有对象 | 位置 | 内容 | 与 WLP 的关系 | 本阶段的用法 |
| --- | --- | --- | --- | --- |
| `greatest`、`maximal`、`union_closed`、`maximal_greatest`、`greatest_unique` | `ILCore` | 一般的最大与极大；并封闭时两者一致且唯一 | 序论框架 | 直接复用（PS84） |
| `ILw B` 及 `ILw_unique`、`il_galois` | `ILCore` | 对接收方族兼容的最大写出语言；语言与族之间的反调 Galois 连接 | 对族中每个接收方都安全的最大写出集合，形同对族的 WLP | 概念对应，未形式连接 |
| `maximal_not_greatest` | `ILWitness` | 没有并封闭时，极大不唯一 | 说明唯一性需要并封闭 | 对照：`Preserve` 并封闭（`preserve_union_closed`） |
| `MaximalLower`、`maximal_lower_not_unique` | `BestApprox` | 下近似可以有多个互不等价的极大者 | 同上 | 对照 |
| `Box`、`Dia`、`box_greatest`、`dia_least` | `PSAdequacy`（PS-II-B；任务中的「PA」按此理解，仓库没有 `PA` 前缀文件） | 必然像与可能像 | `Box pi S` 就是原像关系的 `WLP`（`box_wlp`） | 形式连接（PS89） |
| `BoxW`、`box_vacuous`、`box_dia_img` | `PSRealize`（PS-II-C） | 限制到可实现集合的必然像；像外空真；像内必然推出可能 | 受限关系的 `WLP`；`box_vacuous` 是 `wlp_disabled` 的实例 | 对照 PS87 |
| `ieq_largest` | `IPRelate` | 使解释不变的最大关系 | 对偶的「最大关系」，不是前置条件 | 未用 |
| `PFLogic.WLPO` | PF | 弱有限全知原理 | 与 WLP 无关，只是名字相近 | 未用 |
| `KeepsOn`、`keeps_iff_all_hops` | `PSCompose` | 对满足前提的所有跳，`KeepsOn W` 必要且充分 | 关系层面的最弱条件就是 `KeepsOn`，等价于 `D ∧ P ⊆ WLP` | `wlp_keepson`（PS89） |
| `Preserve`、`Establish`、`Inherits`、`Established` | `PSH1Defense` | 保证来源 | 都可写成 `WLP` 的包含关系 | PS83、PS89 |

## PS82 定义

关系 `T y x` 的方向沿用 PS-III-C2：`y` 是步后看到的值，`x` 是步前写出的值。`D` 是输入域，`Q` 是后端策略。

| 定义 | 含义 |
| --- | --- |
| `WLP T Q x := ∀y, T y x → Q y` | 最弱自由前置条件：`x` 的每个后继都满足 `Q` |
| `Enabled T x := ∃y, T y x` | `x` 有后继（未被拒绝、未提前关闭） |
| `WP T Q x := Enabled T x ∧ WLP T Q x` | 存在后继且所有后继满足 `Q`。不应直接解释为一般非确定性执行中的完全正确性（PS-F19） |
| `Total D T := ∀x, D x → Enabled T x` | 输入域上每个输入都有关系后继。在前缀语义下空列表也可以是合法后继，所以 `Total` 不等于送达（PS-F19） |
| `dwlp D T Q x := D x → WLP T Q x` | 域内是 `WLP`，域外不加限制 |

用 `WLP` 而不是 `WP`，原因是当前模型允许拒绝、提前关闭与空输出，没有进展保证（PS87）。

## PS83 最弱性充要定理

| 结论 | 名称 |
| --- | --- |
| `Preserve D T P Q ⇔ ∀x, D x → P x → WLP T Q x` | `preserve_iff_wlp` |
| `Establish D T Q ⇔ ∀x, D x → WLP T Q x` | `establish_iff_wlp` |
| `WLP T Q` 本身充分：`Preserve D T (WLP T Q) Q` | `wlp_sufficient` |

## PS84 最弱性与唯一性

| 结论 | 名称 | 说明 |
| --- | --- | --- |
| `dwlp D T Q` 是充分前置条件中最大的一个（`ILCore.greatest`） | `wlp_greatest` | 复用 IL 的序论定义 |
| 充分前置条件对任意并封闭 | `preserve_union_closed` | 所以极大即最大（`ILCore.maximal_greatest`） |
| 任何极大的充分前置条件处处等价于 `dwlp` | `weakest_unique` | 处处等价，不只在 `D` 上 |
| 在 `D` 上等价于 `WLP` | `weakest_on_domain` | — |

唯一性依赖并封闭。IL 与 `BestApprox` 中有没有并封闭时极大不唯一的见证，这里不发生。`D` 外的输入不受任何限制，所以最弱条件在 `D` 外恒真，按逻辑等价唯一。

## PS85 单调性

| 变化 | 方向 | 名称 | 严格性 |
| --- | --- | --- | --- |
| 目标策略变弱 `Q ⊆ Q'` | `WLP T Q ⊆ WLP T Q'` | `wlp_mono_Q` | — |
| 行为关系变小 `I ⊆ T` | `WLP T Q ⊆ WLP I Q`（反单调） | `wlp_anti_T` | 严格：`wlp_anti_strict` |
| 输入域变小 `D' ⊆ D` | `dwlp D ⊆ dwlp D'` | `dwlp_dom_anti` | — |
| 合取 | `WLP (Q1 ∧ Q2) = WLP Q1 ∧ WLP Q2` | `wlp_and` | — |
| 析取 | `WLP Q1 ∨ WLP Q2 ⊆ WLP (Q1 ∨ Q2)` | `wlp_or` | 反向不成立：`wlp_or_strict` |
| 恒假目标 | `WLP T False x ⇔ ¬Enabled T x` | `wlp_false_iff` | — |

**合同与实现。** 如果实现行为 `I ⊆ T`，抽象合同 `T` 的最弱条件不弱于实现的最弱条件（`wlp_anti_T`）。所以抽象合同可能比具体实现要求更强的输入限制。`contract_stronger_than_impl` 是一个实例：原样转发 `FExact` 包含在 `FNorm (fun _ => [])` 之内，「值为 `[a]`」对前者在 `[a]` 上成立，对后者不成立。这与 PS-II 的翻译方向一致：安全性质沿更弱的合同迁移，这里是前置条件沿更细的行为关系变弱。

## PS86 关系复合

| 结论 | 名称 |
| --- | --- |
| `WLP (comp T2 T1) Q = WLP T1 (WLP T2 Q)`（`T1` 在先） | `wlp_comp` |
| 有限链 `rchain Ts`（与 `PSH1Field.tcomp` 相同，`tcomp_rchain`）：`WLP (rchain Ts) Q = wlps Ts Q`，即从末端策略逐跳向前求 `WLP` | `wlp_rchain`、`wlp_eq` |
| `Preserve D (rchain Ts) P Q ⇔ ∀x, D x → P x → wlps Ts Q x` | `chain_preserve_iff` |

于是可以从末端希望获得的保证出发，逐层得到每一跳之前需要的条件。

## PS87 非空性与进展

| 结论 | 名称 | 含义 |
| --- | --- | --- |
| 无后继时 `WLP` 自动成立 | `wlp_disabled`；见证 `wlp_vacuous_witness` | 部分正确性不说明请求被处理 |
| `WP T Q x ⇒ ∃y, T y x ∧ Q y` | `wp_some` | — |
| `Total D T` 且 `Preserve` ⇒ 域内满足 `P` 的每个输入都有满足 `Q` 的后继 | `total_preserve` | 进展需要单独的 `Total` |
| `Enabled (comp T2 T1) x ⇔ ∃y, T1 y x ∧ Enabled T2 y` | `enabled_comp_iff` | — |
| `WP T1 (WP T2 Q) ⇒ WP (comp T2 T1) Q` | `wp_comp` | 只是充分 |
| 反向不成立：复合经一条分支可达，另一分支卡住 | `wp_comp_strict` | `WP` 不像 `WLP` 那样精确复合 |
| 什么都不交付的跳满足一切 `Integ` 与 `PolicyPres` | `empty_hop_policy` | HTTP 前缀语义是自由的（liberal）：PS-III 的系统保证都是 `WLP` 型 |

**PS-F19。** 下面五个性质要严格区分，数学定义保持不变：

| 性质 | 含义 | 本阶段 |
| --- | --- | --- |
| `Enabled` | 存在关系后继 | 已定义 |
| `Total` | 域内每个输入都有关系后继；后继可以是空列表 | 已定义 |
| 非空交付 | 非空输入至少交付一条消息 | 未定义 |
| 完整交付 | 每条输入消息都得到对应交付 | 未定义；PS-III-D2 以 `length (h xs) = length xs` 陈述（`PSStream.complete_iff`） |
| 活性 | 执行最终取得进展 | 不在模型内 |

`WLP` 不要求有后继；`Enabled ∧ WLP` 要求这一个输入有满足 `Q` 的关系后继；`Total` 要求域内每个输入都有关系后继。当关系的对象是消息流时，这个后继可能是空列表，所以三者都不推出送达。「所有请求都送达」在 PS-III 中仍是 `UNKNOWN`（PS-III-C1 PS70）。

## PS88 四类字段合同

| 合同 | `WLP` | 名称 |
| --- | --- | --- |
| `FExact` | `Q x` | `wlp_exact` |
| `FNorm N` | `∀y, map N y = map N x → Q y`；若 `Q` 只依赖 `map N`，就是 `Q x`（`wlp_norm_inv`）；否则可严格强于 `Q x`（`wlp_norm_strict`） | `wlp_norm` |
| `FRewrite f` | `Q (f x)` | `wlp_rewrite` |
| `FFree` | `∀y, Q y`（与 `x` 无关） | `wlp_free` |
| PS-III-C2 的 Host 中继链 | `Q (map (gcomp gs) x)` | `wlp_host_chain` |

固定重写 `f = fun _ => c` 时 `WLP = Q c`，与输入无关，这就是 PS-III-C2 中「建立」的来源。`FFree` 的 `WLP` 也与输入无关，但只有普遍成立的 `Q` 才不是恒假。

## PS89 与既有策略理论的连接

| 结论 | 名称 |
| --- | --- |
| `KeepsOn D P Q T ⇔ D ∧ P ⊆ WLP T Q` | `wlp_keepson` |
| `Established ⇔ D ⊆ WLP T Q`，且域内有一个输入有后继 | `established_wlp` |
| `Inherits` ⇒ `D ∧ P ⊆ WLP`，且域内有一个不在 `WLP` 中的输入，它不满足 `P` | `inherits_wlp` |
| `PSAdequacy.Box pi S = WLP (fun u b => pi u = b) S` | `box_wlp` |
| 消息层：前端检查端到端字段合同的 `WLP`，字段策略沿有限链保持 | `field_wlp_policy` |
| Host 链、末端 nginx 函数模型读方：前端策略 `Q ∘ map (gcomp gs)` 充分 | `host_wlp_policy` |

`field_wlp_policy` 与 `host_wlp_policy` 只证明充分。它们最弱的含义是相对于合同关系的：只凭合同能推出的前端条件都包含在其中（`wlp_greatest`）。对具体的跳，消息层的必要性没有实例化：`PSCompose.keeps_iff_all_hops` 给出「对所有满足 `Integ` 的跳都成立」时 `KeepsOn` 必要，它的证明用到输入类型的可判定相等，这只是该证明的构造方式。`qwrite` 含函数字段 `qw_hx : nat → bytes`，要求它的相等可判定是不必要且困难的义务（PS-F20）。PS-III-D2 改走另一条路：字段策略用 `list bytes` 观察，确定性组件直接用函数输出定义前置条件，消息流用 `PolicyPres` 的原始量词，不引入函数外延性或经典公理（[`ps-v10.md`](ps-v10.md)）。

## PS90 第一阶段总结

**最弱条件定理。** 在输入域 `D` 上，充分前置条件恰是包含于 `dwlp D T Q` 的谓词（`preserve_iff_wlp`）。`dwlp` 是其中最大的一个，按逻辑等价唯一（`wlp_greatest`、`weakest_unique`）。它沿关系复合精确地逐跳向前计算（`wlp_comp`、`wlp_rchain`），对目标单调，对行为关系反单调。

**三项区分。**

| 区分 | 本阶段 | 状态 |
| --- | --- | --- |
| 所有数学谓词中的最弱条件 | `dwlp`，已刻画 | 已证 |
| 给定合同语言（配置语言、字段校验器、策略表达式）中可表达的最弱条件 | 未处理；例如 Host 链的 `Q ∘ map (gcomp gs)` 能否由某个前端校验器表达 | `UNKNOWN`（PS-III-D2） |
| 已证明某个具体组件可以实施的条件 | 未处理 | `UNKNOWN`（PS-III-D2） |
| 空真 | `WLP` 与 `Enabled`、`WP`、`Total` 分开；HTTP 前缀语义是自由的；`Total` 不等于送达（PS-F19） | 已证 |
| 合同关系与具体实现 | `I ⊆ T ⇒ WLP T ⊆ WLP I`，可以严格 | 已证 |

**尚未解决的实例化义务。**

| 编号 | 义务 | 状态 |
| --- | --- | --- |
| PS-Open-14 | 消息层最弱性：在 HTTP 字段链上给出最弱条件（不经由 `qwrite` 的可判定相等，PS-F20） | `UNKNOWN`；PS-III-D2 在消息流层解决，见 [`ps-v10.md`](ps-v10.md) |
| PS-Open-15 | 合同语言中可表达的最弱条件，以及具体前端组件可实施的条件 | `UNKNOWN`，PS-III-D2 |
| PS-Open-16 | HTTP 链的非空交付、完整交付与活性（与 `Total` 不同，PS-F19） | `UNKNOWN`（与 PS70 相同） |
| PS-Open-09 | 防御合同的最弱形式 | **关系层面解决**：最弱合同是 `dwlp`；具体 HTTP 防御合同的最弱性评价留给 PS-III-D2 |

无法建立的保证保持 `UNKNOWN`，不解释为系统不安全。本阶段没有新增攻击实例。
