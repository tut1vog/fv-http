# PS-III-D2：消息流最弱前置条件（PS91–PS100）

PS-III-D1 在关系层面给出了最弱充分前置条件 `WLP`。PS-III 的跳是消息流上的函数 `list M → list N`，只保证交付前缀。PS-III-D2 直接在消息流上陈述前置条件，并回答流上才出现的问题：最弱的流条件能否表示为逐条请求独立检查的策略？

全部结论不需要消息类型的可判定相等，不用函数外延性或经典公理（PS-F20）。

| 文件 | 内容 |
| --- | --- |
| `theories/PSStream.v`（新） | PS91–PS99：`StreamPre` 与 `PolicyPres`；流级最弱条件及唯一性；`Integ` 与关系 `WLP` 的连接；逐消息可分解性的充要条件（全域与 `Forall W` 域）；完整交付与前缀交付；Host 链实例；三种表达类 |

计数（`scripts/check-ps.sh` 的规则）：`PSStream` <!-- ps-count: PSStream = 28 --> 28 条，本阶段新增 28 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream = 439 --> 439 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数。PS-II 冻结定义与陈述、此前各阶段的 PS 文件都没有改动。

## PS-F19、PS-F20 修正

- **PS-F19：** `Total` 与「所有请求送达」不能等同。`ps-v9.md` 的 PS82、PS87、PS90 与 PS-Open-16 改为区分以下五个性质：
  - `Enabled`：存在关系后继。
  - `Total`：域内每个输入都有关系后继，后继可以是空列表。
  - 非空交付。
  - 完整交付。
  - 活性。

  `WP := Enabled ∧ WLP` 不解释为一般非确定性执行中的完全正确性。数学定义保持不变，入口文档的局限行已同步。
- **PS-F20：** 下一步不以 `qwrite` 的可判定相等为前提。`qwrite` 含函数字段 `qw_hx`；`keeps_iff_all_hops` 用到可判定相等，只是该证明的构造方式。本阶段的替代做法：
  - 字段策略用 `list bytes` 观察。
  - 确定性组件直接用函数输出定义前置条件（`StreamPre`）。
  - 消息流用 `PolicyPres` 的原始量词。

  `ps-v9.md` 的 PS89 与 PS-Open-14 已改。

## PS91 消息流前置条件

`StreamPre h Q xs := Forall Q (h xs)`：跳 `h` 在输入流 `xs` 上交付的每条消息都满足 `Q`。

| 结论 | 名称 |
| --- | --- |
| `PolicyPres W P Q h ⇔ ∀xs, Forall W xs → Forall P xs → StreamPre h Q xs` | `policypres_iff_streampre` |

## PS92 流级最弱性

`spre W h Q xs := Forall W xs → StreamPre h Q xs`。流谓词 `S` 充分（`SSuff`）指 `∀xs, Forall W xs → S xs → StreamPre h Q xs`。

| 结论 | 名称 |
| --- | --- |
| `spre` 是最大的充分流谓词（`ILCore.greatest`） | `spre_greatest` |
| 充分流谓词对任意并封闭；极大的充分流谓词处处等价于 `spre` | `ssuff_union_closed`、`spre_unique` |
| 逐消息前端策略 `P` 充分 ⇔ `Forall P ⊆ spre` | `policypres_iff_forall_spre` |

充分性来自 `spre_greatest` 的第一个分量。必要性：任何充分的流谓词都包含在 `spre` 中，所以 `PolicyPres` 成立时 `Forall P` 也包含在其中。最大性与唯一性：见上表。这里不对输入策略的表达形式做任何限制。

## PS93 关系层与流层的连接

| 结论 | 名称 | 方向 |
| --- | --- | --- |
| `Integ W R h`、`Forall W xs`、`Forall (WLP R Q) xs` ⇒ `StreamPre h Q xs` | `integ_streampre` | 只充分 |

关系 `WLP` 逐消息检查，给出流级的充分条件。它一般不是流级最弱条件，原因在 PS97。

## PS94、PS95 逐消息可分解性

`Decomp S := ∃P, ∀xs, S xs ⇔ Forall P xs`；输入域版本 `DecompOn W S := ∃P, ∀xs, Forall W xs → (S xs ⇔ Forall P xs)`。

| 结论 | 名称 |
| --- | --- |
| `Decomp S ⇔ S [] ∧ ∀xs ys, S (xs ++ ys) ⇔ S xs ∧ S ys` | `decomp_iff` |
| `DecompOn W S ⇔ S [] ∧ ∀xs ys ∈ Forall W, S (xs ++ ys) ⇔ S xs ∧ S ys` | `decomp_on_iff` |
| `DecompOn True = Decomp` | `decomp_on_true` |
| 只有拼接条件不够（恒假谓词满足拼接条件但不可分解） | `decomp_needs_nil` |
| 只有空列表条件不够（`length ≤ 1`） | `decomp_needs_app` |

两条证明都取 `P x := S [x]`，构造性的，不需要可判定性。输入域 `Forall W` 对拼接及其两部分封闭，这就是限制到输入域时所需的闭合条件。

## PS96 完整交付

| 结论 | 名称 |
| --- | --- |
| `StreamPre (map f) Q xs ⇔ Forall (Q ∘ f) xs` | `streampre_map` |
| `PolicyPres W P Q (map f) ⇔ ∀x, W x → P x → Q (f x)` | `policypres_map_iff` |
| 逐消息完整交付时流条件可分解 | `map_decomp` |
| 前缀完整性对函数图（`R y x ⇒ p y = f x`）且交付长度等于输入长度：`StreamPre h (Q ∘ p) xs ⇔ Forall (Q ∘ f) xs` | `complete_iff` |

完整交付下，流级最弱条件就是逐消息的 `WLP`：在函数图关系上，`WLP (graph f) Q = Q ∘ f`。

## PS97 前缀交付

| 结论 | 名称 | 保留的方向 |
| --- | --- | --- |
| 前缀完整性对函数图：存在 `k ≤ length xs`，`map p (h xs) = map f (firstn k xs)` | `integ_graph_prefix` | — |
| 于是 `StreamPre h (Q ∘ p) xs ⇔ Forall (Q ∘ f) (firstn k xs)`，`k` 依赖 `xs` | `streampre_prefix_iff` | 精确，但只在交付的前缀上 |
| 只交付第一条消息的跳满足前缀完整性，它的流条件不可分解 | `first1_integ`、`prefix_not_decomp` | 流级最弱条件一般不是逐消息策略 |
| 不交付的跳满足前缀完整性，逐消息条件对它不必要 | `prefix_not_necessary` | 逐消息 `Forall (Q ∘ f)` 只充分 |

只有前缀保证时：逐消息条件 ⇒ 流条件保留（`integ_streampre`）；流条件 ⇒ 逐消息条件一般不成立，只对已交付的前缀成立。最弱的流条件由交付长度决定，而交付长度不能逐消息检查。

## PS98 Host 策略实例化

`host_hop hops lim fuel`：PS-III-C2 的 Host 中继链加末端 nginx 函数模型读方。`host_hop_integ`：`HopsOk` 下它对端到端关系 `E2E` 满足前缀完整性，后者在 Host 投影上是函数图 `svals = map (gcomp gs) ∘ fval`。

| 结论 | 名称 |
| --- | --- |
| 存在 `k`：`StreamPre (Q ∘ svals host) ws ⇔ Forall (Q ∘ map (gcomp gs) ∘ fval host) (firstn k ws)` | `host_stream_pre` |
| 完整交付时：`⇔ Forall (Q ∘ map (gcomp gs) ∘ fval host) ws` | `host_stream_complete` |
| PS-III-C2 的两个实例在 `[wq b]` 上完整交付（长度 1）；配置链满足「Host 为 `a`」，转发链不满足 | `host_stream_instances` |

于是在完整交付的流上，Host 链的流级最弱条件恰是逐消息 Host 策略 `Q ∘ map (gcomp gs)`。转发时 `gcomp gs = id`，就是 `Q` 本身；配置时是 `Q [hv]`，与输入无关。在只有前缀交付的流上，它是已交付前缀上的这一策略。

## PS99 合同表达范围

| 表达类 | 定义 | 与上一类的关系 |
| --- | --- | --- |
| 任意流谓词 | `list qwrite → Prop` | 包含 `spre` |
| 逐消息谓词 | `Forall P`，`P : qwrite → Prop` | 严格性只在 bool 载体上证明：`prefix_not_decomp` 给出 bool 流上不可分解的流条件；HTTP 载体 `qwrite` 上的对应见证没有单独给出 |
| 字段策略 | `FieldExpr n P := ∃Pf, ∀w, P w ⇔ Pf (fval n w)` | 在 HTTP 载体 `qwrite` 上是逐消息谓词的真子类：方法策略不是 Host 字段策略（`method_not_field_expr`）；字段策略的流提升可分解（`field_expr_decomp`） |
| 配置语言 | 某个代理的配置或校验器能表达的条件 | 未形式化；`UNKNOWN` |

Host 链的条件 `Q ∘ map (gcomp gs) ∘ fval host` 是 Host 字段策略（`host_pre_field_expr`）。它能否由某个真实配置语言表达不在模型内。

**载体（PS-F22）。** 两个严格性见证用的载体不同：`prefix_not_decomp` 在 bool 消息流上，`method_not_field_expr` 在 HTTP 请求类型 `qwrite` 上。它们分别支持各自载体上的严格性，不构成同一 HTTP 载体上整条严格包含链的证明。

**PS-F21。** `host_pre_field_expr` 证明的是单消息谓词 `P w := Q (map (gcomp gs) (fval host w))` 可由 Host 字段表达。完整的前缀条件是 `Forall P (firstn k ws)`，其中 `k` 可以依赖整个输入流。已证的是：已交付前缀上的单消息谓词可由 Host 字段表达；完整交付时，整个流条件等价于逐消息 Host 校验（`host_stream_complete`）。一般前缀交付时，整个流条件能否逐消息分解需要另外证明。

**PS-F22。** 不可分解与不存在最弱逐消息策略是两回事。`prefix_not_decomp` 证明不存在 `P` 使 `S xs ⇔ Forall P xs`，但仍可能存在最大的逐消息充分策略 `P*`（`Forall P* xs ⇒ S xs`，且对所有这样的 `P` 有 `P ⊆ P*`）。三个问题的状态：

| 问题 | 状态 |
| --- | --- |
| 是否存在最弱流谓词 | 已证（`spre_greatest`） |
| 最弱流谓词能否精确逐消息表达 | 已建立充要条件（`decomp_iff`、`decomp_on_iff`） |
| 不可精确表达时，是否存在最大的逐消息充分策略 | 未一般性解决，登记为 PS-Open-18 |

## PS100 最弱性评价矩阵

| 层次 | 最弱条件 | 充分 | 必要 | 最大与唯一 | 逐消息可表达 | 非空 | 证据边界 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 关系层 | `dwlp D T Q`（PS-III-D1） | `wlp_sufficient` | 对合同关系：`preserve_iff_wlp` | `wlp_greatest`、`weakest_unique` | 逐值的 | `WLP` 空真；`Enabled`、`Total` 分开 | 抽象关系；对实现 `I ⊆ T` 只是充分（`wlp_anti_T`） |
| 流层，任意确定性跳 | `spre W h Q` | `spre_greatest` | `policypres_iff_forall_spre` | `spre_greatest`、`spre_unique` | 当且仅当 `S []` 与拼接条件（`decomp_on_iff`）；一般不可（`prefix_not_decomp`，bool 载体）；不可精确表达时是否有最大的逐消息充分策略未解决（PS-Open-18） | 不交付的跳满足一切（`empty_hop_policy`） | 不需可判定相等 |
| 流层，完整逐消息交付 | `Forall (Q ∘ f)` | `streampre_map`、`complete_iff` | 同左 | 同上 | 可（`map_decomp`） | 依赖完整交付前提 | 前提为 `length (h xs) = length xs` |
| 流层，只有前缀交付 | 已交付前缀上的 `Forall (Q ∘ f)` | `integ_streampre` | 只对前缀（`streampre_prefix_iff`） | — | 一般不可 | 逐消息条件不必要（`prefix_not_necessary`） | 前缀长度依赖输入 |
| Host 链（nginx 函数模型末端） | 前缀上 `Forall (Q ∘ map (gcomp gs) ∘ fval host)` | `host_wlp_policy`、`host_stream_pre` | 前缀上 | — | 已交付前缀上的单消息谓词是 Host 字段策略（`host_pre_field_expr`）；完整交付时整个流条件等价于逐消息 Host 校验（`host_stream_complete`）；一般前缀交付时整个流条件的逐消息可分解性未证（PS-F21） | 两个实例完整交付（`host_stream_instances`） | `HopsOk`、`WH`；函数模型 |
| 配置语言层 | — | — | — | — | — | — | `UNKNOWN`（PS-Open-15） |

**开放问题。**

| 编号 | 问题 | 状态 |
| --- | --- | --- |
| PS-Open-14 | 消息层最弱性 | **流层解决**：`spre` 是最弱且唯一的流条件。完整交付时等于逐消息 `WLP`；只有前缀交付时只在已交付前缀上精确 |
| PS-Open-15 | 合同语言中可表达、具体组件可实施的最弱条件 | `UNKNOWN`，作为独立开放问题保留 |
| PS-Open-16 | 非空交付、完整交付与活性 | `UNKNOWN`；本阶段只在以完整交付为前提的定理中使用它 |
| PS-Open-17 | HTTP 链在哪些输入上完整交付（`length (h ws) = length ws`） | 只有两个具体实例（`host_stream_instances`）；一般条件 `UNKNOWN` |
| PS-Open-18 | 流条件不可精确逐消息表达时，是否存在最大的逐消息充分策略（PS-F22） | `UNKNOWN`；不在 PS-III 内展开 |

无法建立的保证保持 `UNKNOWN`，不解释为系统不安全。本阶段没有新增攻击或负面实例；`prefix_not_decomp`、`prefix_not_necessary` 是抽象类型上的数学见证，不对应任何真实组件。
