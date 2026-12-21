# PS-III-C2：防御策略评价（PS71–PS80）

PS-III-C1 回答了字段策略在什么合同下沿中继链保持。PS-III-C2 进一步回答后端得到的保证来自哪里：是从前端校验继承来的，还是由中间某一步（例如配置的 Host 重写）自己建立的，以及这一判断在什么输入域上成立。评价对象是 K17（前端校验与规范化）中可以严格陈述的部分。本阶段只评价已有的防御合同和正面保证，不构造攻击实例。

| 文件 | 内容 |
| --- | --- |
| `theories/PSH1Defense.v`（新） | PS72–PS79：`Preserve`、`Establish` 与保证来源；四类字段合同下的继承与建立；消息层的保持与建立；Host 的转发、规范化、配置三种模型；末端为 nginx 函数模型读方的 Host 策略定理；混合认证中继链与非空实例 |

计数（`scripts/check-ps.sh` 的规则）：`PSH1Defense` <!-- ps-count: PSH1Defense = 53 --> 53 条，本阶段新增 53 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense = 369 --> 369 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数。PS-II 冻结定义与陈述、此前各阶段的 PS 文件都没有改动（`PSH1Field` 只被引用）。

本报告的组合结论都是充分条件。逐条标明「⇔」的结论是在所写前提（输入域、策略可满足、域非空）下的等价，不是无条件的等价。

## PS-F15、PS-F16 修正

- **PS-F15。** 固定 Host 重写并不排除策略保持。`PSH1Field.rewrite_keeps_iff` 给出 `VKeeps (FRewrite f) P P' ⇔ ∀x, P x ⇒ P' (f x)`；对固定值 `h`、`P` 可满足时化为 `P' [h]`。改后的表述：固定 Host 重写不保证原始 Host 值保持。若后端策略对配置的 Host 成立，则可以获得相应的策略保证，该保证可能独立于前端校验。本阶段 PS75、PS76 把「策略成立」与「策略成立依赖前端校验」分开证明（`const_independent`、`const_not_inherits`）。`ps-v7.md` 的 PS64、PS70 与 README 入口已改。
- **PS-F16。** `FFree` 是推理时使用的合同，不是对具体写方的刻画。改后的表述：仅使用 `FFree` 合同进行推理时，在前端策略可满足的条件下，只能保证普遍成立的后端策略。具体写方是否满足更强的字段合同，需要独立证明。`fk_comp_free` 只证明复合关系蕴含 `FFree`，不是等价。`free_refine` 给出一个落在 `FFree` 之内、却能保持非平凡策略的关系（`FExact`）。`ps-v7.md` 的 PS64、PS70、入口文档的局限与定理行已改。

## PS71 K17 的拆分

| K17 成分 | 形式对象 | 位置 | 保证来源（PS72） |
| --- | --- | --- | --- |
| 前端校验 | 前端策略 `P`：转发的每条请求满足 `P`（`PSCompose.PolicyPres` 的前提 `Forall P`，即 `PSCompose.FrontContract`） | 前端 | 继承：后端保证依赖 `P` |
| 规范化 | 中继写出 `N` 作用后的值：`FRewrite (map N)`（`rw_hk N`）；读方只在 `N` 下保持：`FNorm N`（`PSH1Field.spec_reader_norm`） | 中继或末端读方 | 规范形本身由中继建立；对规范化后值的策略是继承 |
| 配置重写 | 中继写出配置值：`FRewrite (fun _ => [hv])`（`rw_hk (fun _ => hv)` = `rw_hset hv`） | 中继 | 建立：配置值满足后端策略即可，不依赖前端校验 |

K17 中的其他防御（拒绝带体的 GET/HEAD/OPTIONS、Host 以外字段的逐跳校验）不在本阶段，仍为 `UNKNOWN` 或沿用 PS-II、PS-III-A 的评价。

## PS72、PS73 保证来源与输入域受限的策略合同

关系 `T y x` 表示「步前写出 `x` 时，步后可能看到 `y`」；`D` 是显式的输入域。

| 定义 | 含义 |
| --- | --- |
| `Preserve D T P Q := ∀x y, D x → T y x → P x → Q y` | 保持：前端策略 `P` 推出后端策略 `Q`。与 `PSCompose.KeepsOn D P Q T` 等价（`preserve_keepson`） |
| `Establish D T Q := ∀x y, D x → T y x → Q y` | 建立：不需要前端策略 |
| `NonVac D T P := ∃x y, D x ∧ P x ∧ T y x` | 非空：域内有满足前端策略且有后继的输入 |
| `Dependent D T Q := ∃x y, D x ∧ T y x ∧ ¬Q y` | 关系层面的依赖：关系允许域内某输入的后继违反 `Q` |
| `Established D T Q := Establish D T Q ∧ NonVac D T True` | 来源一：由这一步建立（非空） |
| `Inherits D T P Q := Preserve D T P Q ∧ NonVac D T P ∧ Dependent D T Q` | 来源二：从前端策略继承（非空，且不能去掉前端策略） |
| 条件保证 | 在额外前提（写出类 `WH`、读方 `HostSeen`、`GOk g`）下的 `Preserve` 或 `Establish`；这些前提就是本阶段定理的假设 |
| 未知 | 没有定理；保持 `UNKNOWN`，不解释为不安全 |

| 结论 | 名称 | 类型 |
| --- | --- | --- |
| `Establish ⇒ Preserve`（任意 `P`） | `establish_preserve` | 充分 |
| `Establish D T Q ⇔ Preserve D T True Q`：独立于前端校验就是从平凡策略保持 | `establish_iff_preserve_true` | 等价 |
| `Preserve D T P Q ⇔ Establish (D ∧ P) T Q`：前端策略可看作更窄的输入域 | `preserve_as_domain` | 等价 |
| 输入域变窄、关系变小都保持 `Preserve` | `preserve_dom_mono`、`preserve_rel_mono` | 单调 |
| `Dependent ⇒ ¬Establish`；`Inherits ⇒ ¬Established` | `dependent_not_establish`、`inherits_not_established` | 互斥 |
| 空域上任何 `Preserve`、`Establish` 都成立 | `preserve_vacuous` | 说明非空条件必要 |

`Preserve ⇏ Establish`：`exact_inherits`（PS74）给出 `Inherits`，从而 `¬Establish`。反方向 `¬Establish ⇒ Dependent` 需要经典逻辑，本阶段不证明、不使用。

`Dependent` 是关系允许的行为，不是具体组件的实际行为。某个具体组件是否真的产生违反 `Q` 的输出，需要单独的组件级见证（PS76 的 `fwd_depends`）。

## PS74 原样与规范化下的继承

| 结论 | 名称 | 前提 |
| --- | --- | --- |
| `FExact` 保持任意 `P` | `exact_preserve` | — |
| `FExact` 建立 `Q` ⇔ 域内每个值已满足 `Q` | `exact_establish_iff` | — |
| `FExact` 下 `P` 是继承来的 | `exact_inherits` | 域内有一个满足 `P` 的值和一个不满足 `P` 的值 |
| `FNorm N` 保持 `Q ∘ map N` | `norm_preserve` | — |
| `FNorm N` 建立 `Q ∘ map N` ⇔ 域内每个值已满足 | `norm_establish_iff` | — |
| 幂等 `N` 的规范化步 `FRewrite (map N)` 是一个 `FNorm N` 步 | `rewrite_norm` | `N` 幂等 |
| 规范化步建立「看到的值已是规范形」 | `normalize_establish` | `N` 幂等 |

原样转发时，后端策略要么由输入域（写出类）本身保证，要么来自前端校验；中继本身不建立任何新策略。`FNorm N` 只说明前后在 `N` 下相同，不说明看到的值是规范形；规范形需要中继真正执行规范化（`FRewrite (map N)`）。

## PS75 固定重写独立建立后端策略

| 结论 | 名称 | 前提 |
| --- | --- | --- |
| `Preserve D (FRewrite f) P Q ⇔ ∀x, D x → P x → Q (f x)` | `rewrite_preserve_iff` | — |
| `Establish D (FRewrite f) Q ⇔ ∀x, D x → Q (f x)` | `rewrite_establish_iff` | — |
| 固定值 `c`：`Establish ⇔ Q c` | `const_establish_iff` | 域非空 |
| 固定值 `c`：`Preserve ⇔ Q c` | `const_preserve_iff` | 前端策略在域上可满足 |
| 固定重写下非空的保持就是建立：保证不依赖前端校验 | `const_independent` | 同上 |
| 固定重写下不存在继承 | `const_not_inherits` | — |

域为空时两条等价都失效（`preserve_vacuous`），所以非空条件不能省。

**只用 `FFree` 推理（PS-F16）。**

| 结论 | 名称 | 前提 |
| --- | --- | --- |
| `Establish D FFree Q ⇔ ∀y, Q y` | `free_establish_iff` | 域非空 |
| `Preserve D FFree P Q ⇔ ∀y, Q y` | `free_preserve_iff` | 前端策略在域上可满足 |
| `FFree` 下不存在继承 | `free_not_inherits` | — |
| `FExact ⊆ FFree`，但 `FExact` 保持「值为 `[a]`」而 `FFree` 不保持 | `free_refine` | — |

这些是关于合同的结论。一个写方满足 `FFree` 不妨碍它同时满足更强的合同；具体写方的字段合同需要独立证明。

## PS76 校验依赖：消息层

`Dn W n x := ∃w, W w ∧ fval n w = x`：字段 `n` 在写出类 `W` 上可能取的值。

| 结论 | 名称 | 前提 |
| --- | --- | --- |
| 复合合同在 `Dn W n` 上 `Preserve P Q` ⇒ 字段策略沿有限链保持 | `field_preserve` | `FChainOK`、末端读方忠实且有 `RContract`（与 `PSH1Field.field_policy` 相同，但只要求输入域上的 `Preserve`） |
| 复合合同在 `Dn W n` 上 `Establish Q` ⇒ 任意 `W` 中的请求流，末端读到的每条请求满足 `Q` | `field_establish` | 同上；不需要前端策略 |

组件级依赖见证 `fwd_depends`：nginx 函数模型中继转发 Host（`g = id`），末端为 nginx 读方。前提成立；在前端校验「Host 为 `a`」时后端策略「Host 为 `a`」成立；去掉前端校验，Host 为 `b` 的请求经过这个具体中继后，后端读到 `[b]`，后端策略不成立。所以对这个具体组件与这一条策略（「Host 为 `a`」，单个 nginx 函数模型转发中继 `fbe_ngx 4096`、fuel 2，末端 `fbe_ngx 4096`），后端保证依赖指定的输入策略假设，而不只是关系允许违反。不推广到任意 Host 策略或任意组件。这是模型中的正面评价见证，不是攻击实例。

**PS-F17。** `fwd_depends` 比较的是 `PolicyPres W P Q h` 与 `¬PolicyPres W True Q h`，证明的是指定的输入策略假设不能直接删除；它没有证明必须由某个特定的前端安全组件执行校验。输入策略也可能由其他上游合同、可信生成器或部署约束保证。统一表述为：在当前模型及输入域下，后端保证依赖指定的输入策略假设。由哪个组件建立该输入策略，需要独立的实现或部署证据。本报告中「依赖前端校验」都按这一表述理解。

## PS77 Host 的三种模型

一个写方覆盖三种模型：`rw_hk g` 用 nginx 函数模型写方 `ngx_fwd` 写出 Host `g (rhost v)`。`g = id` 时就是 PS-III-C1 的 `rw_hfwd`（`rw_hk_fwd`），`g = fun _ => hv` 时就是 `rw_hset hv`（`rw_hk_set`），其他 `g` 是规范化。`GOk g`：`g` 把可写的 Host 值映到可写的 Host 值（`gok_id`、`gok_const`、`gok_sq`）。

`hk_ok`：读方在 `qw_ok_ctl` 上忠实、`HostSeen`、`GOk g` 时，`hk_relay` 满足三条义务，Host 合同为 `FRewrite (map g)`。

| 模型 | 合同 | 后端保证 | 来源 | 名称 |
| --- | --- | --- | --- | --- |
| 转发 Host | `FRewrite (map id)` | 任意 Host 策略 `P` 保持 | 继承；对具体 nginx 中继有组件级依赖见证 | `host_forward_preserve`、`fwd_depends` |
| 规范化 Host | `FRewrite (map N)` | 看到的 Host 是规范形 | 建立（`N` 幂等） | `host_normalize_establish` |
| 规范化 Host | 同上 | 前端 `Q (map N ·)` ⇒ 后端 `Q` | 继承 | `host_normalize_preserve` |
| 配置 Host | `FRewrite (fun _ => [hv])` | 任意 `Q [hv]` 成立的策略 | 建立，不需要前端策略 | `host_config_establish` |

规范化的实例只有 `N = sq`（`sq_host`：对合法 Host 值它是恒等的）。在 `WH` 上它不改变 Host，所以这个实例没有给出新的规范化防御；大小写折叠等非平凡规范化是否保持可写性没有证明，为 `UNKNOWN`。

## PS78 末端为 nginx 函数模型读方的 Host 策略定理

`HopsOk hops`：每一跳的读方在 `qw_ok_ctl` 上忠实、`HostSeen`，且 `GOk g`。链的 Host 函数 `gcomp`（第一跳先作用）；`tcomp_rewrites`：各跳合同的复合恰是 `FRewrite (map (gcomp gs))`。nginx 读方对名字 `host` 是 `FExact`（`alnum_host`、`PSH1Field.ngx_reader_exact`）。

| 结论 | 名称 | 前提 |
| --- | --- | --- |
| `Preserve (Dn WH host) (FRewrite (map (gcomp gs))) P Q` ⇒ 末端 nginx 读方上 Host 策略保持 | `host_ngx_preserve` | `HopsOk` |
| `Establish ...` ⇒ 任意 `WH` 请求流，末端读到的 Host 满足 `Q` | `host_ngx_establish` | `HopsOk` |

这补上了 PS70 中「末端为 nginx 读方时的 Host 策略推论未单独陈述」一项。

## PS79 混合认证中继链

| 结论 | 名称 | 前提 |
| --- | --- | --- |
| 最后一跳配置 Host 时，前面任意认证中继，末端 nginx 读方读到的 Host 满足 `Q`，不需要前端策略 | `mixed_last_config` | `HopsOk`；`hv` 合法；`Q [hv]` |
| RFC 中继转发、nginx 中继以 `sq` 规范化：在 `WH` 上复合 Host 函数为恒等，任意 Host 策略保持（继承） | `mixed_fwd_norm_preserve` | — |
| 非空实例：`[RFC strict 读方 + 转发；nginx 读方 + 配置 a]`，前提成立；Host 为 `b`、未经前端校验的请求，末端读到 Host `[a]`，视图为原请求视图 | `mixed_chain_nonempty` | — |
| 同一条链对任意 `WH` 请求流建立「Host 为 `a`」 | `mixed_establish` | — |

## PS80 K17 防御评价矩阵

**防御合同 × 保证来源。** 所有项都在函数模型中、写出类 `WH` 上、单个字段名（Host）上成立；都是充分条件。

| 防御合同 | 策略继承 | 主动建立策略 | 是否依赖前端校验 |
| --- | --- | --- | --- |
| Exact | 条件下成立：任意 `P`（`exact_preserve`、`host_forward_preserve`，末端 nginx 函数模型读方） | 只有输入域本身已满足的策略（`exact_establish_iff`）；中继不建立新策略 | 域内有违反 `P` 的值时依赖输入策略假设（`exact_inherits`）；组件级见证只针对策略「Host 为 `a`」与单个 nginx 转发中继（`fwd_depends`），不推广到任意 Host 策略；由哪个组件建立输入策略需独立证据（PS-F17） |
| Normalized | 条件下成立：`Q ∘ map N`（`norm_preserve`、`host_normalize_preserve`） | 规范化步建立规范形（关系层面 `normalize_establish`；消息层面 `host_normalize_establish`，单个规范化中继、末端为 nginx 函数模型读方，`N` 幂等）；读方 `FNorm` 不建立 | 规范形：不依赖；规范化后值上的其他策略：关系层面由 `rewrite_establish_iff` 刻画，组件级依赖见证未给出 |
| Fixed Rewrite | 条件下成立，且前端策略可满足时等价于 `Q c`（`const_preserve_iff`） | 配置满足策略时成立（`const_establish_iff`；`host_config_establish`：单个配置中继；`mixed_last_config`：配置中继是链上最后一个中继，末端为 nginx 函数模型读方。配置中继之后若还有其他中继，需要另证它们保持配置值） | 不依赖：非空时保持即建立（`const_independent`），不存在继承（`const_not_inherits`） |
| Free | 仅有受限保证：前端策略可满足时只保持普遍成立的策略（`free_preserve_iff`） | 只建立普遍成立的策略（`free_establish_iff`） | 不存在继承（`free_not_inherits`）；这是合同结论，具体写方需独立证明更强合同（`free_refine`） |

**K17 主张评价。**

| 防御主张 | 已证充分条件 | 保证来源 | 适用范围 | 证据等级 |
| --- | --- | --- | --- | --- |
| 前端校验 Host 后，后端 Host 满足同一策略 | 转发中继链 `HopsOk`；Host 函数为恒等（`host_forward_preserve`、`host_ngx_preserve`、`PSH1Field.host_policy_hfwd`） | 继承：依赖输入策略假设；组件级见证只针对「Host 为 `a`」与单个 nginx 转发中继（`fwd_depends`）；由哪个组件建立输入策略需独立证据（PS-F17） | Host；`WH`；末端为 nginx 函数模型读方时任意 Host 策略（`host_forward_preserve`、`host_ngx_preserve`）；末端为 RFC 读方时只有 `sq` 下的策略 `Q ∘ map sq`（`host_policy_hfwd`） | 函数模型中已证 |
| 中间组件规范化 Host 后，后端看到规范形 | `GOk N`、`N` 幂等（`host_normalize_establish`） | 由中继建立 | 单个规范化中继，末端为 nginx 函数模型读方；实例只有 `sq`，在 `WH` 上为恒等 | 函数模型中已证；非平凡规范化 `UNKNOWN` |
| 中间组件配置 Host 后，后端 Host 满足策略 | 配置值合法且满足策略（`host_config_establish`、`mixed_last_config`） | 由中继建立，不依赖输入策略假设 | 配置中继是链上最后一个中继，末端为 nginx 函数模型读方；`WH`。其后若还有中继，需另证它们保持配置值（PS-F18） | 函数模型中已证；非空（`mixed_chain_nonempty`） |
| 配置 Host 保持原始 Host 值 | 无 | — | — | 不成立（不保证原始值；`mixed_chain_nonempty` 中原始 `b` 变为 `a`） |
| 只知写方满足 `FFree` 时的字段策略 | 前端策略可满足 | 只能是普遍成立的策略 | 任何字段 | 合同层面已证；具体写方 `UNKNOWN` |
| Host 以外字段的前端校验与规范化 | — | — | 需要转发客户端字段的写方 | `UNKNOWN`（PS-Open-08） |
| 拒绝带体的 GET/HEAD/OPTIONS 等其他 K17 成分 | 本阶段未评价 | — | — | 沿用此前评价 |

K17 的总体评价不变（G；整体 `OUT_OF_SCOPE`），其中可严格陈述的 Host 校验、规范化与配置重写得到上表的条件评价。

**开放问题。**

| 编号 | 问题 | 状态 |
| --- | --- | --- |
| PS-Open-08 | Host 以外的策略保持 | 部分解决（PS-III-C1）；本阶段未变 |
| PS-Open-09 | 防御合同的最弱形式 | 单步上 `Preserve` 在输入域上的形式就是 `KeepsOn`，其必要性沿用 `PSCompose.keeps_iff_all_hops`；链上的最弱合同仍 `UNKNOWN` |
| PS-Open-12 | 非平凡 Host 规范化（大小写折叠、端口省略等）是否满足 `GOk`，以及与 RFC 9110 Host 比较规则的对应 | `UNKNOWN` |
| PS-Open-13 | 规范化与校验在后端读方（而非中继）上的组件级依赖见证 | `UNKNOWN` |

无法建立的保证保持 `UNKNOWN`，不解释为系统不安全。本阶段没有新增攻击实例，`fwd_depends` 与 `mixed_chain_nonempty` 是函数模型中的正面评价见证，不对应任何真实软件或部署。
