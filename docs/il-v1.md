# 互操作语言 IL 第一阶段（IL01–IL10）

源文件：`theories/ILCore.v`（定义、包含、最大性、族单调性、组合）、`theories/ILWitness.v`（严格性与空真见证）。检查：`scripts/check-il.sh`（所有结果不依赖公理，不使用函数外延或命题外延；SD v1.0 冻结不变；本文引用的名字都存在）。

## 1. 问题

给定一组 HTTP 接收者，哪些写出（转发出的请求）被每个接收者以相同方式解释？第一阶段只建立数学基础：三种互操作语言的定义、它们之间的关系、最大性，以及它们和已有组合定理 `Refine.compose` 的连接。可实现性（流式识别）与独立刻画留给后续阶段（第 8 节）。

## 2. IL01：已有定义的审计

| 已有定义 | 位置 | 与 IL 的关系 |
| --- | --- | --- |
| `ReqFwd.backend` | `bytes -> option (m, t, b, r)` | 接收者的类型；`r` 是剩余字节 |
| `ReqFwd.qw_view`、`Refine.obs` | 方法、请求目标、内容 | IL 的观察范围，原样复用；Host 与其他字段值不观察 |
| `ReqFwd.faithful` | 只对 `qw_ok` 写出，`r = y` | 单个接收者、固定写出类、无关闭 |
| `ReqFwdDev.faithful_on P` | 写出类 `P`，`r = y` | 不允许关闭；加上接受即 Persistent 层（`ILCore.pers_iff_faithful_accept`） |
| `Expect.faithful_close_on P`、`ReqFwd.faithful_cl P` | 写出类 `P`，`r = y ∨ r = []` | 允许关闭；逐写出即 Weak 层的单接收者条件 |
| `Refine.gamma W` | `= faithful_close_on W` | 恰好是单成员族的 Weak 兼容性（`ILCore.weak_iff_gamma`） |
| `Refine.compose` | `F ⊆ W`、`be ∈ gamma W` ⇒ `NoSmuggle F be` | IL10 的复用对象 |
| `ESObsDec.AccAll` | 抽象读方接受每个写出 | 与 Strong 层的接受性同类，但在 ES 的抽象读方上，不在 `backend` 上；本阶段不连接 |

所有这些定义都对「之后跟着的任意后缀 `y`」量化，并且都要求 `be [] = None`。

## 3. IL02–IL05：定义

**接收者族**（`ILCore.family`）：任意索引类型 `ix B` 加上每个索引的接收者 `rcv B i`。索引类型可以为空（`ILCore.fempty`）、有限、无限；`ILCore.fam_spec` 以全体 `Profile` 为索引。子族 `ILCore.fsub` 用逐点相等，不需要函数外延。`ILCore.WF B`：没有成员能从空输入读出请求。

**单个接收者、单个写出**（对任意后缀 `y`，在 `qw_bytes w ++ y` 上）：

| 层 | 定义 | 接受 | 读出 | 剩余 |
| --- | --- | --- | --- | --- |
| Weak | `ILCore.weak_at` | 可以拒绝 | 接受时 = `qw_view w` | `y` 或 `[]`（关闭） |
| Strong | `ILCore.strong_at` | 必须接受 | = `qw_view w` | `y` 或 `[]` |
| Persistent | `ILCore.pers_at` | 必须接受 | = `qw_view w` | 恰好 `y` |

**语言**：`ILCore.ILw B`、`ILCore.ILs B`、`ILCore.ILp B` 是对族的每个成员都满足相应条件的写出。

**兼容性**：`ILCore.CompatW L B` 是每个成员都在 `gamma L` 中，即 `compose` 消耗的前提；`ILCore.CompatS` 再要求接受；`ILCore.CompatP` 要求 `WF B` 且接受后剩余恰为 `y`。三者都包含 `WF B`。

后缀量化保留了：只在写出单独位于连接上时读对，不足以进入 `ILw`（`ILWitness.single_not_weak`）。单条报文的互操作性没有被推广成连接级保证；连接级结论在第 6 节由 `compose` 与流引理证明得到。

## 4. IL06–IL08：包含、严格性、最大性

**包含**（IL06）：`ILCore.ILp_ILs`、`ILCore.ILs_ILw`、`ILCore.ILp_ILw`；兼容性上 `ILCore.compatP_S`、`ILCore.compatS_W`。

**严格性**（IL07，抽象接收者，不对应任何实现）：

| 定理 | 内容 |
| --- | --- |
| `ILWitness.weak_not_strong` | 拒绝一切的接收者：`w0 ∈ ILw`，`w0 ∉ ILs` |
| `ILWitness.strong_not_pers` | 读出 `w0` 后关闭的接收者：`w0 ∈ ILs`，`w0 ∉ ILp` |
| `ILWitness.pers_inhabited` | 读出 `w0` 后保留后缀的接收者：`w0 ∈ ILp` |
| `ILWitness.compat_strict` | 同样的分离在兼容语言 `{w0}` 上成立 |
| `ILWitness.single_not_weak` | 单独读对不推出 `weak_at`（后缀量化不可省） |
| `ILWitness.accept_not_weak` | 对 `w0` 总是接受但读出别的请求（`Refine.be_eat`）：接受不等于一致 |
| `ILWitness.antitone_strict` | 增加一个成员严格缩小 `ILs` |

**最大性**（IL08）。核心是三条等价：

- `ILCore.compatW_iff`：`CompatW L B ⇔ WF B ∧ L ⊆ ILw B`
- `ILCore.compatS_iff`：`CompatS L B ⇔ WF B ∧ L ⊆ ILs B`
- `ILCore.compatP_iff`：`CompatP L B ⇔ WF B ∧ L ⊆ ILp B`

由此：`ILCore.ILw_compat`（在 `WF B` 下 `ILw B` 自身兼容）与 `ILCore.ILw_greatest`（任何兼容语言都包含于 `ILw B`），合起来是 `ILCore.ILw_is_greatest`；Strong、Persistent 同理（`ILCore.ILs_is_greatest`、`ILCore.ILp_is_greatest`）。

greatest（最大）与 maximal（极大）分开定义（`ILCore.greatest`、`ILCore.maximal`）。一般结论：最大蕴含极大（`ILCore.greatest_maximal`），最大者唯一（`ILCore.greatest_unique`），在任意并封闭时极大即最大（`ILCore.maximal_greatest`）。三种兼容性在 `WF B` 下对任意并封闭（`ILCore.compatW_union` 等），所以任何极大兼容语言都外延等于 `ILX B`（`ILCore.ILw_unique`、`ILCore.ILs_unique`、`ILCore.ILp_unique`）。并封闭是必需的：`ILWitness.maximal_not_greatest` 给出一个不并封闭的条件，它有两个互不包含的极大语言，没有最大语言。

**如实记录**：最大性与唯一性是展开定义即得的基础性质。IL 语言按定义就是「兼容性条件逐写出成立」的写出集合，兼容性又对写出逐点、对成员逐个量化，所以它是最大的。独立的理论内容在第 5、6 节：空真的精确边界、族上的 Galois 连接、三层在连接上的不同保证，以及已有理论在 IL 下的实例。

## 5. 防止空真

| 情形 | 结论 | 定理 |
| --- | --- | --- |
| 有成员从空输入读出请求 | 没有任何语言兼容，包括空语言；不存在最大兼容语言 | `ILCore.not_WF_no_compat` |
| 同上，但写出仍可在 `ILw` 中 | `ILw B` 非空不等于有兼容语言；`WF` 必须单独检查 | `ILWitness.ilw_without_wf` |
| 空语言 | 三层都兼容 ⇔ `WF B`；兼容本身不说明任何接受 | `ILCore.empty_compat` |
| 空接收者族 | 三层语言都是全体写出 | `ILCore.fempty_all` |
| 所有接收者都拒绝 | `ILw` 是全体写出；只要族非空，`ILs`、`ILp` 是空集 | `ILWitness.all_reject` |
| Weak 不是可用性保证 | 拒绝一切的接收者使 `NoSmuggle` 对任意前端成立，但它在任何连接上都读不出东西 | `ILWitness.weak_no_progress` |

所以 Weak IL 成立只说明「接受时不会读错」，不能解释为可用性；可用性从 Strong 层开始，且需要族非空（第 6 节）。

## 6. IL09–IL10：族单调性与组合

**族反单调性**（IL09）：`ILCore.ILw_antitone`、`ILCore.ILs_antitone`、`ILCore.ILp_antitone`（`fsub B B'` ⇒ `ILX B' ⊆ ILX B`）；`ILCore.WF_antitone`、`ILCore.compatW_antitone`。两个族的不交并的语言是交集（`ILCore.ILw_plus`、`ILCore.ILs_plus`、`ILCore.ILp_plus`）。严格性见 `ILWitness.antitone_strict`。

**Galois 连接**：`ILCore.gfam L` 是 `gamma L` 中全体接收者组成的族（以依赖对为索引）。`ILCore.il_galois`：`WF B ∧ L ⊆ ILw B ⇔ fsub B (gfam L)`。也就是说，`ILw` 与 `gamma` 是关系 `weak_at`（限于良构接收者）的两个极（polar），构成语言与接收者族之间的反序 Galois 连接；`ILCore.il_gamma_unit`、`ILCore.il_gamma_counit`、`ILCore.il_gamma_il` 是它的闭包性质。已有的 `Refine.gamma` 是这个连接的一半，IL 是另一半。

**组合**（IL10）：

| 定理 | 结论 |
| --- | --- |
| `ILCore.il_compose` | `WF B`、`F ⊆ ILw B` ⇒ 每个成员 `NoSmuggle F` |
| `ILCore.compat_compose` | 对任意兼容的 `W` 同样成立，`compose` 只用一次每个成员 |
| `ILCore.ils_progress` | 首个写出在 `ILs B` 中 ⇒ 每个成员读出它 |
| `ILCore.ils_compose_progress` | Strong：观察到的前缀非空（`k ≥ 1`） |
| `ILCore.ilp_stream`、`ILCore.ilp_exact` | Persistent：燃料足够时观察到的恰好是转发的全部 |

三层在连接上的区别因此是定理，不是定义：Weak 给出前缀（可能为空），Strong 给出非空前缀，Persistent 给出全部。

**实例**：

| 定理 | 内容 |
| --- | --- |
| `ILCore.ctl_weak_spec` | 放宽 CTL 的写出 `qw_ok_ctl` 在全体 profile 族的 Weak IL 中（`ReqFwdDev` 的注释说明有的 profile 拒绝 CTL，所以这里只陈述 Weak；不在 Strong 中这一点没有作为定理证明） |
| `ILCore.ok_pers_spec` | 写出器自己的写出 `qw_ok` 在全体 profile 族的 Persistent IL 中 |
| `ILCore.dev_weak_ngx_hap` | 偏差写出 `qw_ok_dev` 在 nginx（全体缓冲上限）与 HAProxy 模型族的 Weak IL 中 |

## 7. IL 相对 `gamma` 增加了什么

- 已有：对固定写出类 `W` 与单个接收者的 `gamma W`，以及 `compose`。
- 新增，基础性质（展开定义即得）：族上的三层语言、最大性、唯一性、包含、族反单调性。
- 新增，有独立内容：极大与最大的区分及并封闭条件（含反例）；`WF` 与空真的精确边界（空语言、空族、全拒绝、非良构族）；`ILw` 与 `gamma` 的 Galois 连接；三层在连接上分别给出可能为空的前缀、非空前缀、全部转发（`ils_compose_progress`、`ilp_exact`）；严格性见证；全体 profile 的 Persistent IL 包含 `qw_ok`。
- 没有新增：任何不经展开定义的 IL 刻画（例如用语法或自动机描述 `ILs fam_spec`），以及可实现性。

## 8. 边界与后续

- 观察只到方法、请求目标、内容（`Refine.obs`）；Host、其他字段、响应、连接生命周期不在 IL 的一致性中。
- 语言是写出（`qwrite`）的集合，不是字节串的集合：不同写出可以有相同的字节，IL 不讨论字节层的语言。
- 后缀对全体字节串量化，没有限制为「后续也是合法写出」；这比连接级需要的更强，是有意保留的。
- 第一阶段的最大性是基础性质。后续需要：对具体族（例如 `fam_spec`）给出不依赖定义展开的 IL 刻画；研究 IL 能否由流式解析器识别（可实现性）；把 IL 接到 ES 的 `AccAll` 与 SD 的接收者合同。
- 所有接收者见证都是抽象函数，不对应任何真实实现；本阶段不涉及真实软件。
