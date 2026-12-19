# 请求走私定义的独立充分性研究：第一阶段（DA01–DA10）

问题：如果事先不知道 SD v1.0 的定义，只从独立的安全原则出发，能不能重新推导出同一个定义？这一阶段只做理论比较，不引入具体 HTTP 实现，也不展开 Kettle 分类。

证明在 `theories/DADefs.v`（DA02–DA06，替代定义）和 `theories/DACompare.v`（DA07–DA09，比较、前提、反例）。检查由 `scripts/check-da.sh` 完成：

- 所有结论闭合（无 Admitted、无公理）；
- `scripts/da-indep.py` 打印每个替代定义的完整定义闭包（Printing All），确认其中不含 SD v1.0 的任何定义。

类别标注：**定理**（Rocq 已证）、**模型假设**、**规范选择**、**外部义务**。SD v1.0 在一跳上的正面安全性质记作 NoBV(H) ≡ `HopSI H` ∧ `Exclusive (hr H)`（`DALogic.NoBV`）。

> 第二阶段更正（构造逻辑）：原文写「NoBV 即 ¬`BoundaryViolation`」，在构造逻辑下不成立。`BoundaryViolation` 是违反性质 ¬`HopSI` ∨ ¬`Exclusive`。可以证明的是 `BoundaryViolation` ⇒ ¬NoBV（`bv_not_nobv`）；反方向只在双重否定下成立（`nobv_nn`），或在 `HopSI` 可判定时成立（`not_nobv_bv`）。良构 H1 跳上 `HopSI` 可判定，两者在那里一致（`h1_bv_iff`）。见 `da-carrier-v1.md` 第 2 节。

## 1. DA01：O2 与已有充分性研究的审计

O2（`smuggling-core-v1.md` 第 5 节）要求论证：定义覆盖现实中被称为走私的现象。仓库里已有的相关工作如下。

| 工作 | 内容 | 证据等级 |
| --- | --- | --- |
| SD01 `smuggling-definition-audit.md` | 审计已有的十个「不走私」性质 | 文档 |
| SD04 `smuggling-taxonomy.md` | 八个相关概念的定义与区分定理 | 定理（`SDRelations`、`SDSanity`） |
| SD39–SD42 `smuggling-eval-protocol.md`、`smuggling-eval-method.md` | 以公开文献（Kettle 系列）为参照集，规定类别 → 标准配置 → K1–K5 判定 | 协议先于评估写定 |
| SD43 `smuggling-scope.md` | 模型范围与归约规则 | 文档 |
| SD46 `smuggling-evidence-levels.md` | 证据等级 L0（文献）到 L3（`classify` 的 Rocq 判定） | L1、L2 为人工编码与归约 |
| SD49 `smuggling-negative-review.md` | 负对照（流水线等正常行为不被判为走私） | 定理（`SDNegative`） |
| SD51 `smuggling-definition-scope.md` | K3、K4、K5 的规范职责 | 文档 |
| v1.0 `h1_msg_boundary` | 良构 H1 上 SD v1.0 ⇔ K3 | 定理 |

已经证明的：

- K3 在标准配置上的判定（L3）；
- 负对照；
- SD v1.0 在良构 H1 上与 K3 等价。由此，K3 的外部评估结果可以转移到 SD v1.0 的 H1 部分。

剩余的外部义务：

1. **循环性**：SD v1.0 是从 K3 逐步推广得到的，从未和独立出发的定义比较过。本阶段处理这一项。
2. **H2/H3 与链级的外部覆盖**：文献类别只对 H1 做过归约。按要求推迟到下一阶段。
3. **人工步骤**：L1、L2 的编码与归约不是形式化的。
4. **模型充分性**：O5、O9、O10，与另外的分支相关。

## 2. 共享的载体

替代定义复用了 SD 的基础载体。下面的列表由 `da-indep.py` 生成，并由 `check-da.sh` 检查：

<!-- da-indep:begin -->

21 definitions in `DADefs`; closure outside `DADefs` (the shared carrier):

- `SDGeneric.RM`
- `SDGeneric.WM`
- `SDGeneric.r_anchor`
- `SDGeneric.r_foot`
- `SDGeneric.rmsg`
- `SDGeneric.w_anchor`
- `SDGeneric.w_foot`
- `SDGeneric.wmsg`
- `SDTrans.Hop`
- `SDTrans.hop`
- `SDTrans.hr`
- `SDTrans.hw`

<!-- da-indep:end -->

这些名字对应的建模假设（**模型假设**，替代定义与 SD 共享）：

- S1：一跳由写方报文表和读方报文表组成。
- S2：报文抽象为一个起点（锚点）和它占用的单元集合（足迹）；写方报文另有编号。
- S3：读方报文在表中的位置就是它的身份。

不共享的：`Owns`、`StructIntegrity`、`Exclusive`、`WellAnchored`、`HopSI`、`BoundaryViolation`、`ChainSmuggling` 以及 K3 系列定义，`da-indep.py` 列出了禁止清单。替代定义只用两个原始关系：

- `StartsAt s r`：接收从发送的起点开始；
- `Within s r`：接收用到的单元都属于该发送。

## 3. DA02–DA06：五个出发点

| 编号 | 原则 | 定义 | 组合候选（一跳上「不走私」） |
| --- | --- | --- | --- |
| DA02 | 来源真实性：每个接收都有合法的发送来源 | `SrcAuth`：∃ 发送 s，`StartsAt` ∧ `Within`；两个半边 `StartAuth`（起点被发送过）、`UnitAuth`（每个单元被某个发送发过） | — |
| DA03 | 授权唯一性：一次发送的授权不能被消费两次 | `AuthUnique`：同一发送不能授权两个接收（授权 = `StartsAt` ∧ `Within`）；令牌形式 `TokenUnique`：同一发送的起点只能被一个接收使用 | `DAuth` = `SrcAuth` ∧ `AuthUnique`；`DToken` = `SrcAuth` ∧ `TokenUnique` |
| DA04 | 逐单元授权：请求用到的每个单元都获得授权 | `PerUnit`：每个单元都由某个从同一起点开始的发送授权 | `DUnit` = `StartAuth` ∧ `PerUnit` ∧ `TokenUnique` |
| DA05 | 事件匹配：发送事件与接收事件之间有一一匹配 | `Matched`：存在从接收位置到发送位置的单射，每对都是授权 | `Matched` |
| DA06 | 资源消费：授权是不可重复消费的资源 | `ResourceSafe`：起点令牌和单元都由发送产生（`StartAuth`、`UnitAuth`），且没有单元被两个接收消费（`UnitLinear`） | `ResourceSafe` |

规范选择：每个原则在共享载体上都有不止一种写法，上表把主要写法都列出来了（如 `AuthUnique` 与 `TokenUnique`，`SrcAuth` 与它的两个半边），比较时分别处理。

## 4. DA07：与 SD v1.0 的比较

每一格是一条定理。「SD ⇒ 替代」与「替代 ⇒ SD」分开给出；需要前提的，前提的充分性与必要性也分开。

| 替代定义 | NoBV ⇒ 替代 | 替代 ⇒ NoBV | 充分前提 | 必要性 |
| --- | --- | --- | --- | --- |
| `SrcAuth` | ⇔ `HopSI`（`srcauth_si`） | 同左 | 无 | — |
| `StartAuth` ∧ `UnitAuth` | 是（`si_halves`） | 否，推不出 `HopSI`（`halves_not_si`） | — | 跨两个发送的接收 |
| `DToken` | 是 | 是（`dtoken_iff`） | **无** | — |
| `DAuth` | 是（`nobv_dauth`） | 在 `PairCover` 下是（`dauth_nobv`） | `PairCover` | `dauth_needs_cover`：同一起点上有两个发送、且没有发送覆盖两者时，构造出 `DAuth` 成立而 `Exclusive` 不成立的跳 |
| `DUnit` | 是（`nobv_dunit`） | 总能推出 `Exclusive`（`dunit_excl`）；推出 `HopSI` 当且仅当 `MaxAt`（`dunit_iff`） | `MaxAt` | `maxat_iff`：「对任意接收表都能推出 `SrcAuth`」⇔ `MaxAt`，是精确刻画 |
| `Matched` | 是（`nobv_matched`，有限选择，无前提） | 总能推出 `HopSI`（`matched_si`）；推出 `Exclusive` 需要 `AnchorInj`（`matched_excl`） | `AnchorInj` | `matched_needs_inj`：两个不同位置的发送有相同起点时，构造反例 |
| `ResourceSafe` | 在 `WDisjoint` 下是（`nobv_resource`） | 在 `AnchorIn` 下推出 `Exclusive`（`resource_excl`）；**推不出 `HopSI`**，即使所有前提都成立（`resource_not_si`） | `WDisjoint`；`AnchorIn` | `resource_needs_disjoint`：两个起点不同的发送共享一个单元时，构造出 NoBV 成立而 `UnitLinear` 不成立的跳 |

说明：

- `SrcAuth` 与 `HopSI` 在外延上相同，这是由载体决定的。载体只有起点和足迹两项数据，「合法来源」若同时约束两者，就只有这一种写法。所以这一行不是独立的再发现；独立性体现在另外四个原则上。`SrcAuth` 的两个半边是真正的不同选择，而且更弱。
- `DToken` 不加前提就等于 SD v1.0。
  > 第二阶段更正（独立性强度）：`DToken` 的授权关系 `Authorises` = `StartsAt` ∧ `Within`，就是 `Owns` 在共享载体上的改写（定理 `auth_owns`）。所以这条无条件等价主要说明「重建是一致的」，不能当作强独立性的证据。结构不同、因而更有说服力的证据是 `Matched`（事件匹配，需要 `AnchorInj`）和 `ResourceSafe`（资源消费，推不出 `HopSI`）。另外，所有候选都共享载体假设 S1–S3；第二阶段（`da-carrier-v1.md`）从独立的事件表示出发检验了载体本身。
- 构造性说明：Rocq 中 `BoundaryViolation` ⇒ ¬`DToken`（`dtoken_bv`）；反方向要用排中律，所以等价写成正面形式（`dtoken_iff`，与 NoBV 等价，而不是与 ¬`BoundaryViolation` 等价）。

## 5. DA08：前提的强弱与必要性

前提都只约束发送方，均用不含 SD 名字的定义写出（在 `DADefs.v` 中）。

| 前提 | 含义 | 被谁需要 |
| --- | --- | --- |
| `AnchorInj` | 表中不同位置的发送起点不同（**事件身份唯一性**） | `Matched` |
| `WellAnchored`（SD 的） | 起点相同的发送是同一条记录 | 推出下面两条 |
| `MaxAt` | 每个起点上有一个发送覆盖该起点上所有发送 | `DUnit`，精确 |
| `PairCover` | 同一起点上任意两个发送有共同的覆盖发送 | `DAuth` |
| `WDisjoint` | 共享单元的发送起点相同（**足迹互斥性**） | NoBV ⇒ `ResourceSafe` |
| `AnchorIn` | 接收的起点在自己的足迹内 | `ResourceSafe` ⇒ `Exclusive` |

强弱关系（定理）：

- `AnchorInj` ⇒ `WellAnchored` ⇒ `MaxAt` ⇒ `PairCover`（`inj_wa`、`wa_maxat`、`maxat_cover`）。
- 前两步是严格的：
  - `wa_not_inj`：同一条发送在表中出现两次，`WellAnchored` 成立，`AnchorInj` 不成立；
  - `maxat_not_wa`：同一起点上两个编号不同、足迹相同的发送。
- 第二阶段补充（DA11）：起点相等可判定时，`PairCover` ⇒ `MaxAt`（`cover_maxat_dec`），所以最后一步是等价（`cover_iff_maxat`），`DAuth` 与 `DUnit` 需要的是同一个前提。不假设可判定时只能得到双重否定形式（`cover_maxat_nn`）。H1 的起点是自然数，两者一致（`h1_cover_iff_maxat`）。

对复核关注的三个前提，结论如下。

- **WellAnchored**：`DToken` 不需要它。`DAuth`、`DUnit` 只需要更弱的 `PairCover`、`MaxAt`（`wa_coincide`）。所以 WellAnchored 本身不是等价的必要前提。
- **事件身份唯一性**：`Matched` 需要的是 `AnchorInj`，它比 WellAnchored 严格更强。`matched_wa_insufficient` 给出反例：WellAnchored 成立，但同一发送被列了两次，于是两个接收可以分别匹配到两个副本。匹配视角依赖事件身份，SD 不依赖。
- **足迹互斥性**：只在「SD ⇒ 资源视角」这一方向需要，而且是精确需要（`resource_needs_disjoint`）。其他比较都不用它。

具体模型（定理 `h1_premises`）：良构 HTTP/1.1 跳满足 `AnchorInj`、`WDisjoint`、`AnchorIn`。因此在 H1 上，除 `ResourceSafe` 以外的四个组合候选都与 SD v1.0 等价，`ResourceSafe` 被 SD 蕴含，并能推出 `Exclusive`（`h1_coincide`）。

## 6. DA09：区分反例与分歧的来源

| 反例 | 接受它的定义 | 拒绝它的定义 | 分歧来自的规范选择 |
| --- | --- | --- | --- |
| 同一起点上两个足迹不交的发送，各被一个接收使用（`auth_needs_cover_ex`） | `DAuth`、`Matched` | SD、`DToken` | 授权的身份是**发送事件**，还是**起点位置** |
| 同一条发送在表中出现两次（`matched_wa_insufficient`） | `Matched` | SD | 发送事件的身份是记录还是表中位置 |
| 一个接收跨两个发送（`halves_not_si`、`resource_not_si`） | `StartAuth` ∧ `UnitAuth`、`ResourceSafe` | SD 及其余全部 | 接收的单元是否必须来自**同一个**发送（内聚性） |
| 良构 H1 跳上跨两个请求的读取（`h1_resource_misses`） | `ResourceSafe` | SD、K3 | 同上；它是一个 K3 `MsgViolation` |
| 两个起点不同、足迹重叠的发送（`resource_needs_disjoint`） | SD | `ResourceSafe` | 同一单元被两个接收使用是否算违反 |
| 同一起点上的两个空接收 | `ResourceSafe`（`UnitLinear` 空真） | SD | 接收是否必须占用自己的起点 |

哪种更符合要保障的安全性质：

- **起点位置与发送事件之争**：在一条字节流上，两个不同的发送不可能从同一位置开始，所以前两个反例只出现在写方模型本身不良构的情况下。SD 的 `Exclusive` 只看接收方：两个请求不能从同一个边界开始。这在写方模型出错时仍然有效。事件视角则完全信任写方模型给出的事件身份。SD 的选择更稳健。
- **内聚性**：跨两个发送的接收，正是 CL.TE 一类边界走私的形状。`h1_resource_misses` 表明，资源视角在良构 H1 上就会漏掉一个 K3 走私。所以「授权 = 可消费资源」这一原则如果不加上「单元来自同一个发送」，就不足以作为走私的定义。
- **重叠足迹**：在良构 H1 上不会出现（`WDisjoint` 成立）。这只是抽象模型允许的情形，不影响 H1 上的判断。

## 7. 链级

`chain_dtoken`：在有限链上，每一跳都满足 `DToken` ⇔ `SDCore.ChainBoundary`。其余候选可以按第 4 节逐跳转移，前提也逐跳要求。

## 8. DA10：第一阶段结论

| 类别 | 结论 |
| --- | --- |
| 定理 | 五个独立原则中：「来源真实性 + 起点令牌唯一」不加任何前提就重新推导出 SD v1.0（但它的授权关系是 `Owns` 的改写，见第 4 节更正）；「授权唯一」「逐单元授权」「事件匹配」分别在 `PairCover`、`MaxAt`、`AnchorInj` 下推导出 SD，这些前提的必要性都有构造性的反例；「资源消费」推导不出 SD，它漏掉跨发送的接收 |
| 模型假设 | 共享载体 S1–S3（第 2 节，由脚本列出）；良构 H1 满足全部发送方前提 |
| 规范选择 | 授权身份取起点位置而不是发送事件；要求内聚性；不要求接收足迹两两不交 |
| 外部义务 | 载体本身（起点 + 足迹的抽象）是否充分，本阶段没有独立检验，现有的证据只有 H1 上与 K3 的等价（第二阶段 `da-carrier-v1.md` 处理）；文献类别对 H2/H3 与链级的覆盖（下一阶段） |

对验收的三个问题：

1. **独立性**：五个替代定义的闭包里都没有 SD 定义（脚本检查）。这是语法上的独立。`SrcAuth` 与 `HopSI` 外延相同，`DToken` 的授权关系是 `Owns` 的改写，两者只说明重建一致；较强的证据是结构不同的 `Matched` 与 `ResourceSafe`。所有候选共享 S1–S3。
2. **等价性**：没有隐藏前提。每个前提都单独写出，并给出它在什么意义下是必要的。WellAnchored 不是任何一个等价的必要前提；事件身份唯一性只有匹配视角需要；足迹互斥性只有资源视角需要。
3. **解释力**：每个分歧都对应一个规范选择（第 6 节），并说明了 SD 的选择为什么更符合要保障的边界性质。
