# SD01：现有「不走私」相关定义的审计

本文审计仓库中与请求走私定义直接相关的十个性质。每一项记录数学陈述、量化对象、观察维度、隐含假设、保证与不保证的内容，以及仓库中**已经证明**的逻辑关系。凡是「已证明」都给出 Rocq 名字；没有名字的关系都不算已证明。

记号：`prefix_by R l1 l2` 指存在 `k ≤ |l2|` 使 `Forall2 R l1 (firstn k l2)`（`CompSpec.v`），即「接收方的列表按位置、在关系 `R` 下是发送方列表的前缀」。

## 总览

| 定义 | 所在文件 | 对象 | 单次执行 / 系统全称 | 观察 | 身份 | 来源 | 边界 | 生命周期 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `Refine.NoSmuggle F be` | `Refine.v` | 写类 `F`、后端函数 `be` | 系统全称（∀fuel ∀ws） | 方法、target、内容 | 按位置 | 无 | 无 | 只在读到末尾的一次读入上 |
| `CompSpec.Boundary r s` | `CompSpec.v` | 一跳上的两个 `lreq` 列表 | 单次（两张列表） | 结束偏移 `lr_end` | 无 | 无 | 有 | 无 |
| `Security.BoundaryI` | `Security.v` | 两跳各两张列表 | 单次 | 两跳的 `lr_end` | 无 | 无 | 有 | 无 |
| `Security.RequestI` | `Security.v` | 端到端两张列表 | 单次 | 内容、authority、字段（按改写 `W`） | 无 | 无 | 无 | 无 |
| `Security.OriginI` | `Security.v` | 端到端两张列表 | 单次 | `lr_id`、`lr_org` | 有（标签） | 有（标签） | 无 | 无 |
| `Security.OrderI` | `Security.v` | 端到端两张列表 | 单次 | `lr_id` 的子序列、计数 | 有（标签） | 无 | 无 | 无 |
| `XSpec.XSecure ids Front R got` | `XSpec.v` | 一次执行的提交表与 `ids` | 单次（定理对所有可达状态） | 请求内容（经 `R`） | 由 `ids` 提供 | 无 | 无 | 前缀封闭（`xsecure_prefix`） |
| `ChainSecure X O B L A` | `ChainSecure.v` | 五个命题的合取 | 单次（定理对所有可达状态） | 视各分量而定 | 经 `X` | 经 `O` | 经 `B` | 经 `L` |
| `CrossOrigin.OriginAgree` | `CrossOrigin.v` | 三方来源记录与提交表 | 单次 | 来源标签 | 经提交表 | 有（标签） | 无 | 无 |
| `ChainTrace`（`JStep`/`JInv`/`chain_trace_safe`） | `ChainTrace.v` | nginx 两跳联合执行 | 系统全称（所有可达联合状态） | 请求内容（经 `R_chain`）、位置 | 按位置 | 无 | 有（`CompTrace.Inv` 的位置子句） | 有（abort、close） |

## 1. `Refine.NoSmuggle`

**陈述。**

```
NoSmuggle F be := ∀ fuel ws, Forall F ws →
  obs_prefix (be_stream be fuel (qstream ws)) (map qw_view ws)
```

**量化对象。** 前端写类 `F : qwrite → Prop` 里的所有有限写序列 `ws`，以及读取预算 `fuel`。后端是一个函数 `be : bytes → option (…)`，在整个拼接好的输入 `qstream ws` 上反复调用。

**观察维度。** 每个请求的 `(method, target, content)`（`obs`）。不含字段值、版本、边界、身份、来源。

**隐含假设。**
- 前端的转发序列 `ws` 就是「应当被后端看到的请求」，第 i 个后端读出对应第 i 个写入（位置即身份，位置即来源）；
- 一次读完整个输入（没有交错、没有部分投递）；
- `backend` 类型把等待、拒绝、关闭合并为 `None`（见 `Legacy.v` 头注释）；
- 一对一转发：后端读出的条数不超过前端写的条数。

**保证。** 后端按位置读出的方法、target、内容序列是前端转发序列的前缀：没有多出的请求，也没有错位的请求。

**不保证。** 字段（Host 等，另有定理）；两条内容相同的请求谁对应谁；后端读到的请求是否真来自对应写入的字节（来源）；交错执行中的每个时刻；重试、镜像、多路复用重排这类合法的非一对一转发（这些在 `NoSmuggle` 下会被判为违反，见 SD07 的 `provfree_not_prefix_retry`、`provfree_not_prefix_h2`）。

**已证关系。**
- `Refine.compose`：`F ⊆ W ∧ be ∈ gamma W → NoSmuggle F be`；`nosmuggle_front_refine`、`gamma_accept_subset`、`nosmuggle_refine_both` 是精化方向；`under_approx_front_unsound` 是反方向的反例。
- `Legacy.legacy_iff_nosmuggle`：旧配对定理的形状等于 `NoSmuggle`；`Legacy.legacy_obsby`：等于 `CompObs.ObsBy K_old` 在提升后的逻辑请求上；`Legacy.full_legacy`：`CompSpec.Full` 推出它；反方向在 authority、边界、版本上各有反例。
- 新增（SD07）：`SDRelations.obs_prefix_iff`（`obs_prefix` 即 `prefix_by eq`），`SDRelations.refine_nosmuggle_encoded`（`NoSmuggle` 恰是候选 A 在「位置即来源」编码下的实例）。

**评估。** 定义偏**强**（不接受合法的非一对一转发和重排）又偏**弱**（只比内容，内容相同的两条请求可以互相顶替）。它是一条安全性质，但不是「请求走私」的充要定义。

## 2. `CompSpec.Boundary`

**陈述。** `Boundary r s := prefix_by (λ a b, lr_end a = lr_end b) r s`。

**量化对象。** 一跳上接收方提交的逻辑请求列表 `r` 与发送方提交（转发）的列表 `s`。

**观察维度。** 只有载体上的结束偏移 `lr_end`。

**隐含假设。** 载体是一条连续的字节流（或帧流），偏移有意义；第 i 个接收请求与第 i 个发送请求按位置对应。

**保证。** 接收方在每个请求结束时与发送方对齐。

**不保证。** 内容、authority、字段、身份（`CompSpec.boundary_not_content`、`boundary_not_authority`、`boundary_not_field`、`boundary_not_identity`、`boundary_not_semantic`）。

**已证关系。** `boundary_cardinality`；`full_iff`（`Full = Boundary ∧ Semantic`）；`semantic_not_boundary`（反向独立）。新增：`SDCorrespondence.not_desync_iff_boundary`（在字节载体上，`Boundary` 恰是「每次提交后都站在第 j 个写入末尾」的否定式），`no_desync_provenance`（无失步则每个提交恰好实现自己的写入），`desync_without_smuggling`（反之不成立）。

**评估。** 对 HTTP/1.1 字节载体是一个精确的、可观察的条件；对 HTTP/2、HTTP/3 流上的请求，边界由帧层给出，几乎平凡成立，因而**不是**协议无关定义的必要成分（见 SD08 问题 3）。

## 3. `Security.BoundaryI`

**陈述。** `BoundaryI hop1_r hop1_s hop2_r hop2_s := Boundary hop1_r hop1_s ∧ Boundary hop2_r hop2_s`。

**量化对象 / 观察。** 同 `Boundary`，两跳分别。

**隐含假设。** 链为 前端 → nginx → 后端，两跳都是 HTTP/1.1。

**保证 / 不保证。** 同 `Boundary`。不涉及端到端对应。

**已证关系。** `Security.chain_security` 证明它对 nginx 模型和任意忠实后端成立；`SecLattice.boundary_card`；`SecLattice.indep_boundary`（独立于 `RequestI`、`OriginI`、`OrderI`）。

## 4. `Security.RequestI`

**陈述。** `RequestI W N r s := Content W r s ∧ Authority W r s ∧ Field W N r s`。

**观察维度。** 内容（方法、target、版本、正文）、authority、作用域 `N` 内的字段，均在声明的改写 `W` 下比较。

**隐含假设。** 改写关系 `W` 是声明的合法转换（例如 nginx 配置的 Host、SP 串）；位置对应。

**保证。** 请求完整性（integrity）：后端读到的意思是前端发出的意思在合法改写下的像。

**不保证。** 身份、来源、边界。

**已证关系。** `SecLattice.request_origin_semantic`（`RequestI ∧ OriginI ↔ Semantic`）；`SecLattice.indep_request`。

**评估。** 这是**完整性**性质，不是走私性质：改写错误（例如 Host 被替换）满足边界与来源，却违反它。SD 中对应 `SDCorrespondence.SemConsistent`，并与走私定义分开（`SDSanity.rewrite_needs_policy`）。

## 5. `Security.OriginI`

**陈述。** `OriginI r s := Identity r s`，即 `prefix_by (λ a b, lr_id a = lr_id b ∧ lr_org a = lr_org b) r s`。

**观察维度。** 身份标签 `lr_id`、来源标签 `lr_org`。

**隐含假设。** 两端读取同一张来源表 `orgs`（`Legacy.legacy_origin_constructive` 说明旧定理在这一维上是构造性成立的）；位置对应。

**保证。** 第 i 个后端请求带着前端第 i 个请求的身份与来源标签。

**不保证。** 标签是否反映真实因果（标签由模型赋值，不由执行计算）；内容。

**已证关系。** `SecLattice.origin_order`（推出 `OrderI`）；`SecLattice.indep_origin`；`CompSpec.identity_order`。

## 6. `Security.OrderI`

**陈述。** `OrderI r s := Order r s ∧ Cardinality r s`，其中 `Order` 是身份列表的子序列关系。

**保证。** 没有凭空的身份，也没有逆序。

**不保证。** 位置对应（中间漏掉一个请求后后续身份全部错位仍满足 `Order`，`CompSpec.order_not_identity`）；内容。

**已证关系。** `origin_order`；`SecLattice.four_suffice`（它是冗余的）；`CompSpec.cardinality_not_order`。

**评估。** 在多路复用（HTTP/2、HTTP/3）中，提交顺序本来就可以与接收顺序不同；顺序保持是**部署策略**的一部分，不是通用定义的一部分（`SDSanity.h2_order_policy_dependent`）。

## 7. `XSpec.XSecure`

**陈述。**

```
XSecure ids Front R got :=
  (∀ i a, got[i] = a → ∃ u q, ids[i] = u ∧ Front u q ∧ R q a) ∧
  (∀ i j < |got|, ids[i] = ids[j] → i = j)
```

**量化对象。** 一次执行中后端提交的请求 `got`，与每个提交对应的前端单元 `ids`（HTTP/1.1 是位置，HTTP/2、HTTP/3 是 nginx 提交表里的流号）。

**观察维度。** 请求内容（经 `R`：nginx 策略后接后端读取）。

**隐含假设。** `ids` 由模型给出，并且**被当作真实来源**；`Front u q` 是 nginx 在本次执行中读到的单元 `u` 的请求。

**保证。** 每个后端提交都是某个已被接受的前端请求的合法像，且没有一个前端单元被用两次（单射）。这是对应关系的「全性 + 单射 + 语义一致」。

**不保证。** `ids` 是否就是真实来源。若 `ids` 由内容匹配挑选，两个内容相同的请求可以让一个走私出来的提交借用另一个从未被实现的请求的身份（`SDRelations.xsecure_not_provfree`）；用来源读出的 `ids` 则能识别同一执行（`prov_ids_detect`）。不保证顺序、边界、生命周期。

**已证关系。** `xsecure_prefix`（前缀封闭）；`h1_xsecure`、`h2_xsecure`、`h3_xsecure`（三种前端协议的所有可达状态）。新增：`SDRelations.provfree_xsecure`（候选 C 加语义一致推出 `XSecure (prov_ids …)`）。

**评估。** 最接近「请求对应」的已有定义；它的强弱完全取决于 `ids` 的来源，这正是 SD 把来源作为执行的一部分显式建模的原因。

## 8. `ChainSecure`

**陈述。** `ChainSecure X O B L A := X ∧ O ∧ B ∧ L ∧ A`，每个前端协议有自己的实例 `ChainSecure1/2/3`：`X` 为 `XSecure`，`O` 为来源（在 `OriginAgree` 前提下），`B` 为 hop 2 的读取位置在写入边界（`BoundaryHop`），`L` 为生命周期（计数、关闭后冻结、流状态），`A` 为提交时已被接受。

**量化对象。** 联合执行的一个可达状态（`JReach`、`HReach`、`J3Reach`）。

**隐含假设。** 与 `XSecure` 相同，并加上 store-and-forward、nginx 的模型、`rt_ok` 等前提；H1 实例的 `ids` 是 `seq 0 n`（位置）。

**保证。** 五个分量同时在同一执行上成立。

**不保证。** 它是一个具体系统（nginx 链）的性质，不是一个通用定义；`O` 依赖外部给出的 `OriginAgree`。

**已证关系。** `h1_chain_secure` 等；新增 `SDRelations.chainsecure_xsecure`（投影到 `X`）。与 SD 候选定义的联系只经由 `X` 分量。

**评估。** 是**某个系统满足的一组性质的合取**，不预设为走私的定义。

## 9. `CrossOrigin`（`OriginAgree`、`HopAgree`）

**陈述。** `OriginAgree orgsB orgsF cm n := ∀ i < n, orgsB i = orgsF (cm[i])`。

**量化对象。** 后端、nginx、前端各自独立的来源记录与 nginx 的提交表 `cm`。

**保证。** 后端给第 i 个提交记录的来源，就是 nginx 第 i 个提交的那个流的来源（`h2_origin_corresp`、`h3_origin_corresp`、`h2_origin_iff`）。

**不保证。** 记录与真实因果一致；它把「来源一致」作为前提而不是结论。

**已证关系。** `origin_hops`（逐跳一致可组合）；`h2_origin_positional_fails`（按位置比较的来源记录在多路复用下不一致）。

**评估。** 说明来源必须经由提交表（即对应关系）比较，不能按位置比较；这直接支持 SD 用对应关系而不是位置作为基础。

## 10. `ChainTrace`

**陈述。** 联合状态 `jst = (j1, j2)`，联合步 `JStep`（前端写/中止/投递、nginx 提交并转发、策略拒绝并关闭、只读、关闭、后端步），不变式 `JInv`（两跳各自 `CompTrace.Inv` 加 `Mid`）。`chain_trace_safe`：每个可达联合状态满足 `JInv`，且后端提交是前端写入在 `R_chain` 下的前缀。

**量化对象。** 所有交错（系统全称）。

**观察维度。** 内容（经 `R_chain`）、读取位置、abort 的尾字节。

**隐含假设。** store-and-forward；`faithful_tr`、`accept_stable`；位置即身份。

**保证。** 每一时刻都没有走私（在前缀意义下），接收方开着时站在第 `|got|` 个写入末尾。

**不保证。** `avail` 中已投递未读的字节可以包含多个完整请求（`SecTight.reach_two_unread`），这不是违反；内容相同时的来源。

**已证关系。** `XSpec.h1_xsecure`、`ChainSecure.h1_chain_secure`、`ChainRun`、`ChainBatch` 都从它导出。

## 11. 问题汇总

| 问题 | 涉及的定义 | 说明 |
| --- | --- | --- |
| 观察范围不同 | `NoSmuggle`（内容）、`Boundary`（偏移）、`OriginI`（标签）、`XSecure`（内容 + 外给身份） | 各定义比较的是不同的东西，不能互相替代；`SecLattice`、`SecObs` 已证明四个维度互相独立。 |
| 语义重叠 | `RequestI` 与 `NoSmuggle` 的内容维度；`XSecure` 与 `OriginI` 的身份维度 | `NoSmuggle` 把完整性（内容一致）与走私（多出、错位的请求）混在一个前缀关系里。 |
| 过强 | `NoSmuggle`、`OrderI`、`XSecure` 的单射 | 合法重试、镜像、多路复用重排都被判为违反。 |
| 过弱 | `NoSmuggle`、内容匹配的 `XSecure` | 内容相同的两条请求可以掩盖一个走私出来的提交（`SDRelations.prefix_not_provfree`、`xsecure_not_provfree`）。 |
| 来源是标签不是事实 | `OriginI`、`OriginAgree` | 来源由模型赋值；没有一个定义从执行中计算来源。 |
| 协议绑定 | `NoSmuggle`、`Boundary`、`ChainTrace` | 依赖字节偏移或 H1 写入；`XSecure` 已经跨了 H1/H2/H3，是最协议无关的一个。 |
