# SD08：请求走私的形式化定义——第一版评审与基线

> **SD09 修订说明（第二阶段）。** 本文是第一版基线，保留原样以便追溯；经审查（SD-R1–SD-R4）发现的过度陈述已在原处以「SD09 修订」标出。现行基线见 [`smuggling-definition-v2.md`](smuggling-definition-v2.md)，逐条核对见 [`smuggling-claim-audit.md`](smuggling-claim-audit.md)。

本文汇总 SD01–SD07。它是一份评审文档，不是最终定义：所有结论都标明是已证明、在附加前提下成立，还是论证或开放问题。

| 交付物 | 位置 |
| --- | --- |
| SD01 现有定义审计 | [`smuggling-definition-audit.md`](smuggling-definition-audit.md) |
| SD02 抽象执行模型 | `theories/SDExecution.v` |
| SD03 请求对应 | `theories/SDCorrespondence.v` |
| SD04 概念分类 | [`smuggling-taxonomy.md`](smuggling-taxonomy.md) |
| SD05 候选定义比较 | [`smuggling-definition-candidates.md`](smuggling-definition-candidates.md) |
| SD06 非空性与正常行为 | `theories/SDSanity.v` |
| SD07 与已有性质的关系 | `theories/SDRelations.v`，本文第 3 节矩阵 |

检查：`scripts/check-sd.sh` 对 `theories/SD*.v` 中每一条 `Theorem`、`Lemma`、`Corollary`（第一版时 91 条；第二阶段后 151 条）运行 `Print Assumptions`，全部「Closed under the global context」，没有 `Admitted`、没有公理；CI 中有独立一步。SD 只新增文件，没有修改任何已有定理、定义或证明目标。

## 1. 模型摘要

一条**轨迹**（`SDExecution.trace`）是事件序列：

- `EAccept u`：中间件接受上游请求 `u = (u_id, u_org, u_sem)`；
- `EForward u`：授权转发 `u`；
- `ERefuse i`：拒绝；
- `ECommit d`：接收方提交 `d = (d_id, d_sem, d_src, d_org)`；
- `EUClose`、`EDClose`：两侧关闭。

三件事分开记录：**事件身份**（`u_id`、`d_id`）、**语义内容**（`u_sem`、`d_sem`，两侧类型可以不同）、**来源**（`d_src`：此提交由哪些上游请求构成，以及角色 `KMsg`「实现其消息」或 `KData`「取用其数据作为自己的消息结构」）。来源是执行的**事实**，由实例计算（H1：`SDCorrespondence.csrc` 从字节区间算出；H2/H3：流号），不由内容推出。

**转换策略** `policy = (p_rel, p_fanout, p_fanin, p_order, p_self)` 声明合法的语义转换、是否允许一对多（重试、镜像）、多对一（声明的合并）、是否要求保序、中间件可以自发哪些请求。

单次执行的性质是 `trace → Prop`；系统是轨迹的集合；`SysSat Sys P` 是系统全称性质。

## 2. 工作定义

```
ProvFree P tr := Totality ∧ Purity ∧ Functionality ∧ Injectivity ∧ SourceAccepted ∧ OrderPres ∧ Causality
Integrity P tr := SemConsistent ∧ OriginConsistent
SDRelations.SmugglingFree Sys P Obs := ∀ e, Sys e → ProvFree P (Obs e)
```

**SD-R23**：此处的 `SmugglingFree` 是 `SDRelations.SmugglingFree`，v1 的历史候选。正式定义是 `SDSpec.SmugglingFree`（K3，见 `smuggling-k3-spec.md`）。

**请求走私**（作为漏洞类别）（**SD09 修订：过宽。** `ProvFree` 的违反包括单纯的策略违反，例如未授权的重复转发和重排，见 `SDLayers.classify_duplicate`、`classify_reorder`。`ProvFree` 应称为综合的来源完整性性质；漏洞类别的候选改为结构违反 `SDLayers.StructViolation`，见 v2 第 2 节）：存在系统的一个执行 `e`，在观察语义 `Obs` 下读出的轨迹违反 `ProvFree P`。也就是说，接收方提交了一个请求，而在这次执行中，它没有一个合法的、经过授权、在提交前已被授权的上游请求作为其消息来源；或者它把某个上游请求的数据当作了消息结构；或者它违反了策略声明的多重性与顺序。

这是一个**参数化的性质族**，不是一个单一的定义：`no_policy_independent_definition` 证明不存在与策略无关的轨迹谓词同所有 `ProvFree P` 一致（**SD09 修订：** 这只说明 `ProvFree` 这一族依赖策略，并不说明所有可能的走私定义都依赖策略；结构违反就不依赖策略，见 `SDLayers.struct_policy_free`）；`no_content_definition` 证明，即使固定策略，也不存在只依赖「事件顺序 + 来源标签 + 内容」的谓词与之一致。

## 3. 逻辑关系矩阵（SD07）

分类：**等价**（已证明 ↔）、**蕴含**（已证明 →）、**附加前提**（在列出的前提下已证明）、**独立**（两个方向都有已证反例，或已证一个方向不成立）、**未定**。

| # | 关系 | 分类 | Rocq | 备注 |
| --- | --- | --- | --- | --- |
| R1 | `Refine.obs_prefix a b ↔ prefix_by eq a b` | 等价 | `SDRelations.obs_prefix_iff` | |
| R2 | `Refine.NoSmuggle F be ↔ ∀ fuel ws, Forall F ws → PrefixFree (one_to_one eq) (encode …)` | 等价 | `SDRelations.refine_nosmuggle_encoded` | `encode` 把来源设为位置：`NoSmuggle` 是 A 在位置来源下的实例 |
| R3 | `ProvFree P tr ∧ SemConsistent P tr → XSecure (prov_ids tr) (Front tr) (p_rel P) (map d_sem (commits tr))` | 附加前提 | `SDRelations.provfree_xsecure` | 前提：`p_fanout P = false`、`P` 不允许自发请求 |
| R4 | `XSecure ids …`（`ids` 任意给出）`→ ProvFree` | 独立（不成立） | `SDRelations.xsecure_not_provfree` | 内容相同的两条请求 |
| R5 | 同一执行上 `XSecure (prov_ids …)` 失败 | 已证 | `SDRelations.prov_ids_detect` | `XSecure` 的强弱取决于 `ids` 是否取自来源 |
| R6 | `ChainSecure X O B L A → X` | 蕴含 | `SDRelations.chainsecure_xsecure` | `ChainSecure` 与新定义只经 `XSecure` 分量相联系 |
| R7 | `ChainSecure → ProvFree` | 未定 | — | `ChainSecure1` 的 `ids` 是 `seq 0 n`（位置），要得到 `ProvFree` 还需证明 nginx 链的来源就是位置；SD 没有在 `ChainTrace` 上计算来源 |
| R8 | `PrefixFree → ProvFree` | 独立（不成立） | `SDRelations.prefix_not_provfree` | |
| R9 | `ProvFree → PrefixFree` | 独立（不成立） | `provfree_not_prefix_retry`、`provfree_not_prefix_h2` | 重试；多路复用重排 |
| R10 | `Positional tr → (SemConsistent P tr ↔ PrefixFree P tr)` | 附加前提（等价） | `SDRelations.positional_sem_iff_prefix` | 前提：`WF tr`、位置来源 |
| R11 | `ProvFree` 与 `Integrity` | 独立 | `SDRelations.integrity_provfree_independent` | |
| R12 | `ProvFree` 与 `OriginConsistent` | 独立 | `provfree_not_origin`、`origin_not_provfree` | 来源标签不能替代事件身份 |
| R13 | `¬Desync ↔ CBoundary`（H1 载体） | 等价 | `SDCorrespondence.not_desync_iff_boundary` | 状态形式与 `CompSpec.Boundary` 形式 |
| R14 | `¬Desync → ∀ j, csingle j`（H1 载体） | 附加前提（蕴含） | `SDCorrespondence.no_desync_provenance` | 前提：`Incr cs` |
| R15 | `Desync → ¬csingle` | 独立（不成立） | `SDCorrespondence.desync_without_smuggling` | |
| R16 | `BoundaryDisc → ParseDisc`，`AcceptDisc → ParseDisc` | 蕴含 | `boundary_disc_parse`、`accept_disc_parse` | |
| R17 | `ParseDisc → BoundaryDisc` | 独立（不成立） | `parse_disc_not_boundary` | |
| R18 | `ProvFree P → ProvFree P'`（`P'` 更宽松） | 蕴含 | `SDRelations.provfree_policy_mono` | 族对策略单调 |
| R19 | `ProvFree` 是安全性质（前缀封闭） | 附加前提 | `SDCorrespondence.provfree_prefix` | 前提：`WF tr` |
| R20 | `ProvFree` 对上游事件封闭 | 附加前提 | `SDCorrespondence.provfree_upstream` | 前提：`WF (tr ++ [e])` |
| R21 | `ProvFree` 的组合（多跳） | 未定 | — | 开放问题 O3 |
| R22 | `ProvFree` 与 `Security.BoundaryI`、`OrderI`、`OriginI` 的关系 | 未定（仅经 R13、R12 间接） | — | 它们定义在 `h1_lreq` 上，带标签而非来源 |

不得把「未定」一栏当作默认假设。

## 4. 九个问题

### 4.1 请求走私究竟属于哪一种安全性质的违反？

**请求对应的来源完整性**（provenance integrity of request correspondence），不是内容完整性，也不是边界完整性。在本模型中就是 `ProvFree` 的违反：接收方提交的请求，其消息来源不是一个合法的、经授权的上游请求。（**SD09 修订：** 改为「消息结构完整性」的违反，即 `Purity`。`ProvFree` 还包含来源完整性和策略合规两层，见 v2 第 4.1 节。）

支撑：`integrity_provfree_independent`（与内容完整性互相独立）；`desync_without_smuggling`（与边界不等价）；`prefix_not_provfree`（前缀关系不能刻画它）。它是一个**安全性质**（safety，`provfree_prefix`）：违反总能在有限前缀上看到。

### 4.2 请求走私与请求不同步是否等价？

**不等价。** 在 HTTP/1.1 字节载体上，走私蕴含失步（`no_desync_provenance` 的逆否），失步不蕴含走私（`desync_without_smuggling`：读半个请求后拒绝或关闭）。（**SD09 修订：** 第一版只证明了 `csingle`，即字节区间上的来源，并没有涉及完整的 `ProvFree`；`desync_without_smuggling` 也只是一组偏移，不是一个满足 `ProvFree` 的执行。完整陈述现由 `SDCarrier.h1_smuggle_desync`、`h1_desync_provfree`、`h1_provfree_iff` 证明，见 v2 第 4.2 节。）在多路复用协议上「失步」没有协议无关的定义（见 `smuggling-taxonomy.md` 第 4 节），比较本身不成立。

### 4.3 请求边界是否是定义中不可缺少的概念？

**在通用定义中不是；在 HTTP/1.1 实例中是。** 通用定义只用来源（`ProvFree` 没有提到偏移）。在 H1 字节载体上，来源由字节区间计算，此时「无失步」（即 `CompSpec.Boundary`）推出来源正确（R14），是 H1 上判定走私最便宜的充分条件。H2/H3 中来源由流号给出，边界由帧层保证，不需要单独的边界条件。

### 4.4 请求身份与来源是否可以相互替代？

**不可以。** 本模型把三者分开：事件身份（`u_id`）、来源标签（`u_org`，谁发来的）、因果来源（`d_src`，由什么构成）。
- 来源标签不能替代事件身份：`origin_not_provfree`（来源标签一致而走私）、`provfree_not_origin`（无走私而来源标签错）。
- 内容不能替代身份：`same_content_distinct`、`prefix_not_provfree`。
- 身份本身也不够：`XSecure` 里身份由 `ids` 给出，只有当 `ids` 取自因果来源（`prov_ids`）时它才识别走私（R4、R5）。

### 4.5 定义是否依赖前端的主观意图？

**不依赖意图，但依赖参照点的选择。** 定义只用中间件的**接受**与**授权转发**事件作为「应当被提交的请求」，这是中间件实际做出的决策，不是它的意图。代价是：如果中间件自己就误解析了客户端的字节（客户端与中间件之间的解析差异），那么这次误解析产生的请求被当作「已接受」，在这一跳不算走私。要把它算进来，就要把参照点上移一跳（把客户端当作发送方、中间件当作接收方），这是观察语义 `Obs` 的选择，而不是定义的改变。

### 4.6 定义能否统一描述不同 HTTP 协议版本？

**能，以来源为接口。** `ProvFree` 不提及编码；`s_h2_ok` 是上游内容类型与下游不同、提交顺序与接受顺序不同的跨协议执行。各协议的差别全部落在「如何从执行算出 `d_src`」上：H1 用字节区间（`csrc`，已形式化），H2/H3 用流号与帧（`XSpec` 的提交表已经给出，但 SD 尚未把 `HReach`、`J3Reach` 的执行映射为 SD 轨迹，见开放问题 O2）。

### 4.7 哪些性质属于通用定义，哪些依赖具体部署策略？

| 通用（不受策略控制） | 由策略打开或参数化 |
| --- | --- |
| 全性（自发请求的集合由策略声明）| 单射（`p_fanout`：重试、镜像） |
| 纯性（无 `KData`）| 函数性（`p_fanin`：声明的合并） |
| 来源已被接受 | 顺序保持（`p_order`） |
| 因果性（授权先于提交）| 语义转换（`p_rel`，属于完整性） |

支撑：`retry_policy_dependent`、`h2_order_policy_dependent`、`s_health_ok`、`provfree_policy_mono`、`no_policy_independent_definition`。

### 4.8 现有的不走私定理能够支持新定义的哪些部分？

- `Refine.NoSmuggle` 及所有配对定理：给出 `PrefixFree`（R2），在位置来源下等于语义一致（R10）。来源部分（纯性、单射）只在把来源**设定**为位置的编码 `encode` 中成立；真实执行的来源是否就是位置，配对定理本身不证明。两条内容相同的请求可以掩盖一个 `KData` 提交（R8），所以单靠 `NoSmuggle` 推不出 `ProvFree`。
- `CompTrace.trace_safe`、`ChainTrace.chain_trace_safe`：在 H1 上给出每个可达状态的位置不变式，即 `¬Desync`（R13），再经 R14 给出来源正确。这是现有定理中**最接近**新定义的部分，但把它正式连到 `ProvFree` 需要在 `CompTrace` 的状态上计算 `d_src`（开放问题 O1）。
- `XSpec.XSecure`：给出全性、单射与语义一致；如果它的 `ids` 被证明是因果来源，它就给出 `ProvFree` 中除纯性、顺序、因果性以外的部分（R3 的逆方向，未证）。
- `ChainSecure`：只经 `XSecure` 分量（R6）。
- `Security`/`SecLattice` 的四个独立维度：`RequestI` 对应 `Integrity`；`BoundaryI` 对应 H1 的 `¬Desync`；`OriginI` 是标签一致，不是来源。

### 4.9 哪些问题仍然没有解决？

| 编号 | 问题 | 缺什么 |
| --- | --- | --- |
| O1 | 把 `CompTrace`/`ChainTrace` 的执行映射为 SD 轨迹，并证明 `trace_safe` 推出 `ProvFree` | 在 `CompTrace.st` 上按字节区间定义 `d_src`，并证明 `faithful_tr` 下它是位置来源 |
| O2 | 同上，对 `H2Chain.HReach`、`H3Chain.J3Reach` | 用 nginx 提交表 `h_cm` 定义 `d_src`；证明 `XSecure` 的 `ids` 就是因果来源 |
| O3 | `ProvFree` 的多跳组合定理 | 来源的复合：两跳的 `d_src` 如何合成；`KData` 在第二跳是否继承第一跳的角色 |
| O4 | 协议无关的失步定义 | 同时表达字节位置与流状态的连接状态抽象 |
| O5 | 安全影响 | 响应配对、权限主体、后端与缓存状态（`smuggling-taxonomy.md` 第 8 节） |
| O6 | 合并（`p_fanin`）的语义一致 | 当前 `SemConsistent` 是逐对的；声明的批处理需要集合到单个请求的关系 |
| O7 | 来源的可观察性 | `no_content_definition` 说明来源不可由内容观察；实际工具能观察到多少来源（例如 H2 流号可观察、H1 字节区间需要双方解析结果）需要单独刻画 |
| O8 | 「前端误解析客户端」是否归入走私 | 4.5 中参照点的选择；需要客户端—中间件一跳的执行模型 |

## 5. 结论

1. 没有一个脱离转发策略和观察语义的唯一通用定义：`no_policy_independent_definition` 与 `no_content_definition` 是这一点的形式化。走私应当被定义为参数化的性质族 `SmugglingFree(S, P, O)`。（**SD09 修订：** 前半句只对 `ProvFree` 族成立。结构违反不依赖策略，但仍依赖观察语义（`SDLayers.no_content_struct`）。）
2. 在这个族中，与策略无关的核心是**来源纯性 + 来源全性 + 因果授权**；多重性与顺序是策略参数；语义一致是完整性，应当分开陈述。
3. 现有的 `NoSmuggle` 是这个族在「一对一、保序、位置即来源、相等转换」这一点上的**充分条件**的一部分（缺纯性），不是充要定义；`XSecure` 在 `ids` 取自因果来源时更接近；`Boundary` 是 H1 上的充分条件。
4. 第一版基线：路线 C（`ProvFree`）为工作定义，A、B 保留为附加前提下的充分条件。O1、O2 是把现有定理接到新定义上最直接的下一步。
