# PS-FINAL：协议安全基础分支的最终总结与闭合

本文闭合协议安全基础（PS）分支。PS 研究的问题是：外部提出的 HTTP 协议安全主张，哪些能在模型中严格证明，哪些依赖额外假设，哪些属于经验或工程判断。PS-I 到 PS-V 的阶段报告与三份阶段总结（[`ps-ii.md`](ps-ii.md)、[`ps-iii.md`](ps-iii.md)、[`ps-iv.md`](ps-iv.md)）已经给出全部证明与评价；本文只做整理、审计与冻结，不引入新的定义或定理。

PS 分支共 21 个 Rocq 文件、<!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream PSCross PSFrame PSSplit PSIdent PSTrans PSClaims = 540 --> 540 条定理、引理与推论，全部在全局上下文下闭合。这一文件列表就是 PS 分支的全部；`scripts/check-ps.sh` 检查 `theories/PS*.v` 与它一致（第 9 节）。

评价状态沿用 PS-IV-E：

| 状态 | 含义 |
| --- | --- |
| `PROVED` | 原主张在明确形式化范围内成立 |
| `CONDITIONAL` | 增加明确前提后成立 |
| `REFUTED_IN_MODEL` | 已有机器证明否定该形式化命题 |
| `UNKNOWN` | 当前证据不足 |
| `OUT_OF_SCOPE` | 超出现有模型表达能力 |
| `EMPIRICAL` | 需要部署数据或统计证据 |

本文的结论都是模型内的评价，不构成攻击，也不针对任何真实部署。`REFUTED_IN_MODEL` 只否定写出的那个形式化命题，不否定原文作者的意图。

## 1. 五个最终问题

| 问题 | 最终判断 | 依据 |
| --- | --- | --- |
| HTTP/1.1 是否天然具有不可消除的歧义？ | 已建模范围内存在条件化的唯一性保证 | 两个读方都被 profile 覆盖、或都符合 `Allowed` 时，同一输入上共同接受唯一（`PSH1.ps1_conditional_framing`、`PSH1Conform.h1_intrinsic_framing`）；已建模中继满足局部义务时，链上的视图层面边界完整（`PSH1Chain.http_chain_integrity`）。到 RFC MUST 级需要桥梁（PS-Open-01），一般实现为 `UNKNOWN` |
| RFC 符合性是否足以保证端到端安全？ | 不足；仍需明确组合、转发及执行层义务 | 单读方正确不推出组合完整，需要写出类闭合（`PSCompose.integ_comp`、`integ_comp_needs_outputs`）；转发 Host 时后端保证依赖输入策略（`PSH1Defense.fwd_depends`）；Expect 的保证在 MUST 级不是内在的，证明实际需要「截断后不复用」（`PSH1Adequacy.expect_conditional_noreuse`） |
| HTTP/2+ 是否解决了请求走私？ | 已证明若干条件保证；整体主张超出模型 | 帧层边界在帧起点、干净扫描下确定（`PSFrame.h2_frames_coagree`）；内容一致还需要解码一致性（`PSClaims.frames_not_content`）；翻译保证来自翻译器合同（`PSTrans.h2_h1_guar`）；完整交付与实现符合性 `UNKNOWN`；「整个威胁类」`OUT_OF_SCOPE` |
| HTTP/2 在逻辑上是否唯一的方案？ | 对视图层面的边界完整而言，模型内已否定 | 全 HTTP/1.1 的已建模三中继链满足该性质（`PSH1Chain.http_chain_integrity`、`chain_nonempty`）；更强性质下的必要性 `UNKNOWN`；工程上是否唯一可行为 `EMPIRICAL` |
| 工程结论能有多强？ | 可以证明特定条件下的充分性，无法直接确定总体风险及长期可行性 | PS-V 的四种逻辑跳跃（[`ps-v16.md`](ps-v16.md) PS152）；协议之间的总体安全排序 `UNKNOWN`（PS-Open-23）；风险与长期维护为 `EMPIRICAL` 或 `OUT_OF_SCOPE` |

## 2. PS-I 到 PS-V 的研究问题与核心结果

| 阶段 | 报告 | 研究问题 | 核心结果 | 新增 | 累计 |
| --- | --- | --- | --- | --- | --- |
| PS-I | [`ps-v1.md`](ps-v1.md) | 外部主张怎样分类？「协议歧义」有哪几种？ | K01–K20 逐字核对与分类（M、E、P、G）；接受差异、边界歧义、语义差异、流解析差异四种歧义（`PSDefs`）；共同接受唯一性的一般判据（`below_common_coaccept`、`coaccept_unique_join`）；HTTP/1.1 条件分帧（`ps1_conditional_framing`） | 52 | 52 |
| PS-II-A | [`ps-v2.md`](ps-v2.md) | 模型中的结论何时属于规范？ | 角色化符合性；`Allowed` 读方被覆盖（`rfc_reader_covered`）；相对 `Allowed` 的内在分帧（`h1_intrinsic_framing`）；Expect 保证的层级（`expect_level`） | 47 | 99 |
| PS-II-B | [`ps-v3.md`](ps-v3.md) | 形式义务是否如实表达 RFC 原文？ | 五种翻译状态与迁移方向；稳健保证等价于 MUST 级（`should_robust_iff_must`）；`ob82` 是强化翻译（`ob82_strong`）；Expect 只需「截断后不复用」 | 61 | 160 |
| PS-II-C | [`ps-v4.md`](ps-v4.md) | 可实现行为怎样改变可表达性？ | 可表达 ⇔ 在可实现观察类上恒定（`expressible_iff`）；带可实现性前提的 #82 结论（`r82_unrep_w`） | 55 | 215 |
| PS-III-A | [`ps-v5.md`](ps-v5.md) | 局部保证怎样组合成系统保证？ | `Keeps` 与策略保持（`integ_policy`、`keeps_iff_all_hops`）；写出类闭合是组合的充分条件（`integ_comp`） | 见 [`ps-iii.md`](ps-iii.md) 第 1 节 | — |
| PS-III-B | [`ps-v6.md`](ps-v6.md) | HTTP 中继链能否保持边界？ | 读方 + 写方中继；`RwOk ∧ RwPres` 下有限链的视图完整（`http_chain_integrity`、`chain_nonempty`） | 同上 | — |
| PS-III-C1、C2 | [`ps-v7.md`](ps-v7.md)、[`ps-v8.md`](ps-v8.md) | 字段策略、校验与规范化的保证来源？ | 四类字段合同（`field_policy`）；继承与建立（`exact_inherits`、`const_independent`）；Host 实例 | 同上 | — |
| PS-III-D1、D2 | [`ps-v9.md`](ps-v9.md)、[`ps-v10.md`](ps-v10.md) | 最弱充分条件是什么？能否逐请求表达？ | `Preserve ⇔ WLP`（`preserve_iff_wlp`）；流层最弱条件 `spre`；逐消息可分解性判据（`decomp_iff`） | 同上 | 439 |
| PS-IV-A、B | [`ps-v11.md`](ps-v11.md)、[`ps-v12.md`](ps-v12.md) | 三种协议在什么观察上可比？帧边界是否确定？ | 共同观察与信息损失；帧层参数只拒绝（`h2_frames_only_rejects`）；HTTP/3 字节切分（`h3_bytes_coagree`） | 51 | 490 |
| PS-IV-C | [`ps-v13.md`](ps-v13.md) | 身份保证怎样比较？ | DA 多路复用历史上的身份等价式（`h1_ident_k3`、`h2_ident`、`h3_ident_obs`）；身份安全不推出交付 | 25 | 515 |
| PS-IV-D1 | [`ps-v14.md`](ps-v14.md) | 跨协议翻译保持什么？ | 翻译器合同下的边界与内容（`h2_h1_guar`）、Host（`h2_h1_host`）、位置身份（`h2_h1_positional`） | 23 | 538 |
| PS-IV-E | [`ps-v15.md`](ps-v15.md) | K13–K15 能得到什么评价？ | 六种状态；`frames_not_content`；`h3_h1_nonempty` | 2 | 540 |
| PS-V | [`ps-v16.md`](ps-v16.md) | 已证性质能支持多强的工程结论？ | 充分、必要与唯一的区分；K16、K17 评价；K01–K20 汇总；PS-F38–F40 | 0 | 540 |
| PS-FINAL | 本文 | 全分支综合与闭合 | 本文第 1–9 节 | 0 | 540 |

PS-III 各阶段的逐文件计数见 [`ps-iii.md`](ps-iii.md) 第 1 节。修正 PS-F01 到 PS-F40 都已写入各阶段报告。

## 3. K01–K20 的最终评价（冻结）

「原始主张」是 [`ps-v1.md`](ps-v1.md) PS01 逐字核对的原文要点；「形式化读法」是本项目为评价而写出的命题，不归于原文作者。一条主张按成分给出状态。这张表是 PS 的最终评价，替代 [`ps-ii.md`](ps-ii.md) 第 3 节与 [`ps-v16.md`](ps-v16.md) PS160 中的对应行；与 PS160 的差别只在 PS-F38–F40 已写入的措辞。

| 编号 | 原始主张（要点） | 形式化读法 | 最终状态 |
| --- | --- | --- | --- |
| K01 | HTTP/1.1 请求之间的边界很弱，是 fatal flaw | 数学成分：RFC 允许的选择本身不产生共同接受下的边界歧义 | 数学成分相对 `Allowed` 为 `CONDITIONAL`；RFC MUST 级 `UNKNOWN`；「fatal」`EMPIRICAL` |
| K02 | 请求在连接上直接拼接，长度机制有多种 | 连接是请求字节的拼接，长度由 Content-Length、chunked 与连接关闭决定 | `PROVED`（模型构造，不是独立定理） |
| K03 | 攻击者能制造请求结束位置的极端歧义 | 同一输入上两个符合 `Allowed` 的读方存在共同接受下的边界歧义；转发链上存在视图层面的边界歧义 | 同一输入：不存在，`CONDITIONAL`；已建模中继满足义务的链：不存在，`CONDITIONAL`；一般实现 `UNKNOWN` |
| K04 | 服务器链中最小的解析差异就能导致 desync | 任意解析差异都能移动边界 | `CONDITIONAL`：只有接受与拒绝之差时序列仍可比；能移动边界的差异需要越出 profile 的读法 |
| K05 | 「desync 只能由解析差异导致」是谎言 | 存在不来自任何 `BoundaryAmb` 的分歧 | `PROVED`（模型内见证）；客户端动作的 RFC 地位 `UNKNOWN` |
| K06 | 合法 Expect 在众多服务器上导致 0.CL desync | 实测陈述 | `EMPIRICAL`（本项目不复现） |
| K07 | 响应不包含代理解析所需的全部信息 | 响应方向 | `OUT_OF_SCOPE` |
| K08 | Lie 1、4、5（中间件寻址、多个头部块、提前响应） | 响应与连接管理 | `OUT_OF_SCOPE` |
| K09 | 不代理时 HTTP/1.1 才简单 | 单读方正确推出系统完整 | 该推出在一般定理意义上不成立，多跳还需写出类闭合：数学成分 `PROVED`；「simple」`EMPIRICAL` |
| K10 | 怕破坏旧客户端兼容而不做严格校验 | 实践陈述 | `EMPIRICAL` |
| K11 | 上游 HTTP/1.1 inherently insecure | 强读法：任意两个符合 RFC 的解析器都可能切出不同边界 | 强读法相对 `Allowed` 为 `REFUTED_IN_MODEL`（RFC MUST 级 `UNKNOWN`；该读法不归于作者）；部署读法 `EMPIRICAL` |
| K12 | 修补单个实现问题永远消除不了威胁 | 对未来的判断 | `EMPIRICAL` |
| K13 | HTTP/2+ 解决该威胁；消息长度零歧义 | 分帧不依赖接收方读法选择；边界唯一 ⇒ 端到端性质 | 长度无歧义 `CONDITIONAL`；与 HTTP/1.1 的强弱 `UNKNOWN`；「边界唯一 ⇒ 全部端到端性质」`REFUTED_IN_MODEL`；「solves」不是 `PROVED`；「整个威胁类」`OUT_OF_SCOPE`；「pretty much」`EMPIRICAL` |
| K14 | 上游 HTTP/2+ 使 desync 大幅减少 | 概率陈述 | `EMPIRICAL` |
| K15 | 降级引入第四种长度表示，更危险 | 翻译器引入额外长度决策并承担独立边界义务；第四种独立长度表示；风险比较 | 结构成分 `PROVED`（模型内）；严格的第四种独立表示 `UNKNOWN`；风险比较 `EMPIRICAL` |
| K16 | 唯一可行的长期方案是上游 HTTP/2 | K16a 一种方案；K16b 逻辑必要性；K16c 可行；K16d 长期 | K16a：已形式化的单跳边界、内容与身份保证 `CONDITIONAL`，完整交付与实现符合性 `UNKNOWN`，消除整个威胁类别 `OUT_OF_SCOPE`；K16b（视图层面边界完整）`REFUTED_IN_MODEL`；工程上唯一可行 `EMPIRICAL`；长期 `OUT_OF_SCOPE` |
| K17 | 启用前端规范化与校验；拒绝无需内容的方法携带内容；考虑关闭复用；警惕 WAF 说法；优先 Apache/nginx；定期扫描 | 各项隐含的数学成分 | 校验、规范化、配置重写、`qw_xok` 下的内容限制、Expect 类的关闭复用、WAF 保证：`CONDITIONAL`；K17b 必要性 `UNKNOWN`；「复用连接必然不安全」`UNKNOWN`；「all available options」`OUT_OF_SCOPE`；产品选择、扫描、厂商产品 `EMPIRICAL` |
| K18 | RFC 允许裸 LF，在前端之后可被利用 | 同一输入；转发情形 | 同一输入：边界不同则至少一方不符合 `Allowed`，`CONDITIONAL`；转发情形「前端读法必须不符合 `Allowed`」`UNKNOWN` |
| K19 | 防御成熟度类似 2002 年的缓冲区溢出 | 类比 | `EMPIRICAL` |
| K20 | 网站数量与赏金统计 | 统计 | `EMPIRICAL`（只登记） |

状态汇总：

| 状态 | 主张（按成分） |
| --- | --- |
| `PROVED` | K02、K05 存在见证、K09 数学成分、K15 结构成分 |
| `CONDITIONAL` | K01 数学成分、K03、K04、K13 长度、K16a 已形式化的单跳保证、K17 各数学成分、K18 同一输入 |
| `REFUTED_IN_MODEL` | K11 强读法、K13「边界唯一 ⇒ 全部端到端性质」、K16 逻辑必要性读法 |
| `UNKNOWN` | K01 与 K11 的 RFC MUST 级、K05 规范地位、K13 与 HTTP/1.1 的强弱、K15 第四种独立表示、K16a 完整交付与实现符合性、K17b 必要性、K17e 复用必然不安全、K18 转发情形 |
| `OUT_OF_SCOPE` | K07、K08、K13「整个威胁类」、K16a 整个威胁类别、K16 长期、K17「all available options」 |
| `EMPIRICAL` | K06、K10、K12、K14、K19、K20，以及 K01、K09、K11、K13、K15、K16、K17 的经验成分 |

术语说明：PS-I 把 K06、K10 记为 `OUT_OF_SCOPE`（实测），那时只有四种状态；PS-IV-E 引入 `EMPIRICAL` 后改记为 `EMPIRICAL`。这是词汇的细分，不是重新评价。

## 4. 否定性结论审计

逐条核对全部否定性结论的量词、前提、非空性与证据层。「被否定的命题」是形式化读法；否定一个全称命题用一个见证，否定一个存在命题需要全称证明。

### 4.1 对外部主张读法的否定

| 被否定的命题 | 量词 | 证据 | 前提与载体 | 非空 | 层 |
| --- | --- | --- | --- | --- | --- |
| K11 强读法：存在两个符合 RFC 的读方，在同一输入上共同接受而边界不同 | 存在 | 全称定理 `h1_intrinsic_framing`：任意两个符合 `Allowed` 的读方共同接受时边界相同 | 相对 `Allowed`，同一输入；RFC MUST 级 `UNKNOWN` | `Allowed` 非空（`rfc_reader_covered` 的 RFC 读方；`h1_coaccept_te_cl`） | S2 |
| K13：边界唯一 ⇒ 全部端到端性质 | 全称 | 各成分分别有反例或不可表达结论（[`ps-iv.md`](ps-iv.md) 第 3.2 节） | 其中 `h3_not_above_h2_delivery`、`frames_not_content` 在 HTTP 模型上，其余在抽象载体上 | 见证即实例 | S1–S3 |
| K16b：满足视图层面边界完整 ⇒ 上游 HTTP/2 | 全称 | 见证 `chain_nonempty`：全 HTTP/1.1 三中继链满足 `http_chain_integrity` 的前提 | 已建模组件（RFC 参考、nginx、HAProxy 函数模型）；写出类 `qw_ok`；只对视图层面性质 | 见证即实例 | S4/S5 |

### 4.2 对一般定理形式的否定（PS 内部）

| 被否定的命题 | 证据 | 载体 | 读法限制 |
| --- | --- | --- | --- |
| 共同接受一致性可传递 | `PSConform.coagree_not_transitive` | HTTP 函数模型 | 不说明具体链不安全 |
| 覆盖前提是平凡的 | `PSH1.cl0_reader_not_covered` | HTTP 模型 | 只说明前提有内容 |
| 流处处相等 ⇒ 边界相同 | `PSDefs.stream_eq_not_coaccept` | 抽象 bool 读方 | 单读方唯一与边界唯一的关系 |
| 按原文 Expect 的保证是内在的 | `PSH1Adequacy.expect_full_not_intrinsic_rfc82`；可实现版本 `PSH1Realize.expect_rfc82_not_intrinsic_w` | 三条义务的形式模型 | 对完整 RFC 义务集合 `UNKNOWN` |
| `NoReuse` 与 `ob82` 等价 | `PSH1Adequacy.noreuse_weaker` | Expect 模型 | 只说明合同可以更弱 |
| 逐跳完整 ⇒ 组合完整（无写出类闭合） | `PSCompose.integ_comp_needs_outputs`；`SDTrans.hops_si_not_e2e` | 抽象 bool 跳；SD 玩具跳 | 否定一般定理，不说明每个安全系统都必须满足写出类闭合 |
| 只校验首条请求足够 | `TwoHop.first_request_validation_bypass` | HTTP 模型 | Host 校验性质 |
| `Preserve` ⇒ `Establish` | `PSH1Defense.exact_inherits` | 抽象 | 继承与建立的区分 |
| 抽象合同不比实现要求更强 | `PSWlp.contract_stronger_than_impl` | 抽象关系 | 单调性方向 |
| 前缀交付下流条件可逐消息表达 | `PSStream.prefix_not_decomp` | bool 载体 | 最大逐消息充分策略 `UNKNOWN` |
| 接受集合包含是安全序；HTTP/3 在接受上至少与 HTTP/2 一样 | `PSCross.h3_not_above_h2_delivery` | HTTP 模型实例 | 只否定这一方向；一般排序 `UNKNOWN` |
| 共同观察能表达连接位置、流标识、`:authority` | `h1_boundary_unrep`、`h2_stream_unrep`、`h2_authority_unrep` | 流标识在扩展载体上 | 可达集合上流身份 `UNKNOWN`（PS-Open-19） |
| 身份安全 ⇒ 完整提交、至少一次交付 | `PSIdent.msafe_not_complete`、`msafe_not_delivery` | 抽象历史 `mhist nat` | 性质独立性，不是 HTTP 实例 |
| 帧层一致 ⇒ 内容一致 | `PSClaims.frames_not_content` | 两个模型允许的解码器函数（占位，不是 HPACK） | 固定解码器是充分条件，不说明是必要条件 |

### 4.3 撤回或降级的否定

| 原评价 | 现状态 | 原因 |
| --- | --- | --- |
| 「复用连接本身必然不安全」`REFUTED_IN_MODEL`（PS-V 初稿，PS158） | `UNKNOWN` | PS-F40：`ESPool.es_pool_safe` 是可达池执行上的条件全称保证；否定需要一条实际发生复用的可达执行，已有可达见证 `ESPoolWitness.two_conns` 每连接只有一条请求，没有复用 |
| 「关闭复用不是唯一方案」 | `UNKNOWN` | 同上 |
| 「HTTP/3 比 HTTP/2 不安全」类一般排序 | `UNKNOWN` | PS-F35：只否定特定方向 |

审计结论：现存的 `REFUTED_IN_MODEL` 都有明确的见证或全称定理，量词方向与证据类型一致，载体与层已写明。PS-F40 是本轮唯一改变状态的条目；它不影响核心结论。

## 5. 保证矩阵

| 性质 | HTTP/1.1 | HTTP/2 | HTTP/3 | HTTP/2、HTTP/3 → HTTP/1.1 翻译 |
| --- | --- | --- | --- | --- |
| 单跳边界 | `CONDITIONAL`：覆盖或 `Allowed` 前提下同一输入共同接受唯一 | `CONDITIONAL`：帧起点、干净扫描下帧与消费字节相同 | `CONDITIONAL`：帧一致；字节切分一致经辅助关系 | `CONDITIONAL`：翻译器合同（整条消息、由 DATA 计算长度、`h1_ok`）下对任意后端 profile |
| 内容 | `CONDITIONAL`：共同观察一致 | `CONDITIONAL`：需要解码器固定；帧层一致本身不够 | 同 HTTP/2 | `CONDITIONAL`：方法、内容相等；目标为配置决定的转换 |
| 字段与 Host | `CONDITIONAL`：中继义务下 Host 策略保持、规范化与配置建立；Host 以外 `UNKNOWN` | 共同观察上 `:authority` 不可表达 | 同 HTTP/2 | `:authority` 存在时 Host 恰好一个；缺失时 `UNKNOWN` |
| 身份 | `CONDITIONAL`：`MSafe ⇔ K3Formula` | `CONDITIONAL`：`Routed` 下 `MSafe ⇔ NoDup`；可达状态（S5） | `CONDITIONAL`：结构完整性下；可达状态（S5） | 位置对应，单射保序；与 DA 的桥 `UNKNOWN` |
| 交付与活性 | 至多一次最终交付（ES）；完整交付、活性 `UNKNOWN`（PS-Open-16） | 至多一次（ES）；其余 `UNKNOWN` | `UNKNOWN`（PS-Open-25） | 写出类内完整交付；下游 `UNKNOWN` |
| 多跳组合 | `CONDITIONAL`：中继链（视图、字段） | 未建立 | 未建立 | 翻译跳与下游按 `integ_comp` 组合；与 `qwrite` 中继链的对接未建立 |
| 连接复用 | Expect 类不复用充分；ES 池模型（长度前缀载体）可达执行上的条件保证；「复用必然不安全」`UNKNOWN` | — | — | — |
| 协议间排序 | 无总体排序；接受集合包含不是安全序；稳健性强弱未建立（`UNKNOWN`） | | | |

每一格都是条件结论或未知，前提在各协议上不同，前提之间没有建立蕴含关系。逐项定理见 [`ps-iv.md`](ps-iv.md) 第 5 节与 [`ps-iii.md`](ps-iii.md) 第 3 节。

## 6. 开放问题与归属

PS 闭合后不再开启 PS-VI。开放问题按后续研究方向归属：

- **Profile 3.0 / PES**：profile 准确性、规范到 profile 的覆盖、可实现集合。
- **主线（实现符合性与精化）**：函数模型与源码、实现与帧模型的对应。
- **AR（索引、复现与证据）**：证据层、复现入口、统计与经验材料。
- **ES / INV**：交付、活性、连接状态。
- **保留在 PS 文档中的理论问题**：不归属到实现或证据方向的数学问题，作为已登记的开放问题保留，不再在 PS 内展开。

| 编号 | 问题 | 状态 | 归属 |
| --- | --- | --- | --- |
| PS-Open-01 | `Allowed` 与完整 RFC MUST 符合集合的包含关系 | 开放 | Profile 3.0 / PES |
| PS-Open-02 | RFC 原文与形式化义务的一致性 | 部分 | Profile 3.0 / PES |
| PS-Open-03 | 合理理由集合 `Adm` 的具体语义 | 开放 | Profile 3.0 / PES |
| PS-Open-04 | A100：#100 服务器的后端观察 | 开放 | 主线（实现符合性） |
| PS-Open-05 | 可实现集合 `W` 的现实证据 | 开放 | AR |
| PS-Open-06 | `NoReuse` 是否为最弱充分条件 | 开放 | 保留（理论） |
| PS-Open-07 | HTTP 组件之间的写出类闭合（转发客户端字段、chunked 写方） | 部分 | 主线（实现精化） |
| PS-Open-08 | Host 以外的策略保持 | 部分 | 主线（实现精化） |
| PS-Open-09 | 防御合同的最弱形式 | 已解决（数学层面） | — |
| PS-Open-10 | 流层面链与 `MidChain` 的对应 | 开放 | 主线 |
| PS-Open-11 | `IPFieldAudit` 合同与 `qwrite` 中继的对应 | 开放 | 主线（IP 与 PS 的连接） |
| PS-Open-12 | 非平凡 Host 规范化的 `GOk` 与 RFC 9110 比较规则 | 开放 | Profile 3.0 / PES |
| PS-Open-13 | 规范化与校验的组件级依赖见证 | 开放 | 主线 |
| PS-Open-14 | 消息层最弱性 | 已解决（确定性流谓词层面） | — |
| PS-Open-15 | 合同语言中可表达、组件可实施的最弱条件 | 开放 | 保留（理论） |
| PS-Open-16 | 非空交付、完整交付与活性 | 开放 | ES / INV |
| PS-Open-17 | HTTP 链在哪些输入上完整交付 | 开放 | ES / INV |
| PS-Open-18 | 不可精确逐消息表达时的最大逐消息充分策略 | 开放 | 保留（理论） |
| PS-Open-19 | 共同消息内容能否在可达集合上恢复流身份 | 开放 | 保留（理论；DA） |
| PS-Open-20 | 翻译器后端连接与 DA `mhist` 的桥 | 开放 | 主线 |
| PS-Open-21 | `:authority` 缺失时翻译后 Host 的来源与唯一性 | 开放 | 主线（翻译器实现） |
| PS-Open-22 | HPACK/QPACK 连接状态下的解码一致性 | 开放 | 主线（实现精化） |
| PS-Open-23 | 协议稳健性与安全排序的标准 | 开放 | 保留（理论） |
| PS-Open-24 | 长度表示的独立性与计数标准 | 开放 | 保留（理论） |
| PS-Open-25 | HTTP/3 最终交付至多一次 | 开放 | ES / INV |
| （新登记，不编号） | 连接池模型中实际发生复用的可达见证（PS-F40） | 开放 | ES / INV |

经验性材料（K06、K10、K12、K14、K19、K20 及各主张的经验成分）、翻译器配置与部署分布归 AR，本项目只登记，不开展实证研究。

## 7. 与其他分支的一致性

PS 只引用其他分支的定义与定理，没有修改它们。

| 分支 | PS 引用的对象 | 一致性 |
| --- | --- | --- |
| SD | `SDGeneric`、`SDTrans`（`hops_si_not_e2e`）、`SDGenericH1/H2/H3` | HTTP/1.1 身份安全恰好是 SD 的 K3 条件（`PSIdent.h1_ident_k3`）；PS 的逐跳反例与 SD 的同向；不把函数确定性当作协议确定性 |
| Profile | `Exec`、`Main`、`Ambiguity.req_unique`、`Mono` | PS 的 HTTP/1.1 结论对全部已形式化 profile 成立；profile 准确性本身不由 PS 判断，归 Profile 3.0 / PES；profile 冻结未变 |
| ES | `ESPool.es_pool_safe`、`final_unique`、ES190 | ES 的交付结论在长度前缀载体上，PS 只作为 HTTP/2 前端与连接池的条件保证引用；ES 不覆盖 HTTP/3（PS-Open-25）；PS-F40 不改变 ES 的任何结论 |
| IP | `IPCompose`（`PSCompose`、`PSTrans` 等） | PS 的组合定理建立在 IP 的关系复合上；`IPFieldAudit` 与 `qwrite` 的对应未建立（PS-Open-11） |
| IL | `ILCore.greatest` | PS 的最弱条件唯一性复用 IL 的最大元定义 |
| PF | `PFTrace`、`PFTransfer`、`PFExpress` | PS-II-C 的可表达性复用 PF 的 `Sys` 与 `Expressible`；PS 的可实现集合是 PF 的参数实例 |
| DA | `DAMux`、`DAH1`、`DAH2Obs`、`DAH3Obs` | 身份比较在 DA 的多路复用历史上；身份级恰好一次提交与 ES-FINAL 的生命周期交付区分（PS-F32） |

上述分支的冻结检查在本阶段重新运行，结果不变（第 8 节）。

## 8. 公理、复现、历史冻结与 CI

- **公理。** `scripts/check-ps.sh` 对 540 条 PS 结果运行 `Print Assumptions`，全部 `Closed under the global context`；源文件中没有 `Admitted`、`admit`、`Axiom`、`Parameter`、`Conjecture`，不用函数外延性或经典公理。
- **复现。** `nix develop --command scripts/check-ps.sh` 从源码编译全部 `theories/PS*.v`，检查三个冻结清单、全部 `ps-count` 标记与当前总数、PS 文件列表与本文一致，并检查公理。CI 的同名作业运行同一脚本。
- **历史冻结。** PS-II（204 段）、PS-III（210 段）、PS-IV（149 段）的冻结清单在 PS-V 与 PS-FINAL 中未改变。SD、DA、IL、ES、INV、IP、PF、Profile 的冻结与检查在本阶段重新运行，均通过：`check-sd.sh`（765 条）、`check-da.sh`（256 条）、`check-il.sh`（283 段冻结，896 条）、`check-ip.sh`（v1.0 冻结，1139 条）、`check-es.sh`（SD 279 段、ES 1241 段冻结，2057 条）、`check-inv.sh`（816 段冻结，544 条）、`check-pf.sh`（822 条）、`check-profile-v1.py`、`check-profile-v2.py`；EV 由 `check-ev.py` 检查。
- **CI。** 每个 PS 阶段的 PR 都在全部检查通过后合并；本阶段同样。

## 9. 最终冻结与闭合

- **PS 分支闭合。** PS 的 Rocq 文件固定为本文开头标记中的 21 个文件。`scripts/check-ps.sh` 检查 `theories/PS*.v` 的集合与该列表相同：新增 PS 文件会使检查失败，除非新开分支并在文档中说明解冻。
- **定义与陈述。** 由三个冻结清单覆盖，机制见 [`ps-iv.md`](ps-iv.md) 第 1 节；PS-V 与 PS-FINAL 没有新增定义或定理，不需要新的冻结集合。
- **评价。** 第 3 节的 K01–K20 表是最终评价。之后对评价的修改需要新的文档说明原因与证据，不直接改写本表。
- **不再开启 PS-VI。** 后续工作按第 6 节的归属在 Profile 3.0 / PES、主线与 AR 中进行。

PS 的总结论：已证的协议安全性质是条件性的。它们能说明某个方案在列出的前提下充分，能用模型中的见证或全称定理否定特定的形式化读法，但不能把条件充分推成工程可行、唯一、长期有效或总体风险更低。消息边界确定性、消息语义一致性、身份完整性、交付与端到端安全性需要分别论证。这些结论的原创性需要文献对照与外部评价，本文不作主张。
