# PS-V：工程防御主张的形式化评价（PS151–PS160）

PS-I 到 PS-IV 建立了 HTTP/1.1 的条件唯一性、规范义务与语义充分性、多跳组合与跨协议比较。PS-V 用这些已证结论评价 PS01 登记的两条工程主张 K16、K17，并汇总 K01–K20 的最终评价。本阶段回答的问题是：已经证明的协议安全性质，能支持多强的工程结论。

评价状态沿用 PS-IV-E：

| 状态 | 含义 |
| --- | --- |
| `PROVED` | 原主张在明确形式化范围内成立 |
| `CONDITIONAL` | 增加明确前提后成立 |
| `REFUTED_IN_MODEL` | 已有机器证明否定该形式化命题 |
| `UNKNOWN` | 当前证据不足 |
| `OUT_OF_SCOPE` | 超出现有模型表达能力 |
| `EMPIRICAL` | 需要部署数据或统计证据 |

`REFUTED_IN_MODEL` 只否定写出的那个形式化命题，不否定原文作者的意图，也不说明任何真实部署安全或不安全。

本阶段遵守以下约束：

- 优先复用已有证明。不新增实现 profile，不扩张协议模型，不开展新的实证研究，不增加攻击实例。
- 四种逻辑跳跃逐一核对：
  - 存在条件安全定理，不代表存在工程上可行的完整方案；
  - 存在一种安全方案，不代表该方案具有唯一性；
  - 某项防御在特定模型中充分，不代表它在所有部署中充分；
  - 当前缺少其他方案的证明，不代表其他方案不可能存在。

本阶段没有新增定理。PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream PSCross PSFrame PSSplit PSIdent PSTrans PSClaims = 540 --> 540 条，全部在全局上下文下闭合。PS-II、PS-III、PS-IV 的冻结清单不变。

## PS151 主张拆分

原文见 [`ps-v1.md`](ps-v1.md) PS01。

| 子主张 | 原文 | 量词与形式 | 适用范围 | 类别 |
| --- | --- | --- | --- | --- |
| K16a | "the only viable long-term solution is upstream HTTP/2"：上游 HTTP/2 是一种解决方案 | 充分性：采用上游 HTTP/2 ⇒ desync 威胁被消除 | 上游连接 | M + G |
| K16b | 同上，「only」 | 唯一性：任何可行的长期方案都是上游 HTTP/2；逻辑必要性：满足安全性质 ⇒ 上游 HTTP/2 | 所有部署 | M + G |
| K16c | 同上，「viable」 | 工程可实现性 | 现实部署 | G + E |
| K16d | 同上，「long-term」 | 随时间维持：实现演化、维护成本 | 未来 | G + P |
| K17a | "Enable all available normalization and validation options on the front-end server" | 建议；隐含：启用后后端得到安全保证 | 前端 | G（含 M 成分） |
| K17b | "Reject requests that have a body, if the method doesn't require one to be present (GET/HEAD/OPTIONS)" | 建议；隐含：该限制消除一类偏差 | 前端 | G（含 M 成分） |
| K17c | 优先用 Apache/nginx | 产品选择 | 部署 | E + G |
| K17d | 定期扫描 | 运维实践 | 部署 | E + G |
| K17e | "consider disabling upstream connection reuse" | 建议；隐含：不复用消除连接内的边界错位 | 上游连接 | G（含 M 成分） |
| K17f | "be wary of vendor claims that WAFs can thwart desync attacks" | 警示；隐含：WAF 的保证依赖条件 | WAF 部署 | G（含 M 成分） |

K17 的前提语境是「无法升级到 HTTP/2 时」。K17 各项是建议，不是全称主张；评价的是它们隐含的数学成分。

## PS152 充分性、必要性与唯一性

对一个系统类 `Sys`、一个安全性质 `P` 与一个方案（系统上的条件）`S`：

| 关系 | 形式 | 否定它需要 |
| --- | --- | --- |
| 充分 | `∀ s ∈ Sys, S s ⇒ P s` | `Sys` 中满足 `S` 但不满足 `P` 的系统 |
| 必要 | `∀ s ∈ Sys, P s ⇒ S s` | `Sys` 中满足 `P` 但不满足 `S` 的系统 |
| 唯一 | `S` 充分，且每个充分方案 `S'` 都与 `S` 在 `Sys` 上等价（或蕴含 `S`） | 另一个充分方案 `S'`，与 `S` 不等价 |

已有的 PS 结论与这三者的关系：

- PS-III 的组合定理全是充分条件；必要性只在「对所有满足前提的跳」这类一般定理意义上成立（`PSCompose.keeps_iff_all_hops`），或作为相对合同的最弱性（`PSWlp.wlp_greatest`、`PSStream.spre_greatest`），不对具体安全系统主张必要性（PS-F14）。
- 必要性与唯一性都相对一个系统类 `Sys` 与一个性质 `P`。换一个 `Sys`（比如加入部署约束）或换一个 `P`（比如从视图层面的边界完整换成端到端安全），结论可以改变。
- 对必要性或唯一性的否定，可以由模型中的一个见证给出；对它们的肯定，需要对整个 `Sys` 的全称证明。本仓库没有这样的全称证明。

四种跳跃对应如下：

| 跳跃 | 错在哪里 |
| --- | --- |
| 条件安全定理 ⇒ 工程上可行的完整方案 | 定理只说前提成立时结论成立；前提能否在部署中实现、实现成本多少不在定理内 |
| 存在一种安全方案 ⇒ 唯一 | 唯一需要否定所有其他方案，一个见证不够 |
| 特定模型中充分 ⇒ 所有部署中充分 | 充分性相对模型的 `Sys`；部署可能落在 `Sys` 之外 |
| 缺少其他方案的证明 ⇒ 其他方案不可能 | 缺少证明是 `UNKNOWN`，不是否定 |

## PS153 HTTP/1.1 的条件安全定理及其完整前提

| 结论 | 定理 | 完整前提 | 层 |
| --- | --- | --- | --- |
| 两个 profile 读同一输入时共同接受唯一 | `PSH1.h1_coaccept_unique`、`Ambiguity.req_unique` | 读方是已形式化的 profile；同一字节串；观察为 `req_sim` 与剩余字节 | S2 |
| 读法被 profile 覆盖的两个接收方边界相同 | `PSH1.ps1_conditional_framing` | 每个读方被某个 profile 覆盖 | S2 |
| 相对 `Allowed` 的内在分帧 | `PSH1Conform.h1_intrinsic_framing` | 两个读方都符合 `Allowed`；到 RFC MUST 级需要桥梁（`must_framing_if_bridge`） | S2 |
| Expect 情形下不复用连接充分 | `PSH1Adequacy.expect_conditional_noreuse` | MUST 级三条义务模型；`NoReuse` | S3 |
| 中继链末端读到前端视图的前缀 | `PSH1Chain.http_chain_integrity`；非空 `chain_nonempty` | 每跳读方忠实、写方满足 `RwOk ∧ RwPres`，末端读方忠实；写出类 `qw_ok`；视图层面（方法、目标、内容） | S4；实例 S5 |
| 字段策略沿链保持 | `PSH1Field.field_policy`、`host_policy_hfwd` | 字段感知中继的局部义务；复合合同下兼容的策略；单个字段名 | S4/S5 |
| Host 策略的继承与建立 | `PSH1Defense.host_ngx_preserve`、`host_ngx_establish`、`host_normalize_establish`、`mixed_last_config` | 写出类 `WH`；末端 nginx 函数模型读方；`GOk`；规范化幂等；输入策略假设（继承时） | S5 |
| 逐条校验下的 Host 安全 | `TwoHop.validation_each_safe` | 每条请求都校验；后端忠实；只覆盖 Host 性质 | S4/S5 |
| 内容偏差在受限写出类上无害 | `BodyDev.faithful_xspec` | 写出类 `qw_xok d`（不带内容） | S4 |
| WAF 的条件保证 | `Waf.waf_no_bypass` | 规则集 `full`；后端在 `P` 上忠实；前端写出落在 `F ⊆ P` | S4 |
| 连接池（含复用）的安全 | `ESPool.es_pool_safe` | `PReach` 可达的池执行（长度前缀载体，FIFO，单连接为 `CompTrace`） | S3 |
| 消息流上的最弱充分条件 | `PSStream.policypres_iff_forall_spre`、`complete_iff` | 确定性跳；完整交付时等于逐消息 `WLP` | 抽象 |

这些都是充分条件。它们说明在列出的前提下 HTTP/1.1 系统可以有边界与策略保证；它们不说明这些前提在现实部署中容易或能够满足。

## PS154 K16 的「唯一」：逻辑必要性

**K16a（上游 HTTP/2 是一种方案）。** 沿用 PS-IV 已经限定的结论（[`ps-iv.md`](ps-iv.md) 第 6 节），按成分评价，不合并成一个总体状态（PS-F38）：

| 命题 | 状态 |
| --- | --- |
| 已形式化的单跳边界、内容与身份保证 | `CONDITIONAL` |
| 完整交付与实现符合性 | `UNKNOWN` |
| 消除整个威胁类别 | `OUT_OF_SCOPE` |
| 上游 HTTP/2 是工程上唯一可行的方案 | `EMPIRICAL` |

`CONDITIONAL` 只覆盖第一行；它不是 K16a 整体的状态，也不是 `PROVED`。

**K16b（唯一 / 必要）。** 取形式化读法：系统类 `Sys` 为已建模的 HTTP 中继链，性质 `P` 为「末端读方读到前端转发视图的前缀」（PS-III-B 的视图层面边界完整），方案 `S` 为「上游使用 HTTP/2」。

- `PSH1Chain.http_chain_integrity` 与 `chain_nonempty` 给出一条全 HTTP/1.1 的三中继链（RFC 参考、nginx、HAProxy 函数模型），它满足前提，因而满足 `P`，而不满足 `S`。
- 所以「满足 `P` ⇒ 上游 HTTP/2」在这一读法下为 **`REFUTED_IN_MODEL`**。

这一否定的范围：

- 只对视图层面的性质、已建模的组件与写出类成立。换成更强的性质（字段全集、响应方向、交付、活性）时，必要性为 `UNKNOWN`。
- 它不说明 HTTP/1.1 方案的前提（每跳读方忠实、写方义务）在现实中可以维持；那是 K16c、K16d 的问题。
- 它也不说明上游 HTTP/2 不好：K16a 仍是条件成立。

「唯一可行」作为工程判断（K16b 加上 K16c）为 **`EMPIRICAL`**：判断哪些方案在现实中可行，需要部署与维护证据，而模型中存在一个非 HTTP/2 的充分方案只否定逻辑必要性，不否定工程上的唯一性。

## PS155 K16 的「长期可行」：模型的表达能力

模型能表达的：

- 对参数的稳健性。HTTP/1.1 的结论对所有已形式化的 profile 成立（`req_unique`），HTTP/2、HTTP/3 的帧层结论对所有接收方参数成立（`h2_frames_only_rejects`）。这是「在已形式化的选择空间内换一个选择，结论不变」，可以看作一种静态的稳健性。
- 前提的位置。每条保证都列出了由谁承担哪条前提（PS-III 的局部义务，PS-IV 的翻译器合同与 PS147 的义务分配）。

模型不能表达的：

- 时间维度：实现的版本演化、新功能引入的新偏差、修复的引入与回归。
- 成本：维护、监控、迁移与性能代价。
- 生态：哪些实现会被部署、配置会怎样漂移。

所以「长期」**`OUT_OF_SCOPE`**；「可行」（K16c）**`EMPIRICAL`**。模型能提供的只是：HTTP/1.1 方案的前提落在每个中继的读方忠实与写方义务上，需要对每个实现、每个版本分别建立（PS-I 已登记的结构事实，K12）；HTTP/2+ 方案的前提落在帧起点、解码一致性与实现符合性上（PS-IV）。两组前提的长期维护成本无法在模型中比较。

## PS156 K17a：前端规范化与校验

PS-III-C2 把后端保证的来源分为「继承」（`Preserve`）与「建立」（`Establish`）。按这一区分评价 K17a：

| 成分 | 保证来源 | 定理 | 状态 | 前提与限制 |
| --- | --- | --- | --- | --- |
| 前端校验 | 继承：后端保证依赖输入策略 | `PSCompose.contract_compose`、`TwoHop.validation_each_safe`、`PSH1Defense.field_preserve`、`host_ngx_preserve` | `CONDITIONAL` | 每条请求都校验（只校验首条不够：`TwoHop.first_request_validation_bypass`）；写出类闭合；后端忠实；`Keeps`；已证实例只有 Host |
| 规范化 | 建立：幂等规范化建立规范形 | `PSH1Defense.normalize_establish`、`host_normalize_establish` | `CONDITIONAL` | `GOk N`、幂等；对规范化后值的其他策略仍是继承；非平凡规范化（大小写折叠等）`UNKNOWN`（PS-Open-12） |
| 配置重写 | 建立：不依赖前端校验 | `PSH1Defense.const_independent`、`mixed_last_config` | `CONDITIONAL` | 域非空；配置中继之后的中继保持配置值 |
| 最弱校验条件 | 逐消息校验充分 ⇔ 流提升包含于 `spre` | `PSStream.policypres_iff_forall_spre`、`complete_iff` | `PROVED`（抽象定理） | 完整交付时等于逐消息 `WLP`；只有前缀交付时逐消息条件一般不精确 |
| 「all available options」足够 | — | — | `OUT_OF_SCOPE` | 「所有可用选项」依赖具体产品，不在模型内 |
| Host 以外的字段 | — | — | `UNKNOWN` | PS-Open-08 |

K17a 隐含的数学成分在列出的前提下成立。「启用所有选项」作为完整防御是否足够，是部署问题。

## PS157 K17b：请求方法与内容限制

| 命题 | 定理 | 状态 | 说明 |
| --- | --- | --- | --- |
| 写出类满足 `qw_xok d` 时，已建模的内容偏差后端在其上忠实 | `BodyDev.faithful_xspec`（在 `qw_xok d` 上忠实）+ `Refine.compose` | `CONDITIONAL` | 前提是 `qw_xok d w := qw_ok_ctl w ∧ (bd_skip d (qw_m w) (qw_t w) = false ∨ qw_body w = [])`；见下文 |
| 该限制对已建模偏差是必要的 | — | `UNKNOWN` | 没有必要性证明；也没有不需要该限制的替代方案的否定 |
| 该限制覆盖其他偏差 | — | `UNKNOWN` | 只覆盖已建模的一类偏差 |
| 方法集合恰为 GET/HEAD/OPTIONS | — | `OUT_OF_SCOPE` | 方法集合的选择取决于应用语义 |

`qw_xok` 的读法（PS-F39）：

- 不带内容（`qw_body w = []`）只是满足第二个合取项中一个析取支的充分方式；偏差不作用于该方法与目标（`bd_skip … = false`）时，带内容的请求也满足它。
- 第一个合取项 `qw_ok_ctl w` 仍然必须成立，内容限制不能替代控制字段上的写出义务。
- 定理不证明所有请求都必须不带内容，也不证明只能按方法拒绝内容。
- 选择 GET/HEAD/OPTIONS 作为拒绝内容的方法集合，是定理之外的应用语义假设：它把 `bd_skip` 为真的那些请求近似为这几个方法。

## PS158 K17e、K17f：连接复用与 WAF

**K17e（考虑关闭上游连接复用）。**

| 命题 | 定理 | 状态 | 说明 |
| --- | --- | --- | --- |
| Expect 情形下不复用连接是充分的 | `PSH1Adequacy.expect_conditional_noreuse` | `CONDITIONAL` | MUST 级三条义务模型；只覆盖 Expect/100-continue 截断类 |
| `NoReuse` 比强化合同 `ob82` 更弱 | `PSH1Adequacy.noreuse_weaker` | `PROVED` | `ob82` 蕴含 `NoReuse`，反之不成立 |
| 复用连接本身必然不安全 | `ESPool.es_pool_safe`（条件全称保证） | `UNKNOWN` | 见下文；没有引用到实际发生复用的可达执行 |
| 每连接边界完整足以保证连接池安全 | `ESPoolWitness.w_assign`、`w_isolation` | `REFUTED_IN_MODEL` | 抽象快照：每连接边界性质成立，而分配或隔离失败；这些快照在 `ESPool` 中不可达 |
| 关闭复用在一般情形下充分 | — | `UNKNOWN` | 其他非分帧类分歧未建模 |
| 性能代价是否可接受 | — | `OUT_OF_SCOPE` | — |

「复用连接本身必然不安全」的评价（PS-F40）。这里「复用」指一条可达执行中，同一逻辑连接承载至少两条请求，或一个槽位在回收后分配给新的逻辑连接。

- `ESPool.es_pool_safe` 是条件全称保证：对 ES 池模型（长度前缀载体，不是 HTTP/1.1 字节）中每个 `PReach` 可达状态，局部边界、隔离、分配完整、生命周期、日志、全局来源与至多一次都成立。模型的转移允许复用。
- 要否定「复用必然不安全」，还需要一条实际发生复用的可达执行。已有的可达见证 `ESPoolWitness.two_conns` 是两条连接、各一条请求（`c_reqs = [[0];[1]]`），没有复用；`w_assign`、`w_isolation`、`w_local`、`w_lifecycle` 是不可达的抽象快照。仓库中没有找到实际发生复用的可达见证。
- 所以保留 `es_pool_safe` 作为条件保证，该否定性评价暂记为 `UNKNOWN`。本阶段不为此扩张 ES 模型。

所以「关闭复用」在已建模的 Expect 类中是一种充分的方案；它是否唯一、复用是否必然不安全，现有证据不能判定。原文只说「consider」，没有主张必要性，与模型相容。

**K17f（警惕 WAF 能阻止 desync 的说法）。** `Waf.waf_no_bypass`：WAF 的保证需要规则集 `full`、后端在相应类上忠实、前端写出落在该类中；条件不满足时已有模型见证。评价：数学成分 `CONDITIONAL`（WAF 的保证是条件保证），与原文的警示相容；对具体厂商产品的判断 `EMPIRICAL`。

**K17c、K17d（优先 Apache/nginx、定期扫描）。** `EMPIRICAL`。模型中 nginx 函数模型写方满足中继义务（`PSH1Chain.rw_ngx_ok`），这是函数模型层面的事实（S5），不是对产品的比较。

## PS159 K16、K17 证据矩阵

| 子主张 | 状态 | 机器证明 | 前提 | 层 | 缺口 |
| --- | --- | --- | --- | --- | --- |
| K16a 已形式化的单跳边界、内容与身份保证 | `CONDITIONAL` | PS-IV：`h2_frames_coagree`、`h2_full_coagree`、`h2_ident`、`h2_h1_guar` | 帧起点、干净扫描、解码一致性、`Routed`、无降级 | S2–S5 | 见下三行 |
| K16a 完整交付与实现符合性 | `UNKNOWN` | — | — | — | PS-Open-25、实现精化 |
| K16a 消除整个威胁类别 | `OUT_OF_SCOPE` | — | — | — | 威胁类无形式定义 |
| K16b 逻辑必要性（视图层面边界完整） | `REFUTED_IN_MODEL` | `http_chain_integrity`、`chain_nonempty` | 已建模组件、写出类 `qw_ok` | S4/S5 | 更强性质下的必要性 `UNKNOWN` |
| K16b + K16c 工程上唯一可行 | `EMPIRICAL` | — | — | — | 部署与维护证据 |
| K16d 长期 | `OUT_OF_SCOPE` | — | — | — | 模型无时间与成本维度 |
| K17a 校验 | `CONDITIONAL` | `validation_each_safe`、`field_preserve`、`host_ngx_preserve`；反例 `first_request_validation_bypass` | 逐条校验、后端忠实、`Keeps`、输入策略假设 | S4/S5 | Host 以外字段 |
| K17a 规范化、配置重写 | `CONDITIONAL` | `normalize_establish`、`host_normalize_establish`、`const_independent` | `GOk`、幂等、域非空 | S5 | 非平凡规范化 |
| K17a 「all available options」 | `OUT_OF_SCOPE` | — | — | — | — |
| K17b 拒绝无需内容的方法携带内容 | `CONDITIONAL`；必要性 `UNKNOWN` | `faithful_xspec` | `qw_ok_ctl` ∧（偏差不作用 ∨ 不带内容）；已建模的内容偏差 | S4 | 其他偏差；方法集合是应用语义 |
| K17e 关闭复用（充分，Expect 类） | `CONDITIONAL` | `expect_conditional_noreuse`、`noreuse_weaker` | MUST 级三条义务 | S3 | 一般情形 |
| 复用连接必然不安全 | `UNKNOWN` | `es_pool_safe`（条件全称保证） | ES 池模型，`PReach` | S3 | 缺少实际发生复用的可达见证 |
| K17f WAF 保证有条件 | `CONDITIONAL` | `waf_no_bypass` | `full`、后端忠实 | S4 | 厂商产品 `EMPIRICAL` |
| K17c、K17d | `EMPIRICAL` | — | — | — | — |

四种跳跃的核对：

| 跳跃 | 本阶段是否出现 | 处理 |
| --- | --- | --- |
| 条件安全定理 ⇒ 工程上可行的完整方案 | K16a、K17a | 只给 `CONDITIONAL`；可行性 `EMPIRICAL` |
| 存在一种安全方案 ⇒ 唯一 | K16b、K17e | K16b：模型中存在非 HTTP/2 的充分方案（HTTP/1.1 中继链），必要性读法被否定；K17e：没有实际复用的可达见证，唯一性记为 `UNKNOWN` |
| 特定模型中充分 ⇒ 所有部署中充分 | K17a–K17f | 每项都写明模型、写出类与层 |
| 缺少其他方案的证明 ⇒ 其他方案不可能 | K17b 的必要性 | 记为 `UNKNOWN`，不记为否定 |

## PS160 K01–K20 最终评价

分类沿用 PS02（M 数学、E 经验、P 概率、G 工程建议）。一条主张按成分给出状态；「主要依据」只列关键定理，完整依据见各阶段报告。

| 编号 | 分类 | 最终状态 | 主要依据 | 来源 |
| --- | --- | --- | --- | --- |
| K01 | E + G | 数学成分 `CONDITIONAL`：RFC 允许的选择本身不产生共同接受下的边界歧义，相对 `Allowed` 成立，RFC MUST 级 `UNKNOWN`；「fatal」`EMPIRICAL` | `h1_intrinsic_framing`、`must_framing_if_bridge` | PS-II |
| K02 | M | `PROVED`（模型构造层面：连接是请求字节的拼接，长度由 Content-Length、chunked 与连接关闭决定；这是模型的构造方式，不是独立定理） | `Stream.stream_fuel` | PS-I |
| K03 | M | `CONDITIONAL`：同一输入、符合 `Allowed` 的两个读方不存在共同接受下的边界歧义；转发链上，已建模组件满足中继义务时不存在视图层面的边界歧义；一般实现 `UNKNOWN` | `h1_intrinsic_framing`、`http_chain_integrity` | PS-II、PS-III |
| K04 | M | `CONDITIONAL`：只有接受/拒绝之差时请求序列仍可比；能移动边界的差异需要越出 profile 的读法；转发情形见 K03 | `stream_comparable`、`ps1_ambiguity_needs_uncovered` | PS-I |
| K05 | M | `PROVED`（模型内存在见证）：不来自任何 `BoundaryAmb` 的 0.CL 分歧；客户端动作的 RFC 地位 `UNKNOWN` | `ExpectTiming.expect_abort_reuse_desyncs`、`r82_unrep_w` | PS-I、PS-II |
| K06 | E | `EMPIRICAL`（实测，本项目不复现） | — | PS-I |
| K07 | M | `OUT_OF_SCOPE`（响应方向未纳入 PS） | — | PS-I |
| K08 | M | `OUT_OF_SCOPE` | — | PS-I |
| K09 | E + M | 数学成分 `PROVED`：单读方解析正确不推出系统完整，多跳还需写出类闭合（一般定理意义上）；「simple」`EMPIRICAL` | `integ_of_compose`、`integ_comp_needs_outputs` | PS-III |
| K10 | E | `EMPIRICAL` | — | PS-I |
| K11 | E + P | 强读法「任意两个符合 RFC 的解析器都可能切出不同边界」相对 `Allowed` 为 `REFUTED_IN_MODEL`（RFC MUST 级 `UNKNOWN`；该读法不归于作者）；部署层面的读法 `EMPIRICAL` | `h1_intrinsic_framing` | PS-II |
| K12 | P | `EMPIRICAL` | — | PS-I |
| K13 | M + G | 长度无歧义 `CONDITIONAL`；与 HTTP/1.1 的强弱 `UNKNOWN`；「solves this threat」不是 `PROVED`（成分为 `CONDITIONAL`、`UNKNOWN`、`OUT_OF_SCOPE`）；「pretty much」`EMPIRICAL` | `h2_frames_coagree`、`h2_full_coagree`、`frames_not_content` | PS-IV |
| K14 | P | `EMPIRICAL` | — | PS-IV |
| K15 | E + M | 翻译器引入额外长度决策、承担独立边界义务：`PROVED`（模型内）；严格的第四种独立长度表示 `UNKNOWN`；风险比较 `EMPIRICAL` | `h2_h1_guar` | PS-IV |
| K16 | G | 已形式化的单跳边界、内容与身份保证 `CONDITIONAL`；完整交付与实现符合性 `UNKNOWN`；消除整个威胁类别 `OUT_OF_SCOPE`；逻辑必要性（视图层面）`REFUTED_IN_MODEL`；工程上唯一可行 `EMPIRICAL`；长期 `OUT_OF_SCOPE` | `http_chain_integrity`、`chain_nonempty` | PS-V |
| K17 | G | 校验、规范化、配置重写、方法内容限制、关闭复用（Expect 类）、WAF 条件：`CONDITIONAL`；「all available options」`OUT_OF_SCOPE`；产品选择与扫描 `EMPIRICAL`；复用连接必然不安全的读法 `UNKNOWN`（PS-F40） | PS159 | PS-III、PS-V |
| K18 | M | 同一输入：`CONDITIONAL`（边界不同则至少一方不符合 `Allowed`）；转发情形「前端读法必须不符合 `Allowed`」`UNKNOWN` | `h1_coaccept_unique`、`rfc_reader_covered`、`http_chain_integrity` | PS-II、PS-III |
| K19 | E | `EMPIRICAL`（类比） | — | PS-I |
| K20 | E | `EMPIRICAL`（统计，只登记） | — | PS-I |

汇总：

| 状态 | 主张（按成分） |
| --- | --- |
| `PROVED` | K02（模型构造）、K05（存在见证）、K09 数学成分、K15 结构成分 |
| `CONDITIONAL` | K01、K03、K04、K13 长度、K16a 已形式化的单跳保证、K17 各数学成分、K18 同一输入 |
| `REFUTED_IN_MODEL` | K11 强读法、K16 逻辑必要性读法 |
| `UNKNOWN` | K05 规范地位、K13 与 HTTP/1.1 的强弱、K15 第四种独立表示、K16a 完整交付与实现符合性、K17b 必要性、K17e 复用连接必然不安全、K18 转发情形、各项 Host 以外字段与更强性质 |
| `OUT_OF_SCOPE` | K07、K08、K13「威胁类」、K16a 整个威胁类别、K16 长期、K17「all available options」 |
| `EMPIRICAL` | K06、K10、K12、K14、K19、K20，以及 K01、K09、K11、K13、K15、K16、K17 的经验成分 |

所有 `REFUTED_IN_MODEL` 都针对一个明确写出的形式化读法，不是对原文作者的反驳。K11 的强读法与 K16 的必要性读法都不是原文的逐字表述，评价只说明这些读法在模型中不成立。

总的结论：已证的协议安全性质支持的工程结论是条件性的。它们能说明某个方案在列出的前提下充分，能用模型中的见证否定某些必要性读法，但不能把条件充分推成工程可行、唯一或长期有效。

本阶段的结论都是模型内的评价，不构成攻击，也不针对任何真实部署。PS 分支的全分支综合结论与冻结见 [`ps-final.md`](ps-final.md)。
