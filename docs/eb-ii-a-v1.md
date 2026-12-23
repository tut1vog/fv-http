# EB-II-A：历史证据充分性与开发材料试编码（EB11–EB20）

2026-12-22。**这是开发性试编码。** 材料是 EVAL 已冻结的 12 个现象与 4 个对照，编码者只有一名，就是契约与选材规则的作者，而且读过 EVAL 的标签。它不满足 RQ-13，不支持任何泛化结论，没有给候选评分，没有收集新材料，没有回到原文找新的引文，没有新增 Rocq 定理。

**同日按交叉评审修订（EB-F06–F09）。** 撤回了原来唯一的已确认结论（EU-19 的 Q-END），E_certified 现在两个目标都是零；E_semantic 的上下界改为按是否经过独立复核分列；变体与主样本用同一套来源校验。

登记在 [`evidence/eb/round-2/`](../evidence/eb/round-2/)，由 `scripts/eb_pilot.py` 重算（`make check-eb`）。契约见 [`eb-v1.md`](eb-v1.md)。

## 0. 五个验收问题

| 问题 | 回答 |
| --- | --- |
| 真实材料能否装进 EB 的结构？ | 能，但格式改了两处才装得下（只到年月的日期、事实所属的系统），还有三种内容表示不了：推测、中途放弃的读取、没有读完时的认识（第 9 节） |
| 多少能独立定结论（D）？ | 域内 <!-- eb2:counts.main.Q-CROSS.N -->9<!-- /eb2 --> 个中，Q-CROSS <!-- eb2:counts.main.Q-CROSS.D -->5<!-- /eb2 --> 个，Q-END <!-- eb2:counts.main.Q-END.D -->3<!-- /eb2 --> 个，全部是肯定；否定为 <!-- eb2:counts.main.Q-CROSS.D_absent -->0<!-- /eb2 --> 个 |
| 其中多少有充分的机制前提（E）？ | 已确认的 Q-CROSS <!-- eb2:counts.main.Q-CROSS.E_certified -->0<!-- /eb2 --> 个，Q-END <!-- eb2:counts.main.Q-END.E_certified -->0<!-- /eb2 --> 个。每个有结论的单元都给出了反例系统，但反例是否真的相容还没有独立复核，所以 E_semantic 目前只能说在 0 与 D 之间（第 6 节） |
| 要求跨来源独立，上限降多少？ | E 已经是零，看不出降幅。从来源本身看：依据来自两个家族的结论为 <!-- eb2:counts.main.Q-CROSS.D_cross -->0<!-- /eb2 --> 与 <!-- eb2:counts.main.Q-END.D_cross -->0<!-- /eb2 --> 个，前提全部来自依据以外家族的单元为 <!-- eb2:premises_apart.Q-CROSS -->0<!-- /eb2 --> 与 <!-- eb2:premises_apart.Q-END -->0<!-- /eb2 --> 个，所以即使前提充分，E_apart 也是零 |
| 编不出来主要因为什么？ | 没有单一主因。主样本 18 处未确认中，文献 6 处，编码方法 8 处，契约 4 处；对照 8 处中，文献 7 处，契约 1 处。这是编码者一人的判断 |

三点需要一起读：

1. **条件上界对编码约定很敏感。** 允许把利用条件当作前提，编码者自己的条件上界从 0 与 0 变成 <!-- eb2:variants.V-CONDITION.Q-CROSS.E_semantic_max_conditional -->2<!-- /eb2 --> 与 <!-- eb2:variants.V-CONDITION.Q-END.E_semantic_max_conditional -->2<!-- /eb2 -->；这两个单元也只是不再有反例，并没有确认。在约定经过评审之前，这些数字不宜用来定阈值。
2. **跨来源独立在这批材料上是文献的限制。** 有结论的单元，前提与依据都出自同一家族。
3. **来源常把机制写成结果。** 「剩余内容被当作新请求」既是读方的行为，也是 Q-CROSS 本身；前提与依据不相交的要求会把它留在依据一侧，前提随之不足。

12 个现象按层抽取，不代表 46 个主现象；这些比例只描述样本，不能外推。

## 1. 字段映射（EB11）

EVAL 的 55 个字段：可继承 <!-- eb2:mapping.INHERIT -->12<!-- /eb2 -->，需重编码 <!-- eb2:mapping.RECODE -->23<!-- /eb2 -->，不可转换 <!-- eb2:mapping.NOT_CONVERTIBLE -->20<!-- /eb2 -->。检查程序核对两边的字段都恰好列全。

| EVAL | EB | 说明 |
| --- | --- | --- |
| `source.id` | `source.id` | 照用 |
| `source.title` | `source.title` | 照用 |
| `source.url` | `source.origin` | 照用 |
| `source.published` | `source.published` | EVAL 有只到年、月的日期；格式第 2 版改用 pdate 之后可以照用 |
| `source.retrieved` | `source.retrieved` | 照用 |
| `source.text_sha256` | `source.text_sha256` | 照用，并写入 version |
| `fact.locator` | `fact.locator` | 同时按（来源，定位）归并成报告 |
| `fact.quote` | `fact.quote` | 逐字照用，拆分时取子串；不改写 |
| `slot.phenomenon` | `unit.phenomenon` | 一一对应 |
| `phenomenon.title` | `phenomenon.title` | 照用 |
| `phenomenon.key.direction` | `phenomenon.key` | 照用 |
| `phenomenon.key.legs` | `phenomenon.key` | 照用 |
| `source.authors` | `source.dependencies` | 用来判断作者重合；EB 不存作者名单 |
| `source.retrieval` | `source.reading` | html_text、pdf_text 记 verified_text；tool_summary、repo_extract 记 summary_only（后者没有散列，保守处理）；not_obtained 照用 |
| `source.family` | `source.family` | 按依赖关系重新归族，不按机构或论文归族 |
| `source.prior_use` | `source.exposures` | 有先前使用的记 EXPOSED；没有的也至少是 POSSIBLE |
| `fact.id` | `fact.id` | 编号可追溯：F-033 拆成 FCT-033a、b、c |
| `fact.source` | `report.source` | 经报告引用来源 |
| `fact.statement` | `fact.statement` | 按引文重写；转述超出引文的部分不带入 |
| `fact.role` | `fact.about` | mechanism、outcome、context 三类太粗，而且 outcome 常含机制、mechanism 常含结果 |
| `slot.topology` | `phenomenon.key` | 连接段进入去重键 |
| `slot.readings` | `unit.premises` | 逐条判断能否作前提 |
| `slot.outcome` | `unit.conclusions` | 只取直接陈述目标命题的 |
| `slot.connection` | `phenomenon.key` | 连接的后续使用进入去重键 |
| `slot.consequence` | `unit.background` | 列入背景 |
| `claim.source` | `report.source` | 同事实 |
| `claim.section` | `report.locator` | 同事实 |
| `claim.quantifier` | `fact.quantifier` | 131 条现象主张都是 exists，只能给出 SOME_RUN；ALL_RUNS 与 THIS_RUN 要从引文重新判断 |
| `phenomenon.id` | `phenomenon.dev_overlap` | 登记为开发材料的重合 |
| `phenomenon.key.upstream_reading` | `phenomenon.key` | 改成写方、读方；响应方向上下游对调 |
| `phenomenon.key.downstream_reading` | `phenomenon.key` | 同上 |
| `phenomenon.scope` | `unit.scope` | EVAL 的研究域比 D1 宽，要重新判断 |
| `phenomenon.scope_note` | `unit.scope` | 参考其理由，按 D1 重写 |
| `phenomenon.external.boundary` | `unit.conclusions` | 最接近 Q-END；只作事后比较，不继承 |
| `phenomenon.external.connection` | `phenomenon.key` | 只作事后比较 |

不可转换的：`source.publisher`、`source.kind`、`source.retrieval_note`、`source.tier`、`source.routes`、`source.sections`、`source.note`、`slot.trigger`、`claim.id`、`claim.kind`、`claim.statement`、`claim.facts`、`claim.phenomenon`、`phenomenon.key.result`、`phenomenon.description`、`phenomenon.control`、`phenomenon.external.cardinality`、`phenomenon.external.association`、`phenomenon.external.consequence`、`phenomenon.claims`。它们是 EVAL 的归纳、方法记录，或者不属于两个目标；理由逐条写在 `mapping.json`。

EB 需要而 EVAL 没有的，主要是事实的真假与量词、相容系统、未知事实、列全的论证和单次执行。所以 EVAL 能提供来源与引文，不能提供 EB 的评价单元。

## 2. 选材规则（EB12）

规则在编码之前单独提交并推送（提交 `20ec6bf`），之后没有改动。八层覆盖六类要求：来源依赖、评价层级（跨协议或浏览器、响应方向、单个组件）、量词、原评价未定、部分机制、证据较充分；层内按加盐散列排序，盐是 EB-I 合并提交的散列，写规则时已经固定。没有替换任何样本。

规则写出之前，编码者已经看过 EVAL 的全部标签，所以抽样不是盲的：盐排除了逐个挑选，不排除分层设计受影响。

## 3. 来源（EB13）

两个版本共引用 <!-- eb2:sources.sources -->15<!-- /eb2 --> 个来源。按 EVAL 是 <!-- eb2:sources.families_eval -->8<!-- /eb2 --> 个家族，按 EB 的依赖规则是 <!-- eb2:sources.families_eb -->7<!-- /eb2 --> 个：Klein 是 Watchfire 2005 年报告的共同作者，两族合并。Hindawi 一篇只复述已有类型，又没有给出作者，依赖关系没有核对。

五个来源记为 `summary_only`：四个只经摘要读取，一个（CVE 记录）没有正文散列，保守地同样处理。它们只用作前提或背景，没有任何结论以它们为依据。

## 4. 事实与单元（EB14、EB16）

EVAL 为样本引用的每条事实都有去处；引文逐字照用，一段引文同时含机制与结果时拆成几条。结论只看引文，EVAL 的转述超出引文的部分不带入。

| 单元 | 现象 | 层 | 前提 / 背景 / 未知 | Q-CROSS | Q-END | EVAL 的 boundary |
| --- | --- | --- | --- | --- | --- | --- |
| EU-39 | 前端按 HEAD 响应的 Content-Length 读取不存在的内容 | S-DEP | 3 / 2 / 1 | 肯定，INSUFFICIENT_FACTS | 肯定，INSUFFICIENT_FACTS | yes |
| EU-35 | Node.js llhttp 的多行 Transfer-Encoding 处理缺陷 | S-DEP | 3 / 1 / 0 | 未决 | 未决 | undetermined |
| EU-28 | 降级时含冒号的字段名被拆开 | S-LEVEL-HOP | 1 / 1 / 0 | 域外 | 域外 | undetermined |
| EU-43 | 网关转发应用响应时不按其分帧 | S-LEVEL-RESPONSE | 1 / 0 / 1 | 肯定，INSUFFICIENT_FACTS | 未决 | undetermined |
| EU-38 | 服务器的 Content-Length 与应用实际读取的内容不一致 | S-LEVEL-SINGLE | 1 / 1 / 0 | 域外 | 域外 | undetermined |
| EU-08 | 超时后把剩余内容当作新请求（服务器侧） | S-QUANT | 2 / 5 / 1 | 肯定，INSUFFICIENT_FACTS | 未决 | yes |
| EU-53 | 路径参数的识别不同（缓存欺骗） | S-UNDET | 3 / 1 / 0 | 域外 | 域外 | undetermined |
| EU-37 | Node.js 作为代理时续行使 Transfer-Encoding 被当作 chunked 并转发非法值 | S-UNDET | 2 / 1 / 0 | 未决 | 未决 | undetermined |
| EU-02 | TE.CL：前端按 chunked、后端不按 chunked | S-PART | 3 / 9 / 0 | 未决 | 未决 | yes |
| EU-41 | 前端读取越过响应结尾并转发多余字节 | S-PART | 0 / 3 / 0 | 未决 | 未决 | yes |
| EU-06 | 0.CL：前端认为没有请求内容、后端按 Content-Length 等待 | S-RICH | 3 / 11 / 1 | 肯定，INSUFFICIENT_FACTS | 肯定，INSUFFICIENT_FACTS | yes |
| EU-19 | H2.CL：前端按 HTTP/2 帧长度、后端按 Content-Length | S-RICH | 3 / 3 / 2 | 肯定，INSUFFICIENT_FACTS | 肯定，INSUFFICIENT_FACTS | yes |

**对照的适用性。**

| 单元 | 现象 | 层 | 前提 / 背景 / 未知 | Q-CROSS | Q-END | EVAL 的 boundary |
| --- | --- | --- | --- | --- | --- | --- |
| EU-49 | 对照：流水线请求与走私的表象相同 | CONTROL | 0 / 3 / 0 | 未决 | 未决 | undetermined |
| EU-50 | 对照：服务器提前响应但仍读取内容 | CONTROL | 1 / 0 / 0 | 未决 | 未决 | undetermined |
| EU-51 | 对照：服务器在出错或响应后关闭连接 | CONTROL | 2 / 4 / 1 | 未决 | 未决 | undetermined |
| EU-52 | 对照：前端改写有歧义的请求后转发 | CONTROL | 2 / 0 / 0 | 未决 | 未决 | undetermined |

四个对照都不能充当 EB 的否定样本。EVAL 选它们是因为表象与走私相同，不是因为来源证明了没有违反。最接近的是 EU-51（响应后关闭连接）：来源说的是「不可利用」，而且没有说明读方偏向提前还是推迟结束，推迟结束仍会跨界。

**量词与层级。** 16 个单元全部是系统级：来源说的都是「能够发生」。EVAL 没有单次执行的记录，所以本轮没有执行级单元。全称陈述只有几条（例如降级后端「只能」用 CL 或 TE，某些服务器「每次」响应后关闭），都是前提或背景，没有一条直接否定目标。

**与 EVAL 的事后比较。** 域内主样本中 EVAL 判 boundary 为 yes 的有 6 个，EB 的 Q-END 肯定其中 3 个（EU-39、EU-06、EU-19）；另外 3 个（EU-08、EU-02、EU-41）为未决。原因依次是：读方中途放弃时它认为的长度没有说明；引文只有「失步」一词；来源自己只作推测。这不表示 EVAL 判错：两者的标准不同，EVAL 允许综合判断。

## 5. 前提与结论分离（EB15）

依赖闭包没有重叠，没有结果事实进入前提。有两个单元（EU-39、EU-08）的前提与依据取自同一段引文的不同句子，它们满足事实独立，独立程度最弱，已由程序列出。

采用的约定：

- 只有类别名称（失步、请求走私、0.CL）的陈述不算对目标命题的陈述。
- 陈述结果的句子中，顺带提到的情形不取作前提。
- 利用条件（「需要一个……的前端」）是条件，不是对系统的陈述，列入背景。
- 引文没有说到的内容，即使 EVAL 的转述写了，也不登记。
- 来源标明为推测的陈述列入背景，about 记 OTHER；格式目前没有表示推测的字段。
- 读方认为的结束位置只在它取走报文时才进入 Q-END。

## 6. E_semantic 与 E_certified（EB17）

| | Q-CROSS | Q-END |
| --- | --- | --- |
| N | <!-- eb2:counts.main.Q-CROSS.N -->9<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.N -->9<!-- /eb2 --> |
| D | <!-- eb2:counts.main.Q-CROSS.D -->5<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.D -->3<!-- /eb2 --> |
| E_certified | <!-- eb2:counts.main.Q-CROSS.E_certified -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.E_certified -->0<!-- /eb2 --> |
| E_semantic_max_conditional（接受编码者的相容性论证时） | <!-- eb2:counts.main.Q-CROSS.E_semantic_max_conditional -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.E_semantic_max_conditional -->0<!-- /eb2 --> |
| E_semantic_max_reviewed（只扣除已独立复核的） | <!-- eb2:counts.main.Q-CROSS.E_semantic_max_reviewed -->5<!-- /eb2 -->（未评审） | <!-- eb2:counts.main.Q-END.E_semantic_max_reviewed -->3<!-- /eb2 -->（未评审） |
| E_semantic_min_reviewed（充分性已独立复核的） | <!-- eb2:counts.main.Q-CROSS.E_semantic_min_reviewed -->0<!-- /eb2 -->（未评审） | <!-- eb2:counts.main.Q-END.E_semantic_min_reviewed -->0<!-- /eb2 -->（未评审） |

**能够无保留公布的只有后两行：区间是 0 到 D。** 还没有任何独立复核，所以区间没有收窄。E_certified 与条件上界都是零，只说明按编码者自己的论证，没有一个单元的前提充分；这不等于区间已经确定。

**EU-19 的重审（EB-F08）。** 要确认 Q-END，需要对每个与前提相容的系统 s 证明 Q-END(s)。这依赖下面六条，其中只有一条由前提对本系统直接陈述：

| 编号 | 需要假设 | 依据 | 否则 |
| --- | --- | --- | --- |
| AS-1 | 前端按 HTTP/2 帧长度确定内容 | 只有对一类组件的概括（FCT-015a） | 来源说「几乎总是」；本系统的前端可能是例外 |
| AS-2 | 前端不核对 content-length，不因不一致而拒绝 | 前提直接陈述（FCT-017） | — |
| AS-3 | 客户端可以给出比实际内容短的 content-length | 没有陈述 | 只有结果句提到「长度不正确」（FCT-018c），没有取作前提 |
| AS-4 | 前端把这个长度写进 HTTP/1 请求，不重新计算，也不改用 chunked | 没有陈述 | 不核对而重新给出长度的前端也满足 FCT-017；即反例系统 rewrites |
| AS-5 | 后端按这个长度定界 | 只有对一类组件的概括（FCT-015b） | 来源说后端只能用 CL 或 TE，没有说本系统用哪一个 |
| AS-6 | 后端按较短的长度取走一条完整报文，不报错 | 没有陈述 | 后端可能因格式不合而拒绝 |

AS-4 不成立时有明确的反例：前端不核对收到的长度，但写出请求时按帧长度重新给出长度或改用 chunked。它满足全部三条前提，两方的结束位置却一致。因此原报告的「必然能够提前结束」不成立，结论撤回。来源的独立结论不变：Q-END 与 Q-CROSS 都是 `VIOLATED`；两者都**未获得前提充分性确认**，记为 `INSUFFICIENT_FACTS`。

同样的问题也见于别的单元：EU-39 用到「前端常按 Content-Length 读取」，EU-06 没有排除提前响应之后关闭连接。所以全部编码的覆盖都降为 `OPEN`。程序现在规定：覆盖要写成 `ARGUED`，须先有登记并复核过的假设清单；这样的清单目前一份也没有。

反例系统中有两个直接来自文献：EU-08 的读方可以先丢弃剩余内容（Klein 2020 记录过这样的服务器）；EU-06 的双方可以一直互相等待（同一来源说这是通常的结果）。其余反例由编码者构造。全部反例都待 HR-11 复核。

## 7. 未定案的原因（EB18）

| D − E_certified | Q-CROSS | Q-END |
| --- | --- | --- |
| MISSING_ENCODING | <!-- eb2:counts.main.Q-CROSS.gap.MISSING_ENCODING -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.gap.MISSING_ENCODING -->0<!-- /eb2 --> |
| INSUFFICIENT_FACTS | <!-- eb2:counts.main.Q-CROSS.gap.INSUFFICIENT_FACTS -->5<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.gap.INSUFFICIENT_FACTS -->3<!-- /eb2 --> |
| INCOMPLETE_COVERAGE | <!-- eb2:counts.main.Q-CROSS.gap.INCOMPLETE_COVERAGE -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.gap.INCOMPLETE_COVERAGE -->0<!-- /eb2 --> |
| INCONSISTENT_EVIDENCE | <!-- eb2:counts.main.Q-CROSS.gap.INCONSISTENT_EVIDENCE -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.gap.INCONSISTENT_EVIDENCE -->0<!-- /eb2 --> |
| UNRESOLVED | <!-- eb2:counts.main.Q-CROSS.gap.UNRESOLVED -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.gap.UNRESOLVED -->0<!-- /eb2 --> |

N − D 的登记原因全部是 `NO_STATEMENT`（Q-CROSS <!-- eb2:counts.main.Q-CROSS.open.NO_STATEMENT -->4<!-- /eb2 -->，Q-END <!-- eb2:counts.main.Q-END.open.NO_STATEMENT -->6<!-- /eb2 -->），没有来源矛盾。这个代码太粗，所以另外逐处判断了为什么没有得到已确认的结论：

| 原因 | 含义 | Q-CROSS | Q-END | 对照 Q-CROSS | 对照 Q-END |
| --- | --- | --- | --- | --- | --- |
| LITERATURE（文献） | 所收来源没有陈述，或只作推测 | <!-- eb2:causes.main.Q-CROSS.LITERATURE -->3<!-- /eb2 --> | <!-- eb2:causes.main.Q-END.LITERATURE -->3<!-- /eb2 --> | <!-- eb2:causes.controls.Q-CROSS.LITERATURE -->3<!-- /eb2 --> | <!-- eb2:causes.controls.Q-END.LITERATURE -->4<!-- /eb2 --> |
| EXTRACTION（编码方法） | EVAL 摘录的引文没有，来源可能有；本轮规则不回源 | <!-- eb2:causes.main.Q-CROSS.EXTRACTION -->3<!-- /eb2 --> | <!-- eb2:causes.main.Q-END.EXTRACTION -->1<!-- /eb2 --> | <!-- eb2:causes.controls.Q-CROSS.EXTRACTION -->0<!-- /eb2 --> | <!-- eb2:causes.controls.Q-END.EXTRACTION -->0<!-- /eb2 --> |
| CONVENTION（编码方法） | 试编码的拆分约定没有取用 | <!-- eb2:causes.main.Q-CROSS.CONVENTION -->2<!-- /eb2 --> | <!-- eb2:causes.main.Q-END.CONVENTION -->2<!-- /eb2 --> | <!-- eb2:causes.controls.Q-CROSS.CONVENTION -->0<!-- /eb2 --> | <!-- eb2:causes.controls.Q-END.CONVENTION -->0<!-- /eb2 --> |
| CONTRACT（契约） | EB 的证据标准或 D1 的记录格式不接受、不能表示 | <!-- eb2:causes.main.Q-CROSS.CONTRACT -->1<!-- /eb2 --> | <!-- eb2:causes.main.Q-END.CONTRACT -->3<!-- /eb2 --> | <!-- eb2:causes.controls.Q-CROSS.CONTRACT -->1<!-- /eb2 --> | <!-- eb2:causes.controls.Q-END.CONTRACT -->0<!-- /eb2 --> |

INSUFFICIENT_FACTS 指**登记的前提**不足，不等于文献不足：EXTRACTION 与 CONVENTION 的各处，换一种摘录或约定就可能补上。

<details><summary>逐处判断</summary>

| 单元 | 目标 | 原因 | 说明 |
| --- | --- | --- | --- |
| EU-39 | Q-CROSS | CONVENTION | 第二个响应的存在只出现在陈述结果的那一句里；按「结果句中的内容不作前提」的约定没有取用 |
| EU-39 | Q-END | CONVENTION | 同上 |
| EU-35 | Q-CROSS | LITERATURE | 公告只描述单个解析器的缺陷，没有写方与读方的读法 |
| EU-35 | Q-END | LITERATURE | 同上 |
| EU-43 | Q-CROSS | EXTRACTION | 下一跳的定界方式不在 EVAL 的引文里；原文可能说明，本轮不回源 |
| EU-43 | Q-END | CONTRACT | 响应「封装在内容里」蕴含提前结束，但这是编码者的推断，契约要求来源直接陈述 |
| EU-08 | Q-CROSS | CONTRACT | 「剩余内容怎样被读」正是结果本身，来源把机制写成结果；契约不许同一陈述两用 |
| EU-08 | Q-END | CONTRACT | 读方因超时放弃，它认为的报文长度可能与写方相同；D1 的执行记录不能区分「认为在此结束」与「读到此放弃」 |
| EU-37 | Q-CROSS | LITERATURE | 公告没有说明下游怎样读取 |
| EU-37 | Q-END | LITERATURE | 同上 |
| EU-02 | Q-CROSS | EXTRACTION | 引文只摘到读法与「失步」一词；原文的例子应有直接陈述 |
| EU-02 | Q-END | CONTRACT | 来源用「desynchronize」概括，契约不接受只有类别名称的陈述 |
| EU-41 | Q-CROSS | LITERATURE | 来源对机制只作推测 |
| EU-41 | Q-END | LITERATURE | 同上 |
| EU-06 | Q-CROSS | CONVENTION | 后端提前响应是利用条件，不是对系统的陈述；没有取作前提。来源也说通常的结果是死锁 |
| EU-06 | Q-END | CONVENTION | 同上 |
| EU-19 | Q-CROSS | EXTRACTION | 前端写出的请求由什么定界、读方之后是否继续使用连接，引文都没有独立说明；原文可能另有说明 |
| EU-19 | Q-END | EXTRACTION | 引文没有说明前端写出的请求由什么定界；「长度不正确」只见于结果句。原文可能另有说明 |
| EU-49 | Q-CROSS | LITERATURE | 来源说的正是单凭现象无法区分 |
| EU-49 | Q-END | LITERATURE | 同上 |
| EU-50 | Q-CROSS | LITERATURE | 只说有些安全的服务器会提前响应，没有说明边界 |
| EU-50 | Q-END | LITERATURE | 同上 |
| EU-51 | Q-CROSS | CONTRACT | 「不可利用」「阻止走私」说的是后果或类别，契约不接受为 Q-CROSS 的否定；即使接受，读方偏向哪边也没有说明 |
| EU-51 | Q-END | LITERATURE | 没有说明结束位置 |
| EU-52 | Q-CROSS | LITERATURE | 只说变体没有保留，没有说明后端怎样读取 |
| EU-52 | Q-END | LITERATURE | 同上 |

</details>

## 8. 敏感度（EB19）

| 口径 | 目标 | D | E_certified | E_semantic_max_conditional | E_apart |
| --- | --- | --- | --- | --- | --- |
| 本轮约定 | Q-CROSS | <!-- eb2:counts.main.Q-CROSS.D -->5<!-- /eb2 --> | <!-- eb2:counts.main.Q-CROSS.E_certified -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-CROSS.E_semantic_max_conditional -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-CROSS.E_apart -->0<!-- /eb2 --> |
| 本轮约定 | Q-END | <!-- eb2:counts.main.Q-END.D -->3<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.E_certified -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.E_semantic_max_conditional -->0<!-- /eb2 --> | <!-- eb2:counts.main.Q-END.E_apart -->0<!-- /eb2 --> |
| V-TERM：接受类别名称作陈述 | Q-CROSS | <!-- eb2:variants.V-TERM.Q-CROSS.D -->7<!-- /eb2 --> | <!-- eb2:variants.V-TERM.Q-CROSS.E_certified -->0<!-- /eb2 --> | <!-- eb2:variants.V-TERM.Q-CROSS.E_semantic_max_conditional -->2<!-- /eb2 --> | <!-- eb2:variants.V-TERM.Q-CROSS.E_apart -->0<!-- /eb2 --> |
| V-TERM | Q-END | <!-- eb2:variants.V-TERM.Q-END.D -->4<!-- /eb2 --> | <!-- eb2:variants.V-TERM.Q-END.E_certified -->0<!-- /eb2 --> | <!-- eb2:variants.V-TERM.Q-END.E_semantic_max_conditional -->1<!-- /eb2 --> | <!-- eb2:variants.V-TERM.Q-END.E_apart -->0<!-- /eb2 --> |
| V-CONDITION：接受利用条件与前置情形作前提 | Q-CROSS | <!-- eb2:variants.V-CONDITION.Q-CROSS.D -->5<!-- /eb2 --> | <!-- eb2:variants.V-CONDITION.Q-CROSS.E_certified -->0<!-- /eb2 --> | <!-- eb2:variants.V-CONDITION.Q-CROSS.E_semantic_max_conditional -->2<!-- /eb2 --> | <!-- eb2:variants.V-CONDITION.Q-CROSS.E_apart -->0<!-- /eb2 --> |
| V-CONDITION | Q-END | <!-- eb2:variants.V-CONDITION.Q-END.D -->3<!-- /eb2 --> | <!-- eb2:variants.V-CONDITION.Q-END.E_certified -->0<!-- /eb2 --> | <!-- eb2:variants.V-CONDITION.Q-END.E_semantic_max_conditional -->2<!-- /eb2 --> | <!-- eb2:variants.V-CONDITION.Q-END.E_apart -->0<!-- /eb2 --> |

- **同源口径（事实独立）**：E_certified 为 <!-- eb2:counts.main.Q-CROSS.E_certified -->0<!-- /eb2 --> 与 <!-- eb2:counts.main.Q-END.E_certified -->0<!-- /eb2 -->。
- **跨源口径（来源独立）**：E_apart 为 <!-- eb2:counts.main.Q-CROSS.E_apart -->0<!-- /eb2 --> 与 <!-- eb2:counts.main.Q-END.E_apart -->0<!-- /eb2 -->，但 E_certified 为零时它必然为零，不提供信息。有信息的是：前提全部来自依据以外家族的单元为 <!-- eb2:premises_apart.Q-CROSS -->0<!-- /eb2 --> 与 <!-- eb2:premises_apart.Q-END -->0<!-- /eb2 -->；依据来自两个以上家族的结论（D_cross）为 <!-- eb2:counts.main.Q-CROSS.D_cross -->0<!-- /eb2 --> 与 <!-- eb2:counts.main.Q-END.D_cross -->0<!-- /eb2 -->。
- 其他家族提供过机制事实的只有 EU-06（3 条）与 EU-08（2 条）。EU-08 的那两条说的是另一个系统，行为恰好相反，不能支持该结论。所以跨来源独立即使可行，也只在被多次独立研究的机制上可行。
- V-TERM 新增的单元没有编码，记为 MISSING_ENCODING，所以它只抬高 D 与条件上界。
- V-CONDITION 去掉了 EU-39 与 EU-06 的反例，但覆盖仍为 `OPEN`，记为 INCOMPLETE_COVERAGE，不计入 E_certified。初版曾把它们算作已确认（2 与 3，含 EU-19），依据与 EU-19 同样不足，一并撤回。
- 每个变体登记允许改变的字段、新增的事实与涉及的单元；程序核对实际改变与登记恰好一致，并对变体做与主样本相同的来源校验。

这说明把来源独立作为唯一准入条件，会使这批材料的上限为零。CF-03 已裁决（OQ-11，选 C）：两种口径同时公布，来源独立不作唯一准入条件。

## 9. 契约修订建议（EB20）

本轮为了能够编码已经改动的（格式第 2 版，随本轮一起待评审）：

- 发布日期可以只到年或月（`pdate`），不补造日期。
- 事实可以写明所属系统。没有它，不同系统的相反行为会被误报为矛盾。

建议，本轮没有实施；评审（2026-12-22）的处理列在最后一栏。提交 JD 的三项已由研究负责人裁决（OQ-12、OQ-13、OQ-14）；七条都在 [EB-II-B](eb-ii-b-v1.md) 中实施。本文的数字保持当时的结果；按 RQ-26 对执行证据的要求，Q-CROSS 有独立结论的个数在 EB-II-B 中改为 3：

| 编号 | 问题 | 见于 | 建议 | 评审处理 |
| --- | --- | --- | --- | --- |
| RV-1 | 来源自己标明的推测没有字段，只能放进背景 | EU-41、EU-06 | 事实增加「确定程度」，推测不得作前提或依据 | 接受 |
| RV-2 | 读方中途放弃一条报文时，D1 只能把它写成较短的报文，会误判 Q-END | EU-08 | 执行记录区分「认为在此结束」与「读到此放弃」，或规定这类单元的 Q-END 未决 | 提交 JD，暂保留未决 |
| RV-3 | 双方死锁时没有取走报文，来源说的「认为的长度不同」不进入 Q-END | EU-39、EU-06 | 确认这是 D1 有意的限制 | 提交 JD |
| RV-4 | 只有类别名称的陈述怎样处理，影响 D | EU-02、EU-35、EU-37 | 来源自己定义过该名称时，可引用定义与使用两处，作为有依据的推断另行计数 | 有条件接受：须有明确定义与来源依据，单独统计 |
| RV-5 | 利用条件能否作前提，影响 E | EU-39、EU-06 | 把「能够发生」的结论改述为「在此条件下能够发生」，条件登记为前提 | 有条件接受：条件解释与无条件解释分列，是否计入主要成绩由 JD 决定 |
| RV-6 | `NO_STATEMENT` 混合了文献没有、引文没有摘到、标准不接受三种情况 | 全部未决单元 | 拆分该代码 | 接受 |
| RV-7 | 可靠性分级没有字段，而契约要求按可靠性分层 | 全部 | 来源增加分级 | 接受：来源与事实分别分级 |

**下一步的建议。** RV-4、RV-5 与 CF-03 已有裁决。下一步由符合独立性要求的第二名编码者重编同一批材料，看结论是否稳定。EXTRACTION 一类回到已收录的原文补摘即可，不需要新来源。这些都在开发材料上进行，不涉及留出集。

## 10. 局限

- 只有一份编码。结论、相容系统与原因分类都没有经过第二人核对。
- 事实池限于 EVAL 的引文，多数很短；「没有陈述」说的是这些引文。
- 编码者事先知道 EVAL 的标签，比较结果不能当作两次独立判断的一致率。
- 没有否定结论，所以否定证据的标准（穷尽性依据）在真实材料上还没有试过。

## 11. 检查

    make check-eb

`scripts/eb_pilot.py` 核对：以下各项对主样本、对照与全部变体同样适用：样本等于登记规则的输出；每条引文是 EVAL 引文的子串，来源与定位相同；每条事实都有去处；字段映射列全；每处未确认都有一个原因；变体只改变登记过的内容；结果与本文数字等于重算值。`scripts/test_eb_pilot.py` 核对这些检查确实会报错。引文是否忠实于原文、拆分是否恰当，程序看不出来。
