# EVAL-III 表达能力评价 round-3（EVAL21–EVAL30）

阶段 EVAL-III，2026-12-22。规则见 [`eval-protocol-v4.md`](eval-protocol-v4.md) 第 5 节，数据在 `evidence/eval/round-3/`。本轮继承 [`round-2b`](eval-v2b.md) 的评价对象、定理清单、审计与对应，L1、L2 与独立的 category、description 与它相同（脚本核对）。

本轮要回答的问题是：Profile 3.0 的语义能否表示组件的局部行为及其组合。判据是

$$\mathrm{Representable}(P, h) = \mathrm{ComponentRepresentable} \land \mathrm{CompositionRepresentable} \land \mathrm{ObservationRepresentable}.$$

三项对全部 46 个主分母现象分别判定，不要求 L1、L2 达到。

> **修订（EVAL-F09–F12，交叉评审后）。** 冻结数据（`round-3/`，锚定 da3f337）没有改动，改的是报告的解释：第 5 节的结论收紧，3–5 只是协议的评分区间；撤回「组合算子与观察域本身不是瓶颈」；新增第 5.1 节，单列三个达到的现象的抽象范围；第 6 节补四条局限；第 3.1 节「7 个」更正为 6 个。正文中的机器数字以 HTML 注释（`n:` 加数字的键）标出，由 `scripts/check-eval.py` 核对与数据一致。若要改变 PH-18、PH-36 的正式判定，须另开评价轮次。本轮没有修改 Profile 3.0、SD v1.0 或任何定理，没有新增定理或定义，也没有为某个现象写临时函数。表示只能引用 P3 冻结清单（[`docs/p3-v3-frozen.txt`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/p3-v3-frozen.txt)，散列记在 `object.json`）中的项，或经登记的嵌入进入 P 的已有读取器定义。

## 结论概要

- **在冻结的评价规则与已登记的形式化资产范围内，<!-- n:independent_representable.low -->3<!-- /n --> 个现象满足三项表示判据**（PH-05、PH-18、PH-36），另有 2 个（PH-34、PH-35）因外部证据不足无法判断，<!-- n:representable.no_known_representation -->26<!-- /n --> 个本轮没有找到符合评价条件的已有表示。协议的评分区间是 <!-- n:independent_representable.low -->3<!-- /n -->–<!-- n:independent_representable.high -->5<!-- /n -->/<!-- n:independent_representable.denom -->46<!-- /n -->。这个区间只是统计区间，不是 Profile 3.0 表达能力的上下界：没有已知表示不等于不可表示。连续等级的 L3 为 <!-- n:profile_expressiveness.low -->1<!-- /n -->–<!-- n:profile_expressiveness.high -->3<!-- /n -->/46，只有 PH-05 达到。
- **三个达到的现象都不是完整历史现象的表示。** PH-05 表示的是角色，不是来源中的产品；PH-18 用路径谓词代替了「缓存命中」这一原始条件；PH-36 只表示了部分来源事实。三个都用到为来源加入的定义（<!-- n:representable.ifs -->3<!-- /n -->/3）。见第 5.1 节。
- **三项的差别很大。** 组件 <!-- n:independent_component.low -->8<!-- /n -->–<!-- n:independent_component.high -->10<!-- /n -->/46，组合 <!-- n:independent_composition.low -->13<!-- /n -->/46（其中 3 个是单组件的退化情形），观察 <!-- n:independent_observation.low -->31<!-- /n -->/46。观察的 31 个中，<!-- n:observation.undetermined -->9<!-- /n --> 个的基准四维都未确定，只凭说明达到，证据强度较弱。
- **没有证明任何现象不可表达。** 本轮没有 `proven_inexpressible`。未达到的现象中，<!-- n:representable.no_known_representation -->26<!-- /n --> 个是本轮未找到已有表示，<!-- n:representable.declared_out_of_scope -->15<!-- /n --> 个在明文声明的建模范围之外，<!-- n:representable.evidence -->2<!-- /n --> 个证据不足。本轮调查的是「仓库中是否已有符合规则的表示」，不是「冻结语义空间中是否存在表示」。
- **最直接可见的限制是 HTTP 实例与组件定义的覆盖。** 本轮找到的组合实例只有三个：`P3Chain.JProf`（前端固定为 nginx 模型）、`P3Codec.FtbP`（后端只接受读完整条转发）、`aseq (WrP) (RdP)`（写出与读取共用响应类型）；30 个组合未知中有 27 个落在它们的限制上。组合算子与观察语义是否另有更深的表达限制，本轮没有研究，仍然开放。
- **后果维在观察之外。** 后果维已确定的 <!-- n:consequence.determined -->28<!-- /n --> 个现象，其后果都不在 P 的观察域中，单独报告。

## 1. EVAL21–EVAL24：协议与语义空间

协议是 v4 第 5 节，随 PR #502 冻结。冻结前补了两处：

- 基准的四维（边界、数目、归属、连接）都未确定时，观察的 `dimensions` 可以是空表，`why` 说明观察区分了什么。
- 单组件拓扑的组合退化为组件自身。一个角色只出现在某个组合项的固定部分中时，组合只对由这一固定部分体现该角色的现象成立。

语义空间 $P$ 是冻结清单中的 490 个项（83 核心、26 陈述、267 闭包、114 外部），外加经 `of_parser`、`of_rel` 嵌入的已有读取器定义。实现目录 `implementations/`、PC 的证据、HTTP/2 与 HTTP/3 的连接级 profile、时间与活性，都不在 $P$ 中。`theories/` 中的实现读取器模型（例如 `Llhttp.ll_req`）是已有的读取器定义，可以嵌入；它们若是为表达该来源加入的，登记 `introduced_for_source`。

## 2. EVAL25：嵌入与组合项审查

`round-3/embeddings.json` 登记 7 项，脚本核对它们存在于源码中，陈述散列一致。

| 项 | 进入 P 的方式 | 保持的观察 | 不保持的观察 |
| --- | --- | --- | --- |
| `P3Embed.of_parser_obs` | `bytes -> outcome` 的读取函数 | 连接观察：在一条字节串上反复读取 | 两次独立输入之间的字节（无状态）；增量到达；时间 |
| `P3Core.of_rel_obs` | 其他类型的读取函数或关系，经类型适配 | 同上 | 同上；续读函数须只取剩余字节 |
| `P3Chain.JProf` | 后端槽 `mr2`：任意 `mreader` | 两跳请求链的顺序观察：前端提交与转发，后端在持久 hop 2 上的读取与关闭 | 前端固定为 nginx 读取器模型与其写出 `fwd_of`；没有响应方向；只有一个后端 |
| `P3Chain.jprof_parchain` | 同上 | JProf 的观察都是 PC 并行组合的观察 | 同上 |
| `P3Codec.ftb_dec` | 翻译器 `TransP p t` 与后端 `BackP b` | FtbP 的系统分解（`KStep`、`KTrace`） | 后端只在读完整条转发且剩余为空时给出请求；剩余字节与多读出的请求不可见，也不影响下一条转发 |
| `P3Resp.WrP`、`P3Resp.RdP` | 写出函数与读取函数（参数槽） | 响应方向的带缓冲组合：读到的响应、消耗的字节数、按序取出的请求上下文 | 两个槽共用一个响应类型；没有请求方向；只有一条连接 |

三个参数化定义（`JProf`、`WrP`、`RdP`）作为「经参数实例化进入 P」的项登记。实例化本身没有前提，所以前提为空，用到它们的表示强度都是 `existing_term`。

## 3. EVAL26–EVAL28：三个维度

### 3.1 组件（EVAL26）

| 结果 | 现象 | 说明 |
| --- | --- | --- |
| 达到（8） | PH-05、06、18、19、21、29、36、43 | 每个角色都有已有项，并有已有定理给出它在该输入上的读法 |
| 未知：没有已知表示（22） | 见下 | 缺少某个角色的已有项 |
| 不在建模范围（14） | PH-08、33（时间）；PH-11–17、26、27、31、53、54（缓存、URI、路由、Host、WAF） | 建模缺口表或覆盖表明文声明 |
| 证据不足（2） | PH-34、35 | 来源没有说明缺陷形态，无法核对已有读取器的偏差就是它 |

达到的 8 个现象用到的项：

| 现象 | 角色与项 |
| --- | --- |
| PH-05 | 前端 `ClosePolicy.ngx_close_mr`（JProf 的前端），后端 `PSH1.xspec_mr cl0_all strict` |
| PH-06 | 前端 `BodyDev.be_xspec cl0_all strict`，后端 `P3Embed.iota1 strict` |
| PH-18 | 前端 `ClosePolicy.ngx_close_mr`，后端 `PSH1.xspec_mr (cl0_paths early_x) strict`。表示的是「跳过读取」这一局部行为；「缓存命中」这一条件用路径谓词代替，不在表示之内 |
| PH-19 | 前端 `P3Codec.TransP p_loose t_verbatim`，后端 `P3Embed.iota1 lenient` |
| PH-21 | 前端 `P3Codec.TransP`（`BfClFromData`），后端 `BodyDev.be_xspec (cl0_paths …)` |
| PH-29 | 前端 `P3Codec.TransP p_loose t_base`，后端 `P3Embed.iota1 b_ws` |
| PH-36 | `Llhttp.ll_req`，只覆盖请求之间的分隔（F-129、F-136）；不以 CRLF 结束的字段行没有已有定理核对 |
| PH-43 | 写出方 `RespWriters.node_write`，下一跳读取方 `ESBytesRFC.rd_rfc` |

8 个中有 <!-- n:component.ifs -->6<!-- /n --> 个用到为来源加入的定义（PH-05、06、18、21、36、43：`BodyDev`、`PSH1.xspec_mr`、`Llhttp`、`RespWriters`），报告单列；三项都达到的 3 个全部在内。（修订前此处误写为 7。）

未知的 22 个现象，缺的角色可以归为几类：

| 缺的角色 | 现象 |
| --- | --- |
| CL 与 TE 同在时按 CL 读取（或看不到变形的 TE） | PH-01、02 |
| 两方取不同的 Content-Length 值；带偏差的 chunked；在另一行结束头部块 | PH-03、04、07 |
| 原样转发未解析为字段的字节；把单独 CR 当作行分隔符 | PH-10 |
| 把解码后的路径写进转发（写出函数） | PH-09 |
| HTTP/2 前端接受连接专用字段、值中的 CRLF、名字中的冒号或前导空格、重复伪字段 | PH-20、23、24、25、28、30 |
| 逐步翻译器（不在冻结清单，没有登记的嵌入） | PH-22 |
| 浏览器作为写出方 | PH-32 |
| Node.js 代理；应用读取内容的方式 | PH-37、38 |
| 不按方法处理 HEAD、把 1xx 当最终响应、越过响应结尾读取的前端读取器；乱序或注入分帧的写出方 | PH-39、40、41、42、44 |

`Deviation.XChunked`、`XFields` 这类偏差关系只描述消息的一部分（内容或字段节），不是完整的读取器，本轮不把它们算作组件的表示。

### 3.2 组合（EVAL27）

| 结果 | 现象 | 组合项 |
| --- | --- | --- |
| 达到（13） | PH-05、08、18 | `P3Chain.JProf`：前端角色由 nginx 前端体现 |
| | PH-24、28、30 | `P3Codec.FtbP`：后端读完整条转发、只读出一个请求 |
| | PH-39、40、41、42 | `P3Async.aseq (P3Resp.WrP) (P3Resp.RdP)` |
| | PH-34、35、36 | 单组件，退化为组件自身 |
| 未知（30） | 其余 | 见下 |
| 不在范围（3） | PH-12（多个后端）、PH-27、31（应用、缓存） | 覆盖表第三节、建模缺口第 13 条 |

未知的原因集中在三个实例的限制上：

1. **两跳 H1 请求链（17 个现象）。** 唯一的实例 `JProf` 的前端是 nginx 读取器模型，不是参数。通用算子按「一步一个输入、一个输出」组合 SP；后端在两次转发之间保留未读字节，需要一个带字节缓冲的流式后端 SP。`of_parser`、`of_rel` 都没有状态，`P3Inc` 的增量语义是另一套关系，不是 SP。所以前端角色不由 nginx 体现的现象（CL.TE、TE.CL、CL.CL、0.CL、请求拆分、H-V 等）都没有已知的组合表示。
2. **降级链（6 个现象：PH-19、20、21、22、23、29）。** `FtbP` 的后端 `BackP` 只在 `spec b` 读完整条转发且剩余为空时给出请求。H2.CL、H2.TE、H2.0、请求拆分都要求后端留下字节或读出多个请求，`FtbP` 把这些情形都记为 `None`。
3. **浏览器与跨类型（4 个现象：PH-32、33、44、43）。** 浏览器作为写出方没有 P 中的组合项。PH-43 的写出方输入类型是 `node_res`，读取方输出类型是 `response`，`WrP`、`RdP` 共用一个响应类型，二者放不进同一个实例。
4. **其他（3 个现象）。** PH-25、26 的两方都是 HTTP/2 消息处理方，P 中没有这样的组合；PH-38 是服务器把请求交给应用，P 中没有服务器与应用之间的组合。

### 3.3 观察（EVAL28）

| 结果 | 数目 | 观察项 |
| --- | --- | --- |
| 达到 | 31 | `P3Ord.OObs`（在 JProf 上）11；`P3Core.SObs` 10；`P3Core.Obs` 7；`P3Core.Obs1` 3。其中 <!-- n:observation.undetermined -->9<!-- /n --> 个的基准四维都未确定，只凭说明达到 |
| 未知 | 3 | PH-06、09、23：归属维已确定，请求方向没有覆盖它的观察 |
| 不在范围 | 12 | 结果是缓存内容、访问规则的作用对象、选定的主机或后端、应用行为，不是读写序列上的差别 |

观察维度判断的是：来源报告的结果能否写成 $P$ 的某个观察。它不要求组件与组合已经表示出来。所以在组件或组合未知的现象上，观察也可以达到；这时观察只说明「若组合存在，结果可以这样观察」，不能单独作为表示的证据。

**后果维。** 基准中后果维已确定的主分母现象有 28 个，其中 representable 达到的 1 个（PH-05）。这些后果（缓存投毒、绕过访问规则、劫持其他用户的响应）不在 $P$ 的观察域中。即使 representable 达到，$P$ 也只表示到读写序列为止。

## 4. EVAL29：双轨统计

| 能力 | 连续等级 | 独立维度 | 分母 |
| --- | --- | --- | --- |
| 历史研究分类 | 34–36 | 34–36 | 46 |
| 形式描述 | 14–16 | 14 | 46 |
| Profile 表达 | 1–3 | 3–5 | 46 |
| 其中组件 | — | 8–10 | 46 |
| 其中组合 | — | 13 | 46 |
| 其中观察 | — | 31 | 46 |

在 L3 上两套指标第一次出现差别：

- PH-18 与 PH-36 独立地可表示，但 L2 没有达到（本轮清单中没有描述它们的定理），连续等级停在 L2。连续规则挡住的是「有表示、但没有被清单中的定理描述」的现象。
- L2 达到的 14 个现象中，只有 PH-05 可表示。其余 13 个的形式描述都依赖分类计算或固定实例，而这些描述用到的组件或组合在 $P$ 中找不到已有项：11 个未知，2 个（PH-08、PH-12）不在范围。

## 5. EVAL30：结论与证据边界

**能下的结论。**

1. 在冻结的评价规则与已登记的形式化资产范围内，<!-- n:independent_representable.low -->3<!-- /n --> 个现象满足三项表示判据，另有 2 个因外部证据不足无法判断，<!-- n:representable.no_known_representation -->26<!-- /n --> 个本轮没有找到符合评价条件的已有表示，<!-- n:representable.declared_out_of_scope -->15<!-- /n --> 个在声明的建模范围之外。3–5 是协议的评分区间，不是 Profile 3.0 表达能力的数学上下界：

   $$\neg \mathrm{KnownRepresentation}(P, h) \not\Rightarrow \neg \mathrm{Representable}(P, h).$$

2. 三个达到的现象是局部表示，不是完整历史现象的表示（第 5.1 节）。
3. EVAL-III 没有证明 Profile 3.0 对任何基准现象在语义上不可表达。
4. 本轮最直接可见的限制是已有 HTTP 实例与组件定义的覆盖：本轮找到的组合实例只有三个（第 3.2 节），第 3.1 节所列的角色本轮没有找到已有读取器或写出方。

**撤回的结论。** 修订前本节写道「P 的组合算子与观察域本身不是瓶颈」，依据是观察达到 31 个、组合算子对任意 SP 都有定义。这两条依据推不出该结论，现撤回：

- 组合算子全定义只说明组合封闭，即 $\forall p, q \in P,\ p \otimes q \in P$；表达充分性要的是 $\forall h,\ \exists p, q,\ \mathrm{Obs}(p \otimes q) \sim \mathrm{Obs}(h)$，前者推不出后者。
- 观察达到的 31 个中，<!-- n:observation.undetermined -->9<!-- /n --> 个的基准四维都未确定，只凭说明达到；后果维已确定的 <!-- n:consequence.determined -->28<!-- /n --> 个现象，其后果不在观察评价之内。

组合算子与观察语义是否另有更深的表达限制，是待研究的问题，本轮没有证据支持任何一方。

**区分两个问题。**

| 层次 | 问题 | 本轮 |
| --- | --- | --- |
| 已有资产 | 仓库中是否已有符合规则的表示 | 主要调查对象：找到 3 个局部表示 |
| 理论能力 | 冻结语义空间中是否存在满足条件的表示 | 只有有限的正面证据，没有系统的否定证据 |

**不能下的结论。**

- 不能说 P 能表达这些现象。本轮未找到已有表示时，没有构造任何新项，所以「能否补出来」没有证据。
- 不能说 P 不能表达这些现象。本轮没有任何 `proven_inexpressible`：要得到它，需要声明语义域与观察关系并给出证明。
- 观察达到不说明现象可表示（第 3.3 节）。
- 组件表示中有 <!-- n:component.ifs -->6<!-- /n --> 处用到为来源加入的定义，三项都达到的 3 个现象全部如此（<!-- n:representable.ifs -->3<!-- /n -->/3）。这些现象在来源发表后才有表示，本轮没有任何预见能力的正面证据。

### 5.1 三个达到的现象：抽象范围

| 现象 | 表示了什么 | 抽象与替换 | 没有表示的事实 | 归类 |
| --- | --- | --- | --- | --- |
| PH-05（CL.0） | 前端按 Content-Length 转发、后端对所有请求跳过内容时，hop 2 上的读写关系：后端多读出一个请求 | 前端由 nginx 读取器模型充当「按 Content-Length 转发的前端」这一角色 | 来源中的具体产品（Apache、HAProxy 等入口）与它们的实现对应；后果 | 声明抽象边界后的角色表示 |
| PH-18 | 后端在满足条件 $C'$ 的请求上跳过读取内容，未读字节成为下一个请求的开头 | 原始条件 $C$（缓存命中）由路径谓词 $C'$（`cl0_paths early_x`）代替 | 缓存命中这一触发条件。由 $C' \Rightarrow B$ 推不出 $C \Rightarrow B$，除非另外建立 $C$ 与 $C'$ 的对应，本轮没有 | 声明抽象边界后的角色表示；触发条件未表示 |
| PH-36 | llhttp 接受请求前的单独 CR，即不严格以 CRLF 分隔请求（F-129、F-136） | 无 | 不以 CRLF 结束的字段行（F-134、F-138） | 部分事实的表示 |

所以本轮不宣称有完整历史现象获得表示。冻结数据中这三个 `MET` 保留，它们的含义以本节为准。

**后续需要的工作**（按本阶段的约束，本轮不做）：

| 缺口 | 影响的现象 | 需要的项 |
| --- | --- | --- |
| 前端为参数的两跳请求链实例 | 17 | 带字节缓冲的流式后端 SP，或把 `JProf` 的前端改为参数 |
| 降级链的流式后端 | 6 | 把 `TransP` 接到持久 H1 连接上的组合 |
| 请求流与响应流的联合系统 | 3（归属维） | 把 `RPair` 一类的联合模型放进 P |
| 偏差角色的完整读取器 | 22（组件未知） | 第 3.1 节所列角色的读取器或写出方 |

这些是 EVAL-IV 之后的建模工作，要在理论冻结之外另行立项；不能为提高本轮的成绩而加入。

## 6. 局限

- 评价者与 EVAL-I、EVAL-II 是同一个 Agent，不独立。三个维度的判断都由同一评价者给出，脚本只检查格式、项的存在、嵌入登记与规则。
- 组件只有在已有定理给出该项在相关输入上的读法时才算达到。没有逐个检查 `theories/` 中的实现模型（例如 HAProxy、Envoy、Go 的读取器）在每个现象输入上的行为，所以部分「未知」可能在仓库中另有表示。
- nginx 前端被当作「按 Content-Length 转发的前端」这类一般角色的一个实例。PH-05、PH-18 的来源中前端是其他产品（Apache、HAProxy 等），表示的是角色，不是那个产品。
- 观察维度按结果的形状判断，在组合未知的现象上不能由组件与组合推出（第 3.3 节）。
- **联合兼容性没有检查。** 判据是 $\mathrm{Rep}(P,h) = C(P,h) \land K(P,h) \land O(P,h)$，三个维度可以各自选取形式对象。$(\exists c.\,C(c)) \land (\exists k.\,K(k)) \land (\exists o.\,O(o))$ 推不出存在相互兼容的一组 $c, k, o$。三个 `MET` 的说明中，组件项正是组合项的槽，观察作用在该组合上，有对应依据；但检查器没有一般地核对这种兼容性。更严格的评价应要求一个共同的表示见证。这一点转交 MT 分支讨论。
- **局部表示不等于完整解释。** 表示一个组件的局部行为，不等于表达了行为发生的原始条件、来源声明的全部事实、产生行为的内部原因、后续状态与最终后果（第 5.1 节的 PH-18、PH-36）。
- **负面结果依赖检索完整性。** `no_known_representation` 有两种可能：相关资产确实不存在；或者资产存在，本轮没有找到或没有核实。本报告中「没有已有项」「缺少已有项」都应读作「本轮未找到符合评价条件的已有表示」。
- **来源特化。** 组件表示中 <!-- n:component.ifs -->6<!-- /n --> 处用到为来源加入的定义，三项都达到的 3 个现象全部如此。这不否定事后解释的价值，但不提供预见能力的证据。
- **观察的证据强度不一。** 观察达到的 31 个中，<!-- n:observation.undetermined -->9<!-- /n --> 个的基准四维都未确定，按协议 v4 第 5.3 节凭说明达到，证据强度低于有独立外部判断的现象。

## 7. 汇总（脚本生成）

<!-- eval-summary:begin -->
评价轮次 `round-3`，基准 `eval-benchmark-v1`（`a322ea9`），被评价对象 `db2cf1b`，定理清单 62 条，评分范围 L1、L2、L3，独立维度 category、description、component、composition、observation，继承 `round-2b` 的 L1、L2（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

**定理审计**

| 项 | 分布 |
| --- | --- |
| 普遍性 | classification 7、fixed_instance 34、parametric 14、universal 7 |
| 前提种类 | deviation 13、input 7、profile_property 19、topology 6、wellformed 17 |
| 前提状态 | case 24、discharged 1、unfounded 37 |
| 外部依据类 | — |
| 可满足性 | none 3、trivial 22、witnessed 37 |
| 结论泄漏（定理侧） | boundary 10、none 52 |
| 陈述复核有更正 | 12 / 62 |

**现象—主张—定理对应**（对的关系由主张行推出，协议 v4 第 1.3 节）

| 项 | 分布 |
| --- | --- |
| 主张级关系（238 行） | conditional 13、partial 60、related 165 |
| 对的关系（72 对，推出） | conditional 4、partial 35、related 33 |
| IC1 删除测试 | fail 46、n/a 46、pass 146 |
| IC2 局部性测试 | fail 48、n/a 46、pass 144 |
| 主张级严格蕴含 | — |
| 主分母现象的最强主张级对应 | conditional 8、no_theorem 13、partial 15、related 10 |
| 主分母现象的最强对应 | conditional 2、no_theorem 13、partial 21、related 10 |

**指标**（下界只数 MET；上界加上因证据原因未达到的现象）

| 指标 | 下界 | 上界 |
| --- | --- | --- |
| 历史研究分类覆盖率 | 34/46（73.9%） | 36/46（78.3%） |
| 形式描述覆盖率 | 14/46（30.4%） | 16/46（34.8%） |
| 分类能力（独立） | 34/46（73.9%） | 36/46（78.3%） |
| 形式描述能力（独立） | 14/46（30.4%） | 14/46（30.4%） |
| Profile 表达能力（独立） | 3/46（6.5%） | 5/46（10.9%） |
| 组件表达（独立） | 8/46（17.4%） | 10/46（21.7%） |
| 组合表达（独立） | 13/46（28.3%） | 13/46（28.3%） |
| 观察表达（独立） | 31/46（67.4%） | 31/46（67.4%） |
| Profile 表达覆盖率 | 1/46（2.2%） | 3/46（6.5%） |

**分层**（下界 / 该层现象数）

| 分层 | 历史研究分类覆盖率 | 形式描述覆盖率 | 分类能力（独立） | 形式描述能力（独立） | Profile 表达能力（独立） | 组件表达（独立） | 组合表达（独立） | 观察表达（独立） | Profile 表达覆盖率 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 来源家族：PortSwigger only | 16 / 19 | 6 / 19 | 16 / 19 | 6 / 19 | 0 / 19 | 3 / 19 | 6 / 19 | 15 / 19 | 0 / 19 |
| 来源家族：both | 8 / 8 | 6 / 8 | 8 / 8 | 6 / 8 | 1 / 8 | 2 / 8 | 2 / 8 | 6 / 8 | 1 / 8 |
| 来源家族：others only | 10 / 19 | 2 / 19 | 10 / 19 | 2 / 19 | 2 / 19 | 3 / 19 | 5 / 19 | 10 / 19 | 0 / 19 |
| 先验接触：held_out | 2 / 4 | 1 / 4 | 2 / 4 | 1 / 4 | 0 / 4 | 1 / 4 | 1 / 4 | 2 / 4 | 0 / 4 |
| 先验接触：prior_use | 32 / 42 | 13 / 42 | 32 / 42 | 13 / 42 | 3 / 42 | 7 / 42 | 12 / 42 | 29 / 42 | 1 / 42 |
| 证据可靠性：MIXED | 8 / 8 | 6 / 8 | 8 / 8 | 6 / 8 | 1 / 8 | 2 / 8 | 2 / 8 | 6 / 8 | 1 / 8 |
| 证据可靠性：UNVERIFIED | 0 / 1 | 0 / 1 | 0 / 1 | 0 / 1 | 0 / 1 | 0 / 1 | 0 / 1 | 0 / 1 | 0 / 1 |
| 证据可靠性：VERIFIED | 26 / 37 | 8 / 37 | 26 / 37 | 8 / 37 | 2 / 37 | 6 / 37 | 11 / 37 | 25 / 37 | 0 / 37 |
| 来源侧充分性：INSUFFICIENT | 3 / 6 | 0 / 6 | 3 / 6 | 0 / 6 | 1 / 6 | 1 / 6 | 3 / 6 | 4 / 6 | 0 / 6 |
| 来源侧充分性：PARTIAL | 12 / 17 | 5 / 17 | 12 / 17 | 5 / 17 | 1 / 17 | 2 / 17 | 5 / 17 | 10 / 17 | 0 / 17 |
| 来源侧充分性：SUFFICIENT | 19 / 23 | 9 / 23 | 19 / 23 | 9 / 23 | 1 / 23 | 5 / 23 | 5 / 23 | 17 / 23 | 1 / 23 |

**未达到的证据强度**（主分母；连续等级按首个未达到的等级，独立维度逐维）

| 项 | 分布 |
| --- | --- |
| 连续 L1 | declared_out_of_scope 6、evidence 2、no_category 4 |
| 连续 L2 | declared_out_of_scope 1、no_indexed_theorem 19 |
| 连续 L3 | declared_out_of_scope 2、no_known_representation 11 |
| 独立 category | declared_out_of_scope 6、evidence 2、no_category 4 |
| 独立 description | declared_out_of_scope 1、no_indexed_theorem 31 |
| 独立 component | declared_out_of_scope 14、evidence 2、no_known_representation 22 |
| 独立 composition | declared_out_of_scope 3、no_known_representation 30 |
| 独立 observation | declared_out_of_scope 12、no_known_representation 3 |
| 独立 representable | declared_out_of_scope 15、evidence 2、no_known_representation 26 |

**表示的强度**（主分母中达到的现象）

| 维度 | 分布 | 用到为来源加入的定义 |
| --- | --- | --- |
| component | existing_term 8 | 6 |
| composition | existing_term 13 | 0 |
| observation | existing_term 31 | 0 |

**三项都达到的现象**（来源特化与观察依据单列）

| 现象 | 组件项 | 用到为来源加入的定义 | 观察覆盖的已确定维 |
| --- | --- | --- | --- |
| PH-05 | `ClosePolicy.ngx_close_mr`、`PSH1.xspec_mr` | 是 | boundary、cardinality、connection |
| PH-18 | `ClosePolicy.ngx_close_mr`、`PSH1.xspec_mr` | 是 | boundary、connection |
| PH-36 | `Llhttp.ll_req` | 是 | 四维都未确定 |

观察达到 31 个，其中基准四维都未确定（只凭说明达到）的 9 个。

后果维已确定的主分母现象 28 个，其中 representable 达到的 1 个：后果不在 P 的观察域中，单独报告（协议 v4 第 5.3 节）。

嵌入与组合定理登记 7 条：`P3Embed.of_parser_obs`、`P3Core.of_rel_obs`、`P3Chain.JProf`、`P3Chain.jprof_parchain`、`P3Codec.ftb_dec`、`P3Resp.WrP`、`P3Resp.RdP`。

**逐现象判定**（独立维度：✓ 达到，✗ 未达到，? 未知）

| 现象 | L1 | L2 | L3 | 独立 category | 独立 description | 独立 component | 独立 composition | 独立 observation | 独立 representable | L1 类别 | L2 定理 | 最强对应 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| PH-01 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ? | ? | ✓ | ? | `DAExternal.Hidden` | `SDControls.ctl_p_clte` | partial |
| PH-02 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ? | ? | ✓ | ? | `SDCorrespondence.Desync` | `SDControls.ctl_p_clte` | partial |
| PH-03 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `DAExternal.Hidden` | — | related |
| PH-04 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `DAExternal.Hidden` | — | related |
| PH-05 | 达到 | 达到 | 达到 | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | `DAExternal.Hidden` | `BodyDev.cl0_backend_smuggles` | partial |
| PH-06 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ✓ | ? | ? | ? | `DAExternal.Overread` | `BodyDev.zero_cl_hops_disagree` | partial |
| PH-07 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ? | ? | ✓ | ? | `DAExternal.Hidden` | `SDControls.ctl_p_head` | partial |
| PH-08 | 达到 | 达到 | 未达到（M-SCOPE） | ✓ | ✓ | ✗ | ✓ | ✓ | ✗ | `DAExternal.Hidden` | `ConnState.pause_desync` | partial |
| PH-09 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ? | ? | ? | ? | `DAExternal.Hidden` | `NgxNgx.ngx_ngx_uri_var_smuggles` | partial |
| PH-10 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `SDCorrespondence.ParseDisc` | — | partial |
| PH-11 | 未达到（T-NO-CATEGORY） | — | — | ✗ | ✗ | ✗ | ? | ✓ | ✗ | — | — | partial |
| PH-12 | 达到 | 达到 | 未达到（M-SCOPE） | ✓ | ✓ | ✗ | ✗ | ✗ | ✗ | `ConnState.route_first` | `ConnState.first_request_routing` | conditional |
| PH-13 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ✗ | ? | ✗ | ✗ | `SDCorrespondence.ParseDisc` | — | partial |
| PH-14 | 未达到（M-SCOPE） | — | — | ✗ | ✗ | ✗ | ? | ✗ | ✗ | — | — | 无索引定理 |
| PH-15 | 未达到（M-SCOPE） | — | — | ✗ | ✗ | ✗ | ? | ✗ | ✗ | — | — | 无索引定理 |
| PH-16 | 达到 | 未达到（M-SCOPE） | — | ✓ | ✗ | ✗ | ? | ✗ | ✗ | `SDCorrespondence.ParseDisc` | — | 无索引定理 |
| PH-17 | 未达到（T-NO-CATEGORY） | — | — | ✗ | ✗ | ✗ | ? | ✗ | ✗ | — | — | 无索引定理 |
| PH-18 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ✓ | ✓ | ✓ | ✓ | `DAExternal.Hidden` | — | partial |
| PH-19 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ✓ | ? | ✓ | ? | `DAExternal.Hidden` | `H2Trans.ex_cl_verbatim_smuggles` | conditional |
| PH-20 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `SDCorrespondence.BoundaryDisc` | — | related |
| PH-21 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ✓ | ? | ✓ | ? | `SDCorrespondence.Desync` | — | partial |
| PH-22 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `DAExternal.Overread` | — | partial |
| PH-23 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ? | ? | ? | ? | `DAExternal.Hidden` | `SDControls.ctl_p_split` | partial |
| PH-24 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ✓ | ✓ | ? | `SDCorrespondence.ParseDisc` | — | 无索引定理 |
| PH-25 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `Downgrade.PseudoDev` | — | related |
| PH-26 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ✗ | ? | ✗ | ✗ | `Downgrade.HostDev` | — | related |
| PH-27 | 未达到（M-SCOPE） | — | — | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | — | — | 无索引定理 |
| PH-28 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ✓ | ✓ | ? | `Downgrade.NameDev` | — | related |
| PH-29 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ✓ | ? | ✓ | ? | `Downgrade.PseudoDev` | `DowngradeUnchecked.ex_method_ws_smuggles` | partial |
| PH-30 | 未达到（T-NO-CATEGORY） | — | — | ✗ | ✗ | ? | ✓ | ✓ | ? | — | — | 无索引定理 |
| PH-31 | 未达到（M-SCOPE） | — | — | ✗ | ✗ | ✗ | ✗ | ✗ | ✗ | — | — | 无索引定理 |
| PH-32 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ? | ? | ✓ | ? | `BodyDev.BodyDev` | `Browser.csd_smuggles` | partial |
| PH-33 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ✗ | ? | ✓ | ✗ | `DAExternal.Hidden` | — | partial |
| PH-34 | 未知（E-FACT） | — | — | ? | ✗ | ? | ✓ | ✓ | ? | — | — | partial |
| PH-35 | 未知（E-FACT） | — | — | ? | ✗ | ? | ✓ | ✓ | ? | — | — | 无索引定理 |
| PH-36 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ✓ | ✓ | ✓ | ✓ | `Deviation.HeaderDev` | — | partial |
| PH-37 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `Deviation.HeaderDev` | — | related |
| PH-38 | 未达到（T-NO-CATEGORY） | — | — | ✗ | ✗ | ? | ? | ✗ | ✗ | — | — | 无索引定理 |
| PH-39 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ✓ | ✓ | ? | `DAExternal.Overread` | — | related |
| PH-40 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ? | ✓ | ✓ | ? | `DAExternal.Overread` | `NgxFwd.ngx_fwd_dev_1xx_split` | partial |
| PH-41 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ✓ | ✓ | ? | `DAExternal.Overread` | — | related |
| PH-42 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ✓ | ✓ | ? | `RPairs.reads_answers` | — | related |
| PH-43 | 达到 | 达到 | 未知（T-NO-REPRESENTATION） | ✓ | ✓ | ✓ | ? | ✓ | ? | `DAExternal.Hidden` | `RespWriters.node_cl_poison` | partial |
| PH-44 | 达到 | 未达到（T-UNPROVED） | — | ✓ | ✗ | ? | ? | ✓ | ? | `DAExternal.Hidden` | — | 无索引定理 |
| PH-53 | 未达到（M-SCOPE） | — | — | ✗ | ✗ | ✗ | ? | ✗ | ✗ | — | — | 无索引定理 |
| PH-54 | 未达到（M-SCOPE） | — | — | ✗ | ✗ | ✗ | ? | ✗ | ✗ | — | — | 无索引定理 |

**成绩单**（连续等级与独立维度并列，协议 v4 第 3 节）

| 能力 | 连续等级 | 独立维度 | 分母 |
| --- | --- | --- | --- |
| 历史研究分类 | 34–36 | 34–36 | 46 |
| 形式描述 | 14–16 | 14–14 | 46 |
| Profile 表达 | 1–3 | 3–5 | 46 |
| Profile 表达：组件 | — | 8–10 | 46 |
| Profile 表达：组合 | — | 13–13 | 46 |
| Profile 表达：观察 | — | 31–31 | 46 |
| **Profile 独立推导覆盖率**（主指标） | 待评价 | 待评价 | 46 |
| 条件推导覆盖率 | 待评价 | 待评价 | 46 |
| SD 与独立标准一致率（边界维） | 待评价 | 待评价 | — |
| SD 与独立标准一致率（数目维） | 待评价 | 待评价 | — |
| 普遍定理覆盖率 | 待评价 | 待评价 | 46 |
| 外部证据不足比例 | 待评价 | 待评价 | 46 |
| 理论本身不足比例 | 待评价 | 待评价 | 46 |
<!-- eval-summary:end -->
