# EVAL-V 报告：解释的独立性、条件性与普遍性（EVAL41–EVAL50）

协议 v7（[`eval-protocol-v7.md`](eval-protocol-v7.md)），评价轮次 `evidence/eval/round-5/`。

本轮依据的已冻结轮次：
- 推导候选与定理审计：`round-2b`；
- 表示：`round-3`；
- SD 判定：`round-4b`。

本轮没有新增或修改定理，Profile 3.0 与 SD v1.0 的冻结语义不变。正文中带标记的数字由脚本与数据核对。研究负责人要求允许零结果，本报告照常公布全部零值。

## 结论概要

- **没有一个现象得到独立解释。** 主分母 <!-- n:main.D -->46<!-- /n --> 个现象中：
  - 联合表示 <!-- n:joint.joint -->0<!-- /n --> 个；
  - 条件推导 <!-- n:main.conditional_phen -->8<!-- /n --> 个（<!-- n:main.conditional -->11<!-- /n --> 行）；
  - 独立解释 <!-- n:main.independent_phen -->0<!-- /n --> 个。

  L4 的独立统计与连续统计都是 <!-- n:main.l4_ind.MET -->0<!-- /n --> 和 <!-- n:main.l4_cont.MET -->0<!-- /n -->。L5 的两套统计也都是 <!-- n:main.l5_ind.MET -->0<!-- /n --> 和 <!-- n:main.l5_cont.MET -->0<!-- /n -->。
- **条件推导都停在同一处：结论不是已命名形式标准的判定。** 11 行推导的结论都是固定字节上读出的请求或响应。没有一行推出 SD 判定或另一个已命名安全标准的判定（<!-- n:main.fail.V-NO-CRITERION -->11<!-- /n --> 行）。round-4b 中这些对象也没有 SD 判定值。
- **前提多数只有同源依据。** 推导定理的 <!-- n:basis.premise -->14<!-- /n --> 条前提中：
  - 独立依据（I）<!-- n:basis.premise.I -->2<!-- /n --> 条；
  - 只有同一来源家族的机制陈述（S）<!-- n:basis.premise.S -->9<!-- /n --> 条；
  - 没有覆盖的依据（none）<!-- n:basis.premise.none -->3<!-- /n --> 条；
  - 由结果反推（O）<!-- n:basis.premise.O -->0<!-- /n --> 条。
- **没有发现循环。** 结果泄漏 <!-- n:leak.leaked -->0<!-- /n --> 条，前提独立不通过 <!-- n:premise_independence.fail -->0<!-- /n --> 条。但 <!-- n:theorems -->13<!-- /n --> 条推导定理中有 <!-- n:specialization.definition -->6<!-- /n --> 条所用的偏差是为表达同一来源加入的。这些行的前提又没有独立依据，所以即使结论是判定，它们也不能算独立解释。
- **检索失败没有被升级。** 联合表示中缺失的部分有 <!-- n:joint.missing.not_found -->34<!-- /n --> 个记为检索范围内未找到，<!-- n:joint.missing.scope -->4<!-- /n --> 个记为声明的模型范围之外。没有一个记为已证明的限制。一般主张中也没有一条记为不可表达。

## 1. 三种证据等级（EVAL41）

协议 v7 第 0.3 节把「理论解释了现象」拆成三个命题：

| 等级 | 命题 |
| --- | --- |
| 联合表示 | 现象的组件与组合放进同一个具体的形式对象 |
| 条件推导 | 接受前提后，机器检查的定理推出覆盖主张的结论 |
| 独立解释 | 条件推导的前提都有独立依据，并且没有循环、可满足，结论是已命名标准的判定 |

三者分别统计，见第 4 节汇总块的第一张表。条件推导的 8 个现象都不是联合表示，也都不是独立解释。三种等级之间没有一个现象同时成立两项。

## 2. 联合表示（EVAL42）

<!-- n:joint.joint -->0<!-- /n --> 个现象的四个部分（载体、对象、对应、判定）都成立。其余现象分布如下：

| 结果 | 个数 | 说明 |
| --- | --- | --- |
| 编码表示 | <!-- n:joint.encoded -->8<!-- /n --> | `SDControls` 中按公开类别写出的配置，判定成立但对应由构造得到；不计入联合表示 |
| 停在载体 | <!-- n:joint.stop.carrier -->25<!-- /n --> | round-3 没有组合项，也没有 v5 载体上的对象 |
| 停在对象 | <!-- n:joint.stop.object -->12<!-- /n --> | 有组合项，但没有把各角色填成具体组件的已有项 |
| 停在判定 | <!-- n:joint.stop.verdict -->1<!-- /n --> | PH-36（见下） |

- **停在对象的 12 个。** 载体是 round-3 中组合维为 `MET` 的项：`P3Chain.JProf`、`P3Codec.FtbP`、`P3Core.of_rel` 或 `P3Async.aseq`。
  - PH-05、PH-18：把后端槽填成 `PSH1.xspec_mr` 的 `JProf` 实例类型正确，但源码中没有这个命名项，也没有它的运行。`BodyDev.cl0_backend_smuggles` 是 `be_stream` 上的固定计算，不是 `JProf` 的运行。这与 round-4b 中两者只达到「载体可用」一致。
  - PH-08 的后端角色依赖超时，属于声明的模型范围之外，记 `scope`。
  - 其余的组件维在 round-3 为 `UNKNOWN`。
- **PH-36 是唯一越过对象与对应的现象。** 对象是 llhttp 的请求读取函数 `Llhttp.ll_req`（单组件拓扑）。`NodeReq.node_dev_lead_cr` 说明它接受每个 RFC profile 都拒绝的前导 CR，对应来源说的「不严格以 CRLF 分隔」。但单个组件上没有已命名的安全判定：SD 判定的是一跳的两方，而来源没有说明另一方。
- **缺失的类别。** 第一个缺失部分中，`not_found` 34 个、`scope` 4 个（PH-08、PH-12、PH-27、PH-31）、`proved_limit` 0 个。所以本轮没有证明任何一个现象不可表示；「停在载体」和「停在对象」都是检索结果。

## 3. 前提与组件设定的依据（EVAL43）

依据类由脚本按事实的来源家族、角色与覆盖程度推出（协议 v7 第 2.2 节）。评价者登记的类与推出的类逐条一致。

**推导定理的前提（14 条）。**

| 类 | 前提 |
| --- | --- |
| I | `ConnState.pause_desync` 的「超时后复用连接」：Klein 的 F-231、F-232 独立说明服务器在内容不足、等待超时后继续在同一连接上解析，不是主张 CL-043 的 PortSwigger 家族 |
| I | `H2Stream.ex_progressive_smuggles` 的「逐段写出、来不及核对 content-length」：RFC 9113 §8.1.1 明文承认逐段处理的中间方可能在判定 malformed 之前已经转发 |
| S | CL.0、客户端侧 desync、首个请求路由、`$uri` 注入、H2.CL 沿用 content-length 与两个对照中的 9 条，都只有主张同一家族的机制陈述 |
| none | `BodyDev.zero_cl_hops_disagree`：来源（Watchfire）说代理对 GET 不读内容，定理的实例是 POST |
| none | `RespWriters.node_cl_poison`：来源说的是 Apache 转发两个分帧字段，定理的前提是 Node 应用写出错误的 Content-Length |
| none | `ExpectTiming.expect_timing_safe` 对客户端写出的假设 `c_ok`：来源没有说明客户端 |

**round-3 组件设定（<!-- n:basis.component -->15<!-- /n --> 个）**：I <!-- n:basis.component.I -->6<!-- /n --> 个、S <!-- n:basis.component.S -->7<!-- /n --> 个、none <!-- n:basis.component.none -->2<!-- /n --> 个。

- I 的 6 个中，4 个以 RFC 9112 §6.3 为据（按 Content-Length 读取的前端或下一跳）；另外 2 个（PH-06 的两方）有 PortSwigger 与 Watchfire 两个家族的事实。
- 为来源加入的偏差（`cl0_all`、`cl0_paths`、llhttp 的行为）都只有一个家族的依据。

覆盖的判断（`fit`）由同一评价者作出。例如「后端对 GET 不读内容」不覆盖「后端对 POST 不读内容」。这一判断从严：放宽覆盖条件会把 PR-01、PR-02 一类的前提改成 S 或 I，但不改变独立解释为 0 的结论，因为所有行都先在判定标准上不满足。

## 4. 统计

<!-- eval-summary:begin -->

评价轮次 `round-5`（协议 v7），基准 `eval-benchmark-v1`（`a322ea9`），被评价对象 `db2cf1b`；表示 `round-3`、SD `round-4b`、推导候选与定理审计 `round-2b`（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

**三种证据等级（主分母 D = 46）**

| 等级 | 现象数 | 比例 | 说明 |
| --- | --- | --- | --- |
| 联合表示（四部分都成立） | 0 | 0/46（0.0%） | 编码表示 8 个另列，不计入 |
| 条件推导 | 8 | 8/46（17.4%） | 11 行推导候选 |
| 独立解释 | 0 | 0/46（0.0%） | 0 行 |

**联合表示（第 1 节，主分母）**

| 结果 | 个数 |
| --- | --- |
| joint | 0 |
| encoded | 8 |
| partial：停在载体 | 25 |
| partial：停在对象 | 12 |
| partial：停在对应 | 0 |
| partial：停在判定 | 1 |

第一个缺失部分的类别：not_found 34、scope 4。

**前提与组件设定的依据（第 2 节）**

| 对象 | 条数 | I | S | O | none |
| --- | --- | --- | --- | --- | --- |
| 推导定理的前提 | 14 | 2 | 9 | 0 | 3 |
| round-3 组件设定 | 15 | 6 | 7 | 0 | 2 |

**条件推导（第 3 节，逐行；不是独立解释）**

| 现象 | 主张 | 蕴含式 | 一般性 | 不满足的条件 |
| --- | --- | --- | --- | --- |
| PH-05 | CL-033 | PR-01[S] ⇒ `BodyDev.cl0_backend_smuggles` | fixed_instance | V-NO-CRITERION、V-SPECIALIZED、V-SAME-SOURCE |
| PH-06 | CL-102 | PR-02[none] ⇒ `BodyDev.zero_cl_hops_disagree` | fixed_instance | V-NO-CRITERION、V-NO-BASIS |
| PH-08 | CL-043 | PR-03[I] ⇒ `ConnState.pause_desync` | fixed_instance | V-NO-CRITERION |
| PH-09 | CL-070 | PR-04[S] ⇒ `NgxNgx.ngx_ngx_uri_var_smuggles` | fixed_instance | V-NO-CRITERION、V-SAME-SOURCE |
| PH-12 | CL-028 | PR-05[S] ⇒ `ConnState.first_request_routing` | fixed_instance | V-NO-CRITERION、V-SPECIALIZED、V-SAME-SOURCE |
| PH-12 | CL-028 | PR-06[S] ⇒ `TwoHop.first_request_routing_pair` | fixed_instance | V-NO-CRITERION、V-SPECIALIZED、V-SAME-SOURCE |
| PH-19 | CL-009 | PR-08[I] ⇒ `H2Stream.ex_progressive_smuggles` | fixed_instance | V-NO-CRITERION |
| PH-19 | CL-009 | PR-07[S] ⇒ `H2Trans.ex_cl_verbatim_smuggles` | fixed_instance | V-NO-CRITERION、V-SAME-SOURCE |
| PH-32 | CL-036 | PR-10[S] ⇒ `Browser.csd_hijack` | fixed_instance | V-NO-CRITERION、V-SPECIALIZED、V-SAME-SOURCE |
| PH-32 | CL-037 | PR-09[S] ⇒ `Browser.csd_smuggles` | fixed_instance | V-NO-CRITERION、V-SPECIALIZED、V-SAME-SOURCE |
| PH-43 | CL-161 | PR-11[none] ⇒ `RespWriters.node_cl_poison` | fixed_instance | V-NO-CRITERION、V-NO-BASIS |
| 对照 PH-51 | CL-111 | PR-12[S] ∧ PR-13[none] ⇒ `ExpectTiming.expect_timing_safe` | parametric | V-NO-CRITERION、V-SAME-SOURCE、V-NO-BASIS |
| 对照 PH-52 | CL-112 | PR-14[S] ⇒ `TwoHop.two_hop_no_hv` | parametric | V-NO-CRITERION、V-SAME-SOURCE |

**独立解释不满足的条件（主分母的推导行；一行可有多项）**

| 条件 | 不满足的行 | 作为主要原因 |
| --- | --- | --- |
| V-NO-CRITERION | 11 | 11 |
| V-QUANTIFIER | 0 | 0 |
| V-UNSAT | 0 | 0 |
| V-LEAK | 0 | 0 |
| V-OUTCOME | 0 | 0 |
| V-SPECIALIZED | 5 | 0 |
| V-SAME-SOURCE | 7 | 0 |
| V-NO-BASIS | 2 | 0 |

**循环与可满足性（第 4、5 节，每条推导定理一行）**

| 项 | 个数 |
| --- | --- |
| 推导定理 | 13 |
| 结果泄漏 | 0 |
| 前提独立不通过（有 O 类前提） | 0 |
| 来源特化：为来源引入的定义 | 6 |
| 来源特化：取自来源例子的固定字节 | 0 |
| 可满足性 formally_satisfiable | 13 |
| 可满足性 insufficient_evidence | 0 |
| 可满足性 vacuous | 0 |

**L4 与 L5 的两套统计（第 6、7 节）**

| 统计 | 主分母 MET | 主分母原因 | 对照 MET | 对照原因 |
| --- | --- | --- | --- | --- |
| L4-ind | 0/46（0.0%） | V-NO-DERIVATION 38、V-NO-CRITERION 8 | 0/4 | V-NO-DERIVATION 2、V-NO-CRITERION 2 |
| L4-cont | 0/46（0.0%） | V-L3 45、V-NO-CRITERION 1 | 0/4 | V-L3 4 |
| L5-ind | 0/46（0.0%） | V5-NO-DERIVATION 38、V5-FIXED 8 | 0/4 | V5-NO-DERIVATION 2、V5-NO-INSTANCE 2 |
| L5-cont | 0/46（0.0%） | V5-NO-DERIVATION 38、V5-FIXED 8 | 0/4 | V5-NO-DERIVATION 2、V5-NO-INSTANCE 2 |

**每个现象的推导候选中最强的一般性**

| 一般性 | 主分母 | 对照 |
| --- | --- | --- |
| none | 38 | 2 |
| fixed_instance | 8 | 0 |
| parametric | 0 | 2 |
| universal | 0 | 0 |

**一般主张（第 8 节，21 条）**

| 状态 | 条数 |
| --- | --- |
| formalized | 2 |
| partial | 10 |
| definitional | 4 |
| not_found | 0 |
| out_of_scope | 5 |

读法：sufficient 7、necessary 2、equivalence 1、definition 5、normative 6。`formalized` 中所引项为表达该来源而加入的：2 条。

<!-- eval-summary:end -->

## 5. 条件推导（EVAL44）

上表每行写成 `前提 ⇒ Q`，方括号中是前提的依据类。主分母 <!-- n:main.conditional -->11<!-- /n --> 行、对照 <!-- n:control.conditional -->2<!-- /n --> 行。这些蕴含式由 Rocq 检查。它们只说明：接受方括号中的前提后，定理推出 round-2b 记录的结论。它们**不**说明前提在来源描述的真实系统中成立，也不说明来源的结论是理论推出的。

不满足独立解释的条件按行列出：

- 全部 11 行：结论不是已命名形式标准的判定。
- <!-- n:main.fail.V-SPECIALIZED -->5<!-- /n --> 行：所用偏差为同一来源加入，前提又没有独立依据。它们是 CL.0（`cl0_all`）、首个请求路由（两条）、客户端侧 desync（两条）。
- <!-- n:main.fail.V-SAME-SOURCE -->7<!-- /n --> 行：有前提只有同源依据。
- <!-- n:main.fail.V-NO-BASIS -->2<!-- /n --> 行：有前提没有覆盖的依据。

只有两行在判定标准之外的条件都满足：PH-08 的 `pause_desync` 与 PH-19 的 `ex_progressive_smuggles`。这一观察只说明它们离独立解释差的是什么，不计入任何覆盖率：

- 两者都缺一个已命名标准的判定；
- PH-08 的组件在声明的模型范围之外；
- PH-19 的 H2 降级链在 round-3 中没有组合项。

## 6. 循环论证（EVAL45）

- **结果泄漏：0。** 13 条推导定理的结论都由计算或证明得到。前提与所用定义中没有写入来源的结果陈述。
- **前提独立：0 条不通过。** 没有前提依据为 O。
- **来源特化：6 条。** `BodyDev.cl0_backend_smuggles`、`ConnState.pause_desync`、`ConnState.first_request_routing`、`TwoHop.first_request_routing_pair`、`Browser.csd_smuggles`、`Browser.csd_hijack` 所用的偏差或配置，按引入提交与文件头是为表达同一来源加入的。
  - 这不使推导无效。按 IC3，这些前提必须有独立依据，而其中 5 条只有同源依据。
  - `pause_desync` 的前提有 Klein 的独立依据，所以来源特化不影响它。
- **固定字节**没有与来源例子逐字比对，全部记 `none`。这是一处未完成的审计，见第 10 节。

## 7. 可满足性（EVAL46）

13 条推导定理全部为 `formally_satisfiable`。

- 11 条是固定例子，被证明的陈述本身就满足它写死的前提。
- 2 条参数化定理（两个对照）由 `TwoHop.first_request_validation_bypass` 给出同时满足前提的取值。
- 没有 `vacuous`，也没有 `insufficient_evidence`。

这一结果的分量很轻。它只说明前提在模型中不矛盾，不说明有真实组件满足这些前提；后者是第 3 节依据审计回答的问题，而那里多数前提只有同源依据。

## 8. L4 与 L5（EVAL47、EVAL48）

| 统计 | 主分母 MET | 主要原因 |
| --- | --- | --- |
| L4 独立统计 | <!-- n:main.l4_ind.MET -->0<!-- /n --> | 没有推导候选 <!-- n:main.l4_ind.V-NO-DERIVATION -->38<!-- /n -->，结论不是判定 <!-- n:main.l4_ind.V-NO-CRITERION -->8<!-- /n --> |
| L4 连续统计 | <!-- n:main.l4_cont.MET -->0<!-- /n --> | L3 不是 MET <!-- n:main.l4_cont.V-L3 -->45<!-- /n -->；唯一 L3 为 MET 的 PH-05 停在判定标准 |
| L5 独立统计 | <!-- n:main.l5_ind.MET -->0<!-- /n --> | 只有固定例子 <!-- n:main.l5_ind.V5-FIXED -->8<!-- /n -->，没有推导候选 38 |
| L5 连续统计 | <!-- n:main.l5_cont.MET -->0<!-- /n --> | 同上 |

- 「没有推导候选」指 round-2b 的对应审计中没有 `strict` 或 `conditional` 行。这是检索范围的结果，**不是**不可推出（协议 v7 第 0.4 节）。本轮按协议不另行检索新的推导。
- 一般性方面，主分母中有推导候选的现象最强都只到固定例子（<!-- n:main.generality.fixed_instance -->8<!-- /n --> 个）。只有两个对照有参数化定理（<!-- n:control.generality.parametric -->2<!-- /n --> 个），但没有写出对照现象怎样是这两条定理的实例，所以 L5 也不成立。
- 两套统计的差别本轮没有显现：独立统计已经为 0。

## 9. 一般主张（EVAL49）

21 条一般主张逐条登记：

| 状态 | 条数 | 主张 |
| --- | --- | --- |
| formalized | <!-- n:general.formalized -->2<!-- /n --> | CL-030（存在不含混淆的请求造成走私）、CL-042（有缺陷的超时实现造成 desync） |
| partial | <!-- n:general.partial -->10<!-- /n --> | CL-003、008、051、052、083、129、169、170、175、177 |
| definitional | <!-- n:general.definitional -->4<!-- /n --> | CL-048、104、130、174 |
| not_found | <!-- n:general.not_found -->0<!-- /n --> | — |
| out_of_scope | <!-- n:general.out_of_scope -->5<!-- /n --> | CL-007、068、075、165、178（评价性、频率性或后果层面） |

- **两条 formalized 都是存在性主张，都由固定见证给出，所用偏差都为同一来源加入**（<!-- n:general.formalized.specialized -->2<!-- /n --> 条）。它们说明理论能写出来源说的那种情况，不说明理论独立推出了它。
- **partial 中有三条值得安全专家注意，因为形式结果比主张更精确：**
  - CL-003「只有前后端不一致时才构成威胁」只在 `Exclusive` 成立时成立。重复读取（`DAExternal.dupread_only`）时两方结束位置一致也是违反。
  - CL-129「一台看到一个、另一台看到两个」只有一个方向。读方多出请求推出违反（`MTBaseline.sd_count`），但数目不多也可以违反（`DAExternal.overread_only`）。
  - CL-169「中间方与端点解释不一致」的必要方向有全称定理：两个 RFC profile 在同一字节上读出的请求序列总是可比较（`Stream.stream_comparable`），所以边界不一致需要一方偏离 RFC。
- **CL-170（重复或冲突字段造成走私）只有 encoded 配置。** `Ambiguity.req_unique` 反而说明两个 RFC profile 都接受时读法一致。没有从重复字段推出分歧的已有定理；这是检索结果，不是反例。

## 10. 结论与证据边界（EVAL50）

**假设依赖。** 本轮所有正面结果都依赖前提。

- 条件推导的 14 条前提中，只有 2 条有独立依据。
- 其余都只有同一来源的机制陈述，或者事实不覆盖定理实例中的读法。
- 6 条推导定理的偏差是为同一来源写的。

所以理论目前对这些现象的「解释」，大多是「接受来源对组件的描述后，模型中可以重现来源的结果」。

**证据强度。** 按协议 v7 的三种等级：

| 等级 | 结果 | 意义 |
| --- | --- | --- |
| 联合表示 | 0 | 没有一个现象在 Profile 中有填好全部角色的具体对象 |
| 条件推导 | 8 个现象 | 机器检查的蕴含式，前提多为同源 |
| 独立解释 | 0 | 主要缺口是结论不是已命名标准的判定，其次是前提依据 |

**结论边界。**

- 本轮**不能**说理论独立解释了任何一个历史现象。
- 本轮**也不能**说理论不能解释它们：
  - 38 个现象没有推导候选，是检索范围的结果；
  - 34 个联合表示的缺口是未找到，不是已证明的限制；
  - 没有一条一般主张被记为不可表达。
- 本轮能说的是缺口的位置。要使独立解释成为可能，需要依次补上：
  1. 推导的结论落到已命名的判定上（例如在具体对象上得到 SD 判定，这又需要 round-4b 所缺的实例化与对应）；
  2. 前提有来源之外的依据（另一来源家族、标准文本，或有实现对应证据的源码模型）；
  3. 用全称或参数化定理代替固定例子，才可能达到 L5。

**评价者独立性。** 评价者与理论作者、前几轮的评价者相同。依据覆盖、来源特化与一般主张的读法都是同一评价者的判断。本报告不是独立验证。

**已知的未完成项。**

- 固定字节是否取自来源例子没有逐字比对。
- 推导候选沿用 round-2b，没有重新检索。
- 判定标准按 v1 第 5 节从严，只接受 SD 或另一个已命名标准。

这三项都可能低估理论，但按「允许零结果、不为提高数字改变标准」的要求，本轮不调整。
