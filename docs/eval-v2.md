# EVAL-II 报告：既有定理的实际解释能力审计（EVAL11–EVAL20）

阶段 EVAL-II，2026-12-22。协议见 [`eval-protocol-v3.md`](eval-protocol-v3.md)（先于本轮数据合并并冻结），沿用 v2 与 v1 中没有改动的规则。数据在 `evidence/eval/round-2/`，由 `make check-eval` 检查。

**本轮只评 L1、L2。** L3–L5、条件推导与 SD 判定都记 `NOT_ASSESSED`，成绩单其余指标保持「待评价」。本轮没有修改 Profile 3.0、SD v1.0 或任何定理，也没有新增定理。

## 结论概要

EQ2 问的是：在不修改 Profile 3.0、SD v1.0 和已有定理的条件下，fv-http 已经建立了哪些能够解释历史研究现象的形式化结论。回答如下。

- **分类覆盖率 34–36/46，形式描述覆盖率 14–16/46。** 下界只数达到的现象，上界加上因证据不足（`E-FACT`）未能判定的 2 个。46 个现象中有 34 个能归入 fv-http 已定义的类别，但只有 14 个有 Rocq 陈述同时写出参与组件与结果。
- **没有一条全称或参数化定理正面解释了主分母中的现象。** 清单中 7 条全称定理、14 条参数化定理与主分母现象的 27 个对应里，26 个只是「相关」，方向都是「按 RFC 读法或满足前提时两方一致、没有走私」；唯一的「部分对应」是 `TwoHop.pair_hosts` 与 PH-11。这些安全定理的前提往往恰好排除了攻击所需的情形。
- **正面描述现象的都是固定实例或分类计算。** 主分母中 12 个「条件蕴含」全部来自固定实例，偏差（例如「后端不读内容」）写死在陈述里，在定理层面没有证明或外部依据。唯一的「严格蕴含」是 `NgxNgx.ngx_ngx_uri_var_smuggles`（PH-09）：nginx 的行为有源码模型，来源也只说能够发生。
- **分类计算不能当作推导。** `SDControls` 的 7 条与 `DAExternal` 的 2 条在作者写出的抽象配置上计算判定，配置直接写出了两方的结束位置（定理侧结论泄漏 `boundary`）。它们支持了 L2 中的 4 个现象，只说明「这种形状算违例」。
- **覆盖集中在理论开发时接触过的来源。** 只出自 PortSwigger 系列的 19 个现象中，16 个达到 L1、6 个达到 L2；完全不出自该系列的 19 个现象中，只有 10 个与 2 个。4 个留出现象中 2 个达到 L1、1 个达到 L2。

这说明现有定理的数量不能直接换算成解释能力。fv-http 已经能为多数历史现象给出分类，能为约三成现象写出形式描述；但「从组件属性推出现象」这一步，在现有定理里只以固定例子出现，前提的依据留给 EVAL-III 与以后的阶段判定。

## 1. 交付物与任务对应

| 任务 | 交付物 | 状态 |
| --- | --- | --- |
| EVAL11 固定评价对象 | `round-2/object.json`：基准 `eval-benchmark-v1`（`a322ea9`）、被评价对象 `db2cf1b`（SD v1.0 指纹、Profile 3.0 核心与陈述散列）、62 条定理的陈述散列 | 完成，脚本核对 |
| EVAL12 定理陈述复核 | `round-2/audit.json` 的量词、前提、结论与 `corrections` | 完成，7 处与 EVAL-I 登记不同（第 3.1 节） |
| EVAL13 普遍性分类 | `audit.json` 的 `generality` | 完成 |
| EVAL14 前提依赖审计 | `audit.json` 的 `premises`（种类、状态、依据） | 完成 |
| EVAL15 循环论证审计 | `audit.json` 的 `leak`（IC2 定理侧）；`correspondence.json` 的 `ic1`、`ic2` | 完成 |
| EVAL16 空真与假设审计 | `audit.json` 的 `satisfiable`（IC6）与前提状态（IC5） | 完成，3 条没有可满足性证据 |
| EVAL17 历史主张与定理对应 | `round-2/correspondence.json`，72 个现象—定理对 | 完成 |
| EVAL18 L1、L2 全量评价 | `round-2/ratings.json`，46 个现象 | 完成 |
| EVAL19 独立性与分层统计 | 第 9 节汇总（脚本生成） | 完成 |
| EVAL20 EVAL-II 报告 | 本文 | 完成 |

## 2. 评价对象（EVAL11）

`object.json` 绑定基准版本与它的合并提交、`baseline.json` 最后一条记录（被评价对象 `db2cf1b`），以及 EVAL-I 索引的 62 条定理。脚本核对：基准提交等于 `freeze.json` 的登记；基线等于 `baseline.json` 也等于当前源码；每条定理都在 `prior-results.json` 中，陈述散列等于当前源码。审计、对应与评分只能引用这份清单，清单之外的定理即使存在，本轮也不使用。所以本轮结果是「EVAL-I 索引到的已有成果」的解释能力，不是整个仓库的上限（第 8 节）。

## 3. 定理审计（EVAL12–EVAL16）

### 3.1 陈述复核

逐条重读源码陈述后，7 条与 EVAL-I 的登记不同：

| 定理 | 不同之处 |
| --- | --- |
| `BodyDev.cl0_backend_smuggles` | EVAL-I 记为存在量词定理；存在量词由固定例子给出，归入固定实例 |
| `ConnState.position_decides_cl0` | 同上 |
| `Browser.pair_browser_spec` | EVAL-I 记为条件定理；前提只是良构与输入条件，后端取遍所有 RFC profile，归入全称 |
| `ExpectTiming.expect_timing_safe` | EVAL-I 的量词漏了起始位置 `i` |
| `Expect.abort_then_reuse_desyncs` | 结论第二部分只计算 strict 在 `w_prefix` 上的读法；「同一连接」是解释，不在陈述里 |
| `TwoHop.hap_ngx_vh` | 漏了结论中的「写出是 HAProxy 前端可写出的」 |
| `TwoHop.first_request_validation_bypass` | 漏了结论中的「写出合规」与「nginx 后端同样读到 internal」 |

这些更正都没有改变 EVAL-I 的索引（哪些定理与哪些现象相关），只改变了对定理说了什么的记录。

### 3.2 普遍性

| 类 | 数目 | 例子 |
| --- | --- | --- |
| 全称 | 7 | `Ambiguity.req_unique`、`H2Msg.accept_profile_free`、`SDCore.no_smuggling_iff` |
| 参数化 | 14 | `BodyDev.pair_ngx_xspec`、`TwoHop.validation_each_safe`、`RPairs.rpair_rfc_reader` |
| 固定实例 | 34 | `BodyDev.cl0_backend_smuggles`、`ConnState.pause_desync`、`Browser.csd_smuggles` |
| 分类计算 | 7 | `SDControls.ctl_p_*`、`SDControls.ctl_n_*` |

`SDCore.no_smuggling_iff` 是全称定理，但它是 `ChainSmuggling` 定义的展开，不指向任何现象。

### 3.3 前提与假设（IC5）

62 条定理共有 60 条前提（固定实例写死的偏差或组件行为也登记为前提）。其中 24 条是只限定输入的情形条件；其余 36 条关于组件或拓扑的前提里，32 条在定理层面既没有证明也没有外部依据，3 条以 nginx 的源码模型为依据，1 条（`RPairs.rpair_rfc_reader` 的「后端忠实」）由 `ReqFwd.faithful_spec` 推出。

无依据并不等于错：这些前提多数是来源自己陈述的组件行为，例如「后端不读内容」。按协议，接受它们得到的是「条件蕴含」，它们是否另有独立依据，要到 L4 才判定。

### 3.4 可满足性（IC6）

35 条有前提的定理登记了见证。3 条没有找到同时满足全部前提的登记见证：`RSer.no_response_splitting_through_proxy`、`NgxFwd.ngx_fwd_dev_1xx_split`、`H2Resp.head_response_no_content`。它们以后不能支持 L4 或 L5，除非补上见证。

### 3.5 结论泄漏（IC2，定理侧）

10 条定理的前提或定义直接写出了边界：

- 7 条 `SDControls` 与 2 条 `DAExternal` 的配置直接给出两方的结束位置；
- `RPairs.rpair_rfc_reader` 的前提 `faithful` 规定后端停在每条写出的结尾，也就是两方边界一致。

## 4. 历史主张与定理对应（EVAL17）

72 个对应：严格蕴含 1、条件蕴含 14、部分对应 24、仅相关 33。按定理的普遍性与现象是否在主分母中分开：

| 定理 | 严格 | 条件 | 部分 | 仅相关 |
| --- | --- | --- | --- | --- |
| 全称（主分母） | 0 | 0 | 0 | 15 |
| 参数化（主分母） | 0 | 0 | 1 | 11 |
| 固定实例（主分母） | 1 | 12 | 13 | 5 |
| 分类计算（主分母） | 0 | 0 | 8 | 0 |
| 参数化（对照） | 0 | 2 | 0 | 2 |
| 分类计算（对照） | 0 | 0 | 2 | 0 |

- 参数化定理的两个条件蕴含都在对照上：`ExpectTiming.expect_timing_safe` 对应「出口关闭连接、没有走私」（PH-51），`TwoHop.two_hop_no_hv` 对应「入口重新写出、变体到不了出口」（PH-52）。也就是说，**参数化定理解释的是「为什么不发生」，不是「为什么发生」**。
- IC1 删除测试没有失败：没有定理把结果写进前提。IC2 局部性测试有 1 处失败（`RPairs.rpair_rfc_reader`）。
- 主分母中，有已有定理的 33 个现象的最强对应是：严格 1、条件 9、部分 13、仅相关 10；另有 13 个现象没有任何索引定理。

## 5. L1、L2 判定（EVAL18）

判定规则见协议 v3 第 4 节：L1 须指出源码中的一个类别定义，并说明哪条事实满足它的哪个条件；L2 须引用清单中的定理，且该对应不是「仅相关」。

**L1 达到的 34 个现象用到的类别：**

| 类别 | 现象数 |
| --- | --- |
| `DAExternal.Hidden` | 13 |
| `DAExternal.Overread` | 5 |
| `SDCorrespondence.ParseDisc` | 4 |
| `SDCorrespondence.Desync` | 2 |
| `SDCorrespondence.BoundaryDisc`、`ConnState.route_first`、`Downgrade.NameDev`、`Downgrade.HostDev`、`BodyDev.BodyDev`、`RPairs.reads_answers` | 各 1 |
| `Downgrade.PseudoDev`、`Deviation.HeaderDev` | 各 2 |

其中 PH-02、PH-21 是按来源自己的「desync」一词归入 `Desync`，该研究系列把失步定义为两方对每条报文在哪里结束不一致；这一步依赖来源的术语，没有更直接的事实。

**L1 未达到的 12 个现象：**

- 模型范围 6 个（`M-SCOPE`）：PH-14、15、27、31、53、54。分歧在 URI 解释、路径规范化、Host 取舍或缓存，`docs/modeling-gaps.md` 第 9、13 条声明它们没有建模。
- 理论 4 个（`T-INEXPRESSIBLE`）：
  - PH-11：没有「只对首个请求应用检查」的类别；
  - PH-17：没有请求内容格式的类别；
  - PH-30：降级偏差词汇里没有以空格开头的字段名；
  - PH-38：应用读取内容的方式不是 HTTP 组件。
- 证据 2 个（`E-FACT`）：PH-34、PH-35。来源只说 llhttp「没有正确解析」，没有说读成什么。

PH-11 有一条条件蕴含的固定例子（`TwoHop.first_request_validation_bypass`），但 L1 要求的是已定义的类别，例子不能代替类别。

**L2 未达到的 20 个现象（L1 已达到）：** 理论 19 个（`T-UNPROVED`），模型范围 1 个（PH-16）。

- 10 个现象只有「仅相关」的定理，多数方向相反，例如 PH-20 只有「RFC 内的 H2 profile 都拒绝 transfer-encoding」，没有带偏差的 H2.TE 见证。
- 2 个现象（PH-24、PH-44）没有任何已有成果。
- 其余 7 个只有部分对应，例如：
  - PH-18 的定理按路径跳过内容，来源说的是缓存命中时跳过；
  - PH-21 的定理只有 H1 前端；
  - PH-33 没有浏览器与暂停的组合。

## 6. 独立性与分层（EVAL19）

逐层数字见第 9 节。要点：

- **来源家族。** PortSwigger 系列是 fv-http 的映射文档主要依据的来源。只出自该系列的 19 个现象中，L1 达到 16 个、L2 达到 6 个；两者都有的 8 个现象中为 8 个、6 个；完全不出自该系列的 19 个现象中只有 10 个、2 个。形式描述几乎只覆盖了开发时参照的那一族研究。
- **先验接触。** 4 个留出现象中，L1 达到 2 个（PH-24、PH-42），L2 达到 1 个（PH-40）。样本太小，不能据此估计泛化能力（协议 v2 第 8 节）。
- **证据可靠性。** 全文核验（VERIFIED）的 37 个现象中，L1、L2 分别达到 26 个、8 个；MIXED 的 8 个现象中分别为 8 个、6 个；完全依赖摘要来源的 1 个（PH-15）为 0 个。MIXED 层覆盖率高于 VERIFIED 层，但只有 8 个现象，不能据此说摘要来源抬高或压低了结果。
- **来源侧充分性。** SUFFICIENT 的 23 个现象中，L1、L2 分别达到 19 个、9 个；INSUFFICIENT 的 6 个现象中，L1 达到 3 个，L2 为 0。

## 7. 已经建立的结论与适用边界（EVAL20）

| 结论 | 依据 | 适用边界 |
| --- | --- | --- |
| RFC 9112 允许的任何两种读法在同一字节上读出相似的请求与相同的余下 | `Ambiguity.req_unique`（全称） | 只比较两个都接受的 RFC 内 profile；历史现象都需要偏差，这条定理说明的是偏差的必要性，不解释任何现象 |
| 在 nginx 前端之后，内容偏差不生效时后端读不出多余的请求 | `BodyDev.pair_ngx_xspec`（参数化） | 第二条前提恰好排除 CL.0 所需的情形 |
| 后端无条件不读内容时，nginx 前端可写出的 POST 被读成两条请求 | `BodyDev.cl0_backend_smuggles`（固定实例） | 偏差作为输入；只是一个例子；对 CL.0 的主张是条件蕴含 |
| nginx 按 `$uri` 转发时，解码出的 CR LF 使上游读出两条请求 | `NgxNgx.ngx_ngx_uri_var_smuggles`（固定实例） | 唯一的严格蕴含；只在这一条固定输入与这一种配置上 |
| 超时后复用连接时，后半个请求被读成新请求 | `ConnState.pause_desync`（固定实例） | 「超时后复用」是布尔输入，不从时钟或实现推出 |
| 降级前端沿用收到的 content-length 时，后端读出第二条请求 | `H2Trans.ex_cl_verbatim_smuggles`（固定实例） | 前端取值作为输入 |
| 浏览器发出的 fetch 请求遇到对某路径不读内容的服务器时，被读成两条 | `Browser.csd_smuggles`、`Browser.csd_hijack`（固定实例） | 服务器偏差作为输入 |
| 抽象配置下，CL.TE、CL.0、0.CL、请求拆分、头部结束分歧被判为边界违例，流水线与回答后关闭不是 | `SDControls.*`（分类计算） | 配置由作者按公开类别写出，判定是分类，不是从来源推出 |

## 8. 局限

1. **评价者不独立。** 审计与评分由执行 EVAL-I 的同一个 Agent 完成，它读过 fv-http 的映射文档。外部审阅 `NOT_PERFORMED`，本报告不是独立验证。
2. **清单只有 EVAL-I 索引的 62 条定理。** 仓库中可能还有能表达某些现象的定理（例如 H2.TE 的偏差见证），本轮不使用。它们只能经过新的索引版本与新的轮次进入评价，不能在本轮补入。
3. **判断由同一人作出。** 对应关系、L1 类别与 L2 是否「表达了组件与结果」都是审计者的判断；脚本只检查结构、引用与规则一致，不检查判断本身。
4. **类别的选择。** 同一现象常能归入多个类别（例如 `Hidden` 与 `BoundaryDisc`），本轮选与来源事实最直接对应的一个。L1 只问「能否归类」，不受选择影响。
5. **前提状态是定理层面的。** 「无依据」只说明定理及其所在模块没有证明或外部依据，不说明仓库其他部分（例如 PC、PES）没有相关证据。L4 判定时需要逐条查证。
6. EVAL-I 的局限（9 份摘要来源、PortSwigger 依赖、B 层只登记书目）全部沿用。

## 9. 汇总（脚本生成）

<!-- eval-summary:begin -->
评价轮次 `round-2`，基准 `eval-benchmark-v1`（`a322ea9`），被评价对象 `db2cf1b`，定理清单 62 条，评分范围 L1、L2（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

**定理审计**

| 项 | 分布 |
| --- | --- |
| 普遍性 | classification 7、fixed_instance 34、parametric 14、universal 7 |
| 前提种类 | deviation 13、input 7、profile_property 19、topology 4、wellformed 17 |
| 前提状态 | case 24、discharged 1、external_basis 3、unfounded 32 |
| 可满足性 | none 3、trivial 24、witnessed 35 |
| 结论泄漏（定理侧） | boundary 10、none 52 |
| 陈述复核有更正 | 7 / 62 |

**现象—定理对应**

| 项 | 分布 |
| --- | --- |
| 对应关系（72 对） | conditional 14、partial 24、related 33、strict 1 |
| IC1 删除测试 | n/a 25、pass 47 |
| IC2 局部性测试 | fail 1、n/a 25、pass 46 |
| 主分母现象的最强对应 | conditional 9、no_theorem 13、partial 13、related 10、strict 1 |

**指标**（下界只数 MET；上界加上因证据原因未达到的现象）

| 指标 | 下界 | 上界 |
| --- | --- | --- |
| 历史研究分类覆盖率 | 34/46（73.9%） | 36/46（78.3%） |
| 形式描述覆盖率 | 14/46（30.4%） | 16/46（34.8%） |

**分层**（下界 / 该层现象数）

| 分层 | 历史研究分类覆盖率 | 形式描述覆盖率 |
| --- | --- | --- |
| 来源家族：PortSwigger only | 16 / 19 | 6 / 19 |
| 来源家族：both | 8 / 8 | 6 / 8 |
| 来源家族：others only | 10 / 19 | 2 / 19 |
| 先验接触：held_out | 2 / 4 | 1 / 4 |
| 先验接触：prior_use | 32 / 42 | 13 / 42 |
| 证据可靠性：MIXED | 8 / 8 | 6 / 8 |
| 证据可靠性：UNVERIFIED | 0 / 1 | 0 / 1 |
| 证据可靠性：VERIFIED | 26 / 37 | 8 / 37 |
| 来源侧充分性：INSUFFICIENT | 3 / 6 | 0 / 6 |
| 来源侧充分性：PARTIAL | 12 / 17 | 5 / 17 |
| 来源侧充分性：SUFFICIENT | 19 / 23 | 9 / 23 |

**未达到的原因**（主分母，按首个未达到的等级）

| 等级 | 证据 | 模型范围 | 理论 |
| --- | --- | --- | --- |
| L1 | 2 | 6 | 4 |
| L2 | 0 | 1 | 19 |

**逐现象判定**

| 现象 | L1 | L2 | L1 类别 | L2 定理 | 最强对应 |
| --- | --- | --- | --- | --- | --- |
| PH-01 | 达到 | 达到 | `DAExternal.Hidden` | `SDControls.ctl_p_clte` | partial |
| PH-02 | 达到 | 达到 | `SDCorrespondence.Desync` | `SDControls.ctl_p_clte` | partial |
| PH-03 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Hidden` | — | related |
| PH-04 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Hidden` | — | related |
| PH-05 | 达到 | 达到 | `DAExternal.Hidden` | `BodyDev.cl0_backend_smuggles` | conditional |
| PH-06 | 达到 | 达到 | `DAExternal.Overread` | `BodyDev.zero_cl_hops_disagree` | conditional |
| PH-07 | 达到 | 达到 | `DAExternal.Hidden` | `SDControls.ctl_p_head` | partial |
| PH-08 | 达到 | 达到 | `DAExternal.Hidden` | `ConnState.pause_desync` | conditional |
| PH-09 | 达到 | 达到 | `DAExternal.Hidden` | `NgxNgx.ngx_ngx_uri_var_smuggles` | strict |
| PH-10 | 达到 | 未达到（T-UNPROVED） | `SDCorrespondence.ParseDisc` | — | partial |
| PH-11 | 未达到（T-INEXPRESSIBLE） | — | — | — | conditional |
| PH-12 | 达到 | 达到 | `ConnState.route_first` | `ConnState.first_request_routing` | conditional |
| PH-13 | 达到 | 未达到（T-UNPROVED） | `SDCorrespondence.ParseDisc` | — | partial |
| PH-14 | 未达到（M-SCOPE） | — | — | — | 无索引定理 |
| PH-15 | 未达到（M-SCOPE） | — | — | — | 无索引定理 |
| PH-16 | 达到 | 未达到（M-SCOPE） | `SDCorrespondence.ParseDisc` | — | 无索引定理 |
| PH-17 | 未达到（T-INEXPRESSIBLE） | — | — | — | 无索引定理 |
| PH-18 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Hidden` | — | partial |
| PH-19 | 达到 | 达到 | `DAExternal.Hidden` | `H2Trans.ex_cl_verbatim_smuggles` | conditional |
| PH-20 | 达到 | 未达到（T-UNPROVED） | `SDCorrespondence.BoundaryDisc` | — | related |
| PH-21 | 达到 | 未达到（T-UNPROVED） | `SDCorrespondence.Desync` | — | partial |
| PH-22 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Overread` | — | partial |
| PH-23 | 达到 | 达到 | `DAExternal.Hidden` | `SDControls.ctl_p_split` | partial |
| PH-24 | 达到 | 未达到（T-UNPROVED） | `SDCorrespondence.ParseDisc` | — | 无索引定理 |
| PH-25 | 达到 | 未达到（T-UNPROVED） | `Downgrade.PseudoDev` | — | related |
| PH-26 | 达到 | 未达到（T-UNPROVED） | `Downgrade.HostDev` | — | related |
| PH-27 | 未达到（M-SCOPE） | — | — | — | 无索引定理 |
| PH-28 | 达到 | 未达到（T-UNPROVED） | `Downgrade.NameDev` | — | related |
| PH-29 | 达到 | 达到 | `Downgrade.PseudoDev` | `DowngradeUnchecked.ex_method_ws_smuggles` | conditional |
| PH-30 | 未达到（T-INEXPRESSIBLE） | — | — | — | 无索引定理 |
| PH-31 | 未达到（M-SCOPE） | — | — | — | 无索引定理 |
| PH-32 | 达到 | 达到 | `BodyDev.BodyDev` | `Browser.csd_smuggles` | conditional |
| PH-33 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Hidden` | — | partial |
| PH-34 | 未知（E-FACT） | — | — | — | partial |
| PH-35 | 未知（E-FACT） | — | — | — | 无索引定理 |
| PH-36 | 达到 | 未达到（T-UNPROVED） | `Deviation.HeaderDev` | — | partial |
| PH-37 | 达到 | 未达到（T-UNPROVED） | `Deviation.HeaderDev` | — | related |
| PH-38 | 未达到（T-INEXPRESSIBLE） | — | — | — | 无索引定理 |
| PH-39 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Overread` | — | related |
| PH-40 | 达到 | 达到 | `DAExternal.Overread` | `NgxFwd.ngx_fwd_dev_1xx_split` | partial |
| PH-41 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Overread` | — | related |
| PH-42 | 达到 | 未达到（T-UNPROVED） | `RPairs.reads_answers` | — | related |
| PH-43 | 达到 | 达到 | `DAExternal.Hidden` | `RespWriters.node_cl_poison` | conditional |
| PH-44 | 达到 | 未达到（T-UNPROVED） | `DAExternal.Hidden` | — | 无索引定理 |
| PH-53 | 未达到（M-SCOPE） | — | — | — | 无索引定理 |
| PH-54 | 未达到（M-SCOPE） | — | — | — | 无索引定理 |

**成绩单**

| 核心指标 | 本轮结果 | 分母 |
| --- | --- | --- |
| 历史研究分类覆盖率 | 34–36 | 46 |
| 形式描述覆盖率 | 14–16 | 46 |
| Profile 表达覆盖率 | 待评价 | 46 |
| **Profile 独立推导覆盖率**（主指标） | 待评价 | 46 |
| 条件推导覆盖率 | 待评价 | 46 |
| SD 与独立标准一致率（边界维） | 待评价 | — |
| SD 与独立标准一致率（数目维） | 待评价 | — |
| 普遍定理覆盖率 | 待评价 | 46 |
| 外部证据不足比例 | 待评价 | 46 |
| 理论本身不足比例 | 待评价 | 46 |
<!-- eval-summary:end -->
