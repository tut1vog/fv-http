# EVAL-II 更正轮次 round-2b（EVAL-F05–F08）

阶段 EVAL-II 的更正，2026-12-22。规则见 [`eval-protocol-v4.md`](eval-protocol-v4.md)，数据在 `evidence/eval/round-2b/`。原始轮次 `round-2` 与报告 [`eval-v2.md`](eval-v2.md) 保持原样，已锚定到合并提交 3a364c8；本轮的结果与它并列公布。

评价对象、基准与 62 条定理的清单都与 `round-2` 相同。本轮没有修改 Profile 3.0、SD v1.0 或任何定理，也没有新增定理。

## 结论概要

- **EVAL-II 报告中「唯一的严格蕴含」撤回。** 对应细化到主张之后，全部 238 个「现象 × 主张 × 定理」中没有严格蕴含。PH-09 的三条主张：CL-070 降为条件蕴含（见第 1 节），CL-071 与 CL-072 都是部分对应。所以 `NgxNgx.ngx_ngx_uri_var_smuggles` 与 PH-09 这一对是部分对应。
- **条件蕴含只覆盖单条主张。** 主张级的条件蕴含有 13 个，分布在 10 个现象上。其中主分母现象 8 个（11 个主张级条件蕴含），对照 2 个。只有 PH-12、PH-19 两个主分母现象的全部主张都被条件蕴含，因为它们各自只有一条主张。其余现象都只有部分主张被条件蕴含，所以这些对按协议 v4 第 1.3 节都是部分对应。
- **另外两处条件蕴含降为部分对应。** 一处是 PH-11：校验发生的位置没有建模，「代理只校验首个请求」不是定理的前提，不能作为接受的前提。另一处是 PH-29：「前端规则作用于 `:path`」没有出现在陈述中。
- **覆盖率不变。** 分类覆盖率仍为 34–36/46，形式描述覆盖率仍为 14–16/46。独立维度的 category、description 也是 34 与 14。在 L1、L2 这两级，连续规则没有挡住任何现象（第 3 节）。
- **没有任何「已证不可表达」。** v3 中记为 `T-INEXPRESSIBLE` 的 4 个现象，原因都是没有类别定义，现改为 `T-NO-CATEGORY`。L2 的 19 个 `T-UNPROVED` 都只限于本轮清单（`no_indexed_theorem`），不是对整个仓库的检索结论。

## 1. EVAL-F05：主张级对应

**PH-09 的复核。** 定理 `NgxNgx.ngx_ngx_uri_var_smuggles` 的陈述有四个合取项：nginx 的请求解析接受 `uri_req`；`NgxUri.ngx_norm` 把 `uri_t` 解码为含 CR LF 的 `uri_dec`；`uri_dec` 不是 `slash_safe`；后端从 `uri_write` 的字节读出 `GET /a` 与 `GET /admin`。其中 `uri_write` 是作者手写的写出，`mkQw hex "GET" uri_dec [hb; cclose] QLen []`，并不是由 nginx 前端的转发模型算出的。「前端按 `$uri` 把解码后的路径写进请求行」依据的是作者对 nginx 源码的阅读（`ngx_http_proxy_create_request`），见源码注释。`docs/modeling-gaps.md` 也写明，`proxy_pass` 的路径替换没有建模。

| 主张 | 合取项 | 由定理建立 | 关系 |
| --- | --- | --- | --- |
| CL-070 | 前端把解码出的 CRLF 写入转发的请求 | 解码由 `ngx_norm` 给出；写入请求行是接受的前提（S 类，事实 F-108） | 条件蕴含 |
| | 上游把它当作换行 | 后端读出两条请求 | |
| CL-071 | 注入的 CRLF 使上游看到恰好两个请求 | 接受前提后，后端读出两条请求 | 部分对应 |
| | 造成响应队列投毒 | 没有：陈述中没有响应队列 | |
| CL-072 | 走私两个完整请求 | 接受前提后，后端读出两条完整请求 | 部分对应 |
| | 响应被交给其他用户 | 没有 | |

评审指出的问题成立：若历史主张是 $C = A \land B$，而定理只给出 $T \Rightarrow A$，就不能登记 $T \Rightarrow C$。复核还发现了第二个问题：$A$ 中「前端写入请求行」这一部分本身也是写进例子的，并不是推出的。所以 CL-070 是条件蕴含，不是严格蕴含。

**全量复查。** 本轮对 round-2 中关系不是「仅相关」的 39 个对，逐条主张作了分解。结果如下：

| 变化 | 对 |
| --- | --- |
| strict → partial | PH-09 · `NgxNgx.ngx_ngx_uri_var_smuggles` |
| conditional → partial（多条主张中只有部分被覆盖） | PH-05 · `BodyDev.cl0_backend_smuggles`；PH-06 · `BodyDev.zero_cl_hops_disagree`；PH-08 · `ConnState.pause_desync`；PH-32 · `Browser.csd_smuggles`、`Browser.csd_hijack`；PH-43 · `RespWriters.node_cl_poison`；对照 PH-51、PH-52 |
| conditional → partial（主张级也降级） | PH-11 · `TwoHop.first_request_validation_bypass`；PH-29 · `DowngradeUnchecked.ex_method_ws_smuggles` |
| 保持 conditional | PH-12 · `ConnState.first_request_routing`、`TwoHop.first_request_routing_pair`；PH-19 · `H2Trans.ex_cl_verbatim_smuggles`、`H2Stream.ex_progressive_smuggles` |

在 round-2 中是「仅相关」的 33 个对，其各条主张仍记为「仅相关」，理由沿用 round-2 对该对的判断。

## 2. EVAL-F08：规则的机器检查与审计更正

协议 v4 的规则 S1–S8 都由 `scripts/check-eval.py` 检查，回归测试见 `scripts/test_check_eval.py`。按 v4 重做 round-2 的数据，有三处变化：

1. **定理侧泄漏与 IC2 一致（S5）。** 7 条 `SDControls` 与 2 条 `DAExternal` 的配置直接写出两方的结束位置，`RPairs.rpair_rfc_reader` 的前提 `faithful` 也规定了边界。它们的每一行现在 IC2 都记 `fail`；分类计算与 `DAExternal` 的 IC1 也记 `fail`，因为配置是按结果写出的。v3 曾把没有前提的分类计算记为 `n/a`。
2. **外部依据须写依据类（v4 第 2.1 节）。** round-2 中以 nginx 源码模型为依据的三条前提是：`BodyDev.pair_ngx_xspec` 与 `Expect.pair_ngx_eclose` 的「写出是 nginx 前端可写出的」，以及 `NgxNgx.ngx_ngx_uri_var_smuggles` 的「按 `$uri` 写进请求行」。按 v1 第 6.1 节，源码模型要有实现对应的证据才算 I 类；而写出方没有实现证据，覆盖表中「写出方（请求）」的实现证据一栏是「无」。所以这三条改记为 `unfounded`。
3. **写死的组件行为登记为前提（v3 第 2.3 节）。** `ConnState.first_request_routing` 与 `TwoHop.first_request_routing_pair` 计算了按首个请求路由（`route_first`、`pin`）的结果，但陈述并没有断言前端采用它。round-2 没有把「前端采用这种路由」登记为前提，本轮补上，种类 `topology`，状态 `unfounded`。

此外，`freeze.json` 中 `round-2` 的提交已填为 3a364c8（PR #500），所以原始轮次的数据不能再原地修改。

## 3. EVAL-F06：两套指标

本轮的独立维度评价 `category` 与 `description`，范围是全部 46 个主分母现象，不要求较低等级达到。

| 能力 | 连续等级 | 独立维度 |
| --- | --- | --- |
| 分类 | 34–36 | 34–36 |
| 形式描述 | 14–16 | 14 |

在这两级上，两套结果相同。L1 未达到的 12 个现象中，只有两个与已有定理的关系强于「仅相关」：

- **PH-11**：`TwoHop.first_request_validation_bypass` 给出了首条 Host 合格、第二条 Host 为 `internal`，并且两种后端都读到 `internal`。但「代理只校验首个请求」这一组件行为，没有任何定义或前提表达，校验位置没有建模。描述缺少一个参与组件，`description` 记未达到。评审曾以 PH-11 为例，说明连续规则挡住了一个已有固定实例的现象。复核的结论是，这个固定实例本身也不够 L2，所以这里没有被挡住的能力。
- **PH-34**：`NodeReq.node_dev_te_junk` 只表达了一个组件。

两套指标在 L1、L2 上一致，并不说明在 L3 上也一致。EVAL-III 的 `representable` 对全部现象单独判定，两者之差在那里公布。

## 4. EVAL-F07：证据强度

| 未达到 | round-2 原因 | round-2b 强度 | 数目 | 含义 |
| --- | --- | --- | --- | --- |
| L1 | `M-SCOPE` | `declared_out_of_scope`（`docs/modeling-gaps.md`） | 6 | 建模缺口文档声明不覆盖 |
| L1 | `T-INEXPRESSIBLE` → `T-NO-CATEGORY` | `no_category` | 4 | 源码中没有满足条件的类别定义；不说明 Profile 不能表达 |
| L1 | `E-FACT` | `evidence` | 2 | 来源没有说读成什么 |
| L2 | `T-UNPROVED` | `no_indexed_theorem` | 19 | 本轮 62 条定理中没有；仓库中可能另有定理，本轮没有检索 |
| L2 | `M-SCOPE` | `declared_out_of_scope` | 1 | 同上 |

本轮没有 `proven_inexpressible` 与 `no_known_theorem`。要得到前者，需要声明语义域与观察关系，并给出证明；要得到后者，需要对整个仓库做有范围的检索。这两项都不在本轮。

## 5. 对 EVAL-II 结论的影响

| EVAL-II 的结论 | round-2b 之后 |
| --- | --- |
| 分类覆盖率 34–36/46，形式描述覆盖率 14–16/46 | 不变 |
| 「唯一的严格蕴含是 PH-09」 | 撤回：没有严格蕴含，主张级也没有 |
| 主分母中 12 个条件蕴含的对 | 4 个对，属于 PH-12 与 PH-19；主张级 11 个条件蕴含，分布在 8 个主分母现象上 |
| 全称与参数化定理对主分母现象只有「相关」与 1 处部分对应 | 不变 |
| 正面描述现象的都是固定实例或分类计算，偏差写在陈述里 | 不变；另确认 nginx 写出方的前提也没有 I 类依据 |
| 4 个现象「理论不可表达」（`T-INEXPRESSIBLE`） | 改为「没有类别定义」（`T-NO-CATEGORY`），没有不可表达的证明 |

## 6. 局限

- 主张的分解与「由定理哪部分建立」都由同一个评价者判断，脚本只检查格式与规则。评价者与 EVAL-I、EVAL-II 是同一个 Agent，不独立。
- 在 round-2 中为「仅相关」的对，本轮没有逐条重新分解，只沿用 round-2 的判断。
- 依据类的判断（写出方没有实现证据）依据的是 [`docs/profile-v3-coverage.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/profile-v3-coverage.md) 的覆盖表，没有逐个核对 PC 分支的证据清单。

## 7. 汇总（脚本生成）

<!-- eval-summary:begin -->
评价轮次 `round-2b`，基准 `eval-benchmark-v1`（`a322ea9`），被评价对象 `db2cf1b`，定理清单 62 条，评分范围 L1、L2，独立维度 category、description（由 `scripts/check-eval.py --write-summary` 生成，CI 检查一致）。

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

**分层**（下界 / 该层现象数）

| 分层 | 历史研究分类覆盖率 | 形式描述覆盖率 | 分类能力（独立） | 形式描述能力（独立） |
| --- | --- | --- | --- | --- |
| 来源家族：PortSwigger only | 16 / 19 | 6 / 19 | 16 / 19 | 6 / 19 |
| 来源家族：both | 8 / 8 | 6 / 8 | 8 / 8 | 6 / 8 |
| 来源家族：others only | 10 / 19 | 2 / 19 | 10 / 19 | 2 / 19 |
| 先验接触：held_out | 2 / 4 | 1 / 4 | 2 / 4 | 1 / 4 |
| 先验接触：prior_use | 32 / 42 | 13 / 42 | 32 / 42 | 13 / 42 |
| 证据可靠性：MIXED | 8 / 8 | 6 / 8 | 8 / 8 | 6 / 8 |
| 证据可靠性：UNVERIFIED | 0 / 1 | 0 / 1 | 0 / 1 | 0 / 1 |
| 证据可靠性：VERIFIED | 26 / 37 | 8 / 37 | 26 / 37 | 8 / 37 |
| 来源侧充分性：INSUFFICIENT | 3 / 6 | 0 / 6 | 3 / 6 | 0 / 6 |
| 来源侧充分性：PARTIAL | 12 / 17 | 5 / 17 | 12 / 17 | 5 / 17 |
| 来源侧充分性：SUFFICIENT | 19 / 23 | 9 / 23 | 19 / 23 | 9 / 23 |

**未达到的证据强度**（主分母；连续等级按首个未达到的等级，独立维度逐维）

| 项 | 分布 |
| --- | --- |
| 连续 L1 | declared_out_of_scope 6、evidence 2、no_category 4 |
| 连续 L2 | declared_out_of_scope 1、no_indexed_theorem 19 |
| 独立 category | declared_out_of_scope 6、evidence 2、no_category 4 |
| 独立 description | declared_out_of_scope 1、no_indexed_theorem 31 |

**逐现象判定**（独立维度：✓ 达到，✗ 未达到，? 未知）

| 现象 | L1 | L2 | 独立 category | 独立 description | L1 类别 | L2 定理 | 最强对应 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| PH-01 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `SDControls.ctl_p_clte` | partial |
| PH-02 | 达到 | 达到 | ✓ | ✓ | `SDCorrespondence.Desync` | `SDControls.ctl_p_clte` | partial |
| PH-03 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Hidden` | — | related |
| PH-04 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Hidden` | — | related |
| PH-05 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `BodyDev.cl0_backend_smuggles` | partial |
| PH-06 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Overread` | `BodyDev.zero_cl_hops_disagree` | partial |
| PH-07 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `SDControls.ctl_p_head` | partial |
| PH-08 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `ConnState.pause_desync` | partial |
| PH-09 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `NgxNgx.ngx_ngx_uri_var_smuggles` | partial |
| PH-10 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `SDCorrespondence.ParseDisc` | — | partial |
| PH-11 | 未达到（T-NO-CATEGORY） | — | ✗ | ✗ | — | — | partial |
| PH-12 | 达到 | 达到 | ✓ | ✓ | `ConnState.route_first` | `ConnState.first_request_routing` | conditional |
| PH-13 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `SDCorrespondence.ParseDisc` | — | partial |
| PH-14 | 未达到（M-SCOPE） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-15 | 未达到（M-SCOPE） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-16 | 达到 | 未达到（M-SCOPE） | ✓ | ✗ | `SDCorrespondence.ParseDisc` | — | 无索引定理 |
| PH-17 | 未达到（T-NO-CATEGORY） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-18 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Hidden` | — | partial |
| PH-19 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `H2Trans.ex_cl_verbatim_smuggles` | conditional |
| PH-20 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `SDCorrespondence.BoundaryDisc` | — | related |
| PH-21 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `SDCorrespondence.Desync` | — | partial |
| PH-22 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Overread` | — | partial |
| PH-23 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `SDControls.ctl_p_split` | partial |
| PH-24 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `SDCorrespondence.ParseDisc` | — | 无索引定理 |
| PH-25 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `Downgrade.PseudoDev` | — | related |
| PH-26 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `Downgrade.HostDev` | — | related |
| PH-27 | 未达到（M-SCOPE） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-28 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `Downgrade.NameDev` | — | related |
| PH-29 | 达到 | 达到 | ✓ | ✓ | `Downgrade.PseudoDev` | `DowngradeUnchecked.ex_method_ws_smuggles` | partial |
| PH-30 | 未达到（T-NO-CATEGORY） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-31 | 未达到（M-SCOPE） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-32 | 达到 | 达到 | ✓ | ✓ | `BodyDev.BodyDev` | `Browser.csd_smuggles` | partial |
| PH-33 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Hidden` | — | partial |
| PH-34 | 未知（E-FACT） | — | ? | ✗ | — | — | partial |
| PH-35 | 未知（E-FACT） | — | ? | ✗ | — | — | 无索引定理 |
| PH-36 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `Deviation.HeaderDev` | — | partial |
| PH-37 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `Deviation.HeaderDev` | — | related |
| PH-38 | 未达到（T-NO-CATEGORY） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-39 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Overread` | — | related |
| PH-40 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Overread` | `NgxFwd.ngx_fwd_dev_1xx_split` | partial |
| PH-41 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Overread` | — | related |
| PH-42 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `RPairs.reads_answers` | — | related |
| PH-43 | 达到 | 达到 | ✓ | ✓ | `DAExternal.Hidden` | `RespWriters.node_cl_poison` | partial |
| PH-44 | 达到 | 未达到（T-UNPROVED） | ✓ | ✗ | `DAExternal.Hidden` | — | 无索引定理 |
| PH-53 | 未达到（M-SCOPE） | — | ✗ | ✗ | — | — | 无索引定理 |
| PH-54 | 未达到（M-SCOPE） | — | ✗ | ✗ | — | — | 无索引定理 |

**成绩单**（连续等级与独立维度并列，协议 v4 第 3 节）

| 能力 | 连续等级 | 独立维度 | 分母 |
| --- | --- | --- | --- |
| 历史研究分类 | 34–36 | 34–36 | 46 |
| 形式描述 | 14–16 | 14–14 | 46 |
| Profile 表达 | 待评价 | 待评价 | 46 |
| Profile 表达：组件 | — | 待评价 | 46 |
| Profile 表达：组合 | — | 待评价 | 46 |
| Profile 表达：观察 | — | 待评价 | 46 |
| **Profile 独立推导覆盖率**（主指标） | 待评价 | 待评价 | 46 |
| 条件推导覆盖率 | 待评价 | 待评价 | 46 |
| SD 与独立标准一致率（边界维） | 待评价 | 待评价 | — |
| SD 与独立标准一致率（数目维） | 待评价 | 待评价 | — |
| 普遍定理覆盖率 | 待评价 | 待评价 | 46 |
| 外部证据不足比例 | 待评价 | 待评价 | 46 |
| 理论本身不足比例 | 待评价 | 待评价 | 46 |
<!-- eval-summary:end -->
