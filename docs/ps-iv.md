# PS-IV 总结报告（PS-IV-A 到 PS-IV-E，PS101–PS150）

本文闭合协议安全基础（PS）的第三部分 PS-IV，即 HTTP/1.1、HTTP/2、HTTP/3 的跨协议比较。PS-IV 研究的问题是：三种协议各自的消息边界、消息内容、身份、交付与组合保证是什么；它们之间能否比较、在什么观察上比较；跨协议翻译保持什么；K13–K15 这几条关于 HTTP/2+ 的公开主张在模型中能得到什么评价。

阶段报告：

| 阶段 | 编号 | 报告 |
| --- | --- | --- |
| PS-IV-A | PS101–PS110 | [`ps-v11.md`](ps-v11.md) |
| PS-IV-B | PS111–PS120 | [`ps-v12.md`](ps-v12.md) |
| PS-IV-C | PS121–PS130 | [`ps-v13.md`](ps-v13.md) |
| PS-IV-D1 | PS131–PS140 | [`ps-v14.md`](ps-v14.md) |
| PS-IV-E | PS141–PS150 | [`ps-v15.md`](ps-v15.md) |

修正 PS-F23 到 PS-F37 都已写入各报告。本文只做整理、审计、重新评价与冻结，不引入新的定义或定理。

<!-- ps-count: PSCross PSFrame PSSplit PSIdent PSTrans PSClaims = 101 -->

## 1. 状态与冻结（PS-IV-FINAL-08、FINAL-10）

- PS-IV 的六个文件共 101 条定理、引理与推论：`theories/PSCross.v`、`PSFrame.v`、`PSSplit.v`、`PSIdent.v`、`PSTrans.v`、`PSClaims.v`。全部在全局上下文下闭合，没有 `Admitted`、公理或 `Parameter`，不用函数外延性（`scripts/check-ps.sh`）。PS 累计 540 条。
- **冻结。** PS-IV 有独立的冻结清单，机制与 PS-II、PS-III 相同：
  - 冻结范围：43 个核心定义，以及第 2.2 节的 81 条核心定理陈述。
  - 生成方式：`scripts/ps-freeze.py --set iv` 打印这些文本（`Set Printing All`；定义沿 `PS` 名字传递闭包，定理只打印陈述），连同 SHA-256 写入 [`ps-iv-freeze.txt`](ps-iv-freeze.txt)，共 149 段文本。
  - 检查：`scripts/check-ps.sh` 每次运行三个冻结检查：`ps-freeze.py --check`（PS-II）、`--set iii --check`（PS-III）、`--set iv --check`（PS-IV）。
  - 不受影响：证明过程、注释、辅助引理与新文件。
  - 解冻：只能通过 `--write`，并在文档中说明。
  - PS-II、PS-III 的冻结清单保持不变（204 段、210 段）。
- 闭合阶段没有增加定理。

| 阶段 | 文件 | 新增 | 累计 |
| --- | --- | --- | --- |
| PS-III 结束时 | 十五个文件 | — | 439 |
| PS-IV-A | `PSCross.v` | 28 | 467 |
| PS-IV-B | `PSFrame.v` | 23 | 490 |
| PS-IV-C | `PSSplit.v` 10、`PSIdent.v` 15 | 25 | 515 |
| PS-IV-D1 | `PSTrans.v` | 23 | 538 |
| PS-IV-E | `PSClaims.v` | 2 | 540 |

## 2. 核心定义、定理与依赖关系（PS-IV-FINAL-02）

### 2.1 依赖图

```mermaid
graph TD
  subgraph 复用的既有结果
    EX["Exec.spec、Ambiguity.req_unique、Main.spec_accept"]
    H2["H2Msg.accept、accept_profile_free、accept_cl_consistent；H3Msg.h3_accept_refines_h2"]
    WI["H2Wire、H3Wire、H3Frame：帧解码与扫描"]
    DA["DAMuxEvent.MSafe、msafe_three；DAMux.evsafe_msafe；DAH1；DAMuxH23；DAH3Obs"]
    CH["H2Chain、H3Chain、H2Run、SDGenericH3：nginx 链可达状态"]
    DG["DowngradeAgree：from_data_reads_one、trans_agree_h2/h3、stream_clean"]
    P2["PS-II：PSRealize.UnrepW、factor_finer；PSDefs"]
    P3["PS-III：PSCompose.Integ、integ_comp；PSH1Chain.view"]
  end
  X["PSCross：CoAgree、Sub、cobs<br/>h2_id_coagree、h3_sub_h2、downgrade_cobs、h2_stream_unrep"]
  F["PSFrame：OnlyRejects、h2_full、h3_full<br/>h2_frames_coagree、h2_full_coagree"]
  SP["PSSplit：H3Split<br/>h3_split_unique、h3_bytes_coagree、h3_width_unrep"]
  I["PSIdent：AtLeastOnce、CompleteRecv、ExactlyOnce<br/>h1_ident、h2_ident、h3_ident_obs、h2_reach_ident"]
  T["PSTrans：TGuar、TReal、RelH2、fwd_src<br/>h2_h1_guar、h2_h1_host、h2_h1_positional、trans_then"]
  CL["PSClaims：h3_h1_nonempty、frames_not_content"]
  EX --> X
  H2 --> X
  DG --> X
  P2 --> X
  P3 --> X
  X --> F
  WI --> F
  H2 --> F
  WI --> SP
  F --> SP
  P2 --> SP
  DA --> I
  CH --> I
  X --> T
  DG --> T
  P3 --> T
  T --> CL
  F --> CL
  X --> CL
```

### 2.2 核心定理（冻结的 81 条陈述，按阶段）

| 阶段 | 结论 | 定理 |
| --- | --- | --- |
| PS-IV-A | 读方族的一般关系：一致经函数保持；子集读方继承全称性质与一致性，非空反向 | `PSCross.coagree_map`、`sub_coagree`、`sub_allacc`、`sub_nonempty`、`sub_cross` |
| PS-IV-A | 三种协议在共同观察上的共同接受一致；长度一致；HTTP/3 是 HTTP/2 的子集读方 | `PSCross.h1_cobs_coagree`、`h1_pos_coagree`、`h2_id_coagree`、`h2_cobs_coagree`、`h2_length`、`h3_sub_h2`、`h3_id_coagree`、`h3_length`、`h3_h2_cross` |
| PS-IV-A | 翻译后的共同观察；可表达与不可表达；非空；特定交付方向的反例 | `PSCross.downgrade_cobs`、`factor_expressible`、`h1_boundary_unrep`、`h2_stream_unrep`、`h2_authority_unrep`、`common_instance`、`h3_not_above_h2_delivery` |
| PS-IV-B | 只拒绝的读方族共同接受一致；HTTP/1.1 读法在 `lenient` 之下 | `PSFrame.const_coagree`、`only_rejects_coagree`、`h1_below_lenient`、`h1_rest_coagree` |
| PS-IV-B | HTTP/2 帧、单元、单流消息、扫描一致；消费与声明长度 | `PSFrame.h2_frames_only_rejects`、`h2_frames_coagree`、`h2_units_coagree`、`h2_stream_coagree`、`h2_scan_coagree`、`h2_frames_consumed`、`h2_frames_declared` |
| PS-IV-B | HTTP/3 帧一致与结束标志无关；消费下界；帧层到消息层（解码器固定）；非空 | `PSFrame.h3_scan_end_free`、`h3_frames_only_rejects`、`h3_frames_coagree`、`h3_frames_consumed`、`h2_full_coagree`、`h3_full_coagree`、`h2_demo_ok`、`h3_demo_ok` |
| PS-IV-C | HTTP/3 精确字节分解、切分唯一、字节边界一致；编码宽度不可由帧恢复 | `PSSplit.h3_split_exists`、`h3_split_exact`、`h3_split_unique`、`h3_bytes_coagree`、`h3_width_unrep` |
| PS-IV-C | 身份性质的分解与独立性 | `PSIdent.msafe_exact_footprint`、`msafe_exactly_once`、`msafe_not_delivery`、`msafe_not_complete`、`once_complete_not_msafe` |
| PS-IV-C | 三种协议的身份连接；可达状态；非空 | `PSIdent.h1_ident_k3`、`h1_ident`、`h2_ident`、`h2_claim_is_sid`、`h3_ident_obs`、`h2_reach_ident`、`h3_reach_ident`、`h1_ident_nonempty`、`h2_ident_nonempty`、`h3_ident_nonempty` |
| PS-IV-D1 | 翻译保证形式；HTTP/2、HTTP/3 到 HTTP/1.1 的边界与内容 | `PSTrans.tguar_conj`、`tguar_dom`、`h2_h1_guar`、`h2_h1_real`、`h2_h1_content`、`h3_h1_guar` |
| PS-IV-D1 | 目标转换；Host | `PSTrans.target_origin_verbatim`、`target_checked_vchar`、`target_absolute_differs`、`sp_path_contract`、`h1_host_single`、`h2_h1_host` |
| PS-IV-D1 | 位置身份与源映射；翻译跳与组合；非空 | `PSTrans.fwd_src_sound`、`fwd_src_sorted`、`h2_h1_positional`、`trans_hop_integ`、`trans_hop_complete`、`trans_then`、`h2_h1_nonempty` |
| PS-IV-E | HTTP/3 翻译保证的独立非空实例；帧层一致本身不推出内容一致 | `PSClaims.h3_h1_nonempty`、`frames_not_content` |

## 3. `PROVED` 与 `REFUTED_IN_MODEL` 的审计（PS-IV-FINAL-03）

逐条核对评价中使用的结论与定理的实际量词、载体与前提。「载体」一列说明反例或正面结论所在的对象：HTTP 模型实例，还是抽象载体（bool、自然数历史、玩具跳）。

### 3.1 `PROVED`

| 评价中的结论 | 定理的实际形式 | 量词与前提 | 一致性 |
| --- | --- | --- | --- |
| HTTP/2 帧层接收方参数只拒绝 | `OnlyRejects h2_frames_read (h2_frames_read no_limit)` | 对所有帧大小上限与填充校验参数、所有输入 | 一致；「从帧边界开始」是输入的含义，不是额外前提 |
| HTTP/3 字节切分一致 | `h3_bytes_coagree` | `h3_frames_read` 族中两个都接受的接收方 | 一致；只覆盖单个流 |
| 翻译后边界与内容保持 | `h2_h1_guar`：`TGuar (DomH2 t) (serialize t) (rd_h1 b) (RelH2 t)` | 前提 `tp_body t = BfClFromData`；对所有后端 profile `b`、所有后续字节 `y`；域 `h1_ok` | 一致；整条消息翻译是 `h2req` 的含义（内容已完整） |
| HTTP/3 翻译同样成立 | `h3_h1_guar` | 源域 `RealH3 ∧ DomH2` | 一致；非空由 `h3_h1_nonempty` 单独给出（PS-F33） |
| `:authority` 存在时后端恰好一个 Host | `h2_h1_host`：`∃ v, field_values s_host (req_fields r) = [v] ∧ sq v = sq a` | 前提 `q_authority q = Some a`、`h1_ok`、`BfClFromData`、后端接受 | 一致；值只在 `sq` 后相等；`:authority` 缺失时没有结论（PS-Open-21） |
| 位置身份单射保序 | `fwd_src_sound`、`fwd_src_sorted`、`h2_h1_positional` | 任意接受器与翻译器配置；`h2_h1_positional` 要求前端分帧配置 `BfClFromData` | 一致；只在单条后端连接上 |
| 身份安全等价式 | `h1_ident_k3`、`h2_ident`、`h3_ident_obs` | 分别需要 `UWF ∧ DWF`、`Routed` 与初态与 `Committed`、`StructIntegrity` | 一致；前提各不相同，互不蕴含 |
| 可达状态上消耗单元确定声明身份 | `h2_reach_ident`、`h3_reach_ident` | `HReach`、`J3T`（nginx 函数模型链，S5） | 一致；PS-F31 已收紧措辞 |
| K15c：翻译器引入额外的长度处理决策并承担独立的边界保持义务 | 合同内 `h2_h1_guar`；合同外已有见证（引用） | 模型的翻译器配置空间 | 一致（PS-F37）；「严格意义上的第四种独立长度表示」为 `UNKNOWN` |

### 3.2 `REFUTED_IN_MODEL`

| 被否定的形式化命题 | 定理 | 载体 | 一致性 |
| --- | --- | --- | --- |
| HTTP/3 在消息接受上至少与 HTTP/2 一样 | `h3_not_above_h2_delivery`：同一 profile `p_strict`、同一输入 `fl_port`，HTTP/2 接受、HTTP/3 拒绝 | HTTP 模型实例 | 一致；只否定这一特定方向（PS-F35），一般安全排序为 `UNKNOWN` |
| 帧层一致 ⇒ 内容一致 | `frames_not_content` | HTTP/2 帧模型；两个模型允许的解码器函数（占位，不是 HPACK） | 一致；不说明解码器符合 HPACK、状态可达或解码器相同是必要条件（PS-F36） |
| 共同消息观察能表达流标识 | `h2_stream_unrep` | 扩展载体 `RealS`（流 id 与可接受消息自由组合） | 一致；在可达集合上为 `UNKNOWN`（PS-Open-19） |
| 身份安全 ⇒ 至少一次交付；⇒ 完整提交 | `msafe_not_delivery`、`msafe_not_complete` | 抽象历史 `mhist nat` | 一致；是性质之间的独立性，不是 HTTP 实例 |
| 流处处相等 ⇒ 边界相同 | `stream_eq_not_coaccept` | 抽象 bool 读方 | 一致；用作「单读方唯一与边界唯一的关系」的说明 |
| 逐跳完整 ⇒ 组合完整（无写出类闭合） | `integ_comp_needs_outputs`；`SDTrans.hops_si_not_e2e` | 抽象 bool 跳；SD 玩具跳 | 一致；否定的是一般定理，不说明每个安全系统都必须满足写出类闭合 |

「边界唯一 ⇒ 全部端到端安全性质」被否定，是因为它的各个成分分别有上表中的反例或不可表达结论。其中只有 `h3_not_above_h2_delivery` 与 `frames_not_content` 位于 HTTP 模型上，其余反例位于抽象载体上。

审计没有发现需要改变状态的条目。PS-F35、PS-F36、PS-F37 在本阶段之前已把三处措辞改到与定理一致。

## 4. 共同观察的适用范围与信息损失（PS-IV-FINAL-04）

共同观察是 `PSH1Chain.view`：方法、目标、内容（`PSCross.cobs_h1`、`cobs_h2`）。

适用范围：

- HTTP/1.1：`Exec.spec` 接受的请求（`h1_read`），每个 profile 是一个读方。
- HTTP/2：消息层 `accept`（`h2_read`）；帧层经 `PSFrame.h2_full` 组合，需要解码器固定。
- HTTP/3：消息层 `h3_accept`（`h3_read`）；帧层经 `h3_full`，需要解码器与结束标志固定。
- 翻译：后端读到的共同观察等于 `(q_method, target t q, q_body)`；目标保持 `:path` 时等于源的共同观察（`downgrade_cobs`）。

信息损失（在共同观察上不可表达或不保留的内容）：

| 丢失的信息 | 依据 | 后果 |
| --- | --- | --- |
| HTTP/1.1 连接位置（剩余字节） | `h1_boundary_unrep` | 边界比较需要 `pos_h1` 这一更细的观察 |
| 流标识 | `h2_stream_unrep`（扩展载体） | 身份比较改在 DA 的 `mhist` 上进行（PS-IV-C） |
| `:authority` 与字段 | `h2_authority_unrep` | Host 结论需要字段观察（PS-IV-D1 的 `h2_h1_host`） |
| HTTP/3 变长整数编码宽度 | `h3_width_unrep`（帧观察上） | 字节切分一致需要辅助切分关系（PS-F28、PS-F29） |
| 版本、Trailer、scheme、close 标志 | 不在观察内 | 翻译后的版本与 Trailer 由翻译器配置决定（PS134） |
| 解码器状态 | `frames_not_content` | 帧层一致到内容一致需要解码一致性保证 |

所以共同观察只支持「内容层」的比较。边界、身份、字段与解码状态都需要更细的观察，这些更细的观察在三种协议上的形式不同。

## 5. 五个维度的保证矩阵（PS-IV-FINAL-05）

| 维度 | HTTP/1.1 | HTTP/2 | HTTP/3 | HTTP/2、HTTP/3 → HTTP/1.1 |
| --- | --- | --- | --- | --- |
| 边界 | 覆盖前提下共同接受唯一（`req_unique`、`h1_rest_coagree`）；越出 profile 的读法可破坏 | 帧层只拒绝，共同接受时帧与消费字节相同（`h2_frames_coagree`、`h2_frames_consumed`） | 帧一致（`h3_frames_coagree`）；字节切分一致（`h3_bytes_coagree`） | 翻译器合同下保持，对任意后端 profile（`h2_h1_guar`、`h3_h1_guar`） |
| 内容 | 共同观察一致（`h1_cobs_coagree`） | 消息层一致（`h2_id_coagree`）；帧层到消息层需解码器固定（`h2_full_coagree`），帧层一致本身不够（`frames_not_content`） | 同 HTTP/2（`h3_id_coagree`、`h3_full_coagree`） | 方法、内容相等；目标为配置决定的转换；字段在 `sq` 后一致；`:authority` 存在时 Host 恰好一个（`h2_h1_content`、`h2_h1_host`） |
| 身份 | `MSafe ⇔ K3Formula`（`h1_ident_k3`，`UWF ∧ DWF`） | `Routed ⇒ Honest`，`MSafe ⇔ NoDup`（`h2_ident`）；可达状态（S5，`h2_reach_ident`） | 结构完整性下（`h3_ident_obs`）；可达状态（S5，`h3_reach_ident`） | 位置对应，单射保序（`h2_h1_positional`）；流 id 不进入后端；DA 桥 `UNKNOWN`（PS-Open-20） |
| 交付 | 至多一次最终交付（ES：`final_unique`）；完整提交、至少一次、活性 `UNKNOWN` | 至多一次（ES-F01）；已完成的提交恰好一个最终响应（ES190）；其余 `UNKNOWN` | `UNKNOWN` | 写出类内完整交付（`trans_hop_complete`）；下游与活性 `UNKNOWN` |
| 组合 | 中继链（PS-III：`http_chain_integrity`、`field_policy`） | HTTP/2 中继链未建立 | 未建立 | 翻译跳按 `integ_comp` 与下游组合（`trans_then`）；与 `qwrite` 中继链的对接未建立 |

比较结论：

- 每一维都是条件结论，前提在三种协议上不同，前提之间没有建立蕴含关系。
- 接受集合的包含（`h3_sub_h2`）只传递全称性质，不是安全序（PS-F26、PS-F35）。
- 协议稳健性的强弱关系未建立（PS-F30）；一般协议安全排序为 `UNKNOWN`。

## 6. K13–K15 的最终评价与原始主张映射（PS-IV-FINAL-06）

原文见 [`ps-v1.md`](ps-v1.md) PS01；PS-I 与 PS-II 的状态见 [`ps-v1.md`](ps-v1.md) PS02、[`ps-ii.md`](ps-ii.md) 第 4 节。以下是冻结的最终评价（依据见 [`ps-v15.md`](ps-v15.md) PS149）：

| 原始主张 | PS-I / PS-II 状态 | 子主张 | 最终状态 | 主要依据 |
| --- | --- | --- | --- | --- |
| K13 "zero ambiguity about the length of each message" | `OUT_OF_SCOPE`（PS-IV） | K13a 长度无歧义 | `CONDITIONAL`：帧边界起点、流 id 固定、干净扫描、解码一致性（当前用固定解码器作充分条件） | `h2_frames_coagree`、`h2_stream_coagree`、`h2_length`、`h2_full_coagree` |
| 同上 | 同上 | 与 HTTP/1.1 的对比 | `UNKNOWN`：强弱未建立 | `req_unique`、`h1_coaccept_unique`；PS-F30 |
| K13 "HTTP/2+ solves this threat" | 同上 | K13b | 不是 `PROVED`：单跳边界、内容、身份、组合 `CONDITIONAL`；交付与实现符合性 `UNKNOWN`；威胁类整体 `OUT_OF_SCOPE` | [`ps-v15.md`](ps-v15.md) PS144 |
| K13 "pretty much eliminates the entire attack class" | 同上 | K13c | 形式部分同 K13b；弱化措辞 `EMPIRICAL` | 同上 |
| K14 "vastly less likely"；"probability … significantly lower" | 不可形式化 | K14a、K14b | `EMPIRICAL` | 确定性模型不给出概率 |
| K15 "fourth way to specify the length" | `OUT_OF_SCOPE`（PS-IV） | 额外的长度处理决策；独立的边界保持义务 | `PROVED`（模型内） | `h2_h1_guar`；已有见证 `ex_cl_verbatim_smuggles`、`ex_progressive_smuggles`（引用） |
| 同上 | 同上 | 严格意义上的第四种独立长度表示 | `UNKNOWN` | 独立性与计数标准未建立 |
| K15 "minimal security benefit"；"more exposed"；"even more dangerous than HTTP/1.1 end to end" | 同上 | K15a、K15b、K15d | `EMPIRICAL` | 配置相关的条件保证与总体风险比较之间有证明距离（PS-F34） |

三个不能直接成立的推论：

| 推论 | 最终评价 |
| --- | --- |
| 消息长度唯一 ⇒ 全部端到端安全性质 | 作为形式化命题 `REFUTED_IN_MODEL`（第 3.2 节；部分反例在抽象载体上） |
| 协议接受集合包含 ⇒ 协议安全性存在全序 | 特定交付方向的蕴含 `REFUTED_IN_MODEL`；一般排序 `UNKNOWN`；接受集合包含本身不足以支持总体排序 |
| 确定性安全定理 ⇒ 现实风险概率更低 | 不是有效推论；概率主张为 `EMPIRICAL` |

## 7. 开放问题（PS-IV-FINAL-07）

按性质分为三类。

**未证明（模型内可以陈述，当前为 `UNKNOWN`）：**

| 编号 | 问题 | 来源 |
| --- | --- | --- |
| PS-Open-16 | 非空交付、完整交付与活性 | PS-III，PS-IV 各矩阵沿用 |
| PS-Open-19 | 仅凭共同消息内容能否在可达执行集合上恢复流身份 | PS-F31 |
| PS-Open-20 | 翻译器模型的后端连接与 DA `mhist` 的桥 | PS138 |
| PS-Open-21 | `:authority` 缺失时翻译后 Host 的来源与唯一性 | PS137 |
| PS-Open-22 | 解码一致性：HPACK/QPACK 连接状态下的内容一致性（固定解码器只是充分条件） | PS117、PS-F36 |
| PS-Open-23 | 协议稳健性与安全排序的标准，以及在该标准下的排序 | PS-F26、PS-F30、PS-F35 |
| PS-Open-24 | 长度表示的独立性与计数标准（K15c 的严格读法） | PS-F37 |
| PS-Open-25 | HTTP/3 的最终交付至多一次（ES 只覆盖 HTTP/2 前端） | PS128 |

另有已登记的未建立对接，不单列编号：HTTP/2 中继链的组合实例；翻译跳与 `qwrite` 中继链的拼接；`BfClVerbatim`、`BfChunked` 与逐步转发配置的正面结论。

**模型外（`OUT_OF_SCOPE`）：**

- 「整个威胁类」没有数学定义（K13b）。
- 实现对帧、消息与翻译器模型的精化（S6），以及 HTTP/2 连接前言、QUIC 传输与模型的对应。
- 后端对绝对形式目标与百分号编码的应用语义。

**经验性（`EMPIRICAL`）：**

- K13c 的「pretty much」、K14a、K14b、K15a、K15b、K15d。
- 翻译器配置、实现缺陷与部署在现实中的分布。

PS-Open-01–18 的状态与归属见 [`ps-iii.md`](ps-iii.md) 第 7 节，本文不改变。

## 8. 非空性、公理、复现与历史冻结（PS-IV-FINAL-08）

- **非空。** 每类正面结论都有非空实例：
  - 共同观察：`common_instance`；
  - 帧层：`h2_demo_ok`、`h3_demo_ok`（解码器为占位函数）；
  - 身份：`h1_ident_nonempty`、`h2_ident_nonempty`、`h3_ident_nonempty`；
  - 翻译：`h2_h1_nonempty`、`h3_h1_nonempty`；
  - 翻译保证的可实现性：`h2_h1_real`。
  条件结论的前提因此可以同时满足。
- **公理。** `scripts/check-ps.sh` 对全部 540 条 PS 结果运行 `Print Assumptions`，全部 `Closed under the global context`。源文件中没有 `Admitted`、`admit`、`Axiom`、`Parameter`、`Conjecture`。
- **复现。** `nix develop --command scripts/check-ps.sh` 从源码编译全部 `theories/PS*.v`，检查三个冻结清单、全部 `ps-count` 标记与当前总数，并检查公理。CI 的同名作业运行同一脚本。
- **历史冻结。** PS-II（204 段）与 PS-III（210 段）的冻结清单在 PS-IV 全过程中未改变；SD、DA、IL、EV、ES、INV 的定义没有被 PS-IV 修改，PS-IV 只引用它们。

## 9. 冻结的阶段结论

1. **PS-IV-A。** 三种协议在共同观察（方法、目标、内容）上各有共同接受一致性；连接位置、流标识与 `:authority` 在这一观察上不可表达。HTTP/3 接受的是 HTTP/2 接受的子集，全称性质沿包含传递，但包含不是安全序（PS-F26）。
2. **PS-IV-B。** HTTP/2、HTTP/3 的帧层接收方参数只拒绝，共同接受时帧与单流消息相同；HTTP/1.1 的 profile 改变读法，但覆盖前提下边界同样唯一。三者通过共同基础行为建立一致性，证明结构不同，稳健性强弱未建立（PS-F30）。
3. **PS-IV-C。** 身份比较在 DA 的 `mhist` 上进行；三种协议各有前提化的身份安全等价式，前提互不蕴含。身份安全不推出完整提交或至少一次交付。身份级恰好一次提交与 ES-FINAL 的生命周期交付是不同的性质（PS-F32）。
4. **PS-IV-D1。** 跨协议翻译的边界与内容保证来自翻译器合同（整条消息、由 DATA 计算长度、`h1_ok`），对任意后端 profile 成立；目标是配置决定的转换；`:authority` 存在时 Host 恰好一个；身份在后端是位置。
5. **PS-IV-E。** K13 的长度无歧义为条件成立；「solves this threat」不是已证结论；K14 与 K15 的风险比较是经验问题；K15 的结构性部分（翻译器的长度决策与边界义务）在模型内成立，严格的「第四种独立长度表示」为 `UNKNOWN`。

PS-IV 的研究判断：

| 问题 | 结论 |
| --- | --- |
| HTTP/1.1 是否天然具有不可消除的歧义？ | 已建模范围内存在条件化的唯一性保证 |
| HTTP/2 是否具有确定的帧边界？ | 在明确前提下成立 |
| 帧边界确定能否保证全部消息语义一致？ | 一般不能；需要额外的解码一致性保证 |
| HTTP/3 是否比 HTTP/2 更安全？ | 尚未建立总体排序 |
| 协议转换能否保持边界及内容？ | 满足翻译合同后可以证明 |
| HTTP/2+ 是否彻底解决请求走私？ | 现有形式化结果不足以支持这一整体主张 |
| HTTP/2+ 是否显著降低现实风险？ | 需要经验性证据 |

消息边界确定性、消息语义一致性、身份完整性与端到端安全性是需要分别论证的性质。这些结论的原创性需要文献对照与外部评价，本文不作主张。本文的结论都是模型内的评价，不构成攻击，也不针对任何真实部署。

## 10. 下一阶段

PS-IV 到此闭合，不再扩展。PS-V（外部安全主张的最终评价，K16、K17 等工程建议）是否独立开展，在本次审计之后另行决定。PS-V 见 [`ps-v16.md`](ps-v16.md)。PS 分支的闭合见 [`ps-final.md`](ps-final.md)。PS-II、PS-III、PS-IV 的核心定义与陈述已冻结，后续工作只在新文件中进行。
