# PS-IV-E：HTTP/2+ 安全主张的形式化评价（PS141–PS150）

PS-IV-A 到 PS-IV-D1 建立了跨协议比较所需的观察、帧层、身份与翻译结论。PS-IV-E 回到 PS-I 登记的 K13–K15，逐项评价。本阶段以评价已有证据为主，只在缺少逻辑桥梁时新增定理。

评价状态：

| 状态 | 含义 |
| --- | --- |
| `PROVED` | 原主张在明确形式化范围内成立 |
| `CONDITIONAL` | 增加明确前提后成立 |
| `REFUTED_IN_MODEL` | 已有机器证明否定该形式化命题 |
| `UNKNOWN` | 当前证据不足 |
| `OUT_OF_SCOPE` | 超出现有模型表达能力 |
| `EMPIRICAL` | 需要部署数据或统计证据 |

`REFUTED_IN_MODEL` 只否定写出的那个形式化命题，不否定原文作者的意图，也不说明任何真实部署不安全。

本阶段遵守以下约束：

- 不修改已冻结的定义；新定理只在新文件中。
- 不增加攻击实例。已有的模型见证只引用，不扩展。
- 三个推论不直接成立，评价中逐一核对：
  - 消息长度唯一 ⇒ 全部端到端安全性质成立；
  - 协议接受集合包含 ⇒ 协议安全性存在全序；
  - 确定性安全定理 ⇒ 现实风险概率更低。

| 文件 | 内容 |
| --- | --- |
| `theories/PSClaims.v`（新） | PS-F33：`h3_h1_nonempty`（HTTP/3 翻译保证的独立非空实例）；PS143：`frames_not_content`（帧层一致不推出内容一致，字段段解码器是独立前提） |

计数（`scripts/check-ps.sh` 的规则）：`PSClaims` <!-- ps-count: PSClaims = 2 --> 2 条，本阶段新增 2 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream PSCross PSFrame PSSplit PSIdent PSTrans PSClaims = 540 --> 540 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数，不用函数外延性。PS-II、PS-III 的冻结清单不变。

## PS-F33、PS-F34 修正

**PS-F33（HTTP/3 非空）。** PS140 矩阵原来写 HTTP/3 非空「经 `h3_sub_h2`」。包含关系 `D_H3 ⊆ D_H2` 加上 `D_H2 ≠ ∅` 推不出 `D_H3 ≠ ∅`，方向不对。新增 `PSClaims.h3_h1_nonempty`：严格 profile 的 HTTP/3 读方接受 `fl_get`（输入同 `PSCross.h3_get_ok`），该消息满足翻译合同 `FwdW t_base`，任意后端 profile 读出一个请求、停在空剩余字节处，并且满足 `RelH2`。[`ps-v14.md`](ps-v14.md) PS140 的单元格已改。

**PS-F34（K15 的比较措辞）。** [`ps-v14.md`](ps-v14.md) PS140 末段改为：翻译保证能否成立依赖翻译器配置及其合同；现有结果不足以建立不同协议部署之间的总体风险排序。配置相关的条件保证与总体风险比较之间仍有证明距离。本阶段 PS147、PS148 沿用这一表述。

## PS141 主张重建

原文与类别见 [`ps-v1.md`](ps-v1.md) PS01、PS02。按逻辑量词、适用范围与比较对象拆成子主张：

| 子主张 | 原文 | 量词与形式 | 适用范围 | 比较对象 | 类别 |
| --- | --- | --- | --- | --- | --- |
| K13a | "HTTP/2 is a binary protocol … with zero ambiguity about the length of each message." | 全称：对每条消息，任意两个接收方给出相同长度 | 单个 HTTP/2 跳 | 隐含：HTTP/1.1 | M |
| K13b | "HTTP/2+ solves this threat." | 全称：对整个 desync 威胁类，HTTP/2+ 部署下不存在 | 未限定 | 威胁类本身 | M + G |
| K13c | "pretty much eliminates the entire attack class if it's used for the upstream connections" | 带「pretty much」的弱化全称；条件「上游连接使用 HTTP/2」 | 上游连接 | 攻击类 | M + E |
| K14a | "upstream HTTP/2+ makes desync vulnerabilities vastly less likely." | 概率比较 | 上游 | HTTP/1.1 上游 | P |
| K14b | "the probability that a given bug is actually exploitable is significantly lower." | 条件概率比较（给定实现 bug） | 有 bug 的实现 | HTTP/1.1 | P |
| K15a | 降级 "provides minimal security benefit" | 比较：安全收益很小 | 前端 HTTP/2、上游 HTTP/1.1 | 不降级的部署 | E |
| K15b | 降级 "actually makes websites more exposed to desync attacks" | 比较：暴露程度更高 | 同上 | 端到端 HTTP/1.1 | E + P |
| K15c | 降级 "introduces a fourth way to specify the length of a message" | 结构性：翻译引入额外的长度决定 | 同上 | HTTP/1.1 的三种长度机制 | M |
| K15d | "even more dangerous than using HTTP/1.1 end to end" | 比较：风险排序 | 同上 | 端到端 HTTP/1.1 | E + P |

## PS142 K13a：消息长度无歧义

PS-IV-B 的结论归纳如下（详见 [`ps-v12.md`](ps-v12.md) PS120 与 K13 段）：

| 层 | 结论 | 定理 | 前提 |
| --- | --- | --- | --- |
| 帧层 | 接收方参数只拒绝，共同接受时帧相同 | `PSFrame.h2_frames_only_rejects`、`h2_frames_coagree` | 输入从帧边界开始 |
| 帧层 | 消费字节等于帧结构 | `PSFrame.h2_frames_consumed` | 同上 |
| 单流消息 | 共同接受时单元与单流消息相同 | `PSFrame.h2_units_coagree`、`h2_stream_coagree`、`h2_scan_coagree` | 流 id 固定；干净扫描 |
| 消息层 | 声明长度与 DATA 总长一致，否则拒绝 | `H2Msg.accept_cl_consistent`、`PSCross.h2_length` | — |
| 消息层 | 共同接受时整个请求相同 | `PSFrame.h2_full_coagree` | 字段段解码器相同 |

评价：**`CONDITIONAL`**。在上述前提下，HTTP/2 的帧与单流消息长度不依赖接收方的读法选择。

两点限定：

- 「与 HTTP/1.1 相比」的读法不由定理支持。已形式化的 HTTP/1.1 读法在共同接受时边界也唯一（`PSH1.h1_coaccept_unique`、`Ambiguity.req_unique`），区别在证明结构，不在有无确定性；协议稳健性的强弱关系未建立（PS-F30）。
- 前提中的「解码器相同」不是帧层给出的（PS143）。

## PS143 边界唯一是否蕴含身份与内容一致

逐项核对「消息长度唯一 ⇒ 全部端到端安全性质成立」：

| 被推出的性质 | 结论 | 依据 |
| --- | --- | --- |
| 内容一致 | 不由帧层一致单独推出：同一帧、同一单流消息、同一 profile，模型允许的两个字段段解码器函数得到共同观察不同的两个被接受请求 | `PSClaims.frames_not_content`（新）；正面方向 `h2_full_coagree` 采用「解码器固定」作为充分条件 |
| 流身份 | 在共同消息观察上不可表达 | `PSCross.h2_stream_unrep`（扩展载体，PS-F25） |
| 身份安全 | 需要读方路由 `Routed` 等额外前提 | `PSIdent.h2_ident`（PS-IV-C） |
| 完整提交、至少一次交付 | 不由身份安全推出 | `PSIdent.msafe_not_complete`、`msafe_not_delivery` |
| 单读方边界唯一 ⇒ 流相等 | 反方向也不成立：流处处相等时边界仍可不同 | `PSDefs.stream_eq_not_coaccept` |
| 逐跳完整 ⇒ 端到端 | 不成立：缺写出类闭合时组合失败；逐跳结构完整不推出端到端来源 | `PSCompose.integ_comp_needs_outputs`、`SDTrans.hops_si_not_e2e` |

评价：形式化命题「单跳边界唯一 ⇒ 内容一致、身份安全、完整交付与端到端完整」为 **`REFUTED_IN_MODEL`**（每个成分各有机器证明的反例或不可表达结论）。各成分在各自的额外前提下有正面结论（`CONDITIONAL`），前提列在上表依据列中。

`frames_not_content` 量化的是模型允许的不同解码器函数（PS-F36）。它证明帧层一致本身不足以保证内容一致，需要额外的解码一致性保证；固定解码器是当前证明采用的充分条件。它没有证明：两个解码器都符合完整 HPACK 规范；两种解码状态都能由合法连接历史到达；解码器完全相同是内容一致的必要条件。HPACK 连接状态仍是 PS-IV-B 登记的外部义务。它不是攻击实例。

## PS144 K13b：「solves this threat」

把 K13b 写成可评价的命题：对 desync 威胁类中的每个成分，全 HTTP/2+ 部署下该成分不出现。按成分拆开：

| 成分 | 成立所需的完整前提 | 状态 | 依据 |
| --- | --- | --- | --- |
| 单跳请求边界 | 帧边界起点、流 id 固定、干净扫描 | `CONDITIONAL` | PS142 |
| 单跳请求内容 | 上一行 + 解码一致性保证（当前证明用固定解码器作充分条件） | `CONDITIONAL` | `h2_full_coagree`；`frames_not_content` 说明帧层一致本身不够（PS-F36） |
| 身份与归属 | `Routed`（HTTP/3：`StructIntegrity`）；可达性只在 nginx 函数模型（S5） | `CONDITIONAL` | `PSIdent.h2_ident`、`h2_reach_ident` |
| 上游不降级 | 全链 HTTP/2+；否则落入 K15 | 前提 | PS147 |
| 多跳组合 | 写出类闭合与读方忠实 | `CONDITIONAL` | `PSCompose.integ_comp`；HTTP/2 中继链的实例未建立 |
| 交付、活性 | — | `UNKNOWN` | PS-Open-16 |
| 实现符合模型 | 每个实现对帧与消息模型的精化（S6） | `UNKNOWN` | 本分支不含源码精化 |
| 「威胁类」整体 | 威胁类没有数学定义 | `OUT_OF_SCOPE` | — |

评价：K13b 作为原文的全称主张，**不是 `PROVED`**。可形式化的成分在列出的前提下为 `CONDITIONAL`；交付与实现符合性为 `UNKNOWN`；「整个威胁类」为 `OUT_OF_SCOPE`。K13c 的「pretty much」是经验性弱化，形式部分同 K13b，弱化本身为 `EMPIRICAL`。

## PS145 HTTP/2 与 HTTP/3 的保证

| 保证 | HTTP/2 | HTTP/3 | 共同 |
| --- | --- | --- | --- |
| 帧解码一致 | `h2_frames_coagree`、`h2_scan_coagree` | `h3_frames_coagree` | 都是只拒绝的读方族 |
| 字节切分 | `h2_frames_consumed`（等式，帧头 9 字节） | `PSSplit.h3_split_exact`、`h3_bytes_coagree`（经辅助切分关系）；编码宽度不能由帧恢复（`h3_width_unrep`） | 字节边界一致；证明路线不同 |
| 声明长度 = 内容长度 | `h2_length` | `h3_length` | 相同结论 |
| 消息一致（解码器固定） | `h2_full_coagree` | `h3_full_coagree` | 相同前提 |
| 跨协议消息一致 | — | `h3_h2_cross`、`h3_sub_h2` | HTTP/3 接受的是 HTTP/2 接受的子集 |
| 身份 | `h2_ident`（`Routed`） | `h3_ident_obs`（`StructIntegrity`） | 都在 DA `mhist` 上；前提不同，互不蕴含 |
| 可达身份（S5） | `h2_reach_ident` | `h3_reach_ident` | nginx 函数模型 |
| 最终交付至多一次 | ES-FINAL（`es_f01_*`、`es_final`） | `UNKNOWN` | — |
| 翻译到 HTTP/1.1 | `PSTrans.h2_h1_guar` | `PSTrans.h3_h1_guar`；非空 `PSClaims.h3_h1_nonempty` | 同一个翻译器合同 |

接受集合的包含不足以支持总体安全排序（PS-F35）。`PSCross.h3_not_above_h2_delivery` 证明的是一个特定方向：同一个符合 RFC 9114 的 profile 在同一输入上 HTTP/2 接受、HTTP/3 拒绝，所以「HTTP/3 在消息接受（交付的第一层）上至少与 HTTP/2 一样」这一蕴含在模型中不成立（`REFUTED_IN_MODEL`）。它不排除反方向的排序，也不排除其他安全关系上的全序；一般的协议安全排序为 `UNKNOWN`。

## PS146 K14：概率主张

K14a、K14b 是概率比较。本仓库的模型是确定性的，没有部署分布、实现 bug 分布或攻击者模型。

现有确定性结论能支持的范围：

- HTTP/2 帧层接收方参数只改变拒绝集合（`h2_frames_only_rejects`），所以在模型内，帧层参数的差异不改变共同接受时的边界。
- HTTP/1.1 已形式化读法的差异也不改变共同接受时的边界（`req_unique`），但越出 profile 的读法可以（`ps1_ambiguity_needs_uncovered`）。
- 两者都给出「某类差异不改变边界」的条件结论，没有给出「出错的实现中有多少比例可被利用」。

评价：K14a、K14b 为 **`EMPIRICAL`**。「确定性安全定理 ⇒ 现实风险概率更低」不是有效推论：确定性定理只说明在前提成立的系统中某类差异不出现，没有说明前提在现实实现中成立的频率，也没有给出 bug 出现后可利用性的分布。

## PS147 K15：结构性主张与证明义务

**K15c（「第四种指定长度的方式」）。** 模型中，翻译器写给后端的长度由配置点 `TBodyFraming` 决定（`BfClFromData`、`BfClVerbatim`、`BfChunked`），加上转发时机 `ClAtEnd`/`ClProgressive`。这是 HTTP/2 帧长度、`content-length` 字段、HTTP/1.1 分帧之外新增的一个决定点：

- 在翻译器合同内（`BfClFromData`、整条消息翻译、`h1_ok`），后端边界与内容保持，对任意后端 profile（`PSTrans.h2_h1_guar`、`h2_h1_content`）。
- 在合同外，已有模型见证说明边界可能不保持：沿用收到的 `content-length`（`H2Trans.ex_cl_verbatim_smuggles`）；逐步转发时内容在判定畸形之前已写出（`H2Stream.ex_progressive_smuggles`，取值都在 RFC 内）；截断到宣告长度的缓解（`H2Stream.ex_progressive_capped_safe`）。本阶段只引用，不扩展。

评价（PS-F37，把原始命题与结构性解释分开）：

| 命题 | 状态 | 依据 |
| --- | --- | --- |
| 翻译器引入额外的长度处理决策 | `PROVED`（模型内） | 配置点 `TBodyFraming` 与转发时机是翻译器模型的参数；不同取值的后端边界结论不同（上两条） |
| 翻译器承担独立的边界保持义务 | `PROVED`（模型内） | 合同内 `h2_h1_guar` 对任意后端 profile 成立，后端不承担额外条件；合同外有已有见证 |
| 存在严格意义上的第四种独立长度表示 | `UNKNOWN` | 「独立」与「计数」的标准没有建立 |
| 降级导致总体风险上升 | `EMPIRICAL` | 见下 |

这些结论不说明哪个配置在现实中更常见。

**证明义务的分配：**

| 义务 | 承担者 | 依据 |
| --- | --- | --- |
| 源消息的长度一致（`content-length` 与 DATA） | 源协议接收方 | `H2Msg.accept_cl_consistent` |
| 帧层边界与单流消息 | 源协议接收方 | PS142 |
| 由 DATA 计算长度、整条消息后转发 | 翻译器 | `BfClFromData`、`ClAtEnd`；`DowngradeAgree.serialize_from_data` |
| 渲染在严格文法内，否则自己作答 | 翻译器 | `h1_ok`（`DowngradeAgree` 检查翻译器） |
| 持久连接上的串行写出 | 翻译器 | `fwd_ok`、`trans_agree_h2` |
| 后端读法 | 无额外要求 | `from_data_reads_one` 对任意 profile 成立 |
| 实现符合模型、部署选择的配置 | 实现与部署 | S5/S6，`UNKNOWN` |

**K15a、K15b、K15d。** 这三条是比较性风险判断。按 PS-F34：翻译保证能否成立依赖翻译器配置及其合同，现有结果不足以建立不同协议部署之间的总体风险排序。评价：**`EMPIRICAL`**。

## PS148 端到端与跨协议转换的可比性

| 方面 | 端到端 HTTP/1.1 | HTTP/2 → HTTP/1.1 | 可比性 |
| --- | --- | --- | --- |
| 前端输入载体 | 字节流 | 帧、单流消息 | `INCOMPARABLE`（载体不同） |
| 后端输入 | 客户端字节或中继写出 | 翻译器的像 `ser_sp (h1_req t q)`（`serialize_from_data`） | 后端都读 HTTP/1.1 字节；翻译路径的后端输入限于翻译器的像 |
| 共同观察（方法、目标、内容） | `h1_cobs_coagree` | `downgrade_cobs`；目标保持 `:path` 时相等 | 可比：目标保持时，翻译后的共同观察等于源消息的共同观察 |
| 边界 | 覆盖前提下唯一（`ps1_conditional_framing`） | 翻译器合同下保持（`h2_h1_guar`） | 都是条件结论，前提不同：前者在读方，后者在翻译器 |
| 身份 | 位置 | 后端是位置；源是流 id，不进入后端（`h2_h1_positional`） | 位置对应可比；流 id 与 DA 的桥未建立（PS-Open-20） |
| 中继链组合 | `http_chain_integrity`（`qwrite` 写出类） | `trans_then`（`integ_comp`） | 组合框架相同（`PSCompose`），对接未建立 |

评价：在共同观察上，两者在目标保持的条件下**可比**，结论都是条件保证；作为整体风险排序**不可比**（`INCOMPARABLE`），因为输入载体、身份表示与前提承担者都不同。

## PS149 K13–K15 证据与结论矩阵

| 子主张 | 状态 | 机器证明 | 前提 | 层 | 缺口 |
| --- | --- | --- | --- | --- | --- |
| K13a 长度无歧义 | `CONDITIONAL` | `h2_frames_coagree`、`h2_stream_coagree`、`h2_length`、`h2_full_coagree` | 帧边界起点、流 id 固定、干净扫描、解码器相同 | S2 | HPACK 状态；实现精化 |
| K13a 与 HTTP/1.1 的对比 | `UNKNOWN`（强弱未建立） | `req_unique`、`h1_coaccept_unique` | — | S2 | 协议稳健性序（PS-F30） |
| 边界唯一 ⇒ 全部端到端性质 | `REFUTED_IN_MODEL` | `frames_not_content`、`h2_stream_unrep`、`msafe_not_delivery`、`integ_comp_needs_outputs`、`hops_si_not_e2e` | — | S2–S4 | — |
| K13b solves this threat | 成分：`CONDITIONAL` / `UNKNOWN` / `OUT_OF_SCOPE` | PS144 表 | PS144 表 | S2–S5 | 交付、实现、威胁类定义 |
| K13c eliminates the class | 形式部分同 K13b；弱化为 `EMPIRICAL` | 同上 | 上游 HTTP/2 | — | — |
| K14a、K14b | `EMPIRICAL` | 无（确定性模型） | — | — | 部署与 bug 分布 |
| K15c：额外的长度处理决策；独立的边界保持义务 | `PROVED`（模型内，PS-F37） | `h2_h1_guar`；见证 `ex_cl_verbatim_smuggles`、`ex_progressive_smuggles`（引用） | 翻译器配置空间 | S4 | 配置在现实中的分布 |
| K15c：严格意义上的第四种独立长度表示 | `UNKNOWN` | — | — | — | 独立性与计数标准 |
| K15a、K15b、K15d | `EMPIRICAL` | 条件保证：`h2_h1_guar`、`h3_h1_guar` | 翻译器合同 | S4 | 总体风险比较（PS-F34） |
| HTTP/3 在消息接受上至少与 HTTP/2 一样（特定交付方向的蕴含） | `REFUTED_IN_MODEL` | `h3_not_above_h2_delivery` | 同一 profile、同一输入 | S2 | — |
| 一般协议安全排序 | `UNKNOWN`；接受集合包含本身不足以支持（PS-F35） | — | — | — | 排序标准 |
| 确定性定理 ⇒ 概率更低 | 不是有效推论（类别不同） | — | — | — | `EMPIRICAL` |

## PS150 PS-IV 综合评价

**已证（模型内，带明确前提）：**

- 三种协议在共同观察上的共同接受一致（PS-IV-A）。
- 帧层确定性：HTTP/2、HTTP/3 的接收方参数只拒绝；HTTP/3 字节切分一致经辅助关系单独证明（PS-IV-B、PS-F28、PS-F29）。
- 身份：三种协议在 DA `mhist` 上各有前提化的身份安全等价式；nginx 链可达状态上消耗单元确定声明身份（PS-IV-C）。
- 翻译：整条消息翻译、`BfClFromData`、`h1_ok` 下，对任意后端 profile 保持边界与内容；`:authority` 存在时后端恰好读到一个 Host 值，在 `sq` 后等于 `:authority`；位置身份单射保序；可与下游组合（PS-IV-D1）。

**条件成立：**

- K13a（PS142）；K13b 的可形式化成分（PS144）。
- 跨协议的共同观察相等需要目标保持 `:path`（PS136、PS148）。

**在模型中被否定的形式化命题：**

- 消息长度唯一 ⇒ 全部端到端安全性质（PS143）。
- HTTP/3 在消息接受上至少与 HTTP/2 一样（特定交付方向的蕴含，PS145）。一般协议安全排序为 `UNKNOWN`，接受集合包含本身不足以支持它（PS-F35）。

**未知：**

- 协议稳健性的强弱关系（PS-F30）；完整提交、所有请求交付与活性（PS-Open-16）；HTTP/3 最终交付至多一次；HPACK/QPACK 连接状态；实现对模型的精化；PS-Open-19–21。

**模型外：**

- K14 与 K15a/b/d 的概率与风险比较（`EMPIRICAL`）；「威胁类」整体（`OUT_OF_SCOPE`）。

总的结论：在已形式化的范围内，HTTP/2+ 的确定性是条件性的，条件分布在源协议接收方、解码器状态、翻译器与实现上；降级时边界保证的承担者从协议转到翻译器合同。现有结果支持逐项的条件保证，不支持协议或部署之间的总体安全排序。

PS-IV 的综合审计与闭合见 [`ps-iv.md`](ps-iv.md)。

## PS-F35、PS-F36、PS-F37 修正（PS-IV-FINAL-01）

审查后在本文中直接修改：

- **PS-F35。** `h3_not_above_h2_delivery` 只否定「HTTP/3 在消息接受上至少与 HTTP/2 一样」这一特定方向的蕴含（`REFUTED_IN_MODEL`），不排除反方向或其他安全关系上的全序；一般协议安全排序改为 `UNKNOWN`，并说明接受集合包含本身不足以支持总体安全排序（PS145、PS149、PS150）。
- **PS-F36。** `frames_not_content` 量化的是模型允许的解码器函数。表述改为「需要额外的解码一致性保证，固定解码器是当前证明采用的充分条件」，并列出它没有证明的三点（PS143、PS144）。
- **PS-F37。** K15c 拆成四个命题：额外的长度处理决策、独立的边界保持义务（`PROVED`，模型内），严格意义上的第四种独立长度表示（`UNKNOWN`），降级导致总体风险上升（`EMPIRICAL`）（PS147、PS149）。PS150 的 Host 概括补回 `:authority` 存在的前提。本阶段的结论都是模型内的评价，不构成攻击，也不针对任何真实部署。
