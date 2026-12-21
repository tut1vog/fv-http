# PS-IV-C：多路复用、消息身份与请求完整性（PS121–PS130）

PS-IV-B 回答了帧怎样被确定地解析。PS-IV-C 往前推一步：已经正确解析的消息，在连接执行中能否得到唯一、明确、完整的身份对应。本阶段把以下五个性质分开，它们互不替代：

- 消息内容一致；
- 消息身份一致；
- 消息归属正确；
- 提交不重复；
- 完整交付。

本阶段遵守以下约束：

- 不修改已冻结的 SD、DA、ES、INV、PS-II、PS-III 定义。
- 复用已有模型与可达执行证明。
- 不要求三种协议的身份实现相同。
- 不把未证明送达解释为安全性质被证伪。
- 不增加攻击实例。
- HPACK、QPACK 的完整状态精化保留为外部义务。

| 文件 | 内容 |
| --- | --- |
| `theories/PSSplit.v`（新） | PS-F28、PS-F29：HTTP/3 原始字节切分的辅助关系；精确字节分解；切分唯一；两个接收方的字节边界一致；编码宽度不能由解码后的帧恢复 |
| `theories/PSIdent.v`（新） | PS123–PS129：交付侧的身份性质（至少一次、完整接收、身份级恰好一次提交）及其与 `MSafe` 的独立性；HTTP/1.1、HTTP/2、HTTP/3 的身份连接；模型化链可达状态上的身份；非空实例 |

计数（`scripts/check-ps.sh` 的规则）：`PSSplit PSIdent` <!-- ps-count: PSSplit PSIdent = 25 --> 25 条，其中 `PSSplit` 10 条、`PSIdent` 15 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream PSCross PSFrame PSSplit PSIdent = 515 --> 515 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数，不用函数外延性。PS-II、PS-III 的冻结清单不变。ES、INV 的 v1.0 冻结清单也不变：本阶段只引用、不修改 ES、INV 的定义。

## PS-F28、PS-F29、PS-F30 修正

**PS-F28（HTTP/3 的完整消费）。** `PSFrame.h3_frames_consumed` 只是下界，原因是 `H3Wire.h3frame` 不保存变长整数的编码宽度。新增辅助关系，复用 `H3Frame.h3_scan_fuel` 与 `H3Wire.varint`，不修改模型：

- `H3Piece w f`：`w = h1 ++ h2 ++ payload`，其中 `h1` 是帧类型的变长整数，`h2` 是载荷长度的变长整数。两者都按「后面跟任何字节都读出同一个值」陈述（`varint_prefix`）。
- `H3Split x ws fs`：`x = concat ws`，且 `ws` 逐段是 `fs` 的编码。

| 性质 | HTTP/3 状态 | 定理 |
| --- | --- | --- |
| 成功扫描得到唯一帧列表 | 已证 | `PSFrame.h3_frames_coagree` |
| 编码长度下界 | 已证 | `PSFrame.h3_frames_consumed` |
| 完整输入的精确字节分解 | 已证 | `PSSplit.h3_split_exists`（接受的流有切分）、`h3_split_exact`（`length x` 等于各段长度之和，每段至少 2 字节帧头加载荷） |
| 仅由解码后的帧恢复原始编码长度 | 不可表达 | `PSSplit.h3_width_unrep`：类型 1 用 1 字节或 2 字节变长整数编码，帧列表相同，长度不同；在帧观察上不可表达（PS-II-C 的 `UnrepW`） |

**PS-F29（帧序列确定性与字节边界确定性）。** 帧内容列表一致（`h3_frames_coagree`）与原始字节切分一致是两条结论：

- `PSSplit.h3_split_unique`：同一字节串的切分唯一，并且切分决定帧列表。
- `PSSplit.h3_bytes_coagree`：`PSFrame.h3_frames_read` 族中两个都接受的接收方，在同样的字节位置切分。任何其他切分都等于它。

字节切分一致是通过共同的基础扫描与切分唯一性单独建立的，不是由帧列表相等推出的。HTTP/2 不需要这一步：帧头宽度固定为 9 字节，`h2_frames_consumed` 已是等式。

**PS-F30（确定性的来源）。** [`ps-v12.md`](ps-v12.md) PS112、PS120 与 K13 段已改为审查建议的表述：

- 三种协议都通过共同基础行为建立共同接受一致性：`Req lenient`、`H2Wire.frames no_limit`、`PSFrame.h3_scan_base`。
- HTTP/1.1 的证明使用请求语义关系的覆盖与唯一性；HTTP/2、HTTP/3 的帧层证明使用参数化读方向固定扫描函数的接受精化。
- 三者的证明结构不同，当前尚未建立协议稳健性的严格强弱关系。

入口片段同步修改。

## PS121 身份理论盘点

| 研究线 | 定义或定理 | 内容 | 前提 |
| --- | --- | --- | --- |
| DA | `DAMuxEvent.mhist`、`MSafe` | 多路复用历史，包括发出的标识、每个单元的生产者、每次接收（声称的标识与消耗的单元）；`MSafe` 是标识原则 | — |
| DA | `DAMuxEvent.msafe_three` | `MSafe ⇔ Issued ∧ Honest ∧ TokLinear` | 无 |
| DA | `DAMuxEvent.claim_from_unit`、`id_not_from_units` | `MSafe` 下声称的标识可由任一消耗单元恢复；一般不能 | `MSafe` |
| DA | `DAMux.msafe_iff` | `MSafe E ⇔ NoBV (beta E)`：与 SD 的边界定义相连 | 无（重构，不是独立证据，见 DA37） |
| DA | `DAMux.evsafe_msafe` | 位置身份 `EvSafe` 是多路复用身份的保守特例 | `DTags`、`DRecv` |
| DA | `DAH1.ev_domain`、`evsafe_k3formula`、`evsafe_k3` | HTTP/1.1 配置的历史满足 `DTags`、`DRecv`；`EvSafe ⇔ K3Formula`，加 `InRange` 后 `⇔ SmugglingFree` | `UWF`、`DWF`（、`InRange`） |
| DA | `DAMuxH23.h2_msafe_nodup` | `MSafe (h2hist) ⇔ NoDup (map fst cms)` | `Routed`、各流初态为 `sin0`、`Committed` |
| DA | `DAH2Obs.obs_honest` | `Honest (h2hist)` | `Routed` |
| DA | `DAMuxH23.h3_msafe_nodup` | `MSafe (h3hist) ⇔ NoDup (map fst cms)` | `StructIntegrity (h3_w evs) (h3_r cms)` |
| DA | `DAH3Obs.h3_obs_exact` | `MSafe (h3hist) ⇔ MSafe (h3ahist) ∧ Honest (h3hist)` | 声称的标识序列相同 |
| DA | `DAMuxH23.h2_chain_msafe`、`h3_chain_msafe` | nginx HTTP/2、HTTP/3 链的可达状态 `MSafe` | `HReach`、`J3T` |
| SD | `SDObsInst.h2_front_commits_nodup`、`h3_front_commits_nodup` | 可达状态上提交的流 id 不重复 | `HReach`、`J3Reach` |
| SD | `H2Run.chain_h2_witness_corresp`、`SDGenericH3.h3_reach_witness` | 可达状态，提交 `[3; 1]`、`[4; 0]` | — |
| ES | `ESMuxMain.es190_mux` | 抽象多路复用执行中，每个已完成的提交恰好一个最终响应，未完成的没有；每次交付都给提交它的客户端 | `MInit`、有限执行 |
| ES | `ESMuxTermMain.es200` | 加上终止、GOAWAY 与处理证据 | `TInit` |
| ES | `ESE2EOnce.es_f01_streaming`、`es_f01_buffered`、`ESFinal.es_final` | 每条执行中每个流至多一次验证的最终交付 | 执行步骤定义；`E2EContracts` |

## PS122 共同身份观察

共同身份载体取 DA 的 `mhist`，不新定义：

- **HTTP/1.1：** 位置历史 `DAEvent.hist`。HTTP/1.1 的配置 `(cs, ce, me)` 经 `DAH1.ev` 成为位置历史，再经 `DAMux.emb` 成为 `mhist nat`。声称的标识由位置推出（`pclaim`）。
- **HTTP/2：** `DAMuxH23.h2hist`。发出的标识是看到的流 id，单元是帧下标，生产者是帧头中的流 id，接收是一次提交。
- **HTTP/3：** `DAMuxH23.h3hist`，单元是（块下标，偏移）。DA53 另有 `h3nhist`（只计产生字节的流）与 `h3ahist`（按归属记录）。

三种协议的身份实现不同：HTTP/1.1 用位置，HTTP/2、HTTP/3 用流 id。在同一个 `mhist` 上可以比较，前提是各自进入这个载体的条件成立：HTTP/1.1 需要 `DTags ∧ DRecv`，HTTP/2 需要 `Routed`，HTTP/3 需要 `StructIntegrity`。这与 PS-IV-A 的结论不矛盾。PS-IV-A 说流标识在共同消息观察上不可表达；本阶段的比较在 DA 的身份载体上进行，是 PS-F27 所说的「换用更细的共同载体」。

## PS123 身份性质分解

| 性质 | 形式 | 来源 |
| --- | --- | --- |
| 只声称已发出的标识 | `Issued` | DA |
| 归属正确 | `Honest`：接收消耗的每个单元都由它声称的标识产生 | DA |
| 身份唯一、提交至多一次 | `TokLinear`：没有标识被两次接收声称 | DA |
| 完整消息提交 | `CompleteRecv`：接收消耗它声称的标识产生的全部单元 | 本阶段（`PSIdent`） |
| 至少一次 | `AtLeastOnce`：每个发出的标识都被某次接收声称 | 本阶段 |
| 身份级恰好一次提交（Exactly-once identity commitment） | `ExactlyOnce := TokLinear ∧ AtLeastOnce` | 本阶段（PS-F32：只是给定历史上的身份性质） |
| 活性 | 执行最终做出提交或交付 | 未定义；`UNKNOWN`（PS-Open-16） |

关系：

- `MSafe ⇔ Issued ∧ Honest ∧ TokLinear`（`msafe_three`）。
- `msafe_exact_footprint`：`MSafe ∧ CompleteRecv` 时，接收消耗的单元恰好是它声称的流的全部单元。
- `msafe_exactly_once`：`MSafe ∧ AtLeastOnce ⇒ ExactlyOnce`。
- 互不替代：
  - `msafe_not_delivery`：发出而从未提交的流，`MSafe` 成立而 `AtLeastOnce` 不成立；
  - `msafe_not_complete`：只消耗了一部分单元的提交，`MSafe` 成立而 `CompleteRecv` 不成立；
  - `once_complete_not_msafe`：`ExactlyOnce ∧ CompleteRecv ∧ Issued` 成立而 `MSafe` 不成立（消耗了不属于该流的单元）。

这三条是抽象历史上的反例，用来说明性质之间不能互推，不是攻击实例。

`NoDup` 的位置：在 HTTP/2、HTTP/3 上，`MSafe ⇔ NoDup` 依赖路由或结构完整性前提。`NoDup` 本身只是 `TokLinear` 的表现形式，不是全部请求完整性。

## PS124 HTTP/1.1 身份连接

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `PSIdent.h1_ident_k3` | `MSafe (emb (ev cs ce me)) ⇔ K3Formula cs ce me` | `UWF cs hs`、`DWF ce me gs` |
| `PSIdent.h1_ident` | `MSafe (emb (ev cs ce me)) ⇔ SmugglingFree cs ce me` | 另加 `InRange cs me` |

证明组合了 `DAH1.ev_domain`（得到 `DTags`、`DRecv`）、`DAMux.evsafe_msafe` 与 `DAH1.evsafe_k3formula`/`evsafe_k3`。于是 HTTP/1.1 的多路复用身份安全恰好是 SD 的 K3 条件。`InRange` 的必要性见 `DAH1.k3_needs_inrange`。HTTP/1.1 的配置来自执行的方向见 DA22：`SDSynObs.exec_refexact` 说明执行的配置良构；反方向（每个良构配置都由执行产生）不主张。

## PS125 HTTP/2 身份连接

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `PSIdent.h2_ident` | `Honest (h2hist …)`，且 `MSafe (h2hist …) ⇔ NoDup (map fst cms)` | `Routed step view`；每个流初态 `view init s = sin0`；`Committed init step view fr cms` |
| `PSIdent.h2_claim_is_sid` | 提交消耗的每个帧，其帧头流 id 就是提交声称的流（`h2prod fr k = Some s`） | `Routed step view` |

在路由的读方上，归属正确不需要额外条件；剩下的身份条件只有「没有流被提交两次」。

## PS126 HTTP/3 身份连接

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `DAMuxH23.h3_msafe_nodup`（引用） | `MSafe (h3hist evs cms) ⇔ NoDup (map fst cms)` | `StructIntegrity (h3_w evs) (h3_r cms)` |
| `PSIdent.h3_ident_obs` | `NoDup (map fst cms) ⇔ MSafe (h3ahist evs cks) ∧ Honest (h3hist evs cms)` | 同上，且 `map fst cms = map fst cks` |

`h3_ident_obs` 说明：在结构完整性下，提交的流 id 不重复，等价于按归属记录的历史安全，加上提交观察诚实。DA53–DA54 的区别保留：「看到的流」与「产生字节的流」不同（`DAH3Obs.seen_not_produced`）。

## PS127 连接级可实现性

PS-F25 指出，PS-IV-A 的 `RealS` 只约束消息可接受，流 id 与消息自由组合。本阶段在模型化链的可达执行上给出连接级结论：

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `PSIdent.h2_reach_ident` | 提交的流 id 不重复；存在提交记录 `cms`，`map fst cms = h_cm S`，`MSafe`，并且声称的流可由提交消耗的任一帧恢复 | `HReach …`（nginx HTTP/2 链，函数模型） |
| `PSIdent.h3_reach_ident` | `MSafe (h3hist evs (combine (t_cm (j_h3 S)) lt))`，声称的流可由任一消耗单元恢复 | `J3T …`（nginx HTTP/3 链） |

对比如下：

- 在 PS-IV-A 的扩展载体上，流标识不能由消息内容表达（`h2_stream_unrep`）。
- 在可达执行上，流标识可以由消耗的帧或单元表达（`claim_from_unit`）。

所以（PS-F31）：在已有可达执行模型中，消耗单元能够确定其对应的声明身份。仅凭共同消息内容是否能够在该可达集合上恢复流身份，仍为 `UNKNOWN`（PS-Open-19）。已有不可表达性结论（`h2_stream_unrep`）适用于消息可接受性扩展载体：那里流 id 与消息自由组合。按 PS-II-C 的 `PSRealize.restrict_gains`，把载体限制到可达执行可能让原来不可表达的性质变得可表达，所以扩展载体上的否定结论不能搬到可达集合上。

这些结论属于 S5（nginx 函数模型的执行）。RFC 级执行（S3）只有前提化的等价（PS125、PS126），没有对所有符合 RFC 的执行的可达性结论。

## PS128 提交与交付

| 性质 | HTTP/1.1 | HTTP/2 | HTTP/3 | 依据 |
| --- | --- | --- | --- | --- |
| 至多一次（提交） | `TokLinear`，由 `h1_ident` 的 `MSafe` 给出 | `NoDup (h_cm S)`（可达）；`MSafe ⇔ NoDup`（前提化） | `NoDup (t_cm …)`（可达） | PS124–PS127 |
| 至多一次（最终交付） | ES 的 HTTP/1.1 生命周期：`ESLife.final_unique` | `ESE2EOnce.es_f01_*`、`ESFinal.es_final`（ES 的 HTTP/2 前端模型） | `UNKNOWN`（ES 未覆盖 HTTP/3） | ES-FINAL |
| 已完成提交恰好一个最终响应（ES 生命周期交付） | ES 生命周期中完成即有最终响应 | `es190_mux` (3)：完成的提交恰好一个最终响应，未完成的没有 | `UNKNOWN` | ES190 |
| 身份级恰好一次提交（`ExactlyOnce`） | `UNKNOWN`（缺 `AtLeastOnce`） | `UNKNOWN`（缺 `AtLeastOnce`） | `UNKNOWN`（缺 `AtLeastOnce`） | `msafe_exactly_once`：`MSafe ∧ AtLeastOnce ⇒ ExactlyOnce`；三种协议上 `MSafe` 已有前提化或可达结论，`AtLeastOnce` 未证 |
| 至少一次（所有请求） | `UNKNOWN` | `UNKNOWN` | `UNKNOWN` | 抽象历史上 `msafe_not_delivery` 说明它不由身份安全推出 |
| 活性 | `UNKNOWN` | `UNKNOWN` | `UNKNOWN` | ES 范围外；PS-Open-16 |

「至多一次」是安全性质，「至少一次」与活性是进展性质。未证明送达不表示身份安全被证伪（PS-F19）。

术语（PS-F32）：`ExactlyOnce` 称为「身份级恰好一次提交（Exactly-once identity commitment）」。它只说在给定历史上每个发出的标识恰好被一次接收声称；`AtLeastOnce` 是给定历史上的覆盖性质，不是进展性质。`ExactlyOnce` 不包含 `Honest`、`CompleteRecv`、`Issued`，不包含最终响应交付，也不包含活性。ES-FINAL 的生命周期交付保证（`es190_mux`、`final_unique`、`es_f01_*`）说的是最终响应，与它是不同的性质，两者之间没有建立蕴含。

## PS129 非空连接执行

| 定理 | 实例 |
| --- | --- |
| `PSIdent.h1_ident_nonempty` | 配置 `cs = [2]`、`ce = [2]`、`me = [2]`：良构，有一次接收，`MSafe` |
| `PSIdent.h2_ident_nonempty` | `H2Run` 的可达状态，提交 `[3; 1]`，`MSafe` |
| `PSIdent.h3_ident_nonempty` | `SDGenericH3.h3_reach_witness` 的可达状态，提交 `[4; 0]`，`MSafe` |

## PS130 第三版跨协议矩阵

每个已证单元格写明定理与前提。S3 是协议执行语义上的前提化结论，S5 是 nginx 函数模型链的可达执行。

| 性质 | HTTP/1.1 | HTTP/2 | HTTP/3 |
| --- | --- | --- | --- |
| 共同事件表示 | `DAMux.emb (DAH1.ev …)`；需 `UWF`、`DWF`（给出 `DTags`、`DRecv`） | `h2hist`；需 `Routed` | `h3hist`（看到的流）、`h3nhist`（产生字节的流）、`h3ahist`（归属） |
| 消息归属正确（`Honest`） | 包含在 `MSafe ⇔ K3Formula` 中（S3，`h1_ident_k3`） | 已证（S3）：`Routed ⇒ Honest`（`h2_ident`） | 与身份唯一合在一起（S3，`h3_ident_obs`）；可达（S5）：`h3_reach_ident` |
| 身份唯一（`TokLinear`） | 包含在 `MSafe` 中 | 已证（S3）：`MSafe ⇔ NoDup`；可达（S5）：`NoDup (h_cm S)` | 已证（S3）：`MSafe ⇔ NoDup`（`StructIntegrity`）；可达（S5）：`h3_chain_msafe` |
| 提交至多一次 | 同上 | 同上 | 同上 |
| 完整消息提交（`CompleteRecv`） | `UNKNOWN`（`MSafe` 不含此项，`msafe_not_complete`） | `UNKNOWN` | `UNKNOWN` |
| 至多一次最终交付 | ES 生命周期（`final_unique`） | ES-F01（`es_f01_*`） | `UNKNOWN` |
| 所有请求最终交付 | `UNKNOWN` | `UNKNOWN` | `UNKNOWN` |
| 身份级恰好一次提交（`ExactlyOnce`，PS-F32） | `UNKNOWN` | `UNKNOWN` | `UNKNOWN` |
| 消耗单元确定声明身份 | — | 可达（S5）：`h2_reach_ident` | 可达（S5）：`h3_reach_ident` |
| 仅凭共同消息内容在可达集合上恢复流身份 | — | `UNKNOWN`（PS-Open-19，PS-F31） | `UNKNOWN`（PS-Open-19） |
| 非空 | `h1_ident_nonempty` | `h2_ident_nonempty` | `h3_ident_nonempty` |

各单元格依赖的局部合同：

- HTTP/1.1：配置良构 `UWF`、`DWF`，以及 `InRange`（连到 `SmugglingFree` 时）。
- HTTP/2：读方路由 `Routed`、初态、`Committed`。
- HTTP/3：`StructIntegrity`、提交标识序列一致。
- 可达性结论：nginx 链的 `HReach`、`J3T`。
- HPACK/QPACK 的完整状态精化：外部义务。

比较结论：

- 三种协议在 DA 的身份载体上都有「身份安全 ⇔ 提交标识不重复（或 K3 条件）」形式的前提化结论，前提各不相同（`DTags ∧ DRecv`、`Routed`、`StructIntegrity`）。这些前提之间没有建立蕴含关系，所以协议之间不排序。
- 完整消息提交与所有请求最终交付在三种协议上都是 `UNKNOWN`，并且它们不能由身份安全推出。
- HTTP/1.1 的身份由位置决定，HTTP/2、HTTP/3 的身份由流 id 决定。DA32 说明两者在 `DTags ∧ DRecv` 之外互不蕴含（`DAMux.mux_safe_not_positional`、`positional_safe_not_mux`）。

本阶段的结论都是模型内的正面保证与独立性说明，不构成攻击，也不针对任何真实部署。
