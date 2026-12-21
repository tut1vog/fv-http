# PS-IV-D1：协议翻译保证（PS131–PS140）

PS-IV-A 到 PS-IV-C 比较的是三种协议各自的接收方。PS-IV-D1 研究跨协议翻译：HTTP/2、HTTP/3 的消息经翻译器写成 HTTP/1.1 字节，再由后端读方解析。结构写成

```
M_s  --T-->  B_t  --R_t-->  M_t
```

保证的形式是

```
Valid_s(m) ∧ Contract_T(m) ∧ Accept_t(T(m) ++ y, m', rest)  ⇒  rest = y ∧ R(m, m')
```

其中源协议的有效性 `Valid_s`、翻译器的输入域 `Contract_T`、目标读方 `R_t`、翻译后连接上紧跟的剩余字节 `y` 都是显式参数。保证不要求逐字段相等，只要求关系 `R`；本阶段逐项登记 `R` 中哪些成分相等、哪些由配置改写、哪些只在规范化后一致。

本阶段遵守以下约束：

- 不修改已冻结的 SD、DA、IL、EV、ES、INV、PS-II、PS-III 定义；只在新文件中推进。
- 复用已有定理：`DowngradeAgree.from_data_reads_one`、`trans_agree_h2`/`h3`、`route_agree_h2`/`h3`、`PSCross.downgrade_cobs`、`h3_sub_h2`、`PSCompose.integ_comp`。
- 边界、内容、语义、身份四种完整性分开评价。
- 不把翻译函数的确定性当作协议的确定性：翻译器是一个固定的函数，它的确定性不说明源协议或目标协议的任何性质。
- 不增加攻击实例。

| 文件 | 内容 |
| --- | --- |
| `theories/PSTrans.v`（新） | PS132–PS140：翻译保证的形式 `TGuar` 与可实现性 `TReal`；按关系合取逐项评价；HTTP/2、HTTP/3 到 HTTP/1.1 的边界与内容保证；目标转换；Host 字段；连接上的位置身份对应与源映射；翻译跳与下游的组合；非空实例 |

计数（`scripts/check-ps.sh` 的规则）：`PSTrans` <!-- ps-count: PSTrans = 23 --> 23 条，本阶段新增 23 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream PSCross PSFrame PSSplit PSIdent PSTrans = 538 --> 538 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数，不用函数外延性。PS-II、PS-III 的冻结清单不变。

## PS-F31、PS-F32 修正

**PS-F31（PS127 后半句）。** [`ps-v13.md`](ps-v13.md) PS127 的结论改为：在已有可达执行模型中，消耗单元能够确定其对应的声明身份。仅凭共同消息内容是否能够在该可达集合上恢复流身份，仍为 `UNKNOWN`。已有不可表达性结论适用于消息可接受性扩展载体。原因：按 PS-II-C 的 `PSRealize.restrict_gains`，把载体限制到可达执行可能让原来不可表达的性质变得可表达，所以 `h2_stream_unrep` 不能搬到可达集合上。该问题登记为 PS-Open-19，不阻塞 PS-IV-D。PS130 矩阵把原来的「身份可由消耗单元恢复」一行改为「消耗单元确定声明身份」，另加「仅凭共同消息内容在可达集合上恢复流身份」一行，记为 `UNKNOWN`。入口片段同步修改。

**PS-F32（恰好一次的名称）。** `PSIdent.ExactlyOnce := TokLinear ∧ AtLeastOnce` 改称「身份级恰好一次提交（Exactly-once identity commitment）」。它是给定历史上的身份性质，`AtLeastOnce` 是给定历史上的覆盖性质；它不包含 `Honest`、`CompleteRecv`、`Issued`、最终响应交付或活性。PS128 把 ES190 那一行改称「已完成提交恰好一个最终响应（ES 生命周期交付）」，另加 `ExactlyOnce` 一行（三种协议都为 `UNKNOWN`，因为 `AtLeastOnce` 未证）。PS130 矩阵、`PSIdent.v` 的定义注释、`docs/structure.md` 与入口片段同步修改；定义与定理陈述不变。

## PS131 已有翻译定理盘点

「层」沿用 PS102 的证据层。H2Trans 的翻译器是由 `Downgrade` 目录配置点（目标形式、路径重编码、Trailer、分帧、连接字段、TE）参数化的整条消息翻译器，归入 S4（多组件组合）；nginx 链的翻译归入 S5。

| 定理 | 结论 | 域与前提 | 层 |
| --- | --- | --- | --- |
| `DowngradeAgree.from_data_reads_one` | 对任意后端 profile `b` 与任意后续字节 `y`：`spec b (serialize t q ++ y) = OAccept r y c`，且 `req_sim (h1_req t q) r` | `tp_body t = BfClFromData`；`h1_ok t q = true`；对源消息不要求来自 `accept` | S4 |
| `DowngradeAgree.tagree_on_clean`、`tagree_h3_on_clean` | 单消息查询 `agrees1` 为真 | 同上，且 `accept`（或 `h3_accept`）接受 | S4 |
| `DowngradeAgree.trans_agree_h2`、`trans_agree_h3` | 整条连接：`Forall2 req_sim` 于前端应转发的请求与后端读到的请求 | `d_front d` 的分帧配置为 `BfClFromData`；转发的流满足 `fwd_ok`（`h1_ok` 且持久连接） | S4 |
| `DowngradeAgree.trans_agree_h2_exact` | 方法、目标、内容列表相等 | 同上 | S4 |
| `DowngradeAgree.route_agree_h2`、`route_agree_h3` | `RouteAgree … req_target` | 同上 | S4 |
| `PSCross.downgrade_cobs` | 共同观察：方法、`target t q`、内容；目标保持 `:path` 时共同观察相等 | `BfClFromData`、`h1_ok` | S4 |
| `DowngradeAgree.up_translate_accepted` | 响应方向：HTTP/1.1 响应翻译后被 HTTP/2 消息层接受 | 见原文 | S4 |
| `SDTransH23.h2_h1_translation`、`h3_h1_translation` | nginx 链一次可达运行上：两跳结构完整、`TransSource`、`TransInj`、`E2EOrigin`、`E2EExclusive`、`SemFull`、`LifeSafe` | `ReachH …`、`rt_ok`、后端 `Exec`、链自身前提 | S5 |
| `H2Chain.h2_chain_corresp`、`H2Run.chain_h2_witness_corresp` | nginx HTTP/2 链的提交、日志与写出逐项对应；非空 | `HReach`、`rt_ok` | S5 |
| `H2Stream.ex_progressive_smuggles`（引用） | 逐步转发（`ClProgressive`）时内容可能落在请求之外 | 不在本阶段的域内 | S4 |

本阶段新增的是：把这些结论写成同一个保证形式，按四种完整性拆开，补上目标转换、Host 字段、源映射与下游组合。

## PS132 观察关系

| 观察 | 对象 | 定义 |
| --- | --- | --- |
| 源消息 `M_s` | `H2Msg.h2req`（方法、scheme、`:authority`、`:path`、字段、内容、Trailer） | HTTP/2 由 `accept`、HTTP/3 由 `H3Msg.h3_accept` 产生 |
| 翻译结果 `B_t` | 字节 | `H2Trans.serialize t q`；在 `BfClFromData` 下等于 `ser_sp (h1_req t q)`（`DowngradeAgree.serialize_from_data`） |
| 目标解析 `M_t` | `(request, rest)` | `PSTrans.rd_h1 b`：`PSCross.h1_read b` 去掉 close 标志 |
| 关系 `R` | `RelH2 t q r := req_sim (h1_req t q) r` | `req_sim`：方法、目标、版本、内容相等，字段与 Trailer 按 `fs_sim`（名字相等、值 `sq` 后相等） |

保证与可实现性：

- `TGuar Dom T Rd R`：对域内的每个 `m`、每个后续字节 `y`，目标读方若接受 `T m ++ y` 得到 `(m', rest)`，则 `rest = y ∧ R m m'`。这是充分条件形式，读方拒绝时保证空真。
- `TReal Dom T Rd`：域内的每个 `m` 与 `y`，目标读方都接受并停在 `y`。它排除空真。

## PS133 性质分类

`PSTrans.tguar_conj`：对关系的合取，保证成立当且仅当对每个合取项分别成立。所以四种完整性可以分开证明、分开登记，合起来不损失也不增加内容。`tguar_dom`：缩小输入域保持保证。

| 类 | 形式 | 本阶段的结论 |
| --- | --- | --- |
| 边界完整 | `rest = y` | HTTP/2、HTTP/3 到 HTTP/1.1 已证（PS134、PS135） |
| 内容完整 | 方法、内容相等 | 已证 |
| 语义：目标 | `req_target r = target t q`；与 `:path` 相等只在特定配置下 | PS136 |
| 语义：字段策略 | Host 值来源与唯一性 | PS137（`:authority` 存在时） |
| 身份对应 | 后端第 `k` 个请求对应哪条源流 | PS138（位置身份与源映射） |

## PS134 HTTP/2 到 HTTP/1.1

| 定理 | 结论 | 域与前提 |
| --- | --- | --- |
| `PSTrans.h2_h1_guar` | `TGuar (DomH2 t) (serialize t) (rd_h1 b) (RelH2 t)` | `tp_body t = BfClFromData`；对任意后端 profile `b` |
| `PSTrans.h2_h1_real` | `TReal (DomH2 t) (serialize t) (rd_h1 b)` | 同上 |
| `PSTrans.h2_h1_content` | `rest = y`；方法、内容与源相等；`req_target r = target t q`；版本 1.1；没有 Trailer 段；`fs_sim (h1_fields t q) (req_fields r)` | 同上，且后端接受 |

`DomH2 t q := h1_ok t q = true` 是翻译器合同：HTTP/1.1 渲染落在严格文法内，翻译器对域外消息自己作答而不转发（`DowngradeAgree` 的检查翻译器）。保证对后端 profile 没有任何要求：这是 `from_data_reads_one` 的内容，本阶段只把它放进统一形式。

关系 `R` 的逐项登记：

| 成分 | 关系 | 来源 |
| --- | --- | --- |
| 方法 | 相等 | 源协议 |
| 内容 | 相等 | 源协议；`Content-Length` 由 DATA 长度计算（`BfClFromData`） |
| 目标 | 等于 `target t q`，由目标形式与路径重编码配置决定 | 翻译器配置（PS136） |
| 版本 | 固定为 1.1 | 翻译器 |
| 字段 | 名字相等，值在 `sq` 后相等 | 规范化后一致 |
| Host | `:authority` 存在时恰好一个值，`sq` 后等于 `:authority` | 翻译器（PS137） |
| Trailer | 后端没有 Trailer 段；按配置丢弃或并入首部 | 翻译器配置 |
| 连接字段 | 由 `tp_conn` 决定 | 翻译器配置 |

## PS135 HTTP/3 到 HTTP/1.1

`PSTrans.h3_h1_guar`：源域取 HTTP/3 可接受的消息（`RealH3 q`：存在 profile 与输入使 `h3_read` 接受 `q`）且 `DomH2 t q`，保证 `rest = y ∧ RealH2 q ∧ RelH2 t q r`。证明用 `PSCross.h3_sub_h2`：HTTP/3 接受的消息也被 HTTP/2 以相同结果接受，翻译器与目标读方相同。

这不说明 HTTP/3 的翻译比 HTTP/2 更安全或更不安全。两者共用同一个翻译器合同，区别只在源域：HTTP/3 的源域是 HTTP/2 源域的子集（PS-F26：接受集合的包含不是安全序）。QPACK 的完整状态精化仍是外部义务，`RealH3` 只说明消息层可接受。

## PS136 路由与目标

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `PSTrans.target_origin_verbatim` | `target t q = q_path q` | `tp_target t = TfOrigin`、`tp_path t = RVerbatim` |
| `PSTrans.target_checked_vchar` | `target t q = q_path q` | `TfOrigin`，`:path` 全是非空格可见字符（任意重编码配置） |
| `PSTrans.target_absolute_differs` | 严格 profile 接受的 `fl_get`，在绝对形式翻译器 `t_abs` 的域内，`target ≠ :path` | 见证 |
| `PSTrans.sp_path_contract` | 宽松 profile 接受的含空格 `:path`：原样翻译器 `t_base` 的域外（翻译器拒绝），检查翻译器 `t_chk` 的域内且改写目标 | 见证 |
| `DowngradeAgree.route_agree_h2`/`h3`（引用） | 连接上的路由目标一致 | `BfClFromData` |

所以目标保持是两件事：

- 路由一致：后端读到的目标就是翻译器写出的 `target t q`。这在 `BfClFromData` 下对任意后端 profile 成立。
- 与原始 `:path` 相等：只在原点形式且路径不被改写时成立；绝对形式与路径重编码是配置决定的改写。

`sp_path_contract` 说明路径重编码属于翻译器合同的一部分：同一个源消息，在一个配置下不在域内，在另一个配置下在域内但目标被改写。这是模型中的配置对比，不是攻击实例。

## PS137 翻译后的字段策略

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `PSTrans.h1_host_single` | `field_values s_host (req_fields (h1_req t q)) = [a]` | `DomH2 t q`，`q_authority q = Some a` |
| `PSTrans.fs_sim_values` | `fs_sim` 下按名字取出的值逐项 `sq` 相等 | — |
| `PSTrans.h2_h1_host` | 后端读到恰好一个 Host 值 `v`，`sq v = sq a` | `BfClFromData`、`DomH2`、`:authority = a`、后端接受 |

`field_values` 按小写后的名字比较，所以「恰好一个」对大小写不同的 Host 名字也成立。证明的两个来源要分开：Host 来自 `:authority` 是翻译器的写法（`host_fields_of` 放在首位，RFC 9113 §8.3.1）；只有一个 Host 是翻译器合同 `h1_ok` 里的 `host_ok 1` 给出的。

与 PS-III-C 的关系：PS-III-C1 的字段保持合同分为原样、规范化、配置重写、不保证四类。按这一分类，`:authority` 到 Host 是「规范化」（`sq` 后相等）；连接字段、版本、Trailer 的处理是「配置重写」；`:authority` 缺失时 Host 值的来源本阶段不处理（PS-Open-21）。PS-III-C 的 `PSH1Field.field_policy` 是 `qwrite` 中继链上的定理，翻译器的写出不是 `qwrite`，两者的对接未建立（PS139）。

## PS138 身份对应

HTTP/1.1 后端连接上没有流标识，身份是位置。本阶段在整条连接上给出位置对应与源映射：

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `PSTrans.fwd_src_sound` | `fwd_src` 的长度等于转发的流数；第 `k` 个转发消息来自连接中的第 `j` 条流，且就是该流被接受的结果 | 任意接受器、任意翻译器配置 |
| `PSTrans.fwd_src_sorted` | `fwd_src` 严格递增：没有一条流对应两个后端请求，顺序保持 | 同上 |
| `PSTrans.h2_h1_positional` | 后端请求数等于转发的流数；后端第 `k` 个请求与第 `k` 个转发流满足 `RelH2` | `d_front d` 的分帧配置为 `BfClFromData` |

合起来：后端第 `k` 个请求对应源连接中第 `fwd_src k` 条流，这一对应是单射且保序的，内容满足 `RelH2`。这是 SD 的 `TransSource`、`TransInj` 在翻译器模型中的位置形式；SD 在 nginx 链可达运行上的完整陈述是 `SDTransH23.h2_h1_translation`、`h3_h1_translation`（S5）。

边界：

- 流 id 不进入翻译结果（`fconn` 只保存流的顺序，`h1_req` 不读流 id）。所以后端能恢复的是位置，不是 HTTP/2 流 id；把位置连回流 id 需要前端的流顺序记录。
- 翻译器模型与 DA 的 `mhist` 之间的桥（把后端连接写成 DA 的 HTTP/1.1 历史，从而套用 `PSIdent.h1_ident`）未建立（PS-Open-20）。
- 本阶段的身份对应在一条后端连接上，假设前端按顺序串行写出；多条后端连接、连接复用与响应配对不在范围内。

## PS139 翻译与下游的组合

| 定理 | 结论 | 前提 |
| --- | --- | --- |
| `PSTrans.trans_hop_integ` | 翻译跳 `trans_hop b t`（翻译并串接，再由 `b` 读成请求流）满足 `PSCompose.Integ (FwdW t) (fun r q => RelH2 t q r)` | `BfClFromData` |
| `PSTrans.trans_hop_complete` | 写出类内完整交付：输出长度等于输入长度 | 同上 |
| `PSTrans.trans_then` | 翻译跳接任意下游跳 `h2`：组合满足 `Integ (FwdW t) (comp R2 RelH2)` | `BfClFromData`；下游写出类 `W2` 包含每个转发消息的后端读结果；下游 `Integ W2 R2 h2` |

`trans_then` 是 `PSCompose.integ_comp` 的实例，`Outputs` 前提由 `RelH2` 推出（「`W2` 包含每个 `RelH2` 像」是要检查的条件）。由于翻译跳在写出类内完整交付，它满足 PS-III-D2 完整交付结论（`PSStream.complete_iff`）所需的长度条件（这一实例化本阶段没有单独陈述）；与下游组合后是否完整交付取决于下游（PS-Open-17）。

未建立：翻译跳的输出是 `request`，PS-III-B 的中继链输入是 `qwrite`；两者之间的转换与 `PSH1Chain.http_chain_integrity` 的直接拼接没有做。

## PS140 翻译保证矩阵

每个单元格写明结论的来源：源协议（Src）、翻译器合同（Tr）、目标读方（Rd）、组合执行（Ex），以及缺失的实现或部署证据（Gap）。

| 性质 | HTTP/2 → HTTP/1.1 | HTTP/3 → HTTP/1.1 | 来源 | 层 | 缺口 |
| --- | --- | --- | --- | --- | --- |
| 边界完整（`rest = y`） | 已证：`h2_h1_guar`、`h2_h1_real` | 已证：`h3_h1_guar` | Tr（`BfClFromData`、`h1_ok`）；Rd 不需要任何条件 | S4 | `BfClVerbatim`、`BfChunked`、逐步转发（`ClProgressive`）不在域内：`UNKNOWN` |
| 内容（方法、内容） | 已证：`h2_h1_content` | 已证（同一关系） | Src + Tr | S4 | — |
| 目标：路由一致 | 已证：`h2_h1_content`、`route_agree_h2` | 已证：`route_agree_h3` | Tr | S4 | — |
| 目标：等于 `:path` | 条件成立：`target_origin_verbatim`、`target_checked_vchar`；一般不成立：`target_absolute_differs` | 同左 | Tr 配置 | S4 | 后端对绝对形式与百分号编码的解释属于应用语义：`OUT_OF_SCOPE` |
| 字段：Host | 已证（`:authority` 存在）：`h2_h1_host` | 已证（源域更小，同一定理） | Tr（写法 + `host_ok`）；值只在 `sq` 后一致 | S4 | `:authority` 缺失：`UNKNOWN`（PS-Open-21） |
| 字段：其他 | 只有 `fs_sim`：名字相等、值 `sq` 后相等 | 同左 | Tr | S4 | 逐字段策略：`UNKNOWN` |
| 身份：位置对应 | 已证：`h2_h1_positional`、`fwd_src_sound`、`fwd_src_sorted` | 已证（接受器参数化） | Tr + Ex（单条后端连接，串行写出） | S4 | 流 id 不进入后端：后端只能恢复位置；DA 桥：PS-Open-20 |
| 身份：可达运行 | S5：`SDTransH23.h2_h1_translation` | S5：`h3_h1_translation` | Ex（nginx 链） | S5 | 其他实现：`UNKNOWN` |
| 组合 | 已证：`trans_then`（`integ_comp` 实例） | 同左 | Ex | S4 | 与 `qwrite` 中继链的拼接未建立 |
| 完整交付 | 写出类内已证：`trans_hop_complete` | 同左 | Tr + Rd | S4 | 下游与活性：`UNKNOWN`（PS-Open-16、17） |
| 响应方向 | `up_translate_accepted`（引用） | — | Tr | S4 | 不在本阶段的评价内 |
| 非空 | `h2_h1_nonempty` | `PSClaims.h3_h1_nonempty`（PS-F33：独立的 HTTP/3 输入，见 [`ps-v15.md`](ps-v15.md)） | — | S4 | — |

对 K15 的含义（不做最终评价，留给 PS-IV-E）：

- 在整条消息翻译器（`BfClFromData`）、翻译器合同 `h1_ok` 与串行写出的前提下，HTTP/2、HTTP/3 到 HTTP/1.1 的翻译对任意后端 profile 都保持边界与内容。这些结论的来源是翻译器合同，不是源协议本身。
- 「降级引入第四种长度表示」所指的情形（逐步转发、原样复制 `content-length`）在本阶段的域外；已有模型见证 `H2Stream.ex_progressive_smuggles` 只被引用，不扩展。
- 翻译保证能否成立依赖翻译器配置及其合同。现有结果不足以建立不同协议部署之间的总体风险排序（PS-F34）：配置相关的条件保证与总体风险比较之间仍有证明距离。

## 开放问题

| 编号 | 问题 | 状态 |
| --- | --- | --- |
| PS-Open-19 | 仅凭共同消息内容能否在可达执行集合上恢复流身份（PS-F31） | 开放，不阻塞 PS-IV-D |
| PS-Open-20 | 翻译器模型的后端连接与 DA `mhist` 的桥（套用 `PSIdent.h1_ident`） | 开放 |
| PS-Open-21 | `:authority` 缺失时翻译后 Host 的来源与唯一性 | 开放 |

本阶段的结论都是模型内的条件保证，不构成攻击，也不针对任何真实部署。
