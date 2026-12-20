# PS-III-A：局部保证与系统保证（PS41–PS50，PS-F11、PS-F12）

> **PS-III-B 更正。** PS-F13：必要条件是受限版本 `KeepsOn W P P' R`，不是不受限的 `Keeps`；已在 `PSCompose.v` 中新增 `KeepsOn`，`keeps_iff_all_hops` 的右端改为 `KeepsOn W`。PS-F14：凡写「需要」「不能省」之处，已证的都是充分条件或「去掉后一般定理不成立」的见证，不是对每个安全系统的必要性。下文已按此改写，详见 [`ps-v6.md`](ps-v6.md)。

PS-III 研究协议安全保证的系统组合：当各个 HTTP 组件分别具有某项安全保证时，在什么条件下整个系统继承这项保证。PS-III-A 不扩展协议行为模型，也不追求新增大量定理；它盘点已有的组合定理，把局部保证与系统保证分类，给出两者之间已证、已否定与未证明的关系，并据此评价 K09、K17 中有形式化基础的防御主张。

新增的 Rocq 文件只补缺少的连接定理：

| 文件 | 内容 |
| --- | --- |
| `theories/PSCompose.v` | 与协议无关的组合词汇：跳 `hop`、按关系的前缀 `PrefixR`、系统保证 `Integ`、策略保持 `PolicyPres` 与接口条件 `Keeps`；单跳的充分与必要条件；多跳组合与反例；防御合同的组合与反例。关系复合复用 `IPCompose.comp` |
| `theories/PSH1Compose.v` | 把 `Refine.NoSmuggle`、`Refine.compose`、`TwoHop.pair_hosts`、`TwoHop.validation_each_safe` 写成上述词汇下的实例，不新增协议行为 |

计数（按 `scripts/check-ps.sh` 的规则：`theories/PS*.v` 中以 `Theorem`、`Lemma`、`Corollary` 开头的声明）：PSCompose 23、PSH1Compose 9，本阶段新增 32；PS 累计 247。PS-III-B 的 PS-F13 在 `PSCompose.v` 中增加 5 条（`KeepsOn` 及相关结果，见 [`ps-v6.md`](ps-v6.md)），这两个文件现在共 <!-- ps-count: PSCompose PSH1Compose = 37 --> 37 条；到这两个文件为止的累计现为 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose = 252 --> 252 条。全部在全局上下文下闭合（`Print Assumptions`），没有 `Admitted`、公理或参数。PS-II 的冻结定义与陈述没有改动（`scripts/ps-freeze.py --check`）。

## PS-II 表述修正

- **PS-F11（K03、K18 的结论范围）。** 已证的是 `RfcReader(P) ∧ RfcReader(Q) ⇒ CoAcceptUnique(P, Q)`：两个读方**处理同一输入**，按 `CoAcceptUnique` 的观察关系比较。`docs/ps-ii.md` 第 3 节原来把它延伸到现实系统（「现实歧义需要至少一方不符合 `Allowed`」「前端读法必须不符合 `Allowed`」）。转发、重新编码与多组件组合下，后端读的是前端写出的字节，不是原始输入，这条定理不适用。K03、K18 中涉及这些情形的部分改为 `UNKNOWN`，由本阶段的组合定理评价（见 PS44 的 L1 行与 PS49）。已改：`docs/ps-ii.md` 第 3 节 K03、K18，`docs/ps-v1.md` K03、K18 行加注，`docs/ps-v2.md` PS20 表。
- **PS-F12（冻结结论中的 Expect 保证）。** `docs/ps-ii.md` 第 5 节第 3 点原来写「按原文 #82，Expect 保证不是内在的」。改为：在自由上下文及当前三条义务构成的形式模型中，采用 R82 后，无法获得原有的内在保证；对于可实现的协议执行及完整 RFC 义务集合，结论仍为 `UNKNOWN`。这与 PS39、PS40 已修正的结论一致。同一表述在 `docs/ps-ii.md` 第 1 节、`docs/ps-v4.md` PS40 表、`docs/theorems.md` 与 README 中一并限定。这两项都只改文档，PS-II 的冻结定义与陈述不变。

## PS41 既有组合定理盘点

下表按模块列出已有的组合、迁移与端到端定理。「局部前提」是每个组件各自要满足的条件，「系统结论」是整体得到的性质。

| 模块 | 定理 | 局部前提 | 系统结论 | 证据范围 |
| --- | --- | --- | --- | --- |
| 主线 | `Refine.compose`、`Refine.gamma_antitone`、`Refine.under_approx_front_unsound` | 前端写出类 `F ⊆ W`；后端对 `W` 忠实（`gamma W be`） | 后端读出前端转发序列的前缀（`NoSmuggle`）；低估前端写出类不可靠 | 模型 |
| 主线 | `Pair.pair_ngx_ngx`、`pair_ngx_hap`、`pair_hap_ngx` | 前端写出满足 `ngx_front`/`hap_front` | 后端请求序列是转发序列的前缀 | 实现函数模型 |
| 主线 | `XSpec.h1_xsecure`（及 H2、H3）、`SFChain.h2_chain_store_forward` | Host 合法、分片拼回、后端忠实且前缀稳定 | 每个可达链状态安全 | 模型 |
| 主线 | `ImplSecure.impl_chain_secure`、`impl_no_smuggle`（`implementations/nginx/bridge/`） | 后端是 RFC 读者；`AllFwdable` | nginx 实现状态机上的链安全 | 实现模型（桥接定理见 `vst-link.md`） |
| TwoHop | `pair_hosts`、`validation_each_safe`、`routing_first_safe` | 写出满足 `qw_ok_ctl`；后端为 spec 读者或 nginx 读者 | 后端看到的 Host 是转发的 Host；逐条校验的 **Host 校验性质**保持 | 模型 + 实现函数模型 |
| TwoHop | `first_request_validation_bypass`、`hap_ngx_vh` | — | 只校验首条请求不够；字段视图不同使校验失配 | 模型见证（已有） |
| Waf | `waf_no_bypass`、`msn_no_bypass_*`、`partial_bypass`、`msn_set_cl_bypass` | WAF 看到全部字节（`full`）；后端对前端写出类忠实 | 后端读出 WAF 检查过的请求的前缀，且每条都通过规则；不满足前提时的已有见证 | 模型 + 实现函数模型 |
| BodyDev | `faithful_xspec` | 写出满足 `qw_xok d` | 带内容偏差的后端仍对该写出类忠实 | 模型 |
| SD | `SDCore.h1_smuggling_chain` | 每跳良构 | 链级走私 ⇔ 存在一跳违反 K3 | 抽象 H1 链模型 |
| SD | `SDTransChain.e2e_writer_exclusive` | 每跳写出排他 | 端到端写出排他 | 抽象模型 |
| IL | `ILCore.il_compose`、`compat_compose`、`ILSD.il_sd_safe` | 写出在 Weak IL 中，`WF B` | 族的每个接收方 `NoSmuggle`；IL 兼容推出 SD 安全 | 模型 |
| IP | `IPCompose.ip_exact_comp`、`ip_exact_comp_needs_agree`、`ipaccept_comp` | 两段各自精确，共享中间解释 | 精确保持在顺序组合下保持；中间读法不一致时每段正确而整体不正确 | 抽象模型 |
| IP | `IPXComp.xc_chain_sound`、`frm_chain_gap` | 逐跳 `Conforms` | 精确组合 ⇒ 组合规约，反向不成立（成帧缺口） | 模型 |
| ES | `ESPool.compose_provenance`、`ESPoolWitness.w_isolation` | `LocalBoundary ∧ Isolation ∧ LogOK` | 全局来源；逐连接安全推不出连接池安全 | 执行语义模型 |
| INV | `INVCompose.fwdsim_compose`、`proj_incompatible`、`INVChain.amo_comp_fails` | 局部模拟义务 | 模拟可复合；两条模拟分别存在不保证观察相容；中间层一对多时至多一次不组合 | 抽象模型 |
| PF | `PFTransfer.chain_transfer`、`comp_unproved_layer` | 每层覆盖与保持 | 多层迁移组合；中间一层缺少保持时失败 | 抽象模型 |
| ImplContract | `contract_weaken`、`bounded_compose`、`backend_contract` | 实现读法在合同之内 | 合同的弱化与组合；后端合同推出边界一致 | 模型 |
| PS | `PSDefs.coaccept_no_boundary_amb`、`PSH1Conform.h1_intrinsic_framing`、`PSConform.coagree_not_transitive` | 两读方符合 `Allowed`，处理同一输入 | 共同接受唯一；与 profile 的一致不能传递 | 模型（相对 `Allowed`） |

## PS42 局部保证分类

| 类别 | 含义 | 观察对象 | 代表 |
| --- | --- | --- | --- |
| L1 解析一致性 | 两个读方**处理同一输入**时共同接受下边界相同 | 同一字节串 | `CoAcceptUnique`、`h1_intrinsic_framing`、`Ambiguity.req_unique` |
| L2 写出正确性 | 组件写出的消息都在某个写出类 `W` 中 | 本组件的输出 | `Pair.ngx_fwd_is_qser`、`qw_ok_ctl`、`ILw B`、`PSCompose.Outputs` |
| L3 读方忠实性 | 读方对写出类 `W` 中的序列恰好读回 | 上游的输出 | `Refine.gamma`、`faithful_on`、`TwoHop.ffaithful_on`、IL 的接收方族 `rcv B`（`ILCore.il_compose`） |
| L4 语义保持 | 转换保持请求意图（精确、可靠或完整） | 消息的解释 | `IPCompose.ip_exact_comp`、`IPXComp.Conforms` |
| L5 执行保证 | 执行语义下的局部边界、隔离、日志 | 运行与状态 | `ESPool.LocalBoundary`、`INVCompose` 的模拟义务 |

L1 与 L2、L3 的区别是关键：L1 比较两个读方对**同一输入**的读法，L2、L3 处理的是一个组件的**输出**被下一个组件读取。

## PS43 系统保证分类

| 类别 | 含义 | 形式 |
| --- | --- | --- |
| G1 边界完整性 | 下游读出的消息序列是上游转发序列的前缀 | `Refine.NoSmuggle`；`PSCompose.Integ W R h`，`R` 取「是其视图」（`PSH1Compose.integ_iff_nosmuggle`） |
| G2 请求完整性 | 逐条消息在某个观察关系下与转发的一致 | `PSCompose.Integ W R h`，`R` 为内容关系（例如 `host_rel_spec`、`req_sim`） |
| G3 策略保持 | 上游对每条转发消息检查过的策略，在下游的观察上仍成立 | `PSCompose.PolicyPres W P P' h`；`TwoHop.validation_each_safe`、`Waf.waf_no_bypass` |
| G4 端到端意图保持 | 整条链的转换保持请求意图 | `IPXComp.xc_chain_sound`、`IPCompose.ip_exact_comp` |

`PrefixR R ns ms`：存在 `k ≤ |ms|`，`ns` 与 `ms` 的前 `k` 条按 `R` 逐条对应。`R` 取等号时就是 `Refine.obs_prefix` 的右端（`PSCompose.prefix_eq_iff`）。

## PS44 保证之间的逻辑关系

记号：⇒ 已证充分；⇔ 已证充要；⇏ 已有见证；`UNKNOWN` 未证明。

| 从 | 到 | 状态 | 依据 |
| --- | --- | --- | --- |
| L1（同一输入） | G1（经过转发） | ⇏ 不直接适用；作为组合前提 `UNKNOWN` | L1 不涉及前端写出；PS-I PS09：转发链安全需要配对定理，不由两两唯一性推出；`PSConform.coagree_not_transitive`（PS-F11） |
| L2 ∧ L3 | G1 | ⇒ | `Refine.compose`；`PSH1Compose.integ_of_compose` |
| L2 ∧ L3（低估写出类） | G1 | ⇏ | `Refine.under_approx_front_unsound` |
| G1 / G2（`Integ W R h`） | G3 | ⇏ | `PSCompose.integ_not_policy`：关系可能丢失策略关心的信息 |
| G2 ∧ `Keeps P P' R` | G3 | ⇒ | `PSCompose.integ_policy` |
| 「每个满足 `Integ W R` 的跳都保持策略」 | 受限版本 `KeepsOn W P P' R` | ⇔（消息类型可判定相等时） | `PSCompose.keeps_needed`、`keeps_iff_all_hops`（PS-F13：必要的是 `KeepsOn W`，不受限的 `Keeps` 只是充分，`keepson_not_keeps`） |
| 只检查首条消息 | G3 | ⇏ | `PSCompose.first_only_not_policy`；HTTP 见证 `TwoHop.first_request_validation_bypass` |
| G1 | G4 | ⇏ | `CompSpec.boundary_not_semantic`；`IPXComp.frm_chain_gap` |
| G4 | G1 | ⇏ | `CompSpec.semantic_not_boundary` |
| 逐段 L4（共享中间解释） | G4 | ⇒ | `IPCompose.ip_exact_comp`、`IPXComp.xc_chain_sound` |
| 逐段 L4（中间读法不一致） | G4 | ⇏ | `IPCompose.ip_exact_comp_needs_agree` |
| 逐连接 L5 | 连接池 G1 | ⇏ | `ESPoolWitness.w_isolation` |
| 逐跳 G1 | 链 G1 | 只在写出类闭合时 ⇒；否则 ⇏ | `PSCompose.integ_comp`、`integ_comp_needs_outputs` |

## PS45 组合前提审计

每条组合定理的结论都依赖三类前提：组件接口（写出类）、输入域、观察关系。

| 定理 | 组件接口 | 输入域 | 观察关系 | 同一输入还是转发 |
| --- | --- | --- | --- | --- |
| `Refine.compose` | `F ⊆ W` | 任意 `ws` 满足 `Forall F` | `qw_view`（方法、目标、内容） | 转发 |
| `TwoHop.validation_each_safe` | `qw_ok_ctl` | 后端为 spec 或 nginx 读者 | 只有 Host 值（spec 侧经 `sq`） | 转发 |
| `Waf.waf_no_bypass` | 前端写出在 `F ⊆ P` 中 | WAF 看到全部字节（`full`） | `iview`（WAF 的检查视图） | 转发 |
| `XSpec.h1_xsecure` | 前端为 nginx 翻译模型 | Host 合法、分片拼回 | `R_chain` | 转发 |
| `SDCore.h1_smuggling_chain` | 每跳 `UWF`、`DWF`、`InRange` | 抽象 H1 链 | K3 消息违例 | 转发 |
| `IPCompose.ip_exact_comp` | 共享中间解释 | 两段定义域相接 | 语义 `Sem` | 转发 |
| `PSH1Conform.h1_intrinsic_framing` | 两读方符合 `Allowed` | 同一字节串 | `CoAcceptUnique` 的关系 | **同一输入** |

两点需要注意。第一，`validation_each_safe` 的观察关系只保留 Host 值，所以它证明的是**特定写出条件下 Host 校验性质的保持**，不能描述为任意安全校验策略均可端到端保持（PS46、PS48）。第二，L1 类定理的输入域是同一字节串，不能直接充当转发情形的组合前提。

## PS46 单跳组合保证

统一的条件安全陈述（`PSCompose.contract_compose`、`integ_policy`）：

> 若前端只写出 `W` 中的消息且每条都满足策略 `P`，后端在 `W` 上有 `Integ W R h`，并且 `R` 把 `P` 带到 `P'`（`Keeps P P' R`），则后端观察到的每条消息都满足 `P'`。

- 这是**充分条件**；把 `Keeps` 换成受限版本 `KeepsOn W P P' R`（只对 `W` 中的 `m` 要求）仍然充分（`integ_policy_on`）。在「对所有满足 `Integ W R` 的跳都成立」的意义下，**必要的是 `KeepsOn W`，不是不受限的 `Keeps`**（`keeps_iff_all_hops`，前提是消息类型上相等可判定；`keepson_not_keeps` 说明 `Keeps` 严格更强，PS-F13）。对某一个具体的跳，二者都不必要。
- 已有定理是它的实例：`Refine.NoSmuggle` 恰是 `Integ`（`integ_iff_nosmuggle`，充要）；`TwoHop.pair_hosts` 是 Host 关系上的 `Integ`（`host_integ_spec`、`host_integ_ngx`）；`validation_each_safe` 由 `integ_policy` 重新推出（`validation_each_safe_integ`），所需的 `Keeps` 成立是因为策略只是 Host 值的函数（`host_policy_scope`）。
- L2 ∧ L3 是单跳 G1 的已证充分条件（`integ_of_compose`）；其必要性及更弱的替代合同仍需独立评价（PS-F14）。L1 不能充当这里的前提。

## PS47 多跳组合保证

- **两跳。** `PSCompose.integ_comp`：第一跳在 `W1` 上有 `Integ W1 R1 h1`，第一跳的输出落在第二跳的写出类中（`Outputs W1 W2 h1`），第二跳有 `Integ W2 R2 h2`；则整条链在 `W1` 上有 `Integ`，关系为 `IPCompose.comp R2 R1`。
- **一般组合定理不能去掉 `Outputs`。** `integ_comp_needs_outputs`：两跳各自有 `Integ`，但第一跳的输出越出第二跳的写出类时，链不再有 `Integ`。这说明去掉 `Outputs` 后一般组合定理不成立，**不**说明每个安全系统都必须满足当前形式的 `Outputs`（PS-F14）。它是「逐跳安全不推出整链安全」的形式内容，与 `PFTransfer.comp_unproved_layer`、`INVChain.amo_comp_fails` 同型。
- **有限链。** `integ_chain`、`policy_chain`：同一消息类型上，每跳都有 `Integ W R` 且输出留在 `W` 中、`R` 自反且传递时，整条链有 `Integ W R`；`Keeps P P R` 时策略沿整条链保持。
- **HTTP 实例的状态。** 已有的 HTTP 链定理是「一个前端 + 一个后端」（`XSpec`、`SFChain`、`ImplSecure`），以及抽象 H1 链模型上的 `SDCore.h1_smuggling_chain`。对于每一跳都重新编码的 n 跳 HTTP 代理链，应用 `integ_comp` 要求中间组件的写出类落在下一跳的忠实类中；这一点对已建模的 nginx、HAProxy 写出类**没有逐对证明**，记为 `UNKNOWN`（PS-Open-07；PS-III-B 已在视图层面给出证明，见 [`ps-v6.md`](ps-v6.md)）。

## PS48 防御合同的组合

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| 前端合同（逐条校验、写出在 `W`）+ 后端合同（`Integ` on `W`）+ 接口（`Keeps`）能否支持系统保证 | 能，三者合取充分 | `contract_compose` |
| 去掉写出类条件 | 一般结论不成立（见证） | `contract_needs_class` |
| 去掉接口条件 `Keeps` | 一般结论不成立（见证） | `contract_needs_keeps` |
| 前端只校验首条请求 | 一般结论不成立（见证） | `first_only_not_policy`；`TwoHop.first_request_validation_bypass` |
| WAF 作为前端合同 | 需要 `full` 与后端在前端写出类上的忠实性；不满足时已有模型见证 | `Waf.waf_no_bypass`；`Waf.partial_bypass`、`msn_set_cl_bypass` |
| 合同是否最弱 | 一般不是：已证的防御合同可能包含不必要的限制 | PS-II `noreuse_weaker`；PS-Open-06 |
| 局部合同的组合是否交换、可独立替换 | 不能任意替换下游规约 | `IPFieldAudit.ngxa_needs_p2`、`ngxa_needs_p3` |

## PS49 公开主张映射

只映射 K09、K17 中已有形式化基础的部分。分类沿用 PS02（M 数学、E 经验、P 概率、G 工程建议），`UNKNOWN`、`OUT_OF_SCOPE` 保留。

| 主张 | 可形式化成分 | 映射到的组合定理 | 评价 |
| --- | --- | --- | --- |
| K09 "HTTP/1.1 is only simple if you're not proxying." | 不经过代理时只涉及单读方的 L1；经过代理时涉及 G1 | L1 不能充当 G1 的前提（PS44 第一行）；L2 ∧ L3 是 G1 的已证充分条件（`Refine.compose`），其必要性及更弱的替代合同仍需独立评价（PS-F14） | **一致**：模型中转发情形的已证保证依赖额外的写出与忠实合同，不由两两唯一性推出。"simple" 无定义，不评价 |
| K17 "Enable all available normalization and validation options on the front-end server" — 校验 | 前端逐条校验 + 后端忠实 ⇒ 策略保持 | `contract_compose`；`validation_each_safe` | **条件成立**：充分条件为逐条校验、写出类闭合、后端忠实、`Keeps`。已证实例只覆盖 Host 校验性质；对其他字段的策略为 `UNKNOWN`。只校验首条不够（`first_request_validation_bypass`） |
| K17 同上 — 规范化 | 前端写出落在后端忠实的类中 | `Refine.compose`、`Pair.ngx_fwd_is_qser` | **条件成立**（单跳，已建模的写出类）；"all available options" 在现实部署上是否足够：`OUT_OF_SCOPE` |
| K17 "Reject requests that have a body, if the method doesn't require one (GET/HEAD/OPTIONS)" | 限制写出类，使后端的内容偏差不触发 | `BodyDev.faithful_xspec`（在 `qw_xok d` 上忠实）+ `Refine.compose` | **部分一致**：对已建模的内容偏差，写出类限制是充分条件；它是否必要、是否覆盖其他偏差为 `UNKNOWN` |
| K17 "consider disabling upstream connection reuse" | 不复用连接作为防御合同 | PS-II `expect_conditional_noreuse`；`ESPoolWitness.w_isolation` | **部分一致**：在 Expect 三条义务模型中 `NoReuse` 充分（PS-II）；一般情形 `UNKNOWN` |
| K17 "be wary of vendor claims that WAFs can thwart desync attacks" | WAF 保证需要 `full` 与后端忠实 | `Waf.waf_no_bypass` 及其已有见证 | **一致**：WAF 的保证是条件保证，条件不满足时已有模型见证 |
| K17 其余（优先 Apache/nginx、定期扫描） | — | — | E/G，`OUT_OF_SCOPE` |
| K03、K18 的转发情形（PS-F11） | 前端转发并可能重新编码 | 相关的是 G1/G2，而非 L1 | `UNKNOWN`：L1 不适用；若前端与后端满足 L2 ∧ L3，则 G1 成立，但已建模实现的逐对证明见 PS-Open-07 |

## PS50 阶段结论：系统组合保证矩阵

| 安全主张 | 局部保证 | 组合保证 | 额外合同 | 证据范围 |
| --- | --- | --- | --- | --- |
| 分帧一致性 | L1 只对同一输入；单跳的已证充分条件为 L2 ∧ L3 | 单跳 ⇒（`Refine.compose`）；多跳在 `Outputs` 下 ⇒（`integ_comp`、`integ_chain`）；去掉 `Outputs` 后一般定理不成立（见证），`Outputs` 是否必要未证明 | 前端写出类 ⊆ 后端忠实类；中间跳写出闭合 | 模型；nginx/HAProxy 单跳为实现函数模型；n 跳 HTTP 实例 `UNKNOWN` |
| 请求完整性 | L3 在内容关系 `R` 上 | `Integ W R h`；关系沿链复合为 `IPCompose.comp` | 同上，且关系保留所需信息 | 模型；Host 关系为实现函数模型（`host_integ_ngx`） |
| 校验策略保持 | 前端逐条校验 | 充分：`contract_compose`（`Keeps`）或 `integ_policy_on`（`KeepsOn W`）；对所有满足 `Integ` 的跳必要：`KeepsOn W`（`keeps_iff_all_hops`），不受限的 `Keeps` 不必要（`keepson_not_keeps`）；只校验首条 ⇏ | 写出类闭合；`KeepsOn W P P' R` | 模型；已证 HTTP 实例只覆盖 Host 校验性质（`validation_each_safe`） |
| 请求意图保持 | L4 逐段精确 | 共享中间解释时 ⇒（`ip_exact_comp`、`xc_chain_sound`）；不一致时 ⇏ | 中间读法一致 | 抽象模型与 IP 模型 |

**证据边界。** 充分条件都有 Rocq 证明；必要性只有一处（`keeps_iff_all_hops`：在「对所有满足前提的跳」的量词下，受限的 `KeepsOn W` 必要，需要可判定相等）；其余关系或为见证（⇏），或为 `UNKNOWN`。没有一条结论来自真实部署。HTTP/2、HTTP/3 不在本阶段。

**新增开放问题。**

| 编号 | 问题 | 状态 |
| --- | --- | --- |
| PS-Open-07 | 已建模 HTTP 实现之间的写出类闭合（`Outputs`）：中间组件的写出类是否落在下一跳的忠实类中 | `UNKNOWN`；多跳 HTTP 结论依赖它 |
| PS-Open-08 | Host 以外的校验策略在已建模的前后端之间是否满足 `Keeps` | `UNKNOWN`；K17 校验主张的适用范围依赖它 |
| PS-Open-09 | 防御合同的最弱形式（拒绝带体的 GET/HEAD/OPTIONS、不复用连接是否必要） | `UNKNOWN`；与 PS-Open-06 同类 |

PS-II 的开放问题 PS-Open-01 到 PS-Open-06 保留不变。

PS-III-A 之后，可以根据上表选择进一步做独立形式化评价的防御主张：已有充分条件但缺少 HTTP 实例的（PS-Open-07、PS-Open-08）最直接。
