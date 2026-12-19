# 证明与证伪（PF）：第七阶段报告（PF61–PF70）具体定理的保证审计（PA-II）

问题：第六阶段的保证表示能不能解释 fv-http 自己的定理到底有多可信？本阶段先修正 PA-I 审查指出的两处问题（PF-F06、PF-F07），给出带派生历史的保证证书，再用同一套表示纵向审计六类语义层的代表定理，并与 [`assurance.md`](assurance.md) 的等级对照。

本阶段不改写已有的 HTTP 证明。审计模块只引用已有定理，每个主张的有效性都由被审计的定理本身证明。

| 文件 | 内容 |
| --- | --- |
| `theories/PFCert.v` | PF-F06、PF61–PF62：派生历史、证书、三种事实来源、规范充分性（通用 PF 理论，只依赖 Stdlib 与 `PFAssure`） |
| `theories/AssureAudit.v` | PF63–PF70 连接模块：六类语义层的审计、与 assurance 等级的对照、综合摘要 |
| `theories/AssureMatrix.v` | PF-F07：「不适用」与「零证据」分开命名 |

`scripts/check-pf.sh` 检查三个连接模块与全部 PF 文件的结论闭合（合计 623 条），检查 `AssureAudit.v` 引用 `PFAssure` 与 `PFCert`，检查本文引用的名字存在。

## 1. PF-F06、PF62：可检查的派生历史

审查指出：`PFAssure.report_full_sound_checked` 的前提里有 `DerivedOK`，即「登记为派生的事实确实成立」，而派生条目本身不带任何可检查的依据。所以计算得到的 `Full` 仍需要一条没有解释的可靠性前提。

**派生历史。** 一步 `PFCert.Step` 是一条主张，连同它的 `Valid` 与 `Coherent` 证明。

- 历史 H 从一个基础状态出发，逐步把每一步的结论以 `Derived` 方式加入（`PFCert.run`）。
- 历史有效 `PFCert.VH`：每一步的假设都已由**它之前**的状态解除。所以自我支撑和向后引用都不可能。`PFCert.vhb_spec` 是它的可计算形式。
- 基础状态不含派生条目（`PFCert.Basic`），其中的 `Checked` 与 `External` 条目成立（`PFCert.BaseSound`）。

**验收要求一。**

| 定理 | 内容 |
| --- | --- |
| `PFCert.valid_history_derived_ok` | Basic ∧ BaseSound ∧ VH ⇒ `DerivedOK`，对历史归纳证明 |
| `PFCert.valid_history_sound` | 同样条件下整个状态可靠 |
| `PFCert.history_cond_ok` | 只信任基础的 `Checked` 条目时，一个派生条目在它列出的外部证据成立后为真 |
| `PFCert.history_trace` | 派生条目列出的每个编号都是基础中的 `External` 条目，并且沿历史可达 |
| `PFCert.circular_not_history` | PA-I 中循环派生的状态（`PFAssure.circular_unsound`）不是任何有效历史的结果 |
| `PFCert.unordered_admits_circular` | 去掉顺序要求后，两步循环能造出这个状态，每一步对最终状态的检查都通过，但状态不可靠 |

所以 `DerivedOK` 不再是未解释的前提：它由「历史有效」这个可计算的条件加上基础证据的可靠性推出。保留的外部前提只有基础中的 `External` 条目，它们都能沿 `PFCert.Reach` 追溯到来源。

## 2. PF61：保证证书

证书 `PFCert.Cert` 包含：主张、基础状态、派生历史、主张的有效性证明、`Basic` 与 `VH` 的证明，以及非空性见证。

- 证书的最终保证 `PFCert.cert_final` 就是 PA-I 的 `report` 在证书状态上的计算结果（`PFCert.cert_final_report`）。区别在于：证书的 `Full`（`PFCert.CertifiedFull`）带着历史有效的证明。
- **认证的 Full**：只需基础的 `Checked` 条目可靠，主张就成立。没有 `DerivedOK` 前提，也没有 `ExternalOK` 前提（`PFCert.cert_full_sound`）；有见证时还给出范围内满足目标的对象（`PFCert.cert_full_witness`）。
- **计算得到的 Full 不够**：存在报告计算为 `Full`、主张有效、`CheckedOK` 成立，但 `DerivedOK` 不成立、主张不成立的实例（`PFCert.computed_full_unsound`）。
- 对证书，PA-I 那条定理的两个前提都成了定理（`PFCert.cert_derived_ok`、`PFCert.cert_full_via_report`）。
- **认证的 ConditionalOn l**：`Checked` 可靠且 l 中的外部证据成立 ⇒ 主张成立（`PFCert.cert_cond_sound`）。l 恰好是用到的外部证据（`PFCert.cert_cond_exact`），其中每个编号都从主张的某个假设沿历史可达（`PFCert.cert_cond_trace`）。`Open` 恰好列出剩余义务（`PFCert.cert_open_exact`）。

## 3. PF-F07：不适用与零证据

[`assurance.md`](assurance.md) 第 5 节矩阵中的「–」表示该维度对这个组件不适用。PA-I 有两种读法，现在分开命名：

| 名字 | 读法 | 用途 |
| --- | --- | --- |
| `AssureMatrix.vec_na_as_zero`、`AssureMatrix.level_na_as_zero` | 「–」读作 0，即该维没有证据 | 保守下界：与其他组件按同一组维度比较时 |
| `AssureMatrix.vec_applicable`、`AssureMatrix.level_applicable` | 去掉不适用的维度 | 组件本身在适用维度上的最弱一环 |

两者只在规约核心（0 与 4）和缓存（0 与 1）上不同，其余 11 行相同（`AssureMatrix.na_zero_vs_applicable`）。对每一行，前者都不超过后者（`AssureMatrix.na_zero_le_applicable`）。说规约核心「等级为 0」是把不适用误读成了没有证据；按适用维度它是 4。

## 4. 三种事实来源与规范充分性

**三种来源**（`PFCert.Source`，验收要求四）：

| 来源 | 含义 | 例子 |
| --- | --- | --- |
| `SRocq` | 本仓库主构建里的 Rocq 定理，机器检查 | `Checked` 条目 |
| `STool` | 有独立可信基的工具或实现证明，在主构建之外运行 | `implementations/` 下的 VST/Clight 证明（依赖 CompCert 的 Clight 语义、clightgen、VST 的逻辑公理），对真实程序的差分测试 |
| `SHuman` | 人工确认、配置与环境假设 | 手工转写的函数模型、读源码、部署配置、目标平台 |

- 报告把用到的外部证据按来源分成三份（`PFCert.src_split`、`PFCert.creport`），三份覆盖全部且两两不交（`PFCert.src_split_partition`、`PFCert.creport_partition`）。
- 来源与证据方式一致（`PFCert.SourceCoherent`）：`Checked` 条目来自 `SRocq`，`External` 条目不来自 `SRocq`。这样外部证据不会被列成机器检查的结论（`PFCert.coherent_no_rocq_external`）。

**规范充分性**（验收要求三）。PA-I 承认「规范是否表达了想要的性质」不是任何一种假设。现在把它单列：

- 实现满足规范：主张的 `Holds`。
- 规范充分地表达想要的性质：`PFCert.Adequate c I`，即范围内的对象满足目标就满足想要的性质 I。它是一条单独的主张（`PFCert.adeq_claim`），有自己的假设编号和证据（`PFCert.adeq_claim_holds`）。
- 两者合起来才给出想要的性质（`PFCert.intended_holds`、`PFCert.cert_intended`）。只有前者不够（`PFCert.holds_not_intended`）。
- 报告看不出充分性：同一份认证的报告，对一个想要的性质充分，对另一个不充分（`PFCert.report_blind_to_intent`）。所以充分性只能作为报告之外的另一份证书。

## 5. PF63–PF68：六类语义层的审计

每条主张的目标就是被审计定理的结论（在真实组件上实例化），假设是定理的前提加上把它带到真实系统所需的精化与环境假设，`Valid` 由定理本身证明。编号的含义见 `AssureAudit.den_audit`，种类见 `AssureAudit.kind_audit`，来源见 `AssureAudit.src_audit`。

| 层 | 被审计的定理 | 主要假设（种类，来源） | 认证的最终保证 | 定理 |
| --- | --- | --- | --- | --- |
| PF63 规约核心 | `Main.spec_sound`、`Ambiguity.req_unique` | 无；`ws_colon p = false` 是配置范围 | `Full`，有见证 | `AssureAudit.audit_spec_core` |
| PF63 规约充分性 | `Allowed` 表达 RFC 9112 允许的东西 | 303 文法等价、Garden 对照、生成报文（STool）；304 需求审计（SHuman） | `ConditionalOn [303; 304]` | `AssureAudit.audit_spec_adequacy` |
| PF64 Profile | `ContractEvidence.contract_refines` | 真实解析器：311 合同成立（精化，STool，差分测试）；模块化例子：313 由 `ContractEvidence.hybrid_contract` 证明（Checked） | 真实解析器 `ConditionalOn [311]`；例子 `Full` | `AssureAudit.audit_contract` |
| PF65 函数模型 | `NgxReqLine.ngx_reqline_refines`、`LlhttpHeaders.ll_headers_refines` | nginx：322 C 函数 = 模型（精化，STool，VST 与桥接），350 VST 的逻辑公理（逻辑，STool），351 Clight 语义与 clightgen（精化，STool），352 x86-64 LP64（部署，SHuman）。llhttp：327 llparse 图的手工转写（精化，SHuman） | nginx `ConditionalOn [322; 350; 351; 352]`；llhttp `ConditionalOn [327]` | `AssureAudit.audit_function_models`、`AssureAudit.function_model_steps` |
| PF66 C 层证明 | `ReqFwdSp.pair_ngx_hap_sp`，在真实 nginx 写出的字节上 | 写出一步作为派生历史：331 `create_request_bridge` 与 `body_pcr`（精化，STool），350–353 VST 可信基，332 桥接前提（显式前提，SHuman），333 默认配置（部署，SHuman）；HAProxy：336 模型 = 代码（精化，SHuman），337 已有 VST 的部分（精化，STool） | `ConditionalOn`，九个外部编号：STool 五个，SHuman 四个 | `AssureAudit.audit_impl`、`AssureAudit.impl_trace`、`AssureAudit.impl_holds` |
| PF67 组合 | `Refine.compose`（经 `AssureMatrix.claim_back`），写出一步 `AssureMatrix.claim_writer` 作为派生历史 | 100 Envoy 类（STool，测试）；101 写出器、102 配置（SHuman）；110 由历史派生 | `ConditionalOn [101; 102; 100]`，与 PA-I 的串联组合一致 | `AssureAudit.audit_compose`、`AssureAudit.composition_trace` |
| PF68 SD | `SDSpec.exec_smuggling_free` | 341–343 实现忠实（精化，STool，nginx 的 VST 桥接构建），344 写出非空（显式前提，STool） | `ConditionalOn [341; 342; 343; 344]`，全部 STool；**没有非空见证** | `AssureAudit.audit_sd` |
| PF68 SD 充分性 | `SDSpec.SmugglingFree` 表达「没有请求走私」 | 346 由 `SDSpec.smuggling_iff` 证明（Checked）；347 DA 的 C 级条件对应（SHuman）；348 外部专家审阅 O2-r（SHuman，未解除） | `Open [348]` | `AssureAudit.audit_sd`、`AssureAudit.sd_adeq_checked`、`AssureAudit.sd_intended` |

几点读法：

- **逻辑闭合只说明本仓库。** PF66 的主张本身 `r_logic` 为空，但 VST 的逻辑公理（350）经写出一步进入了它的依据（`AssureAudit.impl_trace`）。本仓库主构建的「Closed under the global context」不覆盖 `implementations/` 里的证明，审计把这条差别显式写了出来。
- **同一套表示跨层复用。** 六层用的是同一组定义：`Claim`、`Cert`、`Source`、`Adequate`。差别只在登记的假设、种类与来源。
- **规范正确与实现正确分开。** 规约核心的主张是 `Full`，它的充分性却是 `ConditionalOn`；SD 的主张是 `ConditionalOn`，它的充分性是 `Open`，因为外部专家审阅（DA 的 O2-r）还没做。

## 6. PF69：与 assurance.md 的等级对照

`AssureAudit.cert_level` 取一份证书中精化类外部证据在 [`assurance.md`](assurance.md) 第 4 节的最低等级；`Open` 记为 0（`AssureAudit.reconcile_levels`）。

| 链路 | 文档等级 | 计算结果 | 说明 |
| --- | --- | --- | --- |
| nginx → HAProxy（字节层） | L3 | 3 | 一致；但报告还列出等级看不到的四个 SHuman 编号：目标平台、桥接前提、默认配置、HAProxy 转写（`AssureAudit.reconcile_pair_detail`） |
| nginx（带 `proxy_set_header`）→ Envoy | L1–L2 | 1 | 文档给的是范围；带 `ex` 列表的写出器按第 4 节自己的说法是 L1，Envoy 类是 L2，取最低为 L1（`AssureAudit.reconcile_envoy`） |
| X → Go | L1 | 未登记读源码时 `Open [200]`，为 0；登记为 SHuman 后为 1 | 文档的 L1 把读源码算作证据；报告要求把它显式登记（`AssureAudit.reconcile_go`） |
| nginx 请求行（PF65） | L4 | 4 | 一致 |

来源分布见 `AssureAudit.reconcile_sources`。对照的结论是：等级与报告在审计的链路上没有矛盾，但等级只给最弱一环，报告给出完整的剩余依据与来源。

## 7. PF70：综合摘要

`AssureAudit.audit_summary` 列出十三份认证报告，每份是（语义层、主张编号、最终保证、SRocq / STool / SHuman 三份外部证据）。值由计算确定（`AssureAudit.audit_summary_values`）。每份证书的基础状态都满足来源一致（`AssureAudit.audit_sources_coherent`）。

| 层 | `Full` | `ConditionalOn` | `Open` |
| --- | --- | --- | --- |
| 规约核心 | 2 | 1（充分性） | 0 |
| Profile | 1（模块化例子） | 1 | 0 |
| 函数模型 | 0 | 2 | 0 |
| C 层证明 | 0 | 1 | 0 |
| 组合 | 0 | 2 | 1（Go，未登记读源码） |
| SD | 0 | 1 | 1（充分性，待专家审阅） |

只有不涉及真实组件的模型层主张能到 `Full`。凡是关于真实程序的主张，都停在 `ConditionalOn` 或 `Open`。剩下的依据大多是 STool（VST 可信基、差分测试）和 SHuman（转写、配置、平台）。

## 8. 边界

1. 审计是纵向抽样：六类语义层各选代表定理，没有包装仓库的全部定理。未包装的包括 `HapChunked.hap_chunked_refines`、`ProfileRefine.stricter_refines` 和 `Comp*.v` 的通用组合定理。
2. `implementations/` 中的桥接定理（`create_request_bridge`、`ImplSD.pool_sd_free`、`reqline_bridge`）需要 VST 构建，不在主构建里。审计只能把它们登记为 STool 证据，不能在 Rocq 里引用。DA 的外部对应结论同样只在说明中引用。
3. 有三条精化假设（322、327、336）写成「真实代码 = 模型」的逐点相等。真实的桥接只说明特定输出一致，所以这是更强的读法，作为外部假设登记。
4. 合同证据 311 用有限差分测试（∀x∈T）解除了对全部输入的合同（∀x）。审计把它记为 STool、L2，让这个缺口可见，但没有消除它。
5. SD 主张没有非空见证（`r_nonvac` 为 false）。PA-I 的非空性要求在这里没有满足，需要具体实例补上。
6. 来源与种类的登记是人的判断。定理保证的是：登记之后，外部证据不会丢失、不会被列成机器检查、能沿依赖追溯。它不保证登记本身是对的。

**下一阶段。** PF71–PF80 保留为最终统一与闭合阶段，按审计结果决定是否需要额外研究。第八阶段（[`pf-v8.md`](pf-v8.md)）修正了本节第 3、4、5 点暴露的问题（PF-F08 至 PF-F10）。
