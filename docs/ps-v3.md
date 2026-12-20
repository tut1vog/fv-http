# PS-II-B：规范义务的语义充分性审计（PS21–PS30）

PS-II-A 把 RFC 条款写成了 `oblig`（角色、强度、谓词），并据此区分协议内在、条件与实现级保证。PS-II-B 不扩展新的协议行为模型，只审计这些谓词**是否如实表达了 RFC 原文**：触发条件、例外、SHOULD 的含义是否保留；形式谓词与原文是等价、强化、弱化、不可比，还是在给定载体上根本不可表达；以及在每种关系下，哪些已证结论还能迁移到 RFC 原文。

本轮同时更正 PS-II-A 的两处过强表述：

- **PS-F05**：`PSH1Conform.h1_intrinsic_framing` 原来被称为「MUST 级的内在性质」，现在降级为「相对 `Allowed` 的内在分帧性质。将其归属于 RFC MUST 级符合性，需要额外的规范覆盖证明或明确的充分性假设。」`Allowed` 包含若干 MAY/SHOULD 选择，并不说明它覆盖全部 MUST 符合行为。已改：`docs/ps-v2.md`（PS16、PS20 表、阶段结论）、README、`docs/architecture.md`、`docs/roadmap.md`、`docs/theorems.md`、`theories/PSH1Conform.v` 的注释。
- **PS-F06**：`ob82` 比 RFC 9110 §7.5 原文更强（去掉了触发条件和例外），现在标注为「强化后的模型合同」。`expect_intrinsic_full` 的数学结论不变；`expect_level` 不再被解释为 RFC MUST 与 SHOULD 的真实分界。改动同上。
- **PS-F03**：`docs/ps-v1.md` PS07 对 TE+CL 的说明改正：条款是 RFC 9112 §6.1（原写 §6.3）；服务器可以拒绝，或只按 Transfer-Encoding 处理，两种方式都要求在响应后关闭连接。原文「两种处理的 close 标志不同」把模型结果的数据结构（`OReject` 不带 close 字段）误当成了 RFC 的连接关闭义务。同样改了 `docs/ps-v1.md` PS08 表与 `theories/PSH1.v` 的注释（只改注释）。README 与其他入口文档没有这一误述。`theories/Spec.v` 中 `te_with_cl` 的字段注释也写作 §6.3；该文件属于冻结的主规范，本轮不改，记在这里。
- **PS-F04**：计数按 `scripts/check-ps.sh` 的匹配规则（行首 `Theorem`、`Lemma`、`Corollary`）重新统计，并区分各阶段新增与累计：

  | 阶段 | 文件 | 新增 | 累计 | 原记录 |
  | --- | --- | --- | --- | --- |
  | PS-I（含 PS-F01） | PSDefs 23、PSH1 29 | 52 | 52 | 46 |
  | PS-II-A | PSConform 18、PSH1Conform 29 | 47 | 99 | 97 |
  | PS-II-B | PSAdequacy 32、PSH1Adequacy 29 | 61 | 160 | — |

  每份报告里的计数旁有一行 `<!-- ps-count: 文件… = N -->`，`scripts/check-ps.sh` 按同一规则重新统计并比对，不一致时失败，以免后续新增引理造成统计漂移。全部结果经 `Print Assumptions` 闭合检查。

新增文件：

| 文件 | 内容 |
| --- | --- |
| `theories/PSAdequacy.v` | 与协议无关：触发、例外与履行条件（`nreq`）；SHOULD 的合理理由语义（`SysConfJ`）；翻译关系（`tstatus`、`TRel`）与不可表达性（`Unrep`、`Box`、`Dia`）；各关系下的迁移方向与反例 |
| `theories/PSH1Adequacy.v` | fv-http 实例：#82 在 `xbeh` 上不可表达、`ob82` 是它的必然像并严格更强；按原文 #82 重新评价 Expect；`ob100` 在服务器动作字母表上的翻译；`Allowed` 与 MUST 级符合的关系 |

`theories/PS*.v` 现有 160 条结果（PSAdequacy 32、PSH1Adequacy 29，加上 PS-I、PS-II-A 的 99 条），全部 `Closed under the global context`（`scripts/check-ps.sh`）。没有修改任何已有定义或定理陈述；`theories/PSH1Conform.v`、`theories/PSH1.v` 只改了注释。

<!-- ps-count: PSAdequacy PSH1Adequacy = 61 -->
<!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy = 160 -->

## 核心关系表

形式谓词 F 与 RFC 原文要求 S 的关系，以及已证安全性质能否从 F 迁移到 S（`PSAdequacy.v` PS24、PS25）：

| 关系 | 定义 | 安全性质 F ⊨ φ ⇒ S ⊨ φ | 见证（F 中的 b 使 ¬φ）⇒ S 中的反例 | 定理 |
| --- | --- | --- | --- | --- |
| 等价（F = S） | 两个方向都包含 | 成立，且反向也成立 | 成立 | `exact_transfer` |
| 强化（F ⊊ S） | F ⊆ S，S ⊄ F | 一般不成立；当 φ 在差集上也成立时成立 | 成立 | `strong_no_transfer`、`strong_gap_transfer`、`strong_witness_transfer` |
| 弱化（S ⊊ F） | S ⊆ F，F ⊄ S | 成立 | 一般不成立 | `weak_transfer`、`weak_witness_no_transfer` |
| 不可比 | 两个方向都不包含 | 一般不成立 | 一般不成立 | `incomp_no_transfer` |
| `UNREPRESENTABLE` | 载体丢掉了 S 依赖的信息：两个行为在载体上的像相同，一个满足 S，另一个不满足 | 不存在等价的 F；只能选强化（如 `Box`）或弱化（如 `Dia`）的翻译，按上两行处理 | 同上 | `unrep_no_exact`、`unrep_box_strong`、`unrep_dia_weak` |

四种包含关系两两互斥（`trel_unique`），在两个包含方向都判定后恰有一种成立（`trel_cases`）。`UNREPRESENTABLE` 是 S 与载体投影 `pi` 的性质，不是 F 的性质；它与「强化」「弱化」并存，只排除「等价」。

**不可表达的条件不能默认取真或取假。** 把不可表达的条件默认为真得到的是弱化翻译（`unrep_true_weak`），默认为假得到的是强化翻译（`unrep_false_strong`），两者都不是等价，所以都必须按上表的相应一行标注，不能当作等价使用。

## PS21 触发条件与履行条件

`PSAdequacy.nreq` 把一条 RFC 要求拆成三部分：触发条件 `nr_trig`（何时适用）、例外与豁免 `nr_exc`（何时暂停）、履行条件 `nr_ful`（做到什么算满足）。`NHolds n b := trig b → ¬ exc b → ful b`。

- 不触发时要求空真成立（`untriggered_vacuous`）。
- 去掉触发条件（「无论何时都要履行」）是一种强化（`drop_trig_stronger`）；只要有一个不触发、不例外、也不履行的行为，强化就是严格的（`drop_trig_strict`）。
- 同时去掉触发与例外后只剩履行条件（`bare_iff`）。PS-II-A 的 `ob82` 正是这种「只剩履行条件」的写法。

## PS22 例外、豁免与条件性义务

例外与触发对称：落在例外内时要求空真成立（`excepted_vacuous`），去掉例外是强化（`drop_exc_stronger`），存在触发、例外、不履行的行为时严格（`drop_exc_strict`）。条件性义务（「如果……则 MUST」）就是带触发条件的 `nreq`；RFC 文本中「unless」「except」引出的是 `nr_exc`。

## PS23 SHOULD 语义

BCP 14 对 SHOULD 的定义是：在特定情况下可能存在忽略它的合理理由，但必须理解其全部含义并慎重权衡。RFC 不列举这些理由。`PSAdequacy.SysConfJ J` 把它们作为未知参数 `J o b`（行为 `b` 对 SHOULD `o` 有合理理由）：MUST 必须满足，SHOULD 要么满足、要么有合理理由。

| 读法 | 形式 | 与 PS-II-A 的级别 | 定理 |
| --- | --- | --- | --- |
| 推荐，永不出现合理理由（合同读法） | `J = ⊥` | `SysConf LFull` | `sysconfj_none`、`should_contract_iff_full` |
| 推荐，合理理由可以随时出现 | `J = ⊤` | `SysConf LMust` | `sysconfj_all` |
| RFC 原意：存在未列举的合理例外 | 某个未知的 `J` | 介于两者之间 | `sysconfj_between` |

- 对所有不受约束的理由谓词 J 均成立的安全保证，等价于 MUST 级保证。现实中哪些理由可被视为合理，需要额外的 Admissible J 假设（`should_robust_iff_must`；PS-F07 更正：原文写「对任意合理理由都成立」，但 `J` 是不受约束的谓词，含恒真的 `J`，不等于 RFC 2119 所说的、经过理解与权衡的合理理由）。带显式可接受性假设 `Adm` 的版本见 [`ps-v4.md`](ps-v4.md) 的 `PSRealize.AdmRobust`。
- 所以 PS-II-A 的 `LFull` 是 SHOULD 的「强化合同」读法，`LMust` 是最弱的读法；两者之差给出 SHOULD 语义的上下界，**不是** SHOULD 语义本身。`expect_level` 区分的是这两个极端读法，不是 RFC 的 MUST/SHOULD 分界（PS-F06）。
- 实例：Expect 的保证不是对所有不受约束的理由谓词都稳健（`PSH1Adequacy.expect_not_should_robust`）。这不说明存在一个现实中合理的 SHOULD 例外使保证失效（PS-F07）。

## PS24 翻译关系

见上面的核心关系表。补充两条最优性结果：

- `Box S`（在载体上的像相同的所有行为都满足 S）是**最大的**强化翻译：任何满足 lift F ⊆ S 的 F 都包含于 `Box S`（`box_greatest`）。
- `Dia S`（存在一个像相同的行为满足 S）是**最小的**弱化翻译（`dia_least`）。
- S 不依赖载体丢掉的信息时，`Box S` 是等价翻译（`rep_box_exact`）。

## PS25 强化或弱化后的安全迁移

见核心关系表。两条对本项目要紧的推论：

- **正面保证沿弱化方向迁移，见证沿强化方向迁移。** 一个在强化谓词下证明的「内在」保证（例如 `expect_intrinsic_full`）不能直接读成 RFC 原文的内在保证；而在强化谓词下构造的见证（例如 `expect_sender_not_enough`）仍是原文下的见证。
- 逐条强化义务、保持角色与强度不变，得到的符合集合也是强化的（`sysconf_mono`）。

## PS26 行为载体的可表达性

PS-II-A 的 Expect 载体是 `xbeh = list (qwrite × cact) × (nat → sact)`：客户端的写出与每条的动作，服务器在每个位置的动作。为了审计，`PSH1Adequacy.v` 引入**审计注记** `xctx`：每条请求「发送期间是否收到了响应」`xc_resp`，以及「是否收到明确的相反指示」`xc_ind`。注记不赋予字节任何语义，不是新的协议行为模型；它只用来说明 `xbeh` 丢掉了什么。

| RFC 要求中的成分 | `xbeh` 中是否可表达 | 依据 |
| --- | --- | --- |
| #82 触发条件：客户端在发送请求期间收到响应 | **UNREPRESENTABLE** | 客户端动作只记录发送了多少，不记录何时收到什么（`r82_unrep`） |
| #82 例外：收到明确的相反指示 | **UNREPRESENTABLE** | 同上；响应的内容（状态码、`Connection: close`）不在载体中 |
| #82 履行：继续发送该请求 | 可表达 | `CSend` |
| #100 触发：服务器已发送响应 | 可表达（每个位置都有响应） | `sact` 的四个动作都隐含发出了响应 |
| #100 履行：读完整个请求内容，或关闭连接 | 可表达 | `S100Read`、`SFinalRead`（读完）、`SFinalClose`（关闭） |
| #100 的其他违反方式（读一部分后继续、多读） | 未表达 | `sact` 只有一种违反动作 `SFinalSkip` |
| #115（RFC 9112 §9.5）客户端看到「服务器不想要内容且将关闭」后应停发并关闭 | 履行可表达（`CAbortClose`），触发不可表达 | 与 #82 相同的原因 |

`r82_unrep`：同一个 `xbeh`（`xb_abort`）在注记 `ctx_quiet`（从未收到响应）下满足 #82，在注记 `ctx_loud`（每条都在发送期间收到响应且没有相反指示）下不满足。

## PS27 ob82 审计

| 项 | 结论 | 定理 |
| --- | --- | --- |
| 原文 | RFC 9110 §7.5，SHOULD："A client that receives a response while it is still sending the associated request SHOULD continue sending that request unless it receives an explicit indication to the contrary" | — |
| 触发条件 | 发送期间收到响应；`xbeh` 上 UNREPRESENTABLE | `r82_unrep` |
| 例外 | 收到明确的相反指示；`xbeh` 上 UNREPRESENTABLE | `r82_unrep` |
| `ob82` 与原文的关系 | **强化**。`ob82` 恰好是原文的必然像 `Box`（每条都触发、都无例外的读法），即最大的强化翻译 | `ob82_box`、`ob82_strong` |
| 最小弱化翻译 | 平凡（处处为真）：在 `xbeh` 上，#82 本身不排除任何行为 | `r82_dia_true` |
| 按原文的三条义务表 | `ob82` 换成原文 #82 后，逐条看是强化关系 | `xobls_strengthen` |
| `expect_intrinsic_full` 的归属 | 相对强化合同 `ob82` 内在；按原文 #82，即使在 MUST+SHOULD 级也**不是**内在的。见证是 `xb_abort` 配上「从未收到响应」的注记：#82 不适用，#100 与写出谓词都满足，后端仍错读 | `expect_full_not_intrinsic_rfc82`、`expect_intrinsic_needs_strengthening` |
| 原文下何时成立 | 每条请求都触发 #82 且无相反指示时成立（条件保证） | `expect_conditional_triggered` |
| 证明实际用到的合同 | 比 `ob82` 弱：从不在截断一条请求后复用连接（截断时必须落在请求内部并关闭）。`ob82` 严格强于它；原文 #82 不蕴含它 | `expect_conditional_noreuse`、`noreuse_weaker`、`noreuse_not_from_rfc82` |
| 「只有发送方符合不够」 | 迁移到原文：`ob82` 更强，所以发送方在原文 #82 下也符合，而服务器跳过内容时仍不安全 | `sender_not_enough_rfc82` |

**K05 的规范地位。** PS-II-A 说「这一见证只违反 SHOULD」。更准确的说法是：

1. 在 `xbeh` 上，这一见证是否违反 #82，取决于两件 `xbeh` 不能表达的事：客户端在停发前是否已收到响应；该响应是否算「明确的相反指示」。RFC 9110 §10.1.1（#211）只要求服务器 SHOULD 说明它打算关闭还是继续读，没有说一个最终状态码本身是否构成相反指示。这是解释问题，状态 `UNKNOWN`。
2. 「截断后复用连接」是否违反某条 MUST：候选是 RFC 9110 §8.6（#141）"a sender MUST NOT forward a message with a Content-Length header field value that is known to be incorrect"。它是否适用于「先发出头部、之后决定截断内容」的客户端，取决于对 forward 与 known to be incorrect 的解释，状态 `UNKNOWN`。
3. 证明真正需要的是 `NoReuse`。它与 RFC 9112 §9.5（#115，SHOULD 停发并关闭）的履行方式一致，但 #115 也带不可表达的触发条件。

这三点给安全专家的线索是：Expect 类 desync 的规范地位集中在「最终响应是否构成相反指示」与「截断后复用」这两个解释点上；模型没有对它们作出判断。

## PS28 ob100 审计

| 项 | 结论 | 定理 |
| --- | --- | --- |
| 原文 | RFC 9112 §9.3，MUST："A server MUST read the entire request message body or close the connection after sending its response" | — |
| 触发 | 服务器发出响应后；`sact` 的每个位置都发出了响应，可表达 | — |
| 例外 | 原文无 | — |
| 履行 | 读完内容（`S100Read`、`SFinalRead`）或关闭（`SFinalClose`）；`ob100` 恰好是这三个动作 | `ob100_alphabet` |
| 与原文的关系 | 在服务器动作字母表上**等价**。在标签层面略强：`ob100` 也禁止对没有内容的请求「跳过」，而原文对这种请求无话可说；但这时跳过与 `SFinalRead` 读到的完全相同，后端观察不到差别 | `skip_nocontent`、`skip_none` |
| 载体的限制 | `sact` 只表达一种违反方式。结论「`ob100` 成立 ⇒ 安全」只覆盖这四个动作；其他符合 #100 的服务器行为在后端看来是否都等同于这三个动作之一，是载体充分性假设（记为 A100），没有证明 | — |

因此 PS-II-A 中依赖 #100 的结论（`expect_sender_not_enough` 中服务器违反 MUST，`expect_intrinsic_full` 中服务器满足 MUST）在 #100 这一侧可以迁移到原文，前提是 A100。

## PS29 Allowed 的归属审计

**已建立的关系。**

| 关系 | 结论 | 定理 |
| --- | --- | --- |
| `RfcReader` ⊆ 被 profile 覆盖 | 成立 | `PSH1Conform.rfc_reader_covered` |
| 不含 `ws_colon` 的 profile ⊆ `RfcReader` | 成立 | `PSH1Conform.profiles_in_rfc` |
| 拒绝分支 | 过度近似：任意输入都可回 413/414/431 | `PSH1Conform.allowed_431`、`rfc_reject_breaks_model_property` |
| `RfcReader` 拒绝 RFC 只以 SHOULD 要求拒绝的非文法输入 | 成立：接受 `G@T / HTTP/1.1` 的读方不符合 `Allowed`；RFC 9112 §2.2（#10）、§3.2（#18）对这类输入只是 SHOULD 400 | `allowed_rejects_ungrammatical` |
| `RfcReader` 含有采用 SHOULD 视为错误之选择的读方 | 成立：`lenient_req` 接受带参数的 chunked，#79 是 SHOULD | `rfc_reader_should_choice` |
| 任意一个被当作「MUST 符合」的读方集合，只要包含于 `RfcReader`（或 `Covered`），PS-I 分帧结论就成立 | 成立（桥梁定理） | `must_framing_if_bridge`、`must_framing_if_covered` |
| 桥梁不是自动的 | 在 `RfcReader` 外加一个读方（PS-I 的 CL.0 读方）就失去该性质 | `bridge_needed` |

**profile 的 24 个决策点与 RFC 强度**（依据 `theories/Spec.v` 中每个字段的注释与 `docs/rfc-requirements.md`）：

| 类别 | 决策点 | `Allowed` 的处理 |
| --- | --- | --- |
| MAY | `bare_lf_start`、`bare_lf_fields`、`bare_lf_trailer`、`lenient_request_line`、`te_with_cl`、`cl_duplicates`、`ctl_fields`、`ctl_trailer`（8 个） | 两种取值都允许 |
| SHOULD | `skip_leading_empty`、`other_codings`、`userinfo_ok`、`chunked_params`、`comp_params`（5 个） | 两种取值都允许（包含违反 SHOULD 的取值） |
| MUST 二选一 | `consume_ws_lines`、`unfold_obs_fold_fields`、`unfold_obs_fold_trailer`、`te_in_http10`、`bare_cr_start`、`bare_cr_fields`、`bare_cr_trailer`、`bare_cr_chunk`、`nul_sp_fields`、`nul_sp_trailer`（10 个） | 两个允许的选择都允许 |
| MUST 禁止 | `ws_colon`（1 个） | `lenient_req` 取 false，排除 |

**缺失的关系与状态。**

| 关系 | 状态 | 说明 |
| --- | --- | --- |
| `Allowed` ⊆ MUST 级符合集合 | `UNKNOWN`（有部分证据） | 在 24 个决策点上与 MUST 级一致；其余点上需要逐条证明 `Req lenient_req` 满足 RFC 9112 的全部 MUST，fv-http 尚无形式化的 MUST 符合集合 |
| MUST 级符合集合 ⊆ `Allowed` | `UNKNOWN`，已有规范文本层面的反向证据，但尚无完整的符合性证明 | `allowed_rejects_ungrammatical` 只证明：接受非文法输入 `x_badm` 的读方不符合 `Allowed`。要得到「不成立」，还缺一个独立前提：存在满足全部相关 MUST 义务、并且接受这类输入的读方。RFC 9112 §2.2（#10）对一般的非文法请求只用 SHOULD，RFC 9110 §2.4 也允许在没有特别规定时尝试恢复无效协议元素，这些是反向证据，但不足以证明这样的完整读方符合全部 MUST（PS-F08 更正：原文标为「不成立」）。所以「相对 MUST 级，`Allowed` 是强化翻译」只是候选 |
| `Allowed` 与 MUST+SHOULD 级符合集合 | 不可比或弱化，`UNKNOWN` | `Allowed` 含违反 SHOULD 的读方（`rfc_reader_should_choice`），所以不包含于它；反向包含未知 |
| PS-I 分帧结论在 RFC MUST 级的地位 | `UNKNOWN` | 按 PS25，强化翻译下的正面保证不自动迁移；需要 MUST 符合读方 ⊆ `RfcReader`（或 ⊆ `Covered`）的桥梁；两者都是 `UNKNOWN`，并且前者有规范文本层面的反向证据（PS-F08） |

## PS30 保证的重新归属

| 结论 | PS-II-A 的归属 | PS-II-B 的归属 |
| --- | --- | --- |
| `Ambiguity.req_unique`、`PSH1.h1_coaccept_unique` | 相对 `Allowed`，MUST 级内在 | 模型中任意两个 profile 的性质；经 `h1_intrinsic_framing` 成为**相对 `Allowed` 的内在分帧性质**。RFC MUST 级：`UNKNOWN`，需要桥梁（`must_framing_if_bridge`）；MUST ⊆ `Allowed` 为 `UNKNOWN`，有反向证据（PS29，PS-F08 更正） |
| `PSH1Conform.h1_intrinsic_framing` | MUST 级内在 | 同上（PS-F05） |
| `PSH1.ps1_conditional_framing` | 条件（前提 `Covered`） | 不变；它正是桥梁的较弱形式（`must_framing_if_covered`） |
| `PSH1Conform.rfc_reject_breaks_model_property` | M ⊆ S 不迁移的实例 | 不变；见证在 S 内，沿任何方向都成立 |
| `PSH1Conform.expect_intrinsic_full` | MUST+SHOULD 级内在 | **相对强化合同 `ob82` 内在**；按原文 #82 不内在（`expect_full_not_intrinsic_rfc82`）；按原文是条件保证，条件为「每条请求都触发且无相反指示」（`expect_conditional_triggered`）或更弱的 `NoReuse`（`expect_conditional_noreuse`） |
| `PSH1Conform.expect_not_intrinsic_must` | MUST 级不内在 | 不变（见证在三条义务表的 MUST 级内，#100 一侧依赖 A100）；对完整 RFC 的 MUST 级，见证是否被某条 MUST 排除为 `UNKNOWN`（候选 #141） |
| `PSH1Conform.expect_level` | RFC 的 MUST/SHOULD 分界 | 只区分这张表的强化合同读法与 MUST-only 读法；不是 RFC 的分界（PS-F06、PS23） |
| `PSH1Conform.expect_conditional_must` | MUST 级条件保证，合同「客户端继续发送」 | 不变；合同就是 `ob82`，现在知道可以换成更弱的 `NoReuse` |
| `PSH1Conform.expect_sender_not_enough` | 两个角色共同承担 | 迁移到原文 #82（`sender_not_enough_rfc82`）；#100 一侧依赖 A100 |
| nginx、HAProxy 的分帧保证 | 实现级，经条件保证 | 不变 |
| PS01 K03、K18 的数学成分 | 相对 `Allowed` 内在 | 不变，但明确不是 RFC MUST 级的结论 |
| PS01 K05（Lie 2） | 在三条义务表下只违反 SHOULD | 是否违反 #82 在 `xbeh` 上 UNREPRESENTABLE；规范地位归结为两个解释点（最终响应是否构成相反指示，#141 是否适用于截断后复用），均为 `UNKNOWN`（PS27） |

**这一阶段的结论。** PS-II-A 中能归属于规范的结论，现在都附有它相对的翻译关系：`h1_intrinsic_framing` 相对 `Allowed`，而 `Allowed` 相对 RFC MUST 级是强化翻译的候选，所以 MUST 级归属需要桥梁；Expect 的内在保证相对强化合同 `ob82`，而 #82 的触发与例外在 `xbeh` 上不可表达，按原文它只是条件保证。两处的共同点是：正面保证只沿弱化方向迁移，见证沿强化方向迁移。

## 待办

- MUST 级符合集合的形式化：逐条把 `docs/rfc-requirements.md` 中 RFC 9112 的 MUST 写成读方上的 `nreq`，判断 `Allowed` ⊆ MUST 级是否成立、⊆ `Covered` 的桥梁是否成立。
- A100 的证明：任何符合 #100 的服务器在后端观察上等同于三个动作之一，需要一个更细的服务器载体，属于扩展行为模型，留到下一阶段。
- 把 `ExpectTiming` 的客户端载体扩展到可表达响应到达时机与内容，才能判断 K05 的两个解释点在模型中的后果；本轮按要求不扩展。
