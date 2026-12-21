# PS-II 总结报告（PS-I 到 PS-II-C，PS01–PS40）

本文闭合协议安全基础（PS）的第一部分：PS-I（PS01–PS10）、PS-II-A（PS11–PS20）、PS-II-B（PS21–PS30）、PS-II-C（PS31–PS40），以及 PS-F01 到 PS-F10 的修正。阶段报告分别是 [`ps-v1.md`](ps-v1.md)、[`ps-v2.md`](ps-v2.md)、[`ps-v3.md`](ps-v3.md)、[`ps-v4.md`](ps-v4.md)；本文只做整理、重新评价与冻结，不引入新的定义。

<!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize = 215 -->

## 1. 状态与冻结（PS-II-F05）

- `theories/PS*.v` 八个文件共 215 条定理、引理与推论，全部 `Closed under the global context`，没有 `Admitted`、公理或 `Parameter`（`scripts/check-ps.sh`）。
- **冻结。** 62 个核心定义与 95 条核心定理的陈述（第 2 节）由 `scripts/ps-freeze.py` 打印（`Set Printing All`，定义沿 PS 名字传递闭包，定理只打印陈述），连同 SHA-256 写入 [`ps-ii-freeze.txt`](ps-ii-freeze.txt)，共 204 段文本。`scripts/check-ps.sh` 每次运行 `ps-freeze.py --check`：任何核心定义的含义或核心定理的陈述改变都会失败。证明、注释、辅助引理与新文件不受影响，所以 PS-III 只在新文件中增加结果。解冻只能通过 `ps-freeze.py --write`，并且必须在文档中说明。
- 各阶段的计数旁有 `ps-count` 标记，`check-ps.sh` 按同一规则重新统计并比对（PS-F04）。

| 阶段 | 文件 | 新增 | 累计 |
| --- | --- | --- | --- |
| PS-I | `PSDefs.v` 23、`PSH1.v` 29 | 52 | 52 |
| PS-II-A | `PSConform.v` 18、`PSH1Conform.v` 29 | 47 | 99 |
| PS-II-B | `PSAdequacy.v` 32、`PSH1Adequacy.v` 29 | 61 | 160 |
| PS-II-C | `PSRealize.v` 44、`PSH1Realize.v` 11 | 55 | 215 |

## 2. 核心定理与依赖关系（PS-II-F02）

### 2.1 依赖图

```mermaid
graph TD
  subgraph 复用的既有结果
    RU["Ambiguity.req_unique / Stream.stream_comparable"]
    PF["PFTransfer.safe_transfer / ObsEq / Observable<br/>PFExpress.Expressible"]
    ET["ExpectTiming.expect_timing_safe<br/>expect_abort_reuse_desyncs / expect_skip_smuggles"]
    BC["BlindCompare.ngx_/hap_accept_bound_false"]
    SP["Main.spec_sound / spec_complete; Spec.Allowed"]
  end
  D["PSDefs：四种差异、CoAcceptUnique、Below<br/>below_common_coaccept、coaccept_unique_join"]
  H1["PSH1：h1_below_lenient、h1_coaccept_unique<br/>ps1_conditional_framing"]
  C["PSConform：oblig、SysConf、Intrinsic/Conditional/ImplSafe<br/>model_transfer、down_transfer2"]
  H1C["PSH1Conform：rfc_reader_covered、h1_intrinsic_framing<br/>expect_intrinsic_full、expect_not_intrinsic_must"]
  A["PSAdequacy：nreq、SysConfJ、TRel、Unrep、Box/Dia<br/>迁移方向"]
  H1A["PSH1Adequacy：r82_unrep、ob82_strong<br/>expect_full_not_intrinsic_rfc82、must_framing_if_bridge"]
  R["PSRealize：expressible_iff、BoxW/DiaW、Finer<br/>迁移、AdmRobust"]
  H1R["PSH1Realize：r82_unrep_w、expect_rfc82_not_intrinsic_w"]
  RU --> H1
  D --> H1
  SP --> H1
  PF --> C
  D --> C
  C --> H1C
  H1 --> H1C
  SP --> H1C
  ET --> H1C
  BC --> H1C
  C --> A
  A --> H1A
  H1C --> H1A
  ET --> H1A
  PF --> R
  A --> R
  R --> H1R
  H1A --> H1R
```

### 2.2 核心定理（冻结的 95 条陈述，按阶段）

| 阶段 | 结论 | 定理 |
| --- | --- | --- |
| PS-I | 两个读方都在同一个读方之下就共同接受唯一；对两个读方这也是必要的 | `PSDefs.below_common_coaccept`、`coaccept_unique_join` |
| PS-I | 单请求唯一 ⇒ 流可比，逆不成立 | `PSDefs.coaccept_stream_comparable`、`stream_eq_not_coaccept` |
| PS-I | 每个 profile 都在 `lenient` 之下；任意两个 profile 共同接受唯一 | `PSH1.h1_below_lenient`、`h1_coaccept_unique` |
| PS-I | 条件分帧定理；歧义必然来自越出 profile 的读法；覆盖前提非平凡 | `PSH1.ps1_conditional_framing`、`ps1_ambiguity_needs_uncovered`、`cl0_reader_not_covered`、`h1_coaccept_te_cl` |
| PS-II-A | 三层行为集合的迁移方向（复用 PF） | `PSConform.model_transfer`、`under_no_transfer`、`down_transfer2` |
| PS-II-A | 三类保证的关系与反例 | `PSConform.intrinsic_conditional`、`conditional_not_intrinsic`、`impl_from_conditional`、`intrinsic_level`、`level_not_intrinsic`、`coagree_not_transitive` |
| PS-II-A | 符合 `Allowed` ⇒ 被覆盖，逆不成立；相对 `Allowed` 的内在分帧性质 | `PSH1Conform.rfc_reader_covered`、`lenient_not_rfc_reader`、`h1_intrinsic_framing` |
| PS-II-A | 不足近似的实例；nginx、HAProxy 不被覆盖 | `PSH1Conform.rfc_reject_breaks_model_property`、`ngx_not_covered`、`hap_not_covered` |
| PS-II-A | Expect：强化合同读法下内在，MUST 级不内在，MUST 级加合同后成立，只有发送方不够 | `PSH1Conform.expect_intrinsic_full`、`expect_not_intrinsic_must`、`expect_conditional_must`、`expect_sender_not_enough` |
| PS-II-B | 去掉触发或例外是强化 | `PSAdequacy.drop_trig_stronger`、`drop_exc_stronger` |
| PS-II-B | SHOULD 理由谓词：介于两极之间；对不受约束的 `J` 稳健 ⇔ MUST 级 | `PSAdequacy.sysconfj_between`、`should_robust_iff_must` |
| PS-II-B | 翻译关系互斥、可判定时完备；不可表达时无等价翻译，默认取真/假分别是弱化/强化；`Box`/`Dia` 最优 | `PSAdequacy.trel_unique`、`trel_cases`、`unrep_no_exact`、`unrep_true_weak`、`unrep_false_strong`、`box_greatest`、`dia_least` |
| PS-II-B | 迁移方向：安全性质沿弱化，见证沿强化 | `PSAdequacy.exact_transfer`、`weak_transfer`、`strong_gap_transfer`、`strong_witness_transfer`、`strong_no_transfer`、`incomp_no_transfer`、`weak_witness_no_transfer`、`sysconf_mono` |
| PS-II-B | #82 在 `xbeh` 上不可表达，`ob82` 是必然像且严格更强 | `PSH1Adequacy.r82_unrep`、`ob82_box`、`ob82_strong` |
| PS-II-B | 自由上下文、三条义务的形式模型中，按原文 #82 Expect 保证不内在（可实现执行与完整义务集合上 `UNKNOWN`，PS-F12）；触发时成立；`NoReuse` 严格更弱且充分，不由 #82 推出 | `PSH1Adequacy.expect_full_not_intrinsic_rfc82`、`expect_conditional_triggered`、`expect_conditional_noreuse`、`noreuse_weaker`、`noreuse_not_from_rfc82`、`sender_not_enough_rfc82` |
| PS-II-B | `ob100` 在动作字母表上等价 | `PSH1Adequacy.ob100_alphabet`、`skip_nocontent` |
| PS-II-B | MUST 级桥梁；桥梁不是自动的；`Allowed` 拒绝只被 SHOULD 拒绝的输入、含 SHOULD 错误选择 | `PSH1Adequacy.must_framing_if_bridge`、`must_framing_if_covered`、`bridge_needed`、`allowed_rejects_ungrammatical`、`rfc_reader_should_choice` |
| PS-II-C | 可表达 ⇔ 在可实现观察类上恒定；不可表达 ⇔ 存在分裂观察 | `PSRealize.expressible_iff`、`const_box_expresses`、`unrepw_iff_split`、`unrepw_not_expressible` |
| PS-II-C | 空观察类；三分法互斥，完备需可判定前提 | `PSRealize.box_vacuous`、`dia_empty`、`box_dia_img`、`box_split_excl`、`notdia_split_excl`、`box_notdia_excl`、`trichotomy_dec` |
| PS-II-C | 观察精化与可实现集合变化下的迁移 | `PSRealize.factor_finer`、`const_finer`、`unrepw_coarser`、`const_restrict`、`unrepw_enlarge`、`coarser_loses`、`restrict_gains` |
| PS-II-C | 受限保证与见证 | `PSRealize.dia_guarantee`、`box_witness`、`guarantee_restrict`、`witness_restrict_lost` |
| PS-II-C | 显式可接受理由下的 SHOULD 稳健性 | `PSRealize.adm_robust_full`、`adm_robust_must` |
| PS-II-C | #82 结论的可实现性前提 | `PSH1Realize.r82_unrep_w`、`r82_const_quiet`、`r82_const_triggered`、`ob82_boxw`、`boxw_ob82`、`expect_rfc82_not_intrinsic_w`、`expect_intrinsic_triggered_w` |

### 2.3 迁移方向总表

| 操作 | 安全性质（正面保证） | 见证 | 可表达性 | 不可表达性 | 定理 |
| --- | --- | --- | --- | --- | --- |
| 形式谓词相对原文弱化（S ⊆ F） | 迁移 | 不一定 | — | — | `weak_transfer`、`weak_witness_no_transfer` |
| 形式谓词相对原文强化（F ⊆ S） | 仅当差集上也成立 | 迁移 | — | — | `strong_gap_transfer`、`strong_witness_transfer` |
| 增强观察信息 | — | — | 保持 | 可能消失 | `const_finer`、`coarser_loses` |
| 削弱观察信息 | — | — | 可能消失 | 保持 | `unrepw_coarser` |
| 缩小可实现行为集合 | 保持 | 可能丢失 | 保持 | 可能消失 | `guarantee_restrict`、`witness_restrict_lost`、`const_restrict`、`restrict_gains` |
| 扩大可实现行为集合 | 可能丢失 | 保持 | 可能消失 | 保持 | `unrepw_enlarge`、`dia_restrict` |

## 3. 外部主张的重新评价（PS-II-F03）

PS01 的 K01–K20 取自 Kettle *HTTP/1.1 Must Die*，原文引文已于 2026-12-20 逐字核对（[`ps-v1.md`](ps-v1.md) PS01）。下表在 PS-I 的评价上加入 PS-II 的归属、翻译与可实现性结论。分类沿用 PS02：M 数学、E 经验、P 概率、G 工程建议。状态 `UNKNOWN`、`OUT_OF_SCOPE` 保留，不因 PS-II 而改为确定结论。

| 编号 | 分类 | PS-I 评价 | PS-II 后的评价 | 依据 |
| --- | --- | --- | --- | --- |
| K01 | E + G | 一致 | 不变。数学成分（RFC 允许的选择本身不产生共同接受下的边界歧义）是**相对 `Allowed` 的内在分帧性质**；RFC MUST 级的地位 `UNKNOWN`（PS-Open-01）。"fatal" 不评价 | `h1_intrinsic_framing`、`must_framing_if_bridge` |
| K02 | M | 一致（模型结构） | 不变 | 模型构造 |
| K03 | M | 一致；RFC 内读法上已证不存在 | 改为：两个符合 `Allowed` 的读方**处理同一输入**、按 `CoAcceptUnique` 的观察关系比较时，已证不存在共同接受下的边界歧义；归属到 RFC MUST 级需要桥梁，桥梁 `UNKNOWN`。模型中的歧义见证需要至少一方不符合 `Allowed`（`cl0_not_rfc`）。转发、重新编码或多组件组合下的歧义（双方看到的不是同一输入）不在这条定理内，为 `UNKNOWN`，交由 PS-III 评价（PS-F11） | `h1_intrinsic_framing`、`bridge_needed` |
| K04 | M | 一致；细化 | 不变 | PS03、`Stream.stream_comparable` |
| K05 | M | 一致（已有见证）；客户端动作的 RFC 地位 `UNKNOWN` | 模型见证保留：不来自任何 `BoundaryAmb` 的 0.CL 分歧。PS-I 原文「客户端在看到最终响应后停发」应读作「客户端停发」：`xbeh` 不记录客户端是否收到响应。该动作是否违反 #82 在 `xbeh` 上不可表达；两个指定完整行为可实现足以推出这一点，可实现性本身是外部义务。规范地位归结为两个解释点（最终响应是否构成明确相反指示；RFC 9110 §8.6 #141 是否适用于截断后复用），仍为 **`UNKNOWN`** | `r82_unrep`、`r82_unrep_w`、`expect_full_not_intrinsic_rfc82`、[`ps-v3.md`](ps-v3.md) PS27 |
| K06 | E | `OUT_OF_SCOPE`（实测） | 不变 | — |
| K07 | M | `OUT_OF_SCOPE`（响应方向） | 不变 | — |
| K08 | M | `OUT_OF_SCOPE` | 不变 | — |
| K09 | E + M | 一致 | 不变；PS-III 研究组合 | PS09 |
| K10 | E | `OUT_OF_SCOPE` | 不变 | — |
| K11 | E + P | `UNKNOWN` | 不变。若读成「任意两个符合 RFC 的解析器都可能切出不同边界」，模型在 `Allowed` 下否定这一读法，但 RFC MUST 级的对应 `UNKNOWN`；原文更可能指部署层面，模型不判断 | `h1_intrinsic_framing` |
| K12 | P | 不可形式化 | 不变 | — |
| K13 | M + G | `OUT_OF_SCOPE`（PS-IV） | 不变 | — |
| K14 | P | 不可形式化 | 不变 | — |
| K15 | E + M | `OUT_OF_SCOPE`（PS-IV） | 不变 | — |
| K16 | G | `OUT_OF_SCOPE`（PS-V） | 不变 | — |
| K17 | G | `OUT_OF_SCOPE`（PS-V） | 不变；其中可严格陈述的防御（逐跳校验、拒绝带体的 GET/HEAD/OPTIONS）的充分性与必要性移到 PS-III。PS-II 的相关事实：防御合同可能包含不必要的限制（`noreuse_weaker`） | `TwoHop.validation_each_safe`、`BodyDev.faithful_xspec` |
| K18 | M | 一致；模型给出精确条件 | 条件陈述改为相对 `Allowed`，并限定在同一输入上：两个读方处理同一字节串时，若共同接受下边界不同，至少一方不符合 `Allowed`（或越出所有 profile）；RFC MUST 级的对应 `UNKNOWN`。原文的「such a front-end」会转发并可能重新编码请求，后端看到的是前端写出的字节，不是原始输入；这种情形下「前端读法必须不符合 `Allowed`」**不是**已证结论，为 `UNKNOWN`，交由 PS-III 评价（PS-F11） | `h1_coaccept_unique`、`rfc_reader_covered` |
| K19 | E | 不可形式化 | 不变 | — |
| K20 | E | 只登记 | 不变 | — |

## 4. 外部假设与未完成的证明义务（PS-II-F04）

### 4.1 开放问题（不要求在 PS-II 内解决）

| 编号 | 开放问题 | 当前状态 | 影响的结论 |
| --- | --- | --- | --- |
| PS-Open-01 | `Allowed` 与完整 RFC MUST 符合集合的包含关系 | 两个方向都 `UNKNOWN`；「MUST ⊆ `Allowed`」有规范文本层面的反向证据（#10、#18 为 SHOULD） | `h1_intrinsic_framing` 的 MUST 级归属；K01、K03、K11、K18 |
| PS-Open-02 | RFC 原文与形式化义务的一致性 | 只审计了 #82（强化，触发与例外不可表达）、#100（动作字母表上等价，依赖 A100）与 `Allowed` 的 24 个决策点（按字段注释分类，未形式证明） | 所有经义务表陈述的结论 |
| PS-Open-03 | 合理理由集合 `Adm` 的具体语义 | 未给出；`AdmRobust` 介于 MUST 与 `LFull` 之间 | SHOULD 级结论的现实解读 |
| PS-Open-04 | A100：符合 #100 的服务器在后端观察上等同于 `S100Read`、`SFinalRead`、`SFinalClose` 之一 | 未证明 | `ob100` 一侧的全部迁移 |
| PS-Open-05 | 可实现集合 `W` 的现实证据 | 未给出；PS39 的结论都以显式可实现性前提陈述 | `r82_unrep_w`、`expect_rfc82_not_intrinsic_w`；K05 |
| PS-Open-06 | `NoReuse` 是否为最弱充分条件 | 只证明它严格弱于 `ob82` 且充分 | Expect 防御合同的必要性 |

### 4.2 其他外部假设

| 假设 | 性质 | 位置 |
| --- | --- | --- |
| `Covered`：实现的读法被某个 profile 覆盖 | 条件分帧定理的显式前提，PS 不对任何实现证明 | PS10，`limitations.md` O9 |
| K05 的两个解释点：最终响应是否构成 #82 的「明确相反指示」；#141 是否适用于截断后复用 | 规范解释，`UNKNOWN` | [`ps-v3.md`](ps-v3.md) PS27 |
| `(xb_abort, ctx_quiet)`、`(xb_abort, ctx_loud)` 可实现 | 对协议执行的外部义务（PS-Open-05 的实例），是充分前提不是必要前提 | [`ps-v4.md`](ps-v4.md) PS39 |
| `docs/rfc-requirements.md` 中条款的强度与适用角色 | 由抽取脚本与人工分类给出，不由 Rocq 证明 | `rfc-requirements.md` |
| K01–K20 引文与语境 | 2026-12-20 逐字核对 | [`ps-v1.md`](ps-v1.md) PS01 |
| `theories/Spec.v` 中 `te_with_cl` 注释写 §6.3（应为 §6.1） | 冻结的主规范中的注释错误，不影响定义 | [`ps-v3.md`](ps-v3.md) PS-F03 |

### 4.3 已知的证明边界

- 只覆盖 RFC 9112 请求方向的已形式化片段；响应方向（`RAllowed`）、转发、HTTP/2/3 不在 PS-II 内。
- `Allowed` 的拒绝分支是过度近似（任意输入可回 413/414/431），依赖拒绝分支的性质不从模型迁移到规范（`rfc_reject_breaks_model_property`）。
- 三分法 `BoxW`/`¬DiaW`/`Split` 的完备性只在可判定前提下证明（PS-F10）。
- 观察精化只有「由函数得到 ⇒ 更细」一个方向。

## 5. 冻结的阶段结论

1. **PS-I。** 在已形式化的请求解析片段内，任意两个 profile 共同接受同一输入时剩余字节相同、请求满足 `req_sim`；close 标志等其他差异另行评价。RFC 允许的差异不必然导致共同接受时的边界歧义；这不证明 HTTP/1.1 整体安全，也不否定 Kettle 关于实现、Expect 类 desync 与 HTTP/2 的判断。
2. **PS-II-A。** PS-I 的分帧结论是**相对 `Allowed` 的内在分帧性质**；将其归属于 RFC MUST 级符合性，需要额外的规范覆盖证明或明确的充分性假设。Expect 的分帧保证在强化合同 `ob82` 读法下内在、在 MUST 级不内在，需要发送方与接收方共同承担；`expect_level` 不是 RFC 的 MUST/SHOULD 分界。nginx、HAProxy 的保证是实现级的。
3. **PS-II-B。** 形式义务相对 RFC 原文有等价、强化、弱化、不可比四种关系，以及载体上的不可表达；正面保证沿弱化迁移，见证沿强化迁移。`ob82` 是 #82 的强化翻译；在自由上下文及当前三条义务构成的形式模型中，采用 R82 后，无法获得原有的内在保证；对于可实现的协议执行及完整 RFC 义务集合，结论仍为 `UNKNOWN`（PS-F12，与 PS39、PS40 一致）；`NoReuse` 是严格更弱的充分合同。对所有不受约束的理由谓词稳健的保证等价于 MUST 级保证，现实中的合理理由需要 `Admissible J` 假设。
4. **PS-II-C。** 一条规范性质能被模型精确表达，当且仅当它在每个可实现的观察等价类上恒定。不可表达结论以具体完整行为的可实现性为充分前提；排除这些行为只说明已有见证不能再用，不推出可表达。

## 6. 下一阶段：PS-III

PS-III 研究协议安全保证的系统组合：多个 HTTP 组件各自具备已证明的安全保证时，在什么条件下整个系统继承这一保证。优先复用 SD、DA、IL、IP、ES、INV 与主线已有的组合定理，评价公开防御主张（K17 等）的充分性、必要性与适用边界，不再扩展 PS 的元理论。PS-II 的核心定义与陈述已冻结，PS-III 只在新文件中工作。PS-III-A、PS-III-B、PS-III-C1、PS-III-C2、PS-III-D1、PS-III-D2 的报告见 [`ps-v5.md`](ps-v5.md)、[`ps-v6.md`](ps-v6.md)、[`ps-v7.md`](ps-v7.md)、[`ps-v8.md`](ps-v8.md)、[`ps-v9.md`](ps-v9.md)、[`ps-v10.md`](ps-v10.md)。PS-III 已闭合并冻结，总结见 [`ps-iii.md`](ps-iii.md)；PS-II 的冻结清单在 PS-III 中保持不变。
