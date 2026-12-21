# PES-III-C2-A：流式合同的组件来源（PES81–PES90）

PES-III-C1（[`pes-v7.md`](pes-v7.md)）的来源矩阵中，`E2EContracts` 的四个流式字段 `c_mono`、`c_prefix`、`c_fin`、`c_iv` 都是 ASSUMED，`c_lim` 是 POLICY。本阶段引用 P3-III-C2-A 的流式组件（`theories/P3Stream.v`：翻译器 Profile、验证器 Profile、它们的参考对象和组合），研究这四个字段能否从组件合同推出。

新增文件 `theories/PESStream.v`（PES83–PES88，14 条定理与引理）和 `theories/PESStreamMigrate.v`（PES89，3 条），全部闭合，没有新增公理。冻结定义不变：ES v1.0、ES-FINAL、SD v1.0、INV v1.0、IL v1.0、Profile v1/v2。组件的状态、事件、观察和联合不变量都由 P3 定义，PES 只做到 ES 参数的投影和合同推导。

**结论。** 三个字段 `c_mono`、`c_fin`、`c_iv` 在原始量化范围上由组件合同推出，`PESStreamMigrate.pes89` 用它们构造原始的 `E2EContracts`，`pes89_final` 恢复 `ESFinal.es_final` 的四个结论，不弱化。`c_prefix` 只能在合法请求域上由组件推出（`PESStream.pes84`），这个受限结果单独保留，不计入已消解的字段；`pes89` 仍以原始全称 `PrefixC` 为前提。`c_lim` 由组件合同决定不了（`PESStream.pes87`），仍是执行策略。

## PES81：四个字段的原始量化范围与语义所有者

| 字段 | ES 定义 | 量化范围 | 语义所有者 | 依赖的 ES 参数 |
| --- | --- | --- | --- | --- |
| `c_mono` | `ESStream.Mono`：`prefix b b' ⇒ prefix (Tp h b) (Tp h b')` | 所有首部 `h`，所有正文 `b`、`b'` | 代理流式翻译器 | `Tp` |
| `c_prefix` | `ESStream.PrefixC`：`prefix b (bd q) ⇒ prefix (Tp (hd q) b) (Tf q)` | 所有请求 `q : R`，包括最终验证从不产生的 `q` | 代理流式翻译器 × 最终翻译 | `Tp`、`Tf`、`hd`、`bd` |
| `c_fin` | `ESStream.FinC`：`fin h b t = Some q ⇒ hd q = h ∧ bd q = b` | `fin` 的所有成功调用 | 代理最终验证器 | `fin`、`hd`、`bd` |
| `c_iv` | `ESStreamLife.IVSound`：`iv h b = true ⇒ Realizable h b` | 所有 `h`、`b` | 代理增量验证器 | `iv`、`fin` |
| `c_lim` | `ESStreamLife.LimC`：`fin h b t = Some q ⇒ lim h < length (Tf q)` | `fin` 的所有成功调用 | 执行策略（转发前的保留量） | `lim`、`Tf`、`fin` |

`c_prefix` 是唯一一个量化范围大于执行可能用到的范围的字段：它约束所有 `q : R`，而 ES 的执行只会处理 `fin` 产生的请求（`ESStreamLife.Legal`）。其他三个字段的量化范围就是组件处理的全部输入。

## PES82：组件到 ES 参数的投影

| 组件（P3） | 参考对象（由 ES 参数构造） | 投影到 ES |
| --- | --- | --- |
| 翻译器 `P : SP (tin H T) bytes` | `P3Stream.TrRef Tp`：每步输出 `Tp` 的增量 | 部分输出 `P3Stream.PartOut` 的拼接对应 `Tp h b`（`P3Stream.TSound`） |
| 翻译器在结束事件后的输出 | `TFullSound fin Tf`：完整输出等于 `Tf q` | `Tf` |
| 验证器 `V : SP (tin H T) (vd R)` | `P3Stream.VRef hd bd fin`：继续、接受（只在可实现的前缀上）、拒绝、确认 `q`（`hd q`、`bd q` 等于已读首部与正文） | 确认事件对应 `fin` 的成功；`IvOf V` 对应 `iv` |

组件满足合同的形式是观察包含 `SObsLe V (VRef …)`、`SObsLe P (TrRef Tp)`（P3-III-B 的 `KTrace` 形式），另加存在性前提：`TProg`（翻译器对任何输入有运行）、`TFullProg`、`FinReal`（`fin` 的每次成功都由验证器的某次运行确认），以及 `iv` 的投影前提 `iv h b = true ⇒ IvOf V h b`。

## PES83：`c_mono` 由累计输出不变量推出

`PESStream.pes83 : SObsLe P (TrRef Tp) → TProg P → Mono H Tp`。全称范围。证明用 P3 的 `stream_mono`（累计输出随运行单调增长）和 `tsound_le`。

- `TProg` 不能去掉：`P3Stream.mono_needs_prog` 给出一个满足 `TSound` 但没有运行、而 `Mono` 不成立的组件。
- 在参考对象本身，前提与字段等价（`P3Stream.trref_prog_iff`：`TProg (TrRef Tp) ↔ Mono`）。推导不是改写，因为别的组件不借助任何 ES 层假设就满足前提：`PESStream.pes83_hdet` 对每个首部决定的翻译器 `HDetTr hb` 证明 `SObsLe (HDetTr hb) (TrRef (hb ++ ·)) ∧ TProg (HDetTr hb)`。

## PES84：`c_prefix` 由部分输出与完整输出的对应推出

`PESStream.pes84`：由 `SObsLe P (TrRef Tp)`、`TFullSound`、`TFullProg`、`FinC` 推出 `PrefixL`，即只在合法请求上成立的 `PrefixC`（PES88 定义）。证明用 P3 的 `stream_prefix_legal`。

- 全称形式 `PESStream.pes84_all` 需要额外前提 `∀q, Legal q`（`fin` 产生所有请求）。这是对 ES 参数的全局假设，本轮不把它计为推导。
- 原因：组件只在实际运行中被观察，从不对 `fin` 产生不了的 `q` 给出输出。`PESStream.pes88_prefix_strict` 是一个 `PrefixL` 成立而 `PrefixC` 不成立的模型，所以组件合同推不出全称 `PrefixC`。

## PES85：`c_fin` 由最终验证合同推出

`PESStream.pes85 : SObsLe V (VRef hd bd fin) → FinReal fin V → FinC`。全称范围。证明先由观察包含得到确认保持（`PESStream.confkeep_le`，用 P3 的 `vref_confkeep`），再用 P3 的 `fin_of_validator`。

- `FinReal` 不能去掉：`P3Stream.confkeep_not_finc` 给出一个满足确认保持、但 `FinC` 不成立的验证器。
- 在参考对象本身：`PESStream.pes85_ref_iff : FinReal fin (VRef hd bd fin) ↔ FinC`。所以这条推导把义务从 ES 参数 `fin` 移到验证器组件：组件只有在确认事件真实对应 `fin` 的成功时才满足前提。

## PES86：`c_iv` 由增量验证合同推出

`PESStream.pes86 : SObsLe V (VRef hd bd fin) → (∀h b, iv h b = true → IvOf V h b) → IVSound fin iv`。全称范围。证明用 P3 的 `vref_sound`、`vsound_le`、`iv_sound`。第二个前提是 `iv` 到验证器接受集的投影。

## PES87：`c_lim` 的独立性

`PESStream.pes87`：在一个合成流式前端上，`Mono`、`PrefixC`、`FinC`、`IVSound` 都成立，取保留量 `lim = 0` 时 `LimC` 成立，取 `lim = 1` 时不成立。所以 `c_lim` 不由四个组件合同决定。它约束的是执行策略（转发前保留多少字节）和翻译输出长度之间的关系，继续作为 POLICY。

## PES88：受限合法域、可达域与全称合同

三种形式，`PrefixC` 为例：

| 形式 | 内容 | 结果 |
| --- | --- | --- |
| 全称 | `PESStream` 之外的原始 `ESStream.PrefixC`：所有 `q` | 组件推不出（`pes88_prefix_strict`）；`pes84_all` 需要 `∀q, Legal q` |
| 合法域 | `PESStream.PrefixL`：`Legal q` 的 `q` | 组件推出（`pes84`）；全称推出合法域形式（`prefixc_l`），反之不成立（`pes88_prefix_strict`） |
| 执行可达域 | 可实现的输入 `Realizable h b` 上 ES281 的结论；P3 的管线 `Pipe VRef (TrRef F)` 每次接受时的输出 | 合法域形式加 `FinC` 推出 ES281 的结论（`pp_pr_on`、`pes84_pp`）；管线上的输出安全见 `P3Stream.pipe_safe`（前提同样是合法域形式） |

另外三个字段的组件结果都在原始量化范围上成立，没有受限形式与全称形式的差别。

ES 的冻结证明中，`PrefixC` 在 `ESStreamLife`、`ESStreamResp`、`ESStreamRoute`、`ESXStream`、`ESE2E`、`ESE2EBody` 中是 Section 假设。`ESStreamLife.pp_pr`（ES281）只在 `fin` 产生的请求上使用它（`pp_pr_on`），但其余用法是否也都只在合法请求上，本轮没有逐条审计，也没有改写冻结证明（PES-O32）。

## PES89：合同入口的扩展

`PESStreamMigrate.pes89` 的前提分为三类：

1. 原有组件合同，与 `PESMigrate.pes69` 相同：`ProfileContracts`、`CodecContracts`、`InfoContracts`、`CtxContracts`、`HvContract`。
2. 流式组件合同 `StreamContracts`：`SObsLe Ptr (TrRef Tp)`、`TProg Ptr`、`SObsLe Vld (VRef hd bd sfin)`、`FinReal sfin Vld`、`iv` 投影。
3. 保留原样的 ES 字段 `RemainingS`：`RdOnline`、`PrefixC`（全称）、`LimC`、`ef [] = None`。

`PESStreamMigrate.pes89_remaining` 由 2 和 3 推出 `PESMigrate.RemainingES`；`pes89` 推出原始的 `E2EContracts`；`pes89_final` 推出 `ESFinal.es_final` 的四个结论，陈述与 `PESMigrate.pes69_final` 相同。

按要求区分三类结果：

| 类别 | 结果 | 是否计入已消解的 ES 合同 |
| --- | --- | --- |
| 恢复原始 `E2EContracts` 的全称版本 | `c_mono`（`pes83`）、`c_fin`（`pes85`）、`c_iv`（`pes86`），经 `pes89` | 计入 |
| 只保证合法域的受限版本 | `c_prefix` 的 `pes84`、`pes84_pp`、`pp_pr_on` | 不计入，单独保留 |
| 只保证执行可达域的版本 | `pes84_pp`（可实现输入上的 ES281 结论）；`P3Stream.pipe_safe`（P3 管线的接受输出） | 不计入，单独保留 |

`pes89` 没有使用第二、三类结果；`c_prefix` 在 `pes89` 中仍是 ES 字段。

## PES90：16 项合同的来源矩阵（更新）

`derivation_kind` 的定义与 PES-F08 相同（[`pes-v7.md`](pes-v7.md) PES70）。与 PES70 相比只改动流式四行和 `c_lim` 一行的来源列。

| contract_field | semantic_owner | source_profile | derivation_theorem | derivation_kind | additional_assumptions | refinement_preservation | status | evidence_level |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `c_sy_init` | 编码器 + 解码器（各自对共同语义） | `P3Codec.EncP`、`P3Codec.DecP`、`SyAbs` | `PESCodec.pes63` | DERIVED | 共同参考初始表 `t0` | 初始事实是状态性质，不由观察精化决定 | 由组件合同推出 | M；实例 M-inst（`pes64_http`） |
| `c_sy_step` | 编码器 + 解码器 | `P3Codec.EncContract`、`P3Codec.DecContract` | `PESCodec.pes64`、`PESCodec.pes64_fields` | DERIVED | 编码器合同覆盖全部字段列表；真子集合法域见 PES80、PES-O30 | `KTrace`、`KStep` 不保持（`pes68_echo_lost`） | 由组件合同推出（全集合法性时） | M；实例 M-inst |
| `c_info` | 客户端（对共同规范） | 判定 Profile `Pi` | `PESCross.pes65_info` | DECOMPOSED | 投影、正确性、一个全状态 | 可靠性保持，全性不保持 | 分解为三项客户端假设 | M（条件）；客户端行为 A |
| `c_faithful` | 后端读取器 × 写出语言 | Profile v1 `PContract` + `CompatB` | `PESH1.pes_faithful` | DERIVED | `CompatB b L` | — | 条件推出（PES-I） | M |
| `c_stable` | 后端读取器 | Profile v1 `WellFormed` | `PESH1.pes_stable` | DERIVED | — | — | 推出 | M |
| `c_online` | 后端响应写出 × 代理响应读取 | 无（P3 没有响应方向组件） | — | ASSUMED | — | — | 保留为 ES 字段 | M-inst（`ESBytesRFC.rfc_online`） |
| `c_ctx` | 派发方 × 读取方 | 两个局部解释合同 + `XIntent` | `PESCross.pes67_ctx` | DECOMPOSED | 跨组件意图合同 `XIntent` | 不适用 | 分解为局部合同 + 独立组合合同 | M（条件） |
| `c_mono` | 代理流式翻译器 | `P3Stream.TrRef`、`P3Stream.TProg` | `PESStream.pes83`、`PESStreamMigrate.pes89` | DERIVED | 翻译器进展 `TProg`（不可去，`P3Stream.mono_needs_prog`） | 观察包含下保持（`P3Stream.tsound_le`）；`TProg` 不随包含传递 | 由组件合同推出，原始全称范围 | M；实例 `PESStream.pes83_hdet`、`P3Stream.h2_stream` |
| `c_prefix` | 代理流式翻译器 × 最终翻译 | `P3Stream.TFullSound`、`P3Stream.TFullProg` | 受限：`PESStream.pes84`（合法域） | ASSUMED | 全称形式需 `∀q, Legal q`（`PESStream.pes84_all`） | 合法域形式在观察包含下保持 | 保留为 ES 字段；合法域受限定理单独保留，不计入 | 受限 M；全称 A；反例 `PESStream.pes88_prefix_strict` |
| `c_fin` | 代理最终验证器 | `P3Stream.VRef`、`P3Stream.FinReal` | `PESStream.pes85`、`PESStreamMigrate.pes89` | DERIVED | 确认事件实现 `fin`（`FinReal`，不可去，`P3Stream.confkeep_not_finc`） | 确认保持在观察包含下保持；`FinReal` 不随包含传递 | 由组件合同推出，原始全称范围 | M；参考对象上等价 `PESStream.pes85_ref_iff` |
| `c_iv` | 代理增量验证器 | `P3Stream.VRef`、`P3Stream.IvOf` | `PESStream.pes86`、`PESStreamMigrate.pes89` | DERIVED | `iv` 是验证器接受集的投影 | 可靠性在观察包含下保持（`P3Stream.vsound_le`） | 由组件合同推出，原始全称范围 | M |
| `c_lim` | 执行策略 | 不是组件行为 | — | POLICY | — | — | 保留；不由四个组件合同决定（`PESStream.pes87`） | M-inst（`ESStreamLifeH2.lim2_ok`） |
| `c_faith` | 后端读取器 × 翻译输出 | Profile v1 `PContract` + `CompatB` + `tw` | `PESH1.pes_faith` | DERIVED | 翻译输出落在 `L` 中 | — | 条件推出（PES-I） | M |
| `c_stab` | 后端读取器 | Profile v1 `WellFormed` | `PESH1.pes_stab` | DERIVED | — | — | 推出 | M |
| `c_ef` | 后端提前响应 | 无（P3 没有响应方向组件） | — | ASSUMED | — | — | 保留 | M-inst（`ESStreamRespH2.efc2`） |
| `c_hv` | 代理 HTTP/2 前端（两个子模型） | `HvRefines` | `PESCross.pes67_hv`（等价） | EQUIVALENT | — | 可靠性方向在验证器轨迹包含下保持 | 等价改写 | M |

计数：DERIVED 9 项（原 6 项加 `c_mono`、`c_fin`、`c_iv`）；DECOMPOSED 2 项（`c_info`、`c_ctx`）；EQUIVALENT 1 项（`c_hv`）；ASSUMED 3 项（`c_online`、`c_prefix`、`c_ef`）；POLICY 1 项（`c_lim`）。共 16 项。

新增三项 DERIVED 的性质：每一项都是“组件对参考对象的观察包含 + 一个存在性前提（进展、确认实现、`iv` 投影）⇒ 字段”。在参考对象本身，前提与字段等价（`trref_prog_iff`、`pes85_ref_iff`），所以推导的作用是把义务从 ES 参数移到组件运行：实现是否满足这些组件合同，仍需实现证据（EVIDENCE_GAP）。`c_prefix` 不计入：只有合法域上的受限定理。

## 充分、必要与等价

- 单向（充分）：`pes83`、`pes84`、`pes84_all`、`pes84_pp`、`pp_pr_on`、`pes85`、`pes86`、`pes89_remaining`、`pes89`、`pes89_final`、`prefixc_l`、`confkeep_le`、`pes85_ref`。
- 等价：`pes85_ref_iff`（只在参考验证器上），P3 的 `trref_prog_iff`（只在参考翻译器上）。
- 必要性（前提不可去，由 Rocq 反例）：`TProg` 对 `pes83`（`P3Stream.mono_needs_prog`）；`FinReal` 对 `pes85`（`P3Stream.confkeep_not_finc`）。
- 反例与边界：`pes88_prefix_strict`（合法域形式严格弱于全称形式）、`pes87`（`c_lim` 独立）。
- 未确定：`pes84_all` 的全局合法性前提是否必要；`pes86` 的 `iv` 投影前提是否可以弱化。都没有反例，记为 OPEN（PES-O32、PES-O33）。

## 未决义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O32 | 审计 ES-FINAL 流式路径中 `PrefixC` 的每一处使用是否只在合法请求上；若是，需要把冻结证明改写为以 `PrefixL` 为假设的版本，`pes89` 才能把 `c_prefix` 计入。本轮不改写冻结证明 | OPEN |
| PES-O33 | `pes86` 的 `iv` 投影前提能否弱化（例如由验证器组件的接受条件直接给出 `iv`） | OPEN |
| PES-O34 | `c_online`、`c_ef` 的组件来源：需要响应方向的流式组件（P3 目前没有） | OPEN |
| PES-O35 | 实际代理实现是否满足 `TrRef`、`VRef` 的观察包含与存在性前提 | EVIDENCE_GAP |
| PES-O28 | 翻译器 Profile 与 ES 完整缓冲路径的对应 | 不变（PES82–PES86 处理的是流式路径，与 `TransP` 的完整缓冲路径无关） |
