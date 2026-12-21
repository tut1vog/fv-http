# PES-F11、PES-III-D2：从系统 Profile 到可观察安全（PES111–PES120）

PES-III-D1（[`pes-v11.md`](pes-v11.md)）在原实例上恢复了 ES-FINAL 的四项结论。本阶段做两件事。第一，按评审决定把合同矩阵分成两层（PES-F11）。第二，把 P3 的系统精化接到 PES 的外部观察保证上（PES111–PES120）。P3 一侧的系统精化来自 P3-III-D2，见 `P3ADec.async_system_refines`。PES 一侧的外部观察保证来自 PES-III-B，见 `PESObs.pes55`。顺序观察取自 P3-III-D3 的 `P3Ord`。

新增文件：

- `theories/PESSys.v`：PES112–PES118。
- `theories/PESSysEntry.v`：PES119 与合成实例。

两个文件全部闭合，没有新增公理。冻结定义与定理没有修改，只被引用。被引用的有 `PESObs`、`PESJoint`、`PESJointInstance`、`P3ADec`、`P3Ord`、`ESE2E`、`ESFinal`。

**结论。**

- 双端执行可以写成一个 P3 系统 `PESSys.JSys`。它的输入是写出方取得的输入，输出是后端的提交。它的顺序观察恰好是各条双端执行的外部观察去掉关闭事件后的结果（`PESSys.pes113`）。
- 系统契约下，`JSys` 在顺序观察上包含于写出方与理想视图读取器的异步组合 `aseq W Vview`（`PESSys.pes112`）。
- PES 的两条外部保证 `Guar` 和 `Causal` 都只依赖可见观察 `VObs`：
  - `Guar` 逐条观察只读输入序列与提交序列。
  - `Causal` 对单条观察依赖交错顺序（`PESSys.pes114_causal_order`）。但对整个系统，它等价于可见观察上的计数界（`PESSys.pes116_iff`）。
  - 因此两者都沿 `VObsLe` 迁移，不需要分解满足顺序条件。
- 统一定理 `PESSysEntry.pes119` 由以下前提推出系统 `I` 的每条顺序观察都满足 `Guar` 与 `Causal`：
  - 异步分解、局部 `KStep` 精化、联合不变量、参考组合的一致性（P3-107）；
  - 参考系统与 `JSys` 的可见对应；
  - 系统契约。
- 加上顺序条件 `OrdDec` 与顺序对应后，任何对 `JSys` 成立的顺序观察性质都对 `I` 成立（`PESSysEntry.pes119_ord`）。
- 合成实例 `PESSysEntry.pes119_instance` 走通了验收要求的五层链。

内部性质（`SDSafeSt`、`Attr`）不能由外部观察包含得到（`PESSys.pes114_hidden`）。只有在状态对应下，它们才对与 `I` 有相同输入、提交的参考执行成立（`PESSysEntry.pes119_state`）。

## PES-F11：双层合同矩阵

评审决定原合同矩阵保持不变，另建 ES-FINAL 结论的实际依赖矩阵。

## PES-F11-A：原始字段矩阵

与 PES110 相同。字段本身的分类不变。

| contract_field | semantic_owner | source_profile | derivation_theorem | derivation_kind | additional_assumptions | refinement_preservation | status | evidence_level |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `c_sy_init` | 编码器 + 解码器（各自对共同语义） | `P3Codec.EncP`、`P3Codec.DecP`、`SyAbs` | `PESCodec.pes63` | DERIVED | 共同参考初始表 `t0` | 初始事实是状态性质，不由观察精化决定 | 由组件合同推出 | M；实例 M-inst（`pes64_http`） |
| `c_sy_step` | 编码器 + 解码器 | `P3Codec.EncContract`、`P3Codec.DecContract` | `PESCodec.pes64`、`PESCodec.pes64_fields` | DERIVED | 编码器合同覆盖全部字段列表；真子集合法域见 PES80、PES-O30 | `KTrace`、`KStep` 不保持（`pes68_echo_lost`） | 由组件合同推出（全集合法性时） | M；实例 M-inst |
| `c_info` | 客户端（对共同规范） | 判定 Profile `Pi` | `PESCross.pes65_info` | DECOMPOSED | 投影、正确性、一个全状态 | 可靠性保持，全性不保持 | 分解为三项客户端假设 | M（条件）；客户端行为 A |
| `c_faithful` | 后端读取器 × 写出语言 | Profile v1 `PContract` + `CompatB` | `PESH1.pes_faithful` | DERIVED | `CompatB b L` | — | 条件推出（PES-I） | M |
| `c_stable` | 后端读取器 | Profile v1 `WellFormed` | `PESH1.pes_stable` | DERIVED | — | — | 推出 | M |
| `c_online` | 响应读取器（对写出方的序列化） | `P3Resp.RdRef`、`P3Resp.RdReal` | `PESResp.pes93`、`PESResp.pes94`、`PESResp.pes95_online`、`PESEntry.pes99` | DERIVED | 读取器实现 `rd`（`RdReal`，不可去，`P3Resp.ref_needs_real`）；`kp` 不受约束 | 观察包含下保持；`RdReal` 不随包含传递 | 由组件合同推出，原始全称范围；另有对 `rd` 的分解路线 `P3Resp.online_of_components`（仅充分，`P3Resp.stable_not_necessary`） | M；参考对象上等价 `PESResp.pes95_ref_iff`（返回后缀的读取器）；实例 `P3Resp.rfc_system` |
| `c_ctx` | 派发方 × 读取方 | 两个局部解释合同 + `XIntent` | `PESCross.pes67_ctx` | DECOMPOSED | 跨组件意图合同 `XIntent` | 不适用 | 分解为局部合同 + 独立组合合同 | M（条件） |
| `c_mono` | 代理流式翻译器 | `P3Stream.TrRef`、`P3Stream.TProg` | `PESStream.pes83`、`PESStreamMigrate.pes89` | DERIVED | 翻译器进展 `TProg`（不可去，`P3Stream.mono_needs_prog`） | 观察包含下保持（`P3Stream.tsound_le`）；`TProg` 不随包含传递 | 由组件合同推出，原始全称范围 | M；实例 `PESStream.pes83_hdet`、`P3Stream.h2_stream` |
| `c_prefix` | 代理流式翻译器 × 最终翻译 | `P3Stream.TFullSound`、`P3Stream.TFullProg` | 字段：受限 `PESStream.pes84`（合法域）；ES-FINAL 结论：`PESExec.pes109`、`PESExecEntry.pes109_components`（只需合法域形式） | ASSUMED | 字段的全称形式需 `∀q, Legal q`（`PESStream.pes84_all`） | 合法域形式在观察包含下保持 | 字段本身仍为假设；原实例上 ES-FINAL 的四项结论已不需要它，合法域形式由组件推出 | 字段：受限 M、全称 A；ES-FINAL 层：M（原实例） |
| `c_fin` | 代理最终验证器 | `P3Stream.VRef`、`P3Stream.FinReal` | `PESStream.pes85`、`PESStreamMigrate.pes89` | DERIVED | 确认事件实现 `fin`（`FinReal`，不可去，`P3Stream.confkeep_not_finc`） | 确认保持在观察包含下保持；`FinReal` 不随包含传递 | 由组件合同推出，原始全称范围 | M；参考对象上等价 `PESStream.pes85_ref_iff` |
| `c_iv` | 代理增量验证器 | `P3Stream.VRef`、`P3Stream.IvOf` | `PESStream.pes86`、`PESStreamMigrate.pes89` | DERIVED | `iv` 是验证器接受集的投影 | 可靠性在观察包含下保持（`P3Stream.vsound_le`） | 由组件合同推出，原始全称范围 | M |
| `c_lim` | 执行策略 | 不是组件行为 | — | POLICY | — | — | 保留；不由四个组件合同决定（`PESStream.pes87`） | M-inst（`ESStreamLifeH2.lim2_ok`） |
| `c_faith` | 后端读取器 × 翻译输出 | Profile v1 `PContract` + `CompatB` + `tw` | `PESH1.pes_faith` | DERIVED | 翻译输出落在 `L` 中 | — | 条件推出（PES-I） | M |
| `c_stab` | 后端读取器 | Profile v1 `WellFormed` | `PESH1.pes_stab` | DERIVED | — | — | 推出 | M |
| `c_ef` | 后端提前响应 | `P3Resp.ERef`、`P3Resp.ENoEmpty`、`P3Resp.EfReal` | `PESResp.pes96`、`PESEntry.pes99` | DERIVED | 提前响应组件实现 `ef`（`EfReal`，不可去，`P3Resp.ef_needs_real`） | — | 由组件合同推出 | M；参考对象上等价 `PESResp.pes96_ref_iff`；实例 M-inst（`ESStreamRespH2.efc2`） |
| `c_hv` | 代理 HTTP/2 前端（两个子模型） | `HvRefines` | `PESCross.pes67_hv`（等价） | EQUIVALENT | — | 可靠性方向在验证器轨迹包含下保持 | 等价改写 | M |

计数（字段层面）：DERIVED 11 项；DECOMPOSED 2 项；EQUIVALENT 1 项；ASSUMED 1 项（`c_prefix`）；POLICY 1 项（`c_lim`）。共 16 项。

## PES-F11-B：ES-FINAL 结论的依赖矩阵

各列含义：

- `safe_b`、`safe_s`、`dcount`：ES-FINAL 的三类结论。`safe_b` 是完整缓冲安全，来自 `ESE2E.es350_buffered`。`safe_s` 是流式安全，原实例上来自 `PESExec.pes107`。`dcount` 是两条至多一次交付结论，来自 `ESE2EOnce.es_f01_buffered`、`ESE2EOnce.es_f01_streaming`。
  - 单元格写“用”：该字段出现在相应冻结定理的前提中。Rocq 只抽象证明实际用到的节假设，这一列按 `Check` 读出的前提列表填写。
  - “用”不表示必要。必要性没有研究。
- `conclusion_kind`：结论入口 `PESExec.pes109` 对该前提的处理。LEGAL_DOMAIN 表示该入口不需要原字段，只需要合法域替代条件。
- `restricted_replacement`：是否有受限域的替代证明。
- `remaining_assumptions`：在 ES-FINAL 结论层面仍要承担的组件或执行策略前提。

| contract_field | field_kind | safe_b | safe_s | dcount | conclusion_kind | restricted_replacement | remaining_assumptions |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `c_sy_init` | DERIVED | 用 | 用 | — | DERIVED | — | 共同参考初始表 |
| `c_sy_step` | DERIVED | 用 | 用 | — | DERIVED | 只在响应成帧部分有（`PESDomain.pes74_components`）；ES-FINAL 入口没有 | 编码器合同覆盖全部字段列表 |
| `c_info` | DECOMPOSED | 用 | 用 | — | DECOMPOSED | — | 客户端判定 Profile 的投影、正确性、全性 |
| `c_faithful` | DERIVED | 用 | — | — | DERIVED | — | `CompatB b L` |
| `c_stable` | DERIVED | 用 | — | — | DERIVED | — | — |
| `c_online` | DERIVED | 用 | — | — | DERIVED | — | 读取器实现满足 `RdReal` |
| `c_ctx` | DECOMPOSED | 用 | — | — | DECOMPOSED | — | 跨组件意图合同 `XIntent` |
| `c_mono` | DERIVED | — | 用 | — | DERIVED | — | 翻译器进展 `TProg` |
| `c_prefix` | ASSUMED | — | 用（以 `PESStream.PrefixL` 代替） | — | LEGAL_DOMAIN | 有：`PESStream.pes84` 由组件推出合法域形式，`PESExec.pes107` 把它用于原实例 | `TFullSound`、`TFullProg` |
| `c_fin` | DERIVED | — | 用 | — | DERIVED | — | 确认实现满足 `FinReal` |
| `c_iv` | DERIVED | — | 用 | — | DERIVED | — | `iv` 是验证器接受集的投影 |
| `c_lim` | POLICY | — | 用 | — | POLICY | — | 执行策略，不是组件行为 |
| `c_faith` | DERIVED | — | 用 | — | DERIVED | — | 翻译输出落在 `L` 中 |
| `c_stab` | DERIVED | — | 用 | — | DERIVED | — | — |
| `c_ef` | DERIVED | — | 用 | — | DERIVED | — | 提前响应实现满足 `EfReal` |
| `c_hv` | EQUIVALENT | — | 用 | — | EQUIVALENT | — | `HvRefines`（等价改写） |

计数（结论层面）：DERIVED 11 项；DECOMPOSED 2 项；EQUIVALENT 1 项；ASSUMED 0 项；LEGAL_DOMAIN 1 项（`c_prefix` 由 `PrefixL` 代替）；POLICY 1 项（`c_lim`）。共 16 项。

这两层计数的含义要分开读：

- 原始 `E2EContracts` 仍含全称 `PrefixC`。
- ES-FINAL 的安全结论在原实例上可以绕开它，由组件推出合法域形式。
- 组件合同、组合条件（`CompatB`、`XIntent`）与执行策略（`c_lim`）仍是信任前提。这不是整个 ES 理论的无假设证明。
- 两条 `dcount` 结论不使用任何字段。

## PES111：语义接口审计

| 接口 | 对象 | 状态 | 一步的标签 | 观察 | 精化或合同 |
| --- | --- | --- | --- | --- | --- |
| `P3Core.SP`、`P3Core.SObs` | 输入由环境提供的组件 | 隐藏 | 一个输入、一个输出 | 逐步的输入、输出序列（运行可在任意处停止） | `P3System.Refines`（`KTrace`、`KBy`、`KStep`） |
| `P3System.SDecomp` | 同步系统 | 系统状态投影到两组件 | 一步对应两组件各一步，经一条接口消息 | 同上 | `P3System.system_refines` |
| `P3ADec.ADecomp`、`P3ADec.HStep`、`P3ADec.hide` | 系统 `SP (option In) (option Out)` | 投影到两组件与缓冲区 | 一步对应 `aseq` 的有限段，至多一个可见输入、一个可见输出 | `P3ADec.VObs`：去掉 `None` 后的输入、输出序列 | `P3ADec.async_system_refines`：精化到 `hide Q` |
| `P3Ord.OObs`、`P3Ord.OrdDec` | 同上 | 同上 | 一步内输入在前 | 交错的输入、输出事件序列 | `P3Ord.async_system_oobs`（需要 `OrdDec`） |
| `PESJoint.JExec` | 写出方 `W`、有状态读取器 `B`、一条连接 | 迹状态、写出方状态、读取器状态、输入与输出历史 | ES 事件：写出、中止、交付、读取、后端关闭 | 无（内部执行） | `PESJoint.pes48`：系统契约下 SD 安全与归属 |
| `PESObs.ohist`、`PESObs.SysC` | 同上 | — | — | 输入、提交、两端关闭的交错序列 | `PESObs.pes55`：`Guar`、`Causal` |

差距：

- `JExec` 不是 `SP`，事件是 ES 事件。
- P3 的观察没有关闭事件。
- `SysC` 是写出方与读取方的契约，不是对系统 `SP` 的精化。

PES113 补上第一个差距。第二个差距记为 PES-O38。第三个差距由 PES118 的对应合同承接。

## PES112：`JExec` 与 `aseq` 的对应范围

`PESSys.jstep_small`：一个 `JStep` 至多取得一个输入、至多产生一个提交，不会两者都有。所以 `JSys` 满足 `OneVis`（`PESSys.jsys_onevis`），与 `aseq` 相同（`P3Ord.aseq_onevis`）。

| `JStep` | 标签 | `aseq` 中的对应 |
| --- | --- | --- |
| `JWrite`、`JAbort` | `(Some x, None)`，写出方一步 | `ALeft`：写出方同一步，输出进入缓冲区 |
| `JBack` 读取并提交 `v` | `(None, Some v)` | `ARight`：缓冲区头部的写出 `w` 被取出，`v = qw_view w` |
| 其余 `JBack`（交付、不提交的读取、关闭） | `(None, None)` | 无对应步 |

`PESSys.pes112`：系统契约下，`OObsLe (JSys W B) (aseq W Vview)`。其中 `PESSys.Vview` 是提交每个写出之视图的理想读取器。构造时用的对应是：

- `aseq` 的状态为（写出方状态，尚未提交的写出方输出，`tt`）。
- 提交的那个写出恰是缓冲区头部，这由 `PESObs.got_outs` 保证：已提交消息是写出方输出视图的前缀。

对应范围：

- 线上字节、交付位置、读取器状态、关闭标志在 `aseq` 一侧没有对应。
- 消息边界由系统契约保证与写出一致，不是由 `aseq` 保证。
- 这一包含是单向的。反方向没有研究：读取器可以停在等待中或提前关闭。

## PES113：`ohist` 与顺序观察

- `PESSys.oseq`：把 `XIn x` 映为 `inl x`，把 `XCommit v` 映为 `inr v`，丢掉关闭。
- `PESSys.JSys`：
  - 状态是联合状态，初始状态是 `JXInit` 的状态。
  - 一步是一个 `JStep`，标签为这一步取得的输入与产生的提交（`PESSys.jin`、`PESSys.jout`）。
  - `PESSys.ev1_jstep`：每步的 `P3Ord.ev1` 等于这一步的外部观察 `xobs` 经 `oseq` 的像。
- `PESSys.pes113`：`OObs JSys h` 当且仅当存在双端执行 `j :: t`，使得 `h = oseq (ohist (j :: t))`。两个方向分别由 `PESSys.jexec_runto` 与 `PESSys.runto_jexec` 给出。

## PES114：各性质依赖的观察信息

| 性质 | 读取的信息 | 是否需要交错顺序 | 定理 |
| --- | --- | --- | --- |
| `Guar` | 输入序列、提交序列，相对写出方模型 `W` | 否 | `PESSys.pes114_guar`、`PESSys.pes114_guar_vobs` |
| `Causal`（单条观察） | 每个前缀中的输入数与提交数 | 是：同样的输入、提交序列，换一种交错可以不成立 | `PESSys.pes114_causal`、`PESSys.pes114_causal_order` |
| `Causal`（整个系统） | 系统的全部可见观察 | 否（PES116） | `PESSys.pes116_iff` |
| `Attr` | 写出方实际运行的状态与输出、已发送写出 | 不在外部观察中 | `PESJoint.Attr` |
| `SDSafeSt` | 迹状态序列 | 不在外部观察中 | `PESSys.pes114_hidden` |

`PESSys.pes114_hidden` 是 `PESObs.pes56_nonunique` 在顺序观察上的形式：PES-F04 系统的两条执行顺序观察相同，交付字节数不同。外部观察包含因此不能直接推出内部性质。

## PES115：`Guar` 的迁移

- `PESSys.safeg_iff`：系统级的 `Guar`，即每条可见观察都有写出方运行可以解释，等价于每条顺序观察满足 `GuarE`。
- `PESSys.pes115`：沿 `VObsLe` 迁移。
- `PESSys.pes115_writer`：跨写出方模型时，需要参考系统的写出方 `Wq` 迹包含于目标写出方 `Wp`，即 `SObsLe Wq Wp`。
- `PESSys.pes115_writer_needed`：写出方之间的关系不能省略。PES-F04 系统满足 `Guar wh`，同一观察对没有运行的写出方不成立。

## PES116：`Causal` 的迁移

`PESSys.pes116_iff`：对任意系统 `P`，`SafeO CausalE P` 等价于“每条可见观察中提交数不超过输入数”（`PESSys.CausalV`）。这是双向结论。依据有两条：

- `SRun` 在前缀下封闭（`PESSys.srun_firstn`）。
- 一步内输入在提交之前（`P3Ord.ev1`）。所以一步内部的中间前缀不会比这一步结束时更差（`PESSys.causal_counts`）。

于是：

- `PESSys.pes116`：沿 `VObsLe` 迁移。
- `Causal` 可以经 `hide` 迁移，分解不需要 `OrdDec`。

对 P3-F08 的回答（PES 一侧）：

- `VObs` 不保留单条观察的交错顺序，`Causal` 对单条观察依赖这一顺序。但系统的可见观察集合按前缀封闭，已足以决定系统级的 `Causal`。
- 一般的前缀封闭顺序性质没有这一性质（`P3Ord.vobs_loses_order`）。需要它们时用 PES119 的顺序形式。
- 这里依赖“一步内输入在前”的约定。换成输出在前的约定时，结论是否成立没有证明。

## PES117：归属的迁移

- `PESSys.AttrE`：观察层的归属。写出方在观察到的输入上的每一次运行都解释观察到的提交。
- `PESSys.pes117_det`：写出方确定（`PESObs.WDet`）时，`GuarE` 推出 `AttrE`。
- `PESSys.pes117_nondet`：非确定写出方 `wnd` 上，`GuarE` 成立而 `AttrE` 不成立。
- `PESSys.pes117_transfer`：`AttrE` 沿 `VObsLe` 迁移，写出方关系与 `Guar` 方向相反（`SObsLe Wp Wq`）。
- `PESSys.pes117_internal`：内部的 `Attr` 与 `SDSafeSt` 需要附加的状态对应 `StateCorr`（PES118）。有了它，参考系统的每个可达状态都对应一条双端执行，输入与提交相同，并且这条执行 SD 安全、有归属。结论属于对应的参考执行，不属于参考系统自己的状态。

## PES118：执行对应合同

| 合同 | 定义 | 给出什么 |
| --- | --- | --- |
| `PESSys.ObsCorr` | `VObsLe Q JSys` | `Guar`、`Causal`；写出方确定时 `AttrE` |
| `PESSys.OrdCorr` | `OObsLe Q JSys` | 任何顺序观察性质 |
| `PESSys.StateCorr` | `StepSim Q (ohide JSys) Rel` | 对应参考执行上的 `SDSafeSt`、`Attr`（`PESSys.pes117_internal`） |

`PESSys.pes118`：`StateCorr` 推出 `OrdCorr`，`OrdCorr` 推出 `ObsCorr`。三者都是对参考系统 `Q` 的假设，不由写出方、读取方的契约推出。在合成实例中它们由枚举证明（PES-O39）。

## PES119：统一定理与合成实例

`PESSysEntry.pes119`：

\[
\begin{aligned}
&\mathit{ADecomp}(I,I_1,I_2)\land I_1\sqsubseteq_{\mathrm{step}}P_1\land I_2\sqsubseteq_{\mathrm{step}}P_2\land \mathit{AJointInv}\land\mathit{AConf}(P_1,P_2,Q)\\
&{}\land \mathit{ObsCorr}(Q)\land \mathit{SysC}(W,B)\Rightarrow \mathit{SafeO}(\mathit{GuarE}\,W)(I)\land\mathit{SafeO}(\mathit{CausalE})(I)
\end{aligned}
\]

前三项是 P3 的系统精化，`ObsCorr` 是观察对应，`SysC` 是参考合同。结论没有出现在前提中。

| 定理 | 额外前提 | 结论 |
| --- | --- | --- |
| `PESSysEntry.pes119` | `ObsCorr` | 每条顺序观察满足 `Guar`、`Causal` |
| `PESSysEntry.pes119_ord` | `OrdDec`、`OrdCorr` | `OObsLe I JSys`、`OObsLe I (aseq W Vview)`；`JSys` 的任何顺序观察性质对 `I` 成立 |
| `PESSysEntry.pes119_attr` | `WDet W`、`ObsCorr` | 每条顺序观察满足 `AttrE` |
| `PESSysEntry.pes119_state` | `StateCorr` | `I` 的每个可达状态都有一条双端执行与之对应：输入、提交相同，并且 SD 安全、有归属 |

合成实例（`PESSysEntry.pes119_instance`）。组件是抽象合成的，不对应任何产品。

| 层 | 内容 | 定理 |
| --- | --- | --- |
| 组件实现模型 | `si_I1`、`si_I2`：计数器状态 | 定义 |
| 局部 Profile 精化 | 到一次性 Profile `si_P1`、`si_P2` | `PESSysEntry.si_local1`、`PESSysEntry.si_local2` |
| 异步系统分解 | 同步系统 `si_sys` 经 `SDecomp` 分解，满足 `OrdDec` | `PESSysEntry.si_dec`、`PESSysEntry.si_orddec` |
| 系统 Profile 精化 | `si_sys` 精化到 `ohide (aseq si_P1 si_P2)` | `PESSysEntry.si_ajinv`、`PESSysEntry.si_aconf`、`PESSysEntry.si_system` |
| 顺序观察对应 | `aseq si_P1 si_P2` 的顺序观察都是 PES-F04 执行的观察 | `PESSysEntry.si_runs`、`PESSysEntry.si_corr` |
| 参考合同 | PES-F04 的写出方与读取方满足 `SysC` | `PESSysEntry.si_sysc` |
| PES 可观察安全 | `si_sys` 的每条顺序观察满足 `Guar wh` 与 `Causal`，`JSys` 的任何顺序性质都迁移到 `si_sys`；`si_sys` 有观察 `[inl tt; inr v1]`（非空） | `PESSysEntry.pes119_instance` |

## PES120：汇总

跨层定理链：

- 组件精化到系统精化：P3-107、P3-III-D3。
- 系统精化到观察包含：`P3ADec.async_system_vobs`、`P3Ord.async_system_oobs`。
- 观察对应：PES118。
- `JSys` 上的安全：`PESSys.jsys_safe`，来自 `PESObs.pes55` 与 `PESSys.pes113`。
- 迁移：PES115–PES117。

适用范围：

- 一条连接，请求方向。
- 有限运行，只有安全性质。
- 两组件、单向 FIFO 缓冲。
- 合成实例中组件是抽象的。

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O38 | 关闭事件（`XFClose`、`XBClose`）不在 P3 的顺序观察中，涉及关闭的观察性质不能经此迁移 | OPEN |
| PES-O39 | `ObsCorr`、`OrdCorr`、`StateCorr` 是参考系统上的假设。只在合成实例中由枚举证明，没有从组件合同推出的一般方法 | OPEN |
| PES-O40 | `PESSys.pes112` 的反方向（`aseq W Vview` 包含于 `JSys`） | UNKNOWN，没有研究 |
| PES-O41 | 实现系统 `I` 自身状态上的内部性质。`pes119_state` 只陈述对应的参考执行 | OPEN |
| PES-O32 | 字段层面：`c_prefix` 仍为 ASSUMED（F11-A）；结论层面为 LEGAL_DOMAIN（F11-B） | 不变 |
| PES-O33 | `pes86` 的 `iv` 投影前提能否弱化 | 不变 |
| PES-O35 | 实际实现满足流式、响应组件合同 | EVIDENCE_GAP，不变 |
| PES-O37 | `c_online` 的活性方向与 `kp` | 不变 |

## 充分、必要与等价

- 等价：
  - `PESSys.pes113`；
  - `PESSys.pes114_guar`、`PESSys.pes114_causal`；
  - `PESSys.safeg_iff`、`PESSys.pes116_iff`。
- 单向（充分）：
  - `PESSys.pes112`、`PESSys.pes115`、`PESSys.pes115_writer`、`PESSys.pes116`；
  - `PESSys.pes117_det`、`PESSys.pes117_transfer`、`PESSys.pes117_internal`、`PESSys.pes118`；
  - `PESSysEntry.pes119`、`PESSysEntry.pes119_ord`、`PESSysEntry.pes119_attr`、`PESSysEntry.pes119_state`。
- 反例：
  - `PESSys.pes114_causal_order`：单条观察的 `Causal` 依赖交错；
  - `PESSys.pes114_hidden`：观察不决定内部执行；
  - `PESSys.pes115_writer_needed`：写出方关系不能省；
  - `PESSys.pes117_nondet`：非确定写出方上 `Guar` 不给归属。
- 必要性：PES119 的各项前提是否必要没有研究。F11-B 中的“用”只表示出现在前提里。
