# PES-III-C2-B：响应合同迁移与 `PrefixC` 适用域审计（PES91–PES100）

PES-III-C2-A（[`pes-v9.md`](pes-v9.md)）之后，16 项合同中 ASSUMED 还剩三项：`c_online`、`c_prefix`、`c_ef`。本阶段做两件事。第一，引用 P3-III-C2-B 的响应方向组件（`theories/P3Resp.v`：响应读取器 Profile `RdP`、参考读取器 `RdRef`、提前响应参考对象 `ERef`），从组件合同推出 `c_online`、`c_ef`。第二，审计 ES-FINAL 证明链中 `PrefixC` 的每一处使用（PES-O32），并给出不需要全称 `PrefixC` 的合法域入口。

新增文件 `theories/PESResp.v`（PES92–PES96，9 条）和 `theories/PESEntry.v`（PES97–PES99，16 条），全部闭合，没有新增公理。冻结定义与定理不变：`ESStream`、`ESStreamLife`、`ESE2E`、`ESFinal` 以及 ES v1.0、SD、INV、IL、Profile v1/v2 都没有改动。组件由 P3 定义，PES 只做投影与合同推导。

**结论。** `c_online`、`c_ef` 在原始全称范围上由组件合同推出（`PESResp.pes95_online`、`PESResp.pes96`），全称入口 `PESEntry.pes99_final` 恢复 ES-FINAL 的四项结论，只剩 `PrefixC`（ASSUMED）与 `LimC`（POLICY）作为 ES 字段前提。`PrefixC` 在 ES-FINAL 证明链中只在 `fin` 产生的请求上被直接使用；冻结证明没有改写，所以原实例仍需全称 `PrefixC`。合法域入口 `PESEntry.pes99_legal_final` 把同一冻结定理实例化在“合法请求”这一请求类型上，从而不需要全称 `PrefixC`；它的结论属于该实例，与原实例执行之间的对应没有证明（PES-O36）。

## PES91：`RdOnline`、`c_online`、`c_ef` 的陈述与使用范围

| 字段 | 陈述 | 量化范围 | 使用位置 | 不约束的内容 |
| --- | --- | --- | --- | --- |
| `c_online` 第一部分 | `ESBytes.RdOnline`：`∀cx eof, rd cx eof [] = None` | 所有上下文、结束标志 | `ESBytes` 中由此推出线路上的响应非空（`b_wire b k <> []`） | — |
| `c_online` 第二部分 | `wok cx x`、`cls cx x = true ⇒ y = []`、`w ++ z = ser cx x ++ y`、`eof = true ⇒ z = []`、`rd cx eof w = Some (x', rest, kp)` ⇒ `eqv x' x ∧ rest ++ z = y` | 所有上下文、响应、字节切分 | `ESBytes` 中对每次成功读取（`proj2 Hrd`，两处） | `kp`（连接是否保持）；读取在合法响应上最终成功（安全方向合同，没有活性） |
| `c_ef` | `ef [] = None` | 单点 | `ESStreamResp` 中提前响应只在剩余写出非空时发生（`EfC`） | `ef` 在非空输入上的行为 |

`c_online` 是安全方向合同：它限制每一次成功读取的结果，不保证任何响应被读出。`c_ef` 在 `E2EContracts` 中只出现在这一字段；ES 的执行在其它位置使用 `ef`，但没有别的合同字段约束它。

## PES92：响应组件到 ES 参数的投影

| 组件（P3） | 参考对象 | 投影 |
| --- | --- | --- |
| 响应读取器 `P : SP (rin Ctx B) (rout Rsp)`，事件 `RCx cx`、`RBy y`、`REof`、`RPoll`，输出 `OWait`、`OResp x n` | `P3Resp.RdRef ser wok cls eqv`：只在 `FrameOK` 成立时给出 `OResp x n` | `P3Resp.RdReal rd P`：`rd cx eof w = Some (x, rest, kp)` 时，`P` 在输入 `RCx cx; RBy w;（eof 时）REof` 上以 `OResp x n` 结束，且 `rest = skipn n w` |
| 提前响应组件 `E : SP bytes (option P)` | `P3Resp.ERef ef` | `P3Resp.EfReal E ef`：`ef w = Some p` 时 `E` 在拼接为 `w` 的输入上以 `Some p` 结束 |

请求上下文在读取器状态中显式保存（`r_cx`），每次读取取队首上下文。

## PES93–PES95：`c_online`

- `PESResp.pes93`：`SObsLe P RdRef`、`RdReal rd P` ⇒ 空输入不读出响应。
- `PESResp.pes94`：同样前提 ⇒ 成功读取时 `eqv x' x`。
- `PESResp.pes95`：同样前提 ⇒ `rest ++ z = y`；`PESResp.pes95_online` 组合为完整的 `RdOnline`。

三条都是原始全称范围。`RdReal` 不能去掉：`P3Resp.ref_needs_real` 给出满足观察包含、但 `RdOnline` 不成立的读取器实现。

参考对象上的关系：`PESResp.pes95_ref_iff`：对返回输入后缀的读取器（`P3Resp.RdSuffix rd`），`RdReal rd RdRef ↔ RdOnline`。与 `c_fin`（`PESStream.pes85_ref_iff`）相同，推导把义务从 ES 参数 `rd` 移到读取器组件的运行上。

关于“由响应联合不变量推导内容等价”：P3 的联合不变量结果 `P3Resp.resp_system` 方向相反，它以 `RdOnline` 为前提，推出写出方与读取方组合精化 `QR`。所以它是 `c_online` 的系统层后果，不是 `c_online` 的来源。本轮内容等价的来源是参考读取器 `RdRef` 的观察包含（PES94）。另一条路线 `P3Resp.online_of_components`（`RdEmpty`、`RdStable`、`RdRoundS`）是对 `rd` 本身的分解，只是充分条件（`P3Resp.stable_not_necessary`），不计入。

## PES96：`c_ef`

`PESResp.pes96`：`ENoEmpty E`、`EfReal E ef` ⇒ `ef [] = None`。`EfReal` 不能去掉（`P3Resp.ef_needs_real`）。参考对象上：`PESResp.pes96_ref_iff`：`ENoEmpty (ERef ef) ∧ EfReal (ERef ef) ef ↔ ef [] = None`。

独立性：`ef` 在 `E2EContracts` 中只出现在 `c_ef`，其余 15 项不涉及 `ef`，所以 `c_ef` 不由它们决定。这是对陈述的检查，本轮没有为此单独构造 Rocq 模型。

## PES97：`PrefixC` 的使用位置（PES-O32）

| theorem | request_domain | legality_available | legality_derivable | restricted_recovery | remaining_obligation |
| --- | --- | --- | --- | --- | --- |
| `ESStreamLife.done_cv` | 已验证请求的 `q`：`l_q r = Some q` | 是：不变量 `LRI` 第五项给出 `fin h (l_in r) t = Some q` | 已在上下文中 | 引理层面可以（证明只在该 `q` 上调用 `Pc`）；冻结证明未改写 | 以 `PrefixL` 为 Section 假设重做 `ESStreamLife` 的 `Section Inv` 及其上层（PES-O32） |
| `ESStreamLife.unfinished_strict` | 两个分支：`l_q r = Some q`；未完成请求由 `LRI` 第七项（`Realizable`）取得的 `q` | 是：两个分支都有 `fin … = Some q` | 已在上下文中 | 同上 | 同上 |
| `ESStreamLife.pp_pr`（ES281） | `Realizable h b` 取得的 `q` | 是 | 已在上下文中 | 已证：`PESStream.pp_pr_on` | 无 |
| 传递使用：`ESStreamLife` 的 `Section Inv` 其余引理与 `es290`；`ESStreamResp`（`linv_step`、`es290`）；`ESStreamRoute`（`rinv_step`、`early_frozen`）；`ESXStream`（`es300` 等）；`ESE2E`、`ESE2EBody`；`ESFinal.es_final` | 只把 `Pc` 传给下层引理，不在任何 `q` 上直接调用 | 不适用 | 不适用 | 归结为前两行 | 同上 |
| `ESStream.progress`（ES275）、`ESStream.es280`、`ESStreamLife.inv180` | `RInvq` 第五项给出 `fin h (r_in r) t = Some q` 的 `q` | 是 | 已在上下文中 | 引理层面可以 | 不在 ES-FINAL 证明链中（只被 H2 实例文件使用） |

审计结论：ES-FINAL 证明链对 `PrefixC` 的每一次直接调用都在已有合法性证据的请求上。所以 `PrefixC` 的全称量化在数学上不是这条证明链所必需的。但冻结引理以全称 `PrefixC` 为 Section 假设，要在原实例上换成 `PrefixL`，需要重做整条链。本轮按要求不改冻结证明，因此对原实例的结论是：**必要性尚未确定**，已知只需要合法域上的形式就能完成每一个直接使用点。

`ESStreamH2.base_not_prefixc`、`merge_not_prefixc`（某些 HTTP/2 翻译不满足 `PrefixC`）不在 ES-FINAL 链中；它们用到的请求是否合法，本轮没有审计。

## PES98：受限域辅助定理

不改写冻结证明的另一条路：把同一冻结定理实例化在更小的请求类型上。

- `PESEntry.RL := { q : R | Legal q }`，`PESEntry.sfinL` 返回 `sfin` 的结果并附上合法性证据，`hdL`、`bdL`、`TfL`、`twL` 是投影。
- `PESEntry.prefixc_RL`：`PrefixL`（在 `R` 上）↔ `PrefixC`（在 `RL` 上）。
- `PESEntry.finc_RL`、`ivsound_RL`、`limc_RL`、`profile_RL`：其余流式字段与 Profile 前提从 `R` 限制到 `RL`。

这一构造等于在建模时直接把请求类型取为 `sfin` 的像；此时每个请求都合法，`PESStream.pes84_all` 的全局合法性前提自动成立。

## PES99：两个统一入口

| 入口 | 定理 | 前提 | 结论的适用范围 |
| --- | --- | --- | --- |
| 原始全称版本 | `PESEntry.pes99`、`PESEntry.pes99_final` | 原组件合同（Profile、编解码、`c_info`、`c_ctx`、`c_hv`）；流式组件合同（PES89）；响应组件合同 `RespContracts`；ES 字段 `PrefixC`、`LimC` | 原实例（请求类型 `R`）：原始 `E2EContracts` 与 ES-FINAL 的四项结论，不弱化 |
| 合法域版本 | `PESEntry.pes99_legal`、`PESEntry.pes99_legal_final` | 同上，但以翻译器完整输出合同（`TFullSound`、`TFullProg`）代替 `PrefixC`；ES 字段只剩 `LimC` | 请求类型为 `RL` 的实例：该实例的 `E2EContracts` 与 ES-FINAL 的四项结论。与原实例执行的对应未证明（PES-O36） |

可达域版本：`PESStream.pes84_pp`（可实现输入上 ES281 的结论）与 `P3Stream.pipe_safe` 不变，仍单独保留。

合法域入口不计入已消解的 ES 合同：矩阵中 `c_prefix` 仍为 ASSUMED。

## PES100：16 项合同的来源矩阵（更新）

`derivation_kind` 的定义同 PES-F08（[`pes-v7.md`](pes-v7.md) PES70）。与 PES90（[`pes-v9.md`](pes-v9.md)）相比改动 `c_online`、`c_ef`、`c_prefix` 三行。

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
| `c_prefix` | 代理流式翻译器 × 最终翻译 | `P3Stream.TFullSound`、`P3Stream.TFullProg` | 受限：`PESStream.pes84`（合法域）；`PESEntry.pes99_legal_final`（请求类型取合法请求的实例） | ASSUMED | 全称形式需 `∀q, Legal q`（`PESStream.pes84_all`） | 合法域形式在观察包含下保持 | 全称入口 `pes99` 中保留为 ES 字段；合法域入口单独保留，不计入 | 受限 M；全称 A；反例 `PESStream.pes88_prefix_strict` |
| `c_fin` | 代理最终验证器 | `P3Stream.VRef`、`P3Stream.FinReal` | `PESStream.pes85`、`PESStreamMigrate.pes89` | DERIVED | 确认事件实现 `fin`（`FinReal`，不可去，`P3Stream.confkeep_not_finc`） | 确认保持在观察包含下保持；`FinReal` 不随包含传递 | 由组件合同推出，原始全称范围 | M；参考对象上等价 `PESStream.pes85_ref_iff` |
| `c_iv` | 代理增量验证器 | `P3Stream.VRef`、`P3Stream.IvOf` | `PESStream.pes86`、`PESStreamMigrate.pes89` | DERIVED | `iv` 是验证器接受集的投影 | 可靠性在观察包含下保持（`P3Stream.vsound_le`） | 由组件合同推出，原始全称范围 | M |
| `c_lim` | 执行策略 | 不是组件行为 | — | POLICY | — | — | 保留；不由四个组件合同决定（`PESStream.pes87`） | M-inst（`ESStreamLifeH2.lim2_ok`） |
| `c_faith` | 后端读取器 × 翻译输出 | Profile v1 `PContract` + `CompatB` + `tw` | `PESH1.pes_faith` | DERIVED | 翻译输出落在 `L` 中 | — | 条件推出（PES-I） | M |
| `c_stab` | 后端读取器 | Profile v1 `WellFormed` | `PESH1.pes_stab` | DERIVED | — | — | 推出 | M |
| `c_ef` | 后端提前响应 | `P3Resp.ERef`、`P3Resp.ENoEmpty`、`P3Resp.EfReal` | `PESResp.pes96`、`PESEntry.pes99` | DERIVED | 提前响应组件实现 `ef`（`EfReal`，不可去，`P3Resp.ef_needs_real`） | — | 由组件合同推出 | M；参考对象上等价 `PESResp.pes96_ref_iff`；实例 M-inst（`ESStreamRespH2.efc2`） |
| `c_hv` | 代理 HTTP/2 前端（两个子模型） | `HvRefines` | `PESCross.pes67_hv`（等价） | EQUIVALENT | — | 可靠性方向在验证器轨迹包含下保持 | 等价改写 | M |

计数：DERIVED 11 项（PES90 的 9 项加 `c_online`、`c_ef`）；DECOMPOSED 2 项（`c_info`、`c_ctx`）；EQUIVALENT 1 项（`c_hv`）；ASSUMED 1 项（`c_prefix`）；POLICY 1 项（`c_lim`）。共 16 项。

新增两项 DERIVED 的性质与 PES90 的三项相同：组件对参考对象的观察包含加一个实现前提（`RdReal`、`EfReal`）⇒ 字段；在参考对象本身前提与字段等价（`pes95_ref_iff`、`pes96_ref_iff`）。推导的作用是把义务从 ES 参数移到组件运行；实现是否满足组件合同仍需实现证据（EVIDENCE_GAP）。DERIVED 表示已有从组件性质出发的推导路径，不表示具体实现已经验证。

## 充分、必要与等价

- 单向（充分）：`pes93`、`pes94`、`pes95`、`pes95_online`、`pes96`、`pes95_ref`、`pes99`、`pes99_final`、`pes99_legal`、`pes99_legal_final`、`finc_RL`、`ivsound_RL`、`limc_RL`、`profile_RL`。
- 等价：`prefixc_RL`；`pes95_ref_iff`、`pes96_ref_iff`（只在参考对象上）。
- 必要性（前提不可去，由 Rocq 反例）：`RdReal`（`P3Resp.ref_needs_real`）、`EfReal`（`P3Resp.ef_needs_real`）。
- 未确定：原实例上全称 `PrefixC` 是否必要（PES97 的结论：每个直接使用点只需合法域形式，但冻结证明未改写）。

## 未决义务

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| PES-O32 | `PrefixC` 的使用审计 | 审计完成（PES97）：每个直接使用点都有合法性证据。在原实例上以 `PrefixL` 恢复需要重做冻结的 `Section Inv` 及其上层，未做；改为 PES98 的实例化路线 |
| PES-O33 | `pes86` 的 `iv` 投影前提能否弱化 | 不变 |
| PES-O34 | `c_online`、`c_ef` 的组件来源 | 解决（PES93–PES96） |
| PES-O35 | 实际实现满足流式、响应组件合同 | EVIDENCE_GAP，扩展到 `RdRef`、`RdReal`、`ERef`、`EfReal` |
| PES-O36 | 请求类型为 `RL` 的实例与原实例之间的执行对应（模拟），使 `pes99_legal_final` 的结论适用于原实例 | OPEN |
| PES-O37 | `c_online` 的活性方向（合法响应最终被读出）与 `kp` 的行为保证 | OPEN；`RdOnline` 不包含这两项 |
