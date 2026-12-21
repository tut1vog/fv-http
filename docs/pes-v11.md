# PES-III-D1：合法域执行迁移（PES101–PES110）

PES-III-C2-B（[`pes-v10.md`](pes-v10.md)）给出两个入口：全称入口仍以全称 `PrefixC` 为前提；合法域入口 `PESEntry.pes99_legal_final` 的结论只属于以合法请求为请求类型的实例（`RL`），与原实例执行的对应没有证明（PES-O36）。本阶段证明这一对应，并把 ES-FINAL 的四项结论搬回原实例。

新增文件 `theories/PESExec.v`（PES101–PES109，35 条）与 `theories/PESExecEntry.v`（PES109，2 条），全部闭合，没有新增公理。冻结定义与定理（`ESStream`、`ESStreamLife`、`ESStreamResp`、`ESStreamRoute`、`ESXStream`、`ESE2E`、`ESE2EOnce`、`ESFinal`）只被引用，没有修改。

**结论。** 原实例（请求类型 `R`）上，ES-FINAL 的四项结论在全称 `PrefixC` 换成合法域形式 `PrefixL` 后仍然成立（`PESExec.pes109`）。由组件合同出发也成立，不假设全称 `PrefixC`（`PESExecEntry.pes109_components`）。PES-O36 解决，PES-O32 在 ES-FINAL 结论层面解决。`E2EContracts` 记录中的 `c_prefix` 字段本身仍不能由组件推出（`PESStream.pes88_prefix_strict`），矩阵中仍为 ASSUMED。

## PES101：请求类型在执行状态中的出现位置

| 层 | 状态 | `R` 的出现 | 事件中的 `R` |
| --- | --- | --- | --- |
| 请求侧 `ESStreamLife` | `ls`：`s_r : nat -> option lr` 等 | 只有 `lr` 的 `l_q : option R`（已验证的请求） | 无：`lev` 只含首部 `X`、尾部 `T`、字节与编号 |
| 响应侧 `ESStreamResp` | `rst`：`r_l : ls` 与响应记录 | 只经由 `r_l` | 无 |
| 路由 `ESStreamRoute` | `srs`：`sr : rst`、`sm`、`sfc`、`sfe`、`sfw` | 只经由 `sr` | 无 |
| 联合 `ESXStream` | `zst`：`zw : srs`、`zb`、`zrt`、`zen` | 只经由 `zw` | 无（`zev` 不含 `R`） |
| 完整缓冲路径 `YR` | 不含 `R` | — | — |

步进函数读取 `R` 的位置只有两处：`LEnd` 写入 `fin h bi t` 的结果；`LFCommit` 比较写出字节与 `Tf q`。`SafeS` 的四个关系中只有请求完整性 `reqi_s` 读取请求记录，读的是首部 `l_h` 与正文 `l_in`，不读 `l_q`。

## PES102：遗忘映射与状态对应

- `PESExec.flr`：`RLg` 上的请求记录映到 `R` 上的记录，`l_q` 取 `proj1_sig`，其余字段不变。
- `PESExec.LRel`、`RRel`、`SRel`、`ZRel`：每层的对应是请求记录经 `flr` 对应，其余分量相等。对应关系中不含任何安全性质。

## PES103：合法性证据

原实例中进入 `l_q` 的请求都来自 `fin` 的成功调用（`LEnd`），所以都有合法性证据。`PESExec.finL_some` 由 `fin h x t = Some q` 给出 `finL h x t = Some q'` 且 `proj1_sig q' = q`；`finL_none` 处理拒绝分支。没有需要转换但缺少证据的请求。

## PES104–PES106：初始状态、单步模拟与可达状态

- 初始状态：两实例的初始状态对应（`lrel_init`、`rrel_init`、`srel_init`；`zr_sim` 的基础情形）。
- 单步：`lstep_sim`、`rstep_sim`、`sstep_sim`、`zstep_sim`。原实例的每一步，合法域实例都在同一事件上走一步，结果仍对应。
- 可达状态：`PESExec.zr_sim`，原实例的每个可达状态都对应合法域实例的某个可达状态。

模拟方向是从原实例到合法域实例，这正是把合法域实例上的安全结论搬回原实例所需的方向。反方向没有证明，这里也不需要。

## PES107：`SafeS` 的迁移

- `PESExec.safes_rel`：对应状态之间，合法域实例的 `SafeS` 推出原实例的 `SafeS`。证明逐项比较：`orig_s`、`ans_s`、`commit_s` 只读相等的分量，`reqi_s` 读的首部与正文由 `flr` 保持（`e2e_mono`）。
- `PESExec.pes107`：在 `PrefixL`（不是 `PrefixC`）与其余流式合同下，原实例每个可达状态满足 `SafeS`。证明是 `zr_sim`、合法域实例上的冻结定理 `ESE2E.es350_streaming`、`safes_rel` 三者的组合。合同从 `R` 迁到 `RLg` 的引理见 `prefixc_L`、`finc_L`、`ivsound_L`、`limc_L`、`faith_L`。

## PES108：交付计数与量化范围

ES-FINAL 的后两项结论量化在任意起点出发的执行轨迹上（`Tr Z L Z'`，`Z` 不要求可达）。它们由 `ESE2EOnce.es_f01_buffered`、`ESE2EOnce.es_f01_streaming` 给出，这两条定理不用任何合同，对任何请求类型都成立。所以在原实例上直接成立，不需要经过模拟，也没有从可达状态到任意起点的范围收缩。

## PES109：原始实例上的合法域安全入口

| 入口 | 定理 | 前提 | 结论 |
| --- | --- | --- | --- |
| 合同记录形式 | `PESExec.pes109` | `E2EContractsL`：`E2EContracts` 的 16 项，其中 `c_prefix` 换成 `PrefixL` | 原实例上 ES-FINAL 的四项结论，陈述与 `ESFinal.es_final` 相同 |
| 组件形式 | `PESExecEntry.pes109_components` | Profile、编解码、`c_info`、`c_ctx`、`c_hv` 的组件合同；流式翻译器与验证器合同，加翻译器完整输出合同；响应读取器与提前响应合同；`LimC` | 同上 |

`PESExec.contractsL_of`：原合同记录推出 `E2EContractsL`，所以 `pes109` 在前提上严格不强于 `ESFinal.es_final`。

`PrefixL` 不是原类型上的 `PrefixC`：二者一般不等价（`PESStream.pes88_prefix_strict`）。本阶段没有把一个当作另一个使用，迁移通过执行对应完成。

现有统一入口（三个层次）：

| 层次 | 定理 | 不再需要的 ES 字段 |
| --- | --- | --- |
| 原始全称合同 | `PESEntry.pes99_final` | 除 `c_prefix`、`c_lim` 外由组件给出 |
| 合法请求类型实例 | `PESEntry.pes99_legal_final` | 结论属于 `RL` 实例 |
| 原实例、合法域前缀合同 | `PESExecEntry.pes109_components` | `c_prefix` 由组件给出的 `PrefixL` 代替；只剩 `c_lim`（POLICY） |

## PES110：矩阵与未决义务的最终状态

`E2EContracts` 记录的 16 个字段的来源矩阵与 PES100 相同，只更新 `c_prefix` 一行，说明 ES-FINAL 结论层面的变化。字段本身的分类不变。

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

结论层面：原实例上 ES-FINAL 的四项结论所依赖的前提中，没有 ASSUMED 字段。前提包括：11 项 DERIVED、2 项 DECOMPOSED、1 项 EQUIVALENT、由组件推出的 `PrefixL`，以及 1 项 POLICY（`c_lim`）。这是对 ES-FINAL 结论的陈述，不是对 `c_prefix` 字段的陈述。是否把 `c_prefix` 在矩阵中改记为其它类别，留给评审决定；本轮不改。

| 编号 | 最终状态 |
| --- | --- |
| PES-O32 | 解决（结论层面）：审计（PES97）显示每个直接使用点都在合法请求上；PES109 在原实例上以 `PrefixL` 恢复 ES-FINAL，冻结证明未改写。全称 `PrefixC` 对 ES-FINAL 结论的必要性：已知可由更弱的 `PrefixL` 代替；在满足其余全部合同的完整模型中，`PrefixL` 成立而 `PrefixC` 不成立的实例没有构造（严格性只在单独模型 `pes88_prefix_strict` 上证明） |
| PES-O36 | 解决：`zr_sim`、`safes_rel`、`pes107` |
| PES-O33 | 不变 |
| PES-O35 | EVIDENCE_GAP，不变 |
| PES-O37 | 不变 |

## 充分、必要与等价

- 单向（充分）：`lstep_sim`、`rstep_sim`、`sstep_sim`、`zstep_sim`、`zr_sim`、`safes_rel`、`pes107`、`pes109`、`pes109_contracts`、`pes109_components`、`contractsL_of`。
- 模拟只有一个方向（原实例 → 合法域实例）；反方向没有证明。
- 必要性：没有新的必要性结论。
