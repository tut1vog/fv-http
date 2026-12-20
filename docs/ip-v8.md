# 意图保持（IP）：第四阶段 C 报告（IP71–IP80）：多跳归属与精确组合

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：IP-IV-B 在单段（源跳 H0、最后一跳 Hn、来源映射 s）上证明了 SD 的 `CommitSemIntegrity`、`RequestIntegrity` 恰是多消息 IP 的实例（`IPSDBridge.csi_seqcsi_plus`、`IPSDBridge.ri_ternary`、`IPSDBridge.ri_lists_min`、`IPSDBridge.ri_identity_min`）。这种对应在任意有限条处理链上能保持到什么程度？SD 的 `seq` 是两跳链的严格过近似（`IPAuthBridge.seq_not_chain`），能否给出精确版本？

回答（限定在形式化模型与明确前提之内）：

- **多跳归属就是 SD 自己的 `Path`。** 不另建多跳语义：由 `SDTransMulti.Path` 定义端到端三元归属 `IPMultiBridge.E2E3`（源提交位置、最后写方标识、最终提交位置）。它**恰是**逐段三元归属 `IPMultiBridge.Seg3` 经过每个中间（写方标识，位置）对的 IP 路径（`IPMultiBridge.e2e3_e3`，无前提），其二元投影**恰是** n 重复合 `IPPathN.acompN`（`IPMultiBridge.e2ep_acompN`，无前提）。在 `OwnerFaithful` 下它就是复合来源映射 `srcN n` 的单段 `Origin3` 形状（`IPMultiBridge.e2e3_srcN`）；不忠实时不成立（`IPInstance8.srcN_needs_faithful`）。`E2EOriginR n` 恰是复合归属的共享见证存在性，`E2EExclusiveR n` 恰是复合归属的 `OExcl`（`IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff`，均无前提）。
- **逐段完整性可以组合（IP78）。** 抽象地，`SeqRI` 两段共享同一个中间内容映射与中间计数时，组合成复合三元归属上关于复合策略 `mcomp Q1 Q2` 的 `SeqRI`，**不需要其他前提**（`IPSeqRIComp.seqri_acomp`），并且实际中间内容就是见证（`IPSeqRIComp.seqri_acomp_via`）。中间内容读法不一致或计数不一致时有反例（`IPSeqRIComp.seqri_acomp_needs_agree`、`IPSeqRIComp.seqri_acomp_needs_count`）。在 SD 上：每一跳的 `RequestIntegrity`（每一跳的提交内容 `cr (S k)` 同时是前一段的终点内容和后一段的源内容）在 `OwnerFaithful` 下组合成 **SD 自己的** `RequestIntegrity`，来源映射为 `srcN n`、策略为 n 重复合 `polN n`（`IPMultiBridge.chain_ri`）；`polN` 恰是 SD 的 `RelN`（`Mid = eq`）（`IPMultiBridge.poln_reln`）。在 SDTransMulti 自己的三跳模型上非空（`IPInstance8.toy_chain_ri`）。
- **三个层次（IP77）。** (3) 沿实际执行、以实际中间消息为见证 ⊊ (2) 存在某个中间消息的关系复合 ⊊ (1) `Conforms (seq P Q)`。两个严格包含都有反例：(1)⊄(2) 是 `IPAuthBridge.seq_not_chain`（`IPMultiBridge.seq_not_level2`）；(2)⊄(3) 即使中间位置由归属唯一确定也成立（`IPMultiBridge.level2_not_level3`、`IPSeqRIComp.mcomp_not_via`）：规约见证是 `r_get`，实际中间请求是 `r_post`。(1) = (2) 的充分条件：每跳授权固定自己的保留字段（`IPMultiBridge.seq_level2_fixed`）；它不是必要条件（`IPMultiBridge.seq_level2_free`）。
- **端到端不给出逐跳（IP79）。** 端到端完整性在中间被破坏又被修复时仍成立（`IPSeqRIComp.listri_not_local`），复用 SD 的 `SDChainInt.e2e_not_local`：中间跳有边界违规、任何进入它的段都不可能有请求完整性，端到端 `RequestIntegrity` 仍成立（`IPMultiBridge.e2e_not_local_ip`）。哪些逐跳性质可以恢复、在什么条件下恢复，见第 9 节。
- **n 跳的信息损失（IP74）。** 三层唯一性：完整路径唯一（`IPPathN.PathUnique3`）⊋ 端到端双重唯一 ⊋ 投影唯一。逐段双重唯一给出完整路径唯一（`IPPathN.pathunique_segs`）；中间跳两个写方标识共享一个锚点时，端到端三元归属仍是单点恒等、路径不唯一（`IPPathN.path_loses`，SD 实例 `IPInstance8.mid_writer_loss`），并且路径唯一性不能由端到端三元归属的任何外延不变性质表达（`IPPathN.pathunique_not_e3`）。

所有新抽象文件只依赖 IP 文件与 Stdlib；SD 依赖集中在两个新桥接文件 `theories/IPMultiBridge.v`、`theories/IPInstance8.v`，已加入 `scripts/check-ip.sh` 的桥接白名单。**SD 文件未修改**（`scripts/check-sd.sh` 通过）。

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| 二元归属复合的结合律 | 成立 | `IPAttrComp.acomp_assoc` | 无 |
| 恒等律 | 只在有界位置上：`rdiag n` 截断越界部分 | `IPAttrComp.acomp_diag_l`、`IPAttrComp.acomp_diag_r`、`IPAttrComp.acomp_id_wf`、`IPAttrComp.acomp_id_needs_wf` | `SrcIn`/`DstIn`（即 `AttrWF`） |
| 唯一、排他、保序在复合下封闭 | 无条件 | `IPAttrComp.acomp_unique`、`IPAttrComp.acomp_excl`、`IPAttrComp.acomp_order` | 无 |
| 良构在复合下封闭 | 只用外侧界，中间界不需要 | `IPAttrComp.acomp_wf` | 无 |
| 存在在复合下封闭 | 需要第二段只读第一段产生的中间位置 | `IPAttrComp.acomp_exists`、`IPAttrComp.acomp_exists_needs_bound` | `SrcIn (< l) R2` |
| 覆盖在复合下封闭 | 对偶 | `IPAttrComp.acomp_cover`、`IPAttrComp.acomp_cover_needs_bound` | `DstIn l R1` |
| 共享见证存在（`E2EOrigin` 的形状） | 第二段的谓词蕴含中间界时封闭 | `IPAttrComp.acomp_existsin` | 谓词 ⇒ 界 |
| n 跳 | 同上逐段 | `IPPathN.acompN_unique`、`IPPathN.acompN_excl`、`IPPathN.acompN_order`、`IPPathN.acompN_wf`、`IPPathN.acompN_exists`、`IPPathN.acompN_existsin`、`IPPathN.acompN_cover`、`IPPathN.acompN_bij` | 逐段 |
| SD 的 `Path` 与 IP 多跳归属 | 恒等：`E2E3 n = E3 Seg3 n`，投影 = `acompN SegP n` | `IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN` | 无 |
| 与 `srcN` | `OwnerFaithful` 下相等；否则不等 | `IPMultiBridge.e2e3_srcN`、`IPInstance8.srcN_needs_faithful` | `OwnerFaithful` |
| `E2EOriginR`、`E2EExclusiveR` | 复合归属的 `OExistsIn`、`OExcl` | `IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff` | 无 |
| 逐跳 `E2EOrigin`/`E2EExclusive` ⇒ 端到端 | 成立 | `IPMultiBridge.chain_origin_ip`、`IPMultiBridge.chain_exclusive_ip` | 无其他 |
| `WellAnchored` 在每个中间跳都需要吗 | 对完整路径唯一与端到端双重唯一：充分；去掉中间跳的会丢失写方或使来源不唯一 | `IPMultiBridge.chain_unique_ip`、`IPInstance8.mid_writer_loss`、`IPInstance8.mid_writer_split` | 跳 1..S n |
| 精确组合能否消除 `seq` 的过近似 | 能，在执行层：(3) ⊊ (2) ⊊ (1) | 第 6 节 | — |
| 逐段 `SeqRI` ⇒ 端到端 `SeqRI` | 成立，策略为 `mcomp` | `IPSeqRIComp.seqri_acomp`、`IPSeqRIComp.seqri_N` | 共享中间内容映射与计数 |
| 逐跳 `RequestIntegrity` ⇒ 端到端 `RequestIntegrity` | 成立（SD 的定义，来源 `srcN n`） | `IPMultiBridge.chain_ri` | `OwnerFaithful` |
| 端到端 ⇒ 逐跳 | 否 | `IPSeqRIComp.listri_not_local`、`IPAttrComp.acomp_not_reflect`、`IPMultiBridge.e2e_not_local_ip` | — |
| 带身份意图形式的组合 | 无条件；恰是 IP-III-B `asound_comp` 的实例 | `IPSeqRIComp.idasound_acomp`、`IPSeqRIComp.attrauth_rcomp`、`IPSeqRIComp.idform_acomp` | 无 |

## 1. 文件与检查

| 文件 | 类别 | 内容 |
| --- | --- | --- |
| `theories/IPAttrComp.v` | 抽象 | IP72、IP73、IP79（归属部分）：二元归属复合 `acomp`；结合律、有界恒等律；逐性质封闭条件与反例；复合对每段的反推 |
| `theories/IPPathN.v` | 抽象 | IP74、IP80（归属部分）：n 重复合 `acompN`、位置路径 `PosPath`、三元路径 `Path3`、端到端三元归属 `E3`、三元复合 `acomp3`；n 跳封闭；三层唯一与信息损失 |
| `theories/IPSeqRIComp.v` | 抽象 | IP76、IP78、IP79–IP80（内容部分）：`mcomp`、`PairsInVia`；`SeqRI` 的组合与一致性条件；列表形式 `ListRI`；带身份意图形式；局部与全局；n 跳 `polN`、`seqri_N`、`listri_N` |
| `theories/IPMultiBridge.v` | 桥接 | IP75、IP77、IP78–IP79（SD 部分）：`Seg3`、`SegP`、`E2E3`、`E2EP`；与 `Path`、`srcN`、`E2EOriginR`、`E2EExclusiveR` 的对应；链上组合；`HopSpec` 的三个层次 |
| `theories/IPInstance8.v` | 桥接 | IP80（实例）：SDTransMulti 三跳模型上的非空组合；中间跳非 `WellAnchored` 的损失；`srcN` 需要忠实属主函数 |

`scripts/check-ip.sh`：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 889 条，其中本阶段 127 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；桥接白名单为 `IPBridge.v`、`IPAuthBridge.v`、`IPSDBridge.v`、`IPInstance7.v`、`IPMultiBridge.v`、`IPInstance8.v`；`docs/ip-v1.md` 到本文引用的名字都存在。

## 2. IP71：审计（已有的定义与定理各自提供什么）

| 已有对象 | 文件 | 提供什么 | 本阶段如何使用 |
| --- | --- | --- | --- |
| `Own H p j` | `SDTransMulti` | 提交位置 p 由写方标识 j 拥有（R49 的两个身份） | 每段三元归属的第一个合取项 |
| `own_unique` | `SDTransMulti` | `WellAnchored` ⇒ 每个位置至多一个写方标识 | 每段 `WUnique`（`IPMultiBridge.seg3_o3unique`） |
| `Path n j i` | `SDTransMulti` | 关系复合 `src 0 ∘ Own ∘ … ∘ src n`，从跳 S n 的写方标识回到跳 0 的提交位置；递归剥离最后一段 | 端到端三元归属 `E2E3` 的定义；`IPPathN.acompN` 采用同样的递归方向 |
| `path_source` | `SDTransMulti` | `TransSource` 与中间跳 `HopSI` ⇒ 每个最终写有来源 | 对应 IP 的 `acompN_exists`（SD 版本的前提是另一组） |
| `path_fun` | `SDTransMulti` | 中间跳 `WellAnchored` ⇒ `Path` 是函数 | IP 形式 `IPMultiBridge.chain_unique_ip`；必要性实例 `IPInstance8.mid_writer_split` |
| `path_inj` | `SDTransMulti` | `TransInj` 与中间跳 `Exclusive` ⇒ 同一来源至多一个最终写 | 对应 IP 的 `acompN_excl`（`IPMultiBridge.chain_exclusive_ip` 用逐跳 `E2EExclusive` 作前提） |
| `srcN`、`OwnerFaithful`、`srcN_path` | `SDTransMulti` | 用属主函数计算的复合来源；忠实时等于 `Path` | `IPMultiBridge.e2e3_srcN`、`IPMultiBridge.chain_ri` |
| `E2EOriginR`、`E2EExclusiveR` | `SDTransMulti` | 关系形式的端到端来源与排他 | `IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff` |
| `RelN`、`MidSafe`、`SemSegs`、`path_sem` | `SDTransMulti` | 段关系 `Rel k` 与跳内关系 `Mid k` 交替复合；沿每条路径得到相关的一对内容 | `IPSeqRIComp.polN` 是 `Mid = eq` 的 `RelN`（`IPMultiBridge.poln_reln`）；`path_sem` 的 IP 对应是 `IPSeqRIComp.seqri_N` 的内容部分 |
| `relN_refines` | `SDSemPolicy` | 一个对「多一跳」封闭的策略族包含 `RelN n` | 说明 `polN` 的任何封闭上界都包含它；本阶段未单独使用 |
| `HopSpec`、`Conforms`、`seq`、`conforms_seq` | `SDAudit` | 跳规约（保留集与授权）与顺序组合（保留集取交、授权取关系复合） | IP77 的层次 (1)；`IPMultiBridge.level2_seq` |
| `chain_spec`、`ChainIntegrity3`、`EConf` | `SDChainInt` | 三跳链的规约与链完整性（每跳边界 + 端到端 `RequestIntegrity`） | IP79：`e2e_not_local`、`local_not_e2e` 是已有的局部/全局分离 |
| `e2e_not_local`、`local_not_e2e`、`corruption_strict` | `SDChainInt`、`SDConsolidate` | 端到端完整性看不到中间跳的边界违规；逐跳边界完整性不给出端到端完整性；内容破坏严格 | `IPMultiBridge.e2e_not_local_ip` 直接复用 |
| `IPCompose.comp`、`IPCompose.ip_exact_comp_needs_agree` | IP-I | 消息变换的关系复合；中间读法不一致时精确保持不组合 | `IPSeqRIComp.seqri_acomp_needs_agree` 是其序列版本 |
| `IPAuthComp.rcomp`、`IPAuthComp.aexact_comp`、`IPAuthComp.atrans_iff` | IP-III-B | 授权的关系复合；同一策略多跳需要传递性 | `IPSeqRIComp.idasound_acomp` 经 `IPSeqRIComp.attrauth_rcomp` 直接用 `asound_comp` |
| `IPAuthBridge.conforms_seq_iff`、`IPAuthBridge.seq_not_chain` | IP-III-B | `seq` 恰是保留集交上的等价加 `rcomp` 上的授权可靠性；严格过近似 | IP77 层次 (1) ⊋ (2) |
| `IPSDBridge.Origin3`、`OriginP`、`e2e_origin_iff`、`e2e_exclusive_iff`、`ri_ternary` | IP-IV-B | 单段对应 | 每段的对应；`IPMultiBridge.seg_origin_iff`、`IPMultiBridge.seg_exclusive_iff` 是其任意载体版本 |

审计给出的两点设计决定：

1. **方向。** IP 的 `R i j` 是「输出 j 来自输入 i」；`acomp R1 R2 i k := ∃ j, R1 i j ∧ R2 j k`（先第一段）。`SDTransMulti.Path n j i` 从最终写方标识 j 回到源位置 i；`IPPathN.acompN` 与 `Path` 一样递归剥离最后一段，所以 `IPMultiBridge.e2e3_e3` 是逐层对齐的归纳，不需要反转列表。
2. **载体。** 归属对应（IP75）对任意载体 `U k` 成立；`RequestIntegrity` 的最终跳类型是 `hop nat`（SD 冻结定义），所以 IP78 的 SD 组合放在全部跳为 `hop nat` 的小节里（`IPMultiBridge.chain_ri`）。

## 3. IP72：二元归属的复合

```
acomp R1 R2 i k := ∃ j, R1 i j ∧ R2 j k          （R1：输入→中间，R2：中间→输出）
rdiag n i j     := i = j ∧ i < n                  （IPSeq，n 个位置上的恒等）
```

| 定律 | 定理 | 前提 |
| --- | --- | --- |
| 结合律 `acomp (acomp R1 R2) R3 = acomp R1 (acomp R2 R3)`（逐点 ⇔） | `IPAttrComp.acomp_assoc` | 无 |
| 左复合恒等 = 限制到源 < n | `IPAttrComp.acomp_diag_l` | 无 |
| 右复合恒等 = 限制到终点 < m | `IPAttrComp.acomp_diag_r` | 无 |
| 左恒等律 | `IPAttrComp.acomp_id_l` | `SrcIn (< n) R` |
| 右恒等律 | `IPAttrComp.acomp_id_r` | `DstIn m R` |
| 两侧恒等律 | `IPAttrComp.acomp_id_wf` | `AttrWF n m R` |
| 前提不可去 | `IPAttrComp.acomp_id_needs_wf`（`rdiag 0` 截断 `r_one`） | — |
| 逆关系 | `IPAttrComp.rflip_acomp`：`rflip (acomp R1 R2) = acomp (rflip R2) (rflip R1)` | 无 |
| 单调、外延 | `IPAttrComp.acomp_mono`、`IPAttrComp.acomp_ext` | — |

所以二元归属在「有界位置」上构成范畴：对象是位置个数 n，态射是 `AttrWF n m` 的关系，恒等是 `rdiag n`。

## 4. IP73：逐性质的封闭条件

| 性质 | 封闭定理 | 额外前提 | 反例（去掉前提） |
| --- | --- | --- | --- |
| `SrcIn`、`DstIn`、`AttrWF` | `IPAttrComp.acomp_srcin`、`IPAttrComp.acomp_dstin`、`IPAttrComp.acomp_wf` | 无；只用外侧界（第一段的源界、第二段的终点界），两段的中间界 l、l' 可以不同 | — |
| `OUnique` | `IPAttrComp.acomp_unique` | 无 | — |
| `OExcl` | `IPAttrComp.acomp_excl` | 无 | — |
| `OrderPres` | `IPAttrComp.acomp_order` | 无 | — |
| `OExists` | `IPAttrComp.acomp_exists` | `OExists l R1` 且 `SrcIn (< l) R2`：第二段只读第一段产生的中间位置 | `IPAttrComp.acomp_exists_needs_bound`：第二段读中间位置 1，第一段只产生 0（「来路不明的中间消息」），两段各自有存在性，复合没有 |
| `OCover` | `IPAttrComp.acomp_cover` | `OCover l R2` 且 `DstIn l R1` | `IPAttrComp.acomp_cover_needs_bound` |
| `OExistsIn`（共享见证） | `IPAttrComp.acomp_existsin` | 第二段的源谓词蕴含中间界 | 同 `OExists` |
| `Bij`、`IdPres` | `IPAttrComp.acomp_bij`、`IPAttrComp.acomp_idpres` | 中间个数一致（`Bij n l`、`Bij l m`） | — |

注意 IP73 的一个事实：**存在性是唯一需要中间界的性质**（覆盖是其对偶）。唯一、排他、保序是「至多一个」或单调性质，沿关系复合天然封闭。这解释了 SD 中 `path_source` 需要中间跳 `HopSI`（每个中间提交有写方属主），而 `path_fun`、`path_inj` 只需要中间跳的唯一类条件。

## 5. IP74：保留中间身份的多跳路径与投影损失

```
acompN Rs 0 = Rs 0,  acompN Rs (S n) = acomp (acompN Rs n) (Rs (S n))
PosPath Rs n i ps k      （ps：中间位置，最后一个中间在前）
Path3 Rs3 n i ws j k     （ws：每个中间跳的（写方标识，位置）对；j：最后写方标识；k：最终位置）
E3 Rs3 n i j k := ∃ ws, Path3 Rs3 n i ws j k
acomp3 A B i j k := ∃ p ja, A i ja p ∧ B p j k      （只保留最后一段的写方标识）
```

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 复合恰是「存在某些中间位置」 | `IPPathN.acompN_path` | 无 |
| `E3` 是逐段 `acomp3` | `IPPathN.e3_zero`、`IPPathN.e3_acomp3` | 无 |
| 三元路径去掉写方标识是位置路径 | `IPPathN.path3_pos` | 无 |
| `E3` 的投影是投影的复合 | `IPPathN.proj3_e3`、`IPPathN.proj3_acomp3` | 无 |
| 首段拆分与末段拆分一致 | `IPPathN.acompN_shift`、`IPPathN.acompN_assoc2` | 无 |
| 三元复合保持双重唯一、排他、存在 | `IPPathN.acomp3_o3unique`、`IPPathN.acomp3_o3excl`、`IPPathN.acomp3_o3exists` | 存在需中间界 |
| 端到端写方唯一只取决于最后一段 | `IPPathN.acomp3_wunique` | 最后一段 `WUnique` |

**三层唯一性**（从强到弱）：

1. `PathUnique3`：最终位置决定源、整条路径（含每个中间写方标识）与最后写方；
2. `O3Unique (E3 …)`：最终位置决定源与最后写方（SD `CommitSemIntegrity` 的唯一性子句在端到端的形状）；
3. `OUnique (acompN …)`：最终位置决定源。

| 结论 | 定理 |
| --- | --- |
| 逐段双重唯一 ⇒ 1 | `IPPathN.pathunique_segs` |
| 1 ⇒ 2 | `IPPathN.pathunique_e3` |
| 2 ⇏ 1：第一段经两个写方标识到达唯一的中间位置（`IPOrigin3.r3_two`），端到端是 `r3_diag 1`，有两条不同路径 | `IPPathN.path_loses` |
| 1 不能由端到端三元归属的任何外延不变性质表达 | `IPPathN.pathunique_not_e3` |
| 二元版本：逐段唯一 ⇒ 中间位置唯一；复制再合并的链复合唯一、中间位置不唯一 | `IPPathN.posunique_segs`、`IPPathN.pos_loses` |
| SD 实例：中间跳 `Hdup`（两个写方标识共享一个锚点）上，端到端三元归属唯一、排他、存在，两条路径经不同中间写方 | `IPInstance8.mid_writer_loss` |
| SD 实例：两个中间写方被送到不同源时，`Path` 不是函数、端到端投影不唯一 | `IPInstance8.mid_writer_split` |

这是 IP-IV-B 的 `IPOrigin3.proj_loses`（单跳丢失最后写方）在 n 跳上的推广：端到端归属丢失每个中间写方标识，`SDTransMulti.path_fun` 的 `WellAnchored` 前提正是防止这种丢失造成来源不唯一。

## 6. IP75：IP 多跳归属与 `SDTransMulti.Path`、`srcN` 的形式对应

```
Seg3 k i j p := Own (H (S k)) p j ∧ src k j = Some i       （段 k 的三元归属；SegP k 为其投影）
E2E3 n i j p := Own (H (S n)) p j ∧ Path H src n j i       （端到端；E2EP n 为其投影）
```

| 对应 | 定理 | 前提 |
| --- | --- | --- |
| `E2E3 n = E3 Seg3 n`：`Path` 就是经每个中间（写方，位置）对的 IP 路径 | `IPMultiBridge.e2e3_e3` | 无 |
| `E2EP n = acompN SegP n` | `IPMultiBridge.e2ep_acompN` | 无 |
| `E2E3 n i j p ⇔ Own (H (S n)) p j ∧ srcN n j = Some i` | `IPMultiBridge.e2e3_srcN` | `OwnerFaithful n` |
| 去掉 `OwnerFaithful`：不知道属主的属主函数使 `srcN` 丢失 `Path` 给出的归属 | `IPInstance8.srcN_needs_faithful` | — |
| `E2EOriginR n ⇔ OExistsIn (len (hr (H (S n)))) (Anch0 (H 0)) (E2EP n)` | `IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_origin_r_acompN` | 无 |
| `E2EExclusiveR n ⇔ OExcl (E2EP n)` | `IPMultiBridge.e2e_exclusive_r_iff`、`IPMultiBridge.e2e_exclusive_r_acompN` | 无 |
| `E2EOriginR n ⇔ E2EOrigin (H 0) (H (S n)) (srcN n)`；`E2EExclusiveR n ⇔ E2EExclusive (H (S n)) (srcN n)` | `IPMultiBridge.e2e_origin_r_srcN`、`IPMultiBridge.e2e_exclusive_r_srcN` | `OwnerFaithful n` |
| 单段、任意载体：`E2EOrigin ⇔ OExistsIn … (SegP k)`、`E2EExclusive ⇔ OExcl (SegP k)` | `IPMultiBridge.seg_origin_iff`、`IPMultiBridge.seg_exclusive_iff` | 无 |

由此 SD 的多跳理论与 IP 的多跳理论逐项对齐：

| SD（`SDTransMulti`） | IP | 桥 |
| --- | --- | --- |
| `Path n` | `E3 Seg3 n`（完整路径 `Path3`），投影 `acompN SegP n` | `IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN` |
| `srcN n` | 单段 `Origin3` 形状 | `IPMultiBridge.e2e3_srcN` |
| `path_fun` | `PathUnique3` / `O3Unique (E3 …)` | `IPMultiBridge.chain_unique_ip` |
| `path_inj`、`chain_exclusive_r` | `acompN_excl` | `IPMultiBridge.chain_exclusive_ip` |
| `path_source`、`chain_origin_r` | `acompN_existsin` | `IPMultiBridge.chain_origin_ip` |
| `E2EOriginR`、`E2EExclusiveR` | `OExistsIn`、`OExcl` of `acompN` | `IPMultiBridge.e2e_origin_r_acompN`、`IPMultiBridge.e2e_exclusive_r_acompN` |
| `RelN` | `polN`（`Mid = eq`） | `IPMultiBridge.poln_reln` |

SD 的组合定理与 IP 版本的前提不同：`SDTransMulti.chain_exclusive_r` 用每段 `TransInj` 与中间跳 `Exclusive`（报文层），`IPMultiBridge.chain_exclusive_ip` 用每段的位置化 `E2EExclusive`（归属层）；`SDTransMulti.chain_origin_r` 用 `TransSource` 与各跳 `HopSI`，`IPMultiBridge.chain_origin_ip` 用每段的 `E2EOrigin`（共享见证存在，源锚定就是下一次复合所需的中间界）。

## 7. IP76–IP77：精确内容组合与三个层次

```
mcomp Q1 Q2 a c := ∃ b, Q1 a b ∧ Q2 b c                                  （层次 2：存在某个中间消息）
PairsInVia Q1 Q2 cx cy cz R1 R2 :=
  ∀ i j k a c, R1 i j → R2 j k → cx i = Some a → cz k = Some c →
     ∃ b, cy j = Some b ∧ Q1 a b ∧ Q2 b c                               （层次 3：实际中间内容是见证）
```

层次 1 是 SD 的 `Conforms (seq P Q)`（保留集取交，授权取 `rcomp`）。

```
  (3) 实际执行与归属路径    ⊊    (2) 关系复合 mcomp     ⊊    (1) Conforms (seq P Q)
     PairsInVia                   ∃ b, Conforms P a b           Preserve (kP ∧ kQ) a c
                                       ∧ Conforms Q b c          ∧ ∃ b, auth P a b ∧ auth Q b c
```

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| (3) ⇒ (2)（在复合归属上） | `IPSeqRIComp.via_mcomp`、`IPMultiBridge.level3_level2` | 无 |
| (2) ⇒ (1) | `IPMultiBridge.level2_seq`（`SDAudit.conforms_seq`） | 无 |
| (3) ⇒ (1) | `IPMultiBridge.level3_seq` | 无 |
| (1) ⇏ (2) | `IPMultiBridge.seq_not_level2`（= `IPAuthBridge.seq_not_chain`） | — |
| (2) ⇏ (3)，中间位置唯一确定（恒等归属、各一条消息） | `IPMultiBridge.level2_not_level3`（请求：规约见证 `r_get`，实际中间 `r_post`）、`IPSeqRIComp.mcomp_not_via`（`bool`） | — |
| 两段内容条件 + 共享中间内容映射 ⇒ (3) | `IPSeqRIComp.pinf_via` | 中间内容存在 |
| (3) ⇒ 每段内容条件（在能延续/被供给的边上） | `IPSeqRIComp.via_first`、`IPSeqRIComp.via_last` | 延续性 |
| (1) = (2) 的充分条件 | `IPMultiBridge.seq_level2_fixed` | 每跳授权固定自己的保留字段（`IPAuth.AFixes`） |
| 该条件不必要 | `IPMultiBridge.seq_level2_free`：`hp_free`（无保留字段、授权一切）上 (1) = (2)，但 `AFixes` 失败 | — |

关于 (1) = (2) 的必要充分条件：逐点的必要充分条件就是「每个被 `seq` 允许的 (a, c)，存在一个同时满足两跳 `Preserve` 的授权见证」，这只是 (2) 的定义重述，所以不另立定理；有内容的是充分条件 `AFixes` 与其不必要性。

**即使中间位置由归属唯一确定，也必须证明实际中间内容与规约见证一致**：`IPMultiBridge.level2_not_level3` 中归属是一个位置上的恒等（双射、保序），端到端的 (a, c) = (`r_get`, `r_get`) 被 (2) 允许（见证 `r_get`），实际中间请求是 `r_post`，两跳都不 `Conforms`。

## 8. IP78：组合定理与中间内容一致性条件

抽象（`IPSeqRIComp`）：

```
seqri_acomp :
  SeqRI nx ny Q1 cx cy A → SeqRI ny nz Q2 cy cz B → SeqRI nx nz (mcomp Q1 Q2) cx cz (acomp3 A B)
seqri_acomp_via : …… ∧ PairsInVia Q1 Q2 cx cy cz (proj3 A) (proj3 B)
```

**一致性条件（精确）**：第一段的终点内容映射与第二段的源内容映射是**同一个**映射 `cy`，第一段的终点个数就是第二段的源界 `ny`。除此之外没有任何前提。

| 结论 | 定理 |
| --- | --- |
| 组合（`SeqCSIPlus`、`SeqRI`） | `IPSeqRIComp.seqcsi_plus_acomp`、`IPSeqRIComp.seqri_acomp`、`IPSeqRIComp.seqri_acomp_via` |
| 两种中间读法 `cy`、`cy'` 在都有定义处由 `Bm` 相关 ⇒ 复合策略 `mcomp Q1 (mcomp Bm Q2)` | `IPSeqRIComp.seqri_acomp_agree` |
| 读法不一致：两段各自 `SeqRI eq`，复合对 `eq` 与 `mcomp eq eq` 都不成立 | `IPSeqRIComp.seqri_acomp_needs_agree`（`IPCompose.ip_exact_comp_needs_agree` 的序列版本） |
| 计数不一致：第二段读第一段没有产生的中间位置，复合存在性失败 | `IPSeqRIComp.seqri_acomp_needs_count` |
| 列表形式（`ri_lists` 的右侧） | `IPSeqRIComp.ListRI`、`IPSeqRIComp.listri_acomp`、`IPSeqRIComp.listri_ext` |
| 带身份意图形式：`IdASound` 组合，无任何前提，恰是 `IPAuthComp.asound_comp` 在携带位置的意图空间上的实例 | `IPSeqRIComp.attrauth_rcomp`、`IPSeqRIComp.idasound_acomp`、`IPSeqRIComp.idform_acomp` |

在 SD 上（`IPMultiBridge`，全部跳为 `hop nat`，每跳提交内容 `cr k`、策略 `Pol k`）：

```
chain_ri n :
  OwnerFaithful H owner n →
  (∀ k ≤ n, RequestIntegrity (H k) (H (S k)) (src k) (cr k) (cr (S k)) (Pol k)) →
  RequestIntegrity (H 0) (H (S n)) (srcN src owner n) (cr 0) (cr (S n)) (polN C Pol n)
```

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 逐跳 RI ⇒ `Exclusive` ∧ 端到端 `SeqRI (E2E3 n)` | `IPMultiBridge.chain_ri_e3` | 无其他 |
| 逐跳 RI ⇒ SD 的端到端 RI（来源 `srcN n`） | `IPMultiBridge.chain_ri` | `OwnerFaithful` |
| 两跳：实际中间提交内容是见证 | `IPMultiBridge.chain2_ri_via` | 无其他 |
| 逐跳 RI ⇒ `E2EOriginR`、`E2EExclusiveR` | `IPMultiBridge.chain_ri_origin` | `HopSI (H 0)`（RI 不含源跳锚定，IP-IV-B `IPInstance7.oexists_not_e2e_anch`） |
| 逐跳 `E2EOrigin` ⇒ `E2EOriginR`；逐跳 `E2EExclusive` ⇒ `E2EExclusiveR` | `IPMultiBridge.chain_origin_ip`、`IPMultiBridge.chain_exclusive_ip` | 无其他 |
| `WellAnchored` 跳 1..S n ⇒ 完整路径唯一与端到端双重唯一 | `IPMultiBridge.chain_unique_ip`、`IPMultiBridge.seg3_o3unique` | 见左 |
| `polN` 是 `Mid = eq` 的 `RelN` | `IPMultiBridge.poln_reln` | 无 |
| 非空：SDTransMulti 的三跳模型（中间跳交换顺序），内容 `[10;20]`、`[20;10]`、`[20;10]`、策略 `eq`，两跳 RI 成立，端到端 RI 成立；端到端归属是交换；改变最终内容后端到端 RI 失败 | `IPInstance8.toy_chain_ri`、`IPInstance8.toy_e2ep`、`IPInstance8.toy_chain_strict` | — |

SD 侧的一致性条件就是：跳 S k 的提交内容 `cr (S k)` 既作为段 k 的 `cf`，又作为段 S k 的 `c0`。SD 的语义链（`SDTransMulti.RelN`）用写内容 `cw` 与读内容 `cr` 两种映射并以 `Mid` 相连；在请求完整性里两段都按提交位置读内容，所以 `Mid = eq`，与 `IPSeqRIComp.seqri_acomp_agree` 的 `Bm = eq` 一致。

## 9. IP79：端到端与逐跳（局部与全局）

**不能**由端到端性质推出逐跳性质：

| 反例 | 定理 |
| --- | --- |
| 复制再合并：复合是单点恒等（双射、保序），第一段不排他、第二段不唯一 | `IPAttrComp.acomp_not_reflect` |
| 内容：中间被破坏、又被第二跳修复，端到端 `ListRI eq` 成立，两段 `ListRI eq` 都失败 | `IPSeqRIComp.listri_not_local` |
| 结构：同一复制合并链，端到端 `ListRI` 成立，两段都失败 | `IPSeqRIComp.listri_not_local` |
| (2) 层次的端到端授权不保证实际中间消息合规 | `IPSeqRIComp.mcomp_not_via`、`IPMultiBridge.level2_not_level3` |
| SD：端到端 `RequestIntegrity` 成立，而中间跳 `Hbad` 有边界违规，任何进入 `Hbad` 的段都不可能有 `RequestIntegrity` | `IPMultiBridge.e2e_not_local_ip`（复用 `SDChainInt.e2e_not_local`、`SDAudit.boundary_not_integrity`） |

反方向（逐跳 ⇒ 端到端）的边界在 SD 中也已有：`SDChainInt.local_not_e2e`（每跳只有边界完整性时推不出端到端 RI）；本阶段的 `IPMultiBridge.chain_ri` 说明逐跳的**请求完整性**（不仅是边界完整性）足以推出端到端。

**可以**恢复的逐跳性质及其条件：

| 可恢复 | 定理 | 条件 |
| --- | --- | --- |
| 最后一段的存在性 | `IPAttrComp.acomp_exists_last` | 无 |
| 第一段的覆盖性 | `IPAttrComp.acomp_cover_first` | 无 |
| 第一段的唯一性 | `IPAttrComp.acomp_unique_first` | 第二段消费第一段的所有中间输出（`OCover l R2`、`DstIn l R1`） |
| 最后一段的排他性 | `IPAttrComp.acomp_excl_last` | 第一段供给第二段读的所有中间位置（`OExists l R1`、`SrcIn (< l) R2`） |
| 最后一段的唯一性 | `IPAttrComp.acomp_unique_last` | 同上，且第一段排他（归属是函数式的） |
| 第一段的排他性 | `IPAttrComp.acomp_excl_first` | 对偶，且第二段唯一 |
| 每段的内容条件 | `IPSeqRIComp.via_first`、`IPSeqRIComp.via_last` | 必须有层次 3（实际中间内容），且边可延续；仅有层次 2 时不能（`IPSeqRIComp.mcomp_not_via`） |

## 10. IP80：任意有限跳数

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| n 跳归属封闭 | `IPPathN.acompN_unique`、`IPPathN.acompN_excl`、`IPPathN.acompN_order`、`IPPathN.acompN_srcin`、`IPPathN.acompN_dstin`、`IPPathN.acompN_wf`、`IPPathN.acompN_exists`、`IPPathN.acompN_existsin`、`IPPathN.acompN_cover`、`IPPathN.acompN_bij` | 逐段；存在需每个中间界，覆盖需每个中间终点界 |
| n 跳 `SeqRI` | `IPSeqRIComp.seqri_N`（每阶段内容类型 `C k`，策略 `polN`） | 每段共享阶段内容映射 `c k` 与阶段大小 `sz k` |
| n 跳 `ListRI` | `IPSeqRIComp.listri_N` | 同上（列表） |
| `SeqRI` 对三元归属外延 | `IPSeqRIComp.seqri_ext` | — |
| n 跳 SD | `IPMultiBridge.chain_ri`、`IPMultiBridge.chain_ri_e3`、`IPMultiBridge.chain_ri_origin`、`IPMultiBridge.chain_origin_ip`、`IPMultiBridge.chain_exclusive_ip`、`IPMultiBridge.chain_unique_ip` | 见第 8 节 |
| 位置路径长度 | `IPPathN.posPath_length`、`IPPathN.path3_length` | — |
| 外延 | `IPPathN.acompN_ext` | — |

## 11. 定理表（新增）

| 定理 | 内容 |
| --- | --- |
| `IPAttrComp.acomp_assoc`、`IPAttrComp.acomp_mono`、`IPAttrComp.acomp_ext`、`IPAttrComp.acomp_diag_l`、`IPAttrComp.acomp_diag_r`、`IPAttrComp.acomp_id_l`、`IPAttrComp.acomp_id_r`、`IPAttrComp.acomp_id_wf`、`IPAttrComp.acomp_id_needs_wf`、`IPAttrComp.rflip_acomp` | IP72 |
| `IPAttrComp.acomp_srcin`、`IPAttrComp.acomp_dstin`、`IPAttrComp.acomp_wf`、`IPAttrComp.acomp_unique`、`IPAttrComp.acomp_excl`、`IPAttrComp.acomp_order`、`IPAttrComp.acomp_exists`、`IPAttrComp.acomp_existsin`、`IPAttrComp.acomp_exists_needs_bound`、`IPAttrComp.acomp_cover`、`IPAttrComp.acomp_cover_needs_bound`、`IPAttrComp.acomp_bij`、`IPAttrComp.acomp_idpres` | IP73 |
| `IPAttrComp.acomp_exists_last`、`IPAttrComp.acomp_cover_first`、`IPAttrComp.acomp_unique_first`、`IPAttrComp.acomp_excl_last`、`IPAttrComp.acomp_unique_last`、`IPAttrComp.acomp_excl_first`、`IPAttrComp.acomp_fork_join`、`IPAttrComp.acomp_not_reflect` | IP79（归属） |
| `IPPathN.acompN_path`、`IPPathN.acompN_shift`、`IPPathN.acompN_assoc2`、`IPPathN.e3_zero`、`IPPathN.e3_acomp3`、`IPPathN.proj3_acomp3`、`IPPathN.path3_pos`、`IPPathN.proj3_e3` | IP74、IP80 结构 |
| `IPPathN.acomp3_o3unique`、`IPPathN.acomp3_wunique`、`IPPathN.acomp3_o3excl`、`IPPathN.acomp3_o3exists` | 三元复合 |
| `IPPathN.pathunique_segs`、`IPPathN.pathunique_e3`、`IPPathN.posunique_segs`、`IPPathN.path_loses`、`IPPathN.pathunique_not_e3`、`IPPathN.pos_loses`、`IPPathN.e3_loss`、`IPPathN.e3_diag` | IP74 损失 |
| `IPSeqRIComp.via_mcomp`、`IPSeqRIComp.pinf_via`、`IPSeqRIComp.via_first`、`IPSeqRIComp.via_last`、`IPSeqRIComp.mcomp_not_via` | IP76 |
| `IPSeqRIComp.seqcsi_plus_acomp`、`IPSeqRIComp.seqri_acomp`、`IPSeqRIComp.seqri_acomp_via`、`IPSeqRIComp.seqri_acomp_agree`、`IPSeqRIComp.seqri_diag1`、`IPSeqRIComp.seqri_acomp_needs_agree`、`IPSeqRIComp.seqri_acomp_needs_count`、`IPSeqRIComp.listri_ext`、`IPSeqRIComp.listri_acomp`、`IPSeqRIComp.attrauth_rcomp`、`IPSeqRIComp.idasound_acomp`、`IPSeqRIComp.idform_acomp` | IP78 |
| `IPSeqRIComp.listri_not_local` | IP79 |
| `IPSeqRIComp.seqri_ext`、`IPSeqRIComp.seqri_N`、`IPSeqRIComp.listri_N` | IP80 |
| `IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN`、`IPMultiBridge.e2e3_srcN`、`IPMultiBridge.own_at`、`IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff`、`IPMultiBridge.e2e_origin_r_acompN`、`IPMultiBridge.e2e_exclusive_r_acompN`、`IPMultiBridge.e2e_origin_r_srcN`、`IPMultiBridge.e2e_exclusive_r_srcN`、`IPMultiBridge.seg_origin_iff`、`IPMultiBridge.seg_exclusive_iff` | IP75 |
| `IPMultiBridge.chain_origin_ip`、`IPMultiBridge.chain_exclusive_ip`、`IPMultiBridge.seg3_o3unique`、`IPMultiBridge.chain_unique_ip`、`IPMultiBridge.seg3_origin3`、`IPMultiBridge.poln_reln`、`IPMultiBridge.chain_ri_e3`、`IPMultiBridge.chain_ri`、`IPMultiBridge.chain2_ri_via`、`IPMultiBridge.chain_ri_origin` | IP78（SD） |
| `IPMultiBridge.level2_seq`、`IPMultiBridge.level3_level2`、`IPMultiBridge.level3_seq`、`IPMultiBridge.seq_not_level2`、`IPMultiBridge.level2_not_level3`、`IPMultiBridge.seq_level2_fixed`、`IPMultiBridge.seq_level2_free` | IP77 |
| `IPMultiBridge.e2e_not_local_ip` | IP79（SD） |
| `IPInstance8.own_hopB`、`IPInstance8.originp_hopM`、`IPInstance8.originp_hopB`、`IPInstance8.toy_hop_ri`、`IPInstance8.toy_chain_ri`、`IPInstance8.toy_e2ep`、`IPInstance8.toy_chain_strict` | 非空 |
| `IPInstance8.hdup_not_wa`、`IPInstance8.e2e3_HL`、`IPInstance8.mid_writer_loss`、`IPInstance8.mid_writer_split`、`IPInstance8.srcN_needs_faithful` | SD 上的损失与前提必要性 |

## 12. 假设审计与如实评估

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。SD 文件未修改，已有定理陈述未修改（`scripts/check-sd.sh`）。
- **没有另建多跳语义，也没有把 SD 定义嵌入新定义。** `acomp`、`acompN`、`Path3`、`E3`、`mcomp`、`PairsInVia`、`ListRI`、`polN` 都是 IP 自己的定义；`IPMultiBridge.E2E3` 用 SD 的 `Own` 与 `Path` 定义（这是桥的数据，不是 IP 性质），所有 IP 性质都在 `E3`/`acompN` 上陈述，再经 `IPMultiBridge.e2e3_e3` 搬运。
- **哪些接近定义展开。** `IPMultiBridge.e2e3_e3`、`IPMultiBridge.e2ep_acompN` 是逐层的存在量词重排（`Path` 的递归与 `acompN` 的递归同向，这是设计使然）；`IPMultiBridge.e2e_origin_r_iff`、`IPMultiBridge.e2e_exclusive_r_iff`、`IPMultiBridge.seg_origin_iff`、`IPMultiBridge.seg_exclusive_iff` 是报文到位置的搬运（同 IP-IV-B）；`IPMultiBridge.seq_not_level2` 是 `IPAuthBridge.seq_not_chain` 的重述；`IPMultiBridge.seg3_origin3` 是 `reflexivity`。有内容的是：IP73 的封闭条件与反例（存在性是唯一需要中间界的性质）、IP74 的三层唯一与不可表达性、`IPSeqRIComp.seqri_acomp` 的「无其他前提」与两个一致性反例、`IPMultiBridge.chain_ri`（逐跳 SD 完整性组合为 SD 端到端完整性）、`IPSeqRIComp.idasound_acomp`（带身份意图形式就是 IP-III-B 的授权组合）、三个层次的两个严格分离、第 9 节的可恢复条件。
- 前提审计：
  - `SrcIn (< l) R2`（存在）、`DstIn l R1`（覆盖）：反例 `IPAttrComp.acomp_exists_needs_bound`、`IPAttrComp.acomp_cover_needs_bound`；
  - 共享中间内容映射：反例 `IPSeqRIComp.seqri_acomp_needs_agree`；可放宽为 `Bm` 相关（`IPSeqRIComp.seqri_acomp_agree`）；
  - 中间计数一致：反例 `IPSeqRIComp.seqri_acomp_needs_count`；
  - `OwnerFaithful`：反例 `IPInstance8.srcN_needs_faithful`；
  - 中间跳 `WellAnchored`（路径唯一）：反例 `IPInstance8.mid_writer_loss`、`IPInstance8.mid_writer_split`；
  - `HopSI (H 0)`（`chain_ri_origin`）：`RequestIntegrity` 不含源跳锚定，IP-IV-B 反例 `IPInstance7.oexists_not_e2e_anch`；
  - `AFixes`（(1) = (2)）：充分不必要，`IPMultiBridge.seq_level2_free`；
  - `IPMultiBridge.chain_ri` 要求所有跳为 `hop nat`：SD 冻结定义 `RequestIntegrity` 的最终跳类型，非理论限制；归属对应（IP75）对任意载体成立。
- 反例都是一到两个报文的小模型；SD 侧复用 `SDTransMulti` 的 `Ht`、`srcT`、`ownT`、`hopB`、`hopM`、`ownT_faithful`，`IPInstance7` 的 `Hdup`、`H0a`、`s0`、`s_two`，`SDChainInt.e2e_not_local`。

## 13. 限制

- 组合定理组合的是 `SeqRI`/`RequestIntegrity` 的逐段实例；**逆命题不成立**，本阶段只给出可恢复的部分（第 9 节），没有刻画「端到端完整性 + 什么样的中间可观察量 ⇔ 逐跳完整性」。
- (1) = (2) 只给出充分条件 `AFixes`；必要充分条件只是定义重述。
- 多跳内容组合假设每跳按提交位置读内容（`Mid = eq`）；SD 的写内容/读内容两套映射以一般 `Mid` 相连时，对应的是 `IPSeqRIComp.seqri_acomp_agree` 的 `Bm`，本阶段没有在 SD 的 `SemSegs`/`MidSafe` 上单独实例化。
- 仍然只有有限序列与静态归属；没有连接状态、调度与时间（ES 分支）。`SDTransMulti` 的生命周期部分（`Back`、`chain_life`、`GlobalCoherence`）未与 IP 对应。
- `Exclusive` 与 `WellAnchored` 仍是锚点层面的事实（`IPInstance7.ri_not_attributional`）：`IPMultiBridge.chain_ri` 从逐跳 RI 中继承了最后一跳的 `Exclusive`，并没有在归属层表达它。

## 14. 开放问题

**IP-IV-D（候选）：带重数的意图保持与统一表达。**

1. IP-IV-B 的 `IPSDBridge.ri_identity_min` 中残留 `OExcl`：集合语义不记录见证的使用次数。用多重集/资源消耗语义（每个输入见证至多被消耗一次）能否把 `OExcl` 吸收进单一的保持性质，使 `RequestIntegrity ⇔ 单一意图保持性质`？本阶段的 `IPSeqRIComp.idasound_acomp` 说明集合语义下的授权可靠性沿链无条件组合；带重数后组合是否仍然无条件（线性复合）是关键问题。
2. `IPInstance7.ri_not_attributional` 说明仅凭三元归属不能恢复 `Exclusive`；无条件统一需要把锚点层信息（哪些读方报文共享锚点）纳入意图空间。n 跳时每个中间跳的 `Exclusive` 与 `WellAnchored` 也要纳入（`IPInstance8.mid_writer_loss`）。
3. 端到端完整性与逐跳完整性之间的精确差：在什么中间可观察量下逆命题成立（与 SD 的 `ChainIntegrity3` 对照）。

**IP-V：HTTP 协议转换实例化。**

4. 把 `IPMultiBridge.chain_ri` 实例化到 SD 的真实链（HTTP/1.1 前端 → nginx → HTTP/2 或 HTTP/3 后端），以 `SDChainInt.chain_spec` 的各跳 `HopSpec` 为 `Pol k`，检查各跳 `AFixes` 是否成立从而 (1) = (2)。
5. 异类内容（源是编码、终点是请求，`EPol`）下的多跳组合。

**IP-VI：主线统一与闭合。**
