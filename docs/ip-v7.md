# 意图保持（IP）：第四阶段 B 报告（IP61–IP70）：SD 边界定义与多消息 IP 的形式对应

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：能否把 SD 独立建立的请求完整性理论（`SDSemPolicy.CommitSemIntegrity`、`SDAudit.RequestIntegrity`）**严格还原**为一个带消息身份与归属的、更一般的意图保持理论的实例，而不是通过把 SD 定义塞进新定义得到平凡等价？

回答（限定在形式化模型与明确前提之内）：

- **第一层（三元归属，无损）。** 由 SD 数据构造三元归属 `IPSDBridge.Origin3`（源位置 i、最后一跳写方标识 j、最终位置 p）。`CommitSemIntegrity Pol` **恰是**抽象的 `IPSeqCSI.SeqCSIPlus`（存在、双重唯一、源有效、内容存在、沿归属的策略五个具名归属性质的合取），**无任何额外假设**（`IPSDBridge.csi_seqcsi_plus`）；`RequestIntegrity` 恰是 `Exclusive (hr Hn)` 加上 `IPSeqCSI.SeqRI`（再加排他性），**无任何额外假设**（`IPSDBridge.ri_ternary`）。
- **第二层（二元投影）。** 在 `WellAnchored`（最后一跳写方由锚点确定）下，`RequestIntegrity` 恰是二元投影 `IPSDBridge.OriginP` 的 `OExists ∧ OUnique ∧ OExcl ∧ 源有效 ∧ 内容存在 ∧ PairsInF Pol`（`IPSDBridge.ri_binary`）；内容由长度与两跳一致的列表给出时，恰是主人提出的形式 `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn Pol`（`IPSDBridge.ri_lists`），其中 `OUnique` 在 `WellAnchored` 下可以推出、可以去掉（`IPSDBridge.ri_lists_min`）。不需要 `OCover` 与 `OrderPres`，并且 `RequestIntegrity` 不蕴含它们（`IPInstance7.ri_not_cover`、`IPInstance7.ri_not_order`）。
- **每个前提都有反例**（第 11 节）：`WellAnchored` 有两个不同的反例（投影丢失写方唯一性、`Exclusive` 失败），两个长度条件、`AttrWF` 也各有反例；`Exclusive` 在没有 `WellAnchored` 时不能由归属表达（`IPInstance7.ri_not_attributional`）。
- **IP69（统一表达）。** 把意图换成携带位置的意图 (i, k)、把授权换成「身份部分由归属给出」的授权后，`RequestIntegrity` 恰是**带身份意图上的 IP-III-B 授权可靠性**（一个性质同时给出来源存在、源有效、内容策略）加上**授权身份部分是部分单射**（`OUnique ∧ OExcl`）（`IPSDBridge.ri_identity`；`WellAnchored` 下只需 `OExcl`，`IPSDBridge.ri_identity_min`）。排他性与唯一性**不是**包含意义下的保持性质（授权可靠性对归属向上封闭，它们向下封闭，`IPSeqIntent.idsound_mono`），所以如实地说：内容、存在与有效性被统一进意图保持；计数类条件（唯一、排他）仍是授权关系的结构条件。

所有新抽象文件只依赖 IP 文件与 Stdlib；SD 依赖集中在两个桥接文件 `theories/IPSDBridge.v`、`theories/IPInstance7.v`，已加入 `scripts/check-ip.sh` 的桥接白名单。**SD 文件未修改**（`scripts/check-sd.sh` 通过，冻结定义检查不变）。

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| 主人警告一：投影是否丢失写方唯一性 | 是。双重唯一 ⇔ 投影唯一 ∧ 写方唯一（`WUnique`）；有反例：投影是单点恒等，双重唯一失败，`CommitSemIntegrity` 与 `RequestIntegrity` 失败 | `IPOrigin3.o3unique_iff`、`IPOrigin3.proj_loses`、`IPInstance7.proj_loss_sd` | — |
| 投影何时无损 | `WUnique`（或更弱的 `JFun`）时无损；`WellAnchored` 给出 `WUnique`；且 SD 的来源映射是函数，所以 `WellAnchored` 下两种唯一性**自动成立** | `IPOrigin3.proj_lossless`、`IPSDBridge.wa_wunique`、`IPSDBridge.wa_o3unique`、`IPSDBridge.wa_ounique` | `WellAnchored` |
| 双重唯一能否由投影的任何性质表达 | 不能 | `IPOrigin3.o3unique_not_proj` | P 外延不变 |
| 主人警告二：`E2EOrigin` ⇔ `OExists`？ | 否。`E2EOrigin` 恰是「共享见证」形式：每个最终消息有**一个**来源，它同时有效且其源读方报文在源跳有属主 | `IPSDBridge.e2e_origin_iff` | 无 |
| `E2EOrigin` ⇒ `OExists` | 成立 | `IPSDBridge.e2e_oexists` | 无 |
| `OExists` ⇒ `E2EOrigin` | 需要 `HopSI H0` 与源有效；两者都有反例 | `IPSDBridge.oexists_e2e`、`IPInstance7.srcvalid_needed`、`IPInstance7.oexists_not_e2e_anch` | `HopSI H0`、`SrcIn` |
| 有唯一性时 | `E2EOrigin` ⇔ `OExists` ∧ 所有来源锚定；无唯一性时 `E2EOrigin` 不给出所有来源有效 | `IPSDBridge.e2e_unique_iff`、`IPSDBridge.e2e_unique_si`、`IPInstance7.e2e_not_srcin` | `OUnique` |
| `E2EExclusive` ⇔ `OExcl`？ | **无条件成立**；不需要 `Exclusive` 或 `WellAnchored` | `IPSDBridge.e2e_exclusive_iff`、`IPSDBridge.e2e_exclusive_o3` | 无 |
| `CommitSemIntegrity Pol` ⇔ `SeqCSI⁺ Pol` | 成立 | `IPSDBridge.csi_seqcsi_plus` | 无 |
| `RequestIntegrity` 一般形式 | `Exclusive (hr Hn)` ∧ `SeqRI`（三元） | `IPSDBridge.ri_ternary` | 无 |
| `RequestIntegrity` 二元形式 | `OExists ∧ OUnique ∧ OExcl ∧ 源有效 ∧ 内容存在 ∧ PairsInF` | `IPSDBridge.ri_binary` | `WellAnchored` |
| 主人目标形式 | `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn Pol`（`OUnique` 可去掉） | `IPSDBridge.ri_lists`、`IPSDBridge.ri_lists_min`、`IPSDBridge.ri_lists_seqcsi` | `WellAnchored`、两个长度 |
| `Exclusive` 可推出还是必须保留 | `WellAnchored` 下可推出；只有 `WUnique` 时必须保留（反例 `Hx`），且不能由三元归属的任何性质表达 | `IPSDBridge.ri_wunique`、`IPInstance7.hx_lossless_not_ri`、`IPInstance7.ri_not_attributional` | — |
| `RequestIntegrity` ⇒ `OCover`、`OrderPres`？ | 否（合法拒绝、合法重排） | `IPInstance7.ri_not_cover`、`IPInstance7.ri_not_order` | — |
| `RequestIntegrity` ⇒ `E2EOrigin`？ | 否：`RequestIntegrity` 不含源跳锚定 | `IPInstance7.oexists_not_e2e_anch` | — |
| 统一为意图保持（IP69） | 内容、存在、有效 = 带身份意图上的授权可靠性；唯一、排他 = 授权身份部分是部分单射 | `IPSDBridge.ri_identity`、`IPSeqIntent.seqri_identity`、`IPSeqIntent.seqcsi_idsound` | 同 `ri_lists` |
| 携带身份后不可表达性是否消失 | 是：身份意图解释是单射，诱导关系恢复归属，`Bij` 成为关系性质 | `IPSeqIntent.seqsem_inj`、`IPSeqIntent.inducedid_attr`、`IPSeqIntent.bij_relational_id`、`IPSeqIntent.inducedid_separates` | `AttrWF` |

## 1. 文件与检查

| 文件 | 类别 | 内容 |
| --- | --- | --- |
| `theories/IPOrigin3.v` | 抽象 | IP62、IP66：三元归属 `Attr3`、投影 `proj3`、`O3Exists`、`O3Unique`、`WUnique`、`JFun`、`SrcFun`、`O3Excl`；投影的信息损失与无损条件；共享见证存在性 `OExistsIn`、`SrcIn`、`DstIn` |
| `theories/IPSeqCSI.v` | 抽象 | IP63、IP67、IP68：内容作为部分映射（`PairsInF`、`CExists`）；`SeqCSIPlus`、`SeqCSI3`；`SeqRI`；二元化与列表形式 |
| `theories/IPSeqIntent.v` | 抽象 | IP69：带身份的意图解释 `SeqSem`、`InducedId`、`AttrAuth`、`IdASound`；捕获什么、不捕获什么 |
| `theories/IPSDBridge.v` | 桥接 | IP61–IP69：`Origin3`、`OriginP`、`Anch0`；全部 SD–IP 对应定理 |
| `theories/IPInstance7.v` | 桥接 | IP70：新的小跳 `Hdup`、`H0u`；分离、最小性、非空实例 |

`scripts/check-ip.sh`：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 762 条，其中本阶段 124 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；桥接白名单为 `IPBridge.v`、`IPAuthBridge.v`、`IPSDBridge.v`、`IPInstance7.v`，其余 IP 文件只依赖 IP 文件；`docs/ip-v1.md` 到本文引用的名字都存在。

## 2. IP61：SD 定义审计（每个定义量化什么）

| 定义 | 量化对象 | 提到位置？ | 提到写方标识？ | 说明 |
| --- | --- | --- | --- | --- |
| `SDGeneric.Owns m w` | 读方报文 m、写方报文 w 的锚点与足迹 | 否 | 否 | 锚点相等 ∧ 足迹包含 |
| `SDGeneric.WellAnchored W` | 写方列表中的报文（`In`） | 否 | 否 | 锚点相同的写方报文相等 |
| `SDGeneric.Exclusive M` | 读方列表的**位置** j、k 与锚点 | 是 | 否 | 锚点相同的两个位置相等 |
| `SDTrans.HopSI h` | 读方报文（`In`）、写方报文（`In`） | 否 | 否 | 每个读方报文有写方属主 |
| `SDTransMulti.Own H p j` | 读方**位置** p、写方标识 j | 是 | 是 | p 处的报文由某个 `w_id = j` 的写方报文拥有 |
| `SDTrans.Origin B src m i` | 读方**报文** m、源位置 i；写方标识被存在量化 | 否（报文） | 存在量化 | m 的某个属主经 src 指向 i |
| `SDTrans.E2EOrigin A B src` | 最终读方报文（`In`）；源位置 i；源跳读方报文 ma 与其属主 wa | 源侧是（`nth_error (hr A) i`） | 存在量化 | 同一个 i 既是 m 的来源，又是有效位置，且源报文在源跳有属主 |
| `SDTrans.E2EExclusive B src` | 最终读方**位置** k、k' 及其报文 m、m'；`Origin m i`、`Origin m' i` | 是 | 存在量化 | 同一来源的两个最终位置相等 |
| `SDSemPolicy.CommitSemIntegrity` | 最终位置 p < `length (hr Hn)`；j、i、a、c；`i < length (hr H0)`；`c0 i`、`cf p`；∀ j' i' | 是 | **是**（唯一性子句中 j' = j） | `H0` 只以长度出现：**不要求源跳锚定** |
| `SDAudit.RequestIntegrity` | `HopSI Hn`、`Exclusive (hr Hn)`、`E2EExclusive Hn s`、`CommitSemIntegrity` | — | — | 不含 `E2EOrigin`、`HopSI H0`、`WellAnchored` |

两点由审计直接得到并在下文证明：

1. `E2EOrigin` 用报文成员关系（`In m (hr B)`），`E2EExclusive` 用位置；两者经 `IPSDBridge.origin_at`（`nth_error (hr Hn) p = Some m → (Origin m i ⇔ OriginP i p)`，无前提，因为 `nth_error` 是函数）统一到位置上。
2. `CommitSemIntegrity` 的唯一性子句量化写方标识 j'，所以它不是二元投影的唯一性（主人警告一）；`RequestIntegrity` 不要求源跳锚定，所以它不蕴含 `E2EOrigin`（主人警告二的另一面，`IPInstance7.oexists_not_e2e_anch`）。

## 3. IP62：三元归属与二元投影

抽象（`IPOrigin3`）：

```
Attr3 := nat → nat → nat → Prop                       （R3 i j p）
proj3 R3 i p   := ∃ j, R3 i j p
O3Exists m R3  := ∀ p < m, ∃ i j, R3 i j p
O3Unique R3    := R3 i j p → R3 i' j' p → j' = j ∧ i' = i      （SD 的双重唯一）
WUnique R3     := R3 i j p → R3 i' j' p → j' = j               （每个 p 至多一个中间标识）
JFun R3        := R3 i j p → R3 i j' p → j' = j                （每个 (i, p) 至多一个中间标识）
SrcFun R3      := R3 i j p → R3 i' j p' → i' = i               （来源是中间标识的函数）
O3Excl R3      := R3 i j p → R3 i j' p' → p = p'
```

即 `IPOrigin3.Attr3`、`IPOrigin3.proj3`、`IPOrigin3.O3Exists`、`IPOrigin3.O3Unique`、`IPOrigin3.WUnique`、`IPOrigin3.JFun`、`IPOrigin3.SrcFun`、`IPOrigin3.O3Excl`。

SD 实例（`IPSDBridge`）：

```
Origin3 Hn s i j p := Own Hn p j ∧ s j = Some i
OriginP Hn s       := proj3 (Origin3 Hn s)
```

即 `IPSDBridge.Origin3`、`IPSDBridge.OriginP`。与 IP-IV-A 的二元性质：`IPOrigin3.o3exists_proj`（存在性不受投影影响）、`IPOrigin3.o3excl_proj`（排他性不受投影影响）、`IPOrigin3.attr3wf_proj`（良构性不受投影影响）。**只有唯一性受投影影响**（第 7 节）。

## 4. IP63：归属的良构性

| 条件 | 含义 | SD 从哪里得到 | 定理 |
| --- | --- | --- | --- |
| 终点有效 p < `length (hr Hn)` | 归属的终点是最后一跳的读方位置 | **总成立**（由 `Own`） | `IPSDBridge.own_pos`、`IPSDBridge.origin3_dst` |
| 源有效 i < `length (hr H0)` | `IPOrigin3.SrcIn` | `CommitSemIntegrity` 的 `i < length (hr H0)`；`E2EOrigin` 只对见证来源给出 | `IPSDBridge.origin3_wf`、`IPSDBridge.csi_wf`；反例 `IPInstance7.srcvalid_needed` |
| 内容存在 `c0 i = Some a`、`cf p = Some c` | `IPSeqCSI.CExists` | `CommitSemIntegrity` 中的 `c0 i = Some a`、`cf p = Some c` | `IPSDBridge.csi_wf`；反例 `IPInstance7.cexists_needed` |
| 源锚定（源跳读方报文有属主） | `IPSDBridge.Anch0` | 只在 `E2EOrigin` 中；`HopSI H0` 给出（`IPSDBridge.hopsi_anch0`） | `IPSDBridge.anch0_valid` |

SD 中内容是部分映射 `nat → option C`，所以本阶段把 IP-IV-A 的 `PairsIn` 推广为 `IPSeqCSI.PairsInF`（两端内容都存在的归属对满足 Q），列表是 `nth_error X` 这一特例（`IPSeqCSI.pinf_lists`，定义相等）。**对列表，内容存在恰是 `AttrWF`**（`IPSeqCSI.cexists_lists`）；对一般映射它是独立条件：`IPInstance7.cexists_needed` 中源内容全不存在，`PairsInF` 甚至对空策略（恒假）也成立，只有内容存在条件阻止空真。

## 5. IP64：`E2EOrigin` 与 `OExists`

**精确刻画（无前提）。** `IPSDBridge.e2e_origin_iff`：

```
E2EOrigin H0 Hn s ⇔ OExistsIn (length (hr Hn)) (Anch0 H0) (OriginP Hn s)
OExistsIn m G R := ∀ j < m, ∃ i, R i j ∧ G i            （共享见证）
Anch0 H0 i := ∃ ma wa, nth_error (hr H0) i = Some ma ∧ In wa (hw H0) ∧ Owns ma wa
```

所以 `E2EOrigin` 是**来源存在与来源锚定共享同一个见证**的形式——与 IP-III-B / IP-IV-A 的「共享见证与分离见证」同一结构。

| 方向 | 结论 | 前提 | 定理 | 前提必要性 |
| --- | --- | --- | --- | --- |
| ⇒ | `E2EOrigin` ⇒ `OExists` | 无 | `IPSDBridge.e2e_oexists` | — |
| ⇐ | `OExists` ⇒ `E2EOrigin` | `HopSI H0`、所有来源有效 | `IPSDBridge.oexists_e2e` | 去掉源有效：`IPInstance7.srcvalid_needed`（`HopSI H0a` 成立，来源越界）；去掉 `HopSI H0`：`IPInstance7.oexists_not_e2e_anch`（来源有效，源跳无写方） |
| ⇔ | `E2EOrigin` ⇔ `OExists` ∧ 所有来源锚定 | `OUnique` | `IPSDBridge.e2e_unique_iff`（抽象：`IPOrigin3.oexistsin_unique`） | 去掉 `OUnique`：`IPInstance7.e2e_not_srcin`（`Hdup` 上一个写方指向有效锚定来源、另一个指向 5：`E2EOrigin` 成立，来源有效与 `OUnique` 都失败）；抽象：`IPOrigin3.oexistsin_not_srcin` |
| ⇔ | `E2EOrigin` ⇔ `OExists` ∧ 所有来源有效 | `HopSI H0`、`OUnique` | `IPSDBridge.e2e_unique_si` | 同上 |
| — | `CommitSemIntegrity` ∧ `HopSI H0` ⇒ `E2EOrigin` | `HopSI H0` | `IPSDBridge.csi_e2e` | `IPInstance7.oexists_not_e2e_anch`：没有 `HopSI H0` 时 `RequestIntegrity`（从而 `CommitSemIntegrity`）成立而 `E2EOrigin` 失败 |

`IPSDBridge.csi_e2e` 是 `SDSemPolicy.commit_integrity` 前提的一个逆：`commit_integrity` 用 `E2EOrigin` 推出 `CommitSemIntegrity`，这里在源跳结构完整时反推。

## 6. IP65：`E2EExclusive` 与 `OExcl`

`IPSDBridge.e2e_exclusive_iff`：**`E2EExclusive Hn s ⇔ OExcl (OriginP Hn s)`，无前提**；`IPSDBridge.e2e_exclusive_o3`：也等于 `O3Excl (Origin3 Hn s)`。

任务书担心从报文上的 `Origin m i` 到位置上的 `Own` 需要 `Exclusive (hr Hn)` 或 `WellAnchored`。实际不需要：`E2EExclusive` 本来就是在位置 k、k' 上陈述的（它通过 `nth_error` 取报文），`IPSDBridge.origin_at` 只用 `nth_error` 是函数。`Exclusive (hr Hn)` 是另一件事（读方位置的锚点互不相同），见第 9 节。

## 7. IP66：SD 的双重唯一性与 `OUnique`

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 双重唯一 ⇔ 投影唯一 ∧ `WUnique` | `IPOrigin3.o3unique_iff` | 无 |
| 双重唯一 ⇔ 投影唯一 ∧ `JFun`（最弱的无损条件） | `IPOrigin3.o3unique_jfun` | 无 |
| `JFun` 严格弱于 `WUnique`，投影唯一时两者相同 | `IPOrigin3.jfun_not_wunique`、`IPOrigin3.wunique_jfun` | — |
| `WUnique` 下投影无损 | `IPOrigin3.proj_lossless` | `WUnique` |
| `WUnique ∧ SrcFun` ⇒ 双重唯一 | `IPOrigin3.wunique_srcfun` | — |
| SD 的来源映射给出 `SrcFun` | `IPSDBridge.origin3_srcfun` | 无 |
| `WellAnchored` ⇒ `WUnique`、双重唯一、投影唯一 | `IPSDBridge.wa_wunique`、`IPSDBridge.wa_o3unique`、`IPSDBridge.wa_ounique`、`IPSDBridge.wa_lossless` | `WellAnchored` |
| `CommitSemIntegrity` ⇒ 双重唯一 | `IPSDBridge.csi_o3unique` | 无 |
| 投影损失（抽象） | `IPOrigin3.proj_loses`：`r3_two`（一个来源、一个终点、两个中间标识）的投影是单点恒等，四个来源性质与保序都成立，`O3Unique`、`WUnique`、`JFun` 失败 | — |
| 投影损失（SD） | `IPInstance7.proj_loss_sd`：`Hdup` 上唯一的读方报文被标识 0、1 两个写方拥有，两者都指向源 0；`HopSI`、`Exclusive`、`E2EExclusive`、投影的存在/唯一/排他/良构/内容都成立；双重唯一失败，`CommitSemIntegrity`、`RequestIntegrity` 失败 | — |
| 双重唯一不能由投影表达 | `IPOrigin3.o3unique_not_proj` | P 外延不变 |
| `WellAnchored` 是充分非必要的无损条件 | `IPInstance7.hx_lossless_not_ri`：`Hx` 不是 `WellAnchored`，但 `WUnique` 成立 | — |

**一个比预期更强的结论。** SD 的来源映射 s 是函数（来源由写方标识决定），所以在 `WellAnchored` 下 SD 的唯一性子句**自动成立**；它真正约束的只是写方标识的唯一性。这与 `SDSemPolicy.commit_integrity` 用 `WellAnchored` 推出唯一性一致。因此二元形式中的 `OUnique` 在 `WellAnchored` 下是冗余的（`IPSDBridge.ri_lists_min`）——它不是被丢掉，而是被推出。

## 8. IP67：`CommitSemIntegrity Pol ⇔ SeqCSI⁺ Pol`

抽象定义（`IPSeqCSI.SeqCSIPlus`，不提 SD）：

```
SeqCSIPlus n m Q cx cy R3 :=
  O3Exists m R3                          存在
  ∧ O3Unique R3                          双重唯一（保留中间标识）
  ∧ SrcIn (fun i => i < n) (proj3 R3)    源有效
  ∧ CExists cx cy (proj3 R3)             内容存在
  ∧ PairsInF Q cx cy (proj3 R3)          沿归属的内容策略
```

逐点形式 `IPSeqCSI.SeqCSI3`（每个终点有唯一的 (j, i)，源有效、内容存在且满足 Q），`IPSeqCSI.seqcsi3_plus`：终点在界内时两者等价。

**定理**（`IPSDBridge.csi_seqcsi_plus`，无前提）：

```
CommitSemIntegrity _ _ _ H0 Hn s c0 cf Pol
  ⇔ SeqCSIPlus (length (hr H0)) (length (hr Hn)) Pol c0 cf (Origin3 Hn s)
```

证明经 `IPSDBridge.csi_seqcsi3`（展开 `Origin3`）与 `IPSeqCSI.seqcsi3_plus`（抽象的分解定理；终点界由 `IPSDBridge.origin3_dst` 提供）。`IPSDBridge.boundary_plus`：`IPBridge.Boundary` 恰是前四个结构合取项；`IPSDBridge.pinf_linkt`：第五项恰是 `IPBridge.csi_decompose` 的关系部分（`IPSDBridge.linkt_attr`：`IPBridge.LinkT` 是沿 `OriginP` 诱导的内容关系）。

与 IP-IV-A 的连接：`IPSeqCSI.seqcsi_plus_lists`：内容是列表、三元归属良构时，`SeqCSIPlus` ⇔ `IPSeqBridge.SeqCSI Q X Y (proj3 R3)` ∧ `WUnique R3`。即 IP-IV-A 的抽象镜像 `SeqCSI` 加上投影丢掉的写方唯一性，正好是 `CommitSemIntegrity`。

**如实评估。** `csi_seqcsi3` 是展开；有内容的是 `seqcsi3_plus`（把「每个终点有唯一见证并满足一切」拆成五个独立的归属性质，唯一性用来把见证上的性质传到一切归属对上）。五个合取项都独立：存在（`SDAudit.si_not_integrity`）、双重唯一（`IPInstance7.proj_loss_sd`）、源有效（`IPInstance7.srcvalid_needed`）、内容存在（`IPInstance7.cexists_needed`）、策略（`SDConsolidate.corruption_strict`、`IPBridge.corruption_ip`）。

## 9. IP68：`RequestIntegrity`

`IPSeqCSI.SeqRI := SeqCSIPlus ∧ O3Excl`（抽象）。

| 定理 | 陈述 | 前提 |
| --- | --- | --- |
| `IPSDBridge.ri_ternary` | `RequestIntegrity` ⇔ `Exclusive (hr Hn)` ∧ `SeqRI (len H0) (len Hn) Pol c0 cf Origin3` | **无** |
| `IPSDBridge.ri_wunique` | ⇔ `Exclusive (hr Hn)` ∧ `OExists` ∧ `OUnique` ∧ `OExcl` ∧ 源有效 ∧ 内容存在 ∧ `PairsInF Pol`（全在 `OriginP` 上） | `WUnique (Origin3 Hn s)` |
| `IPSDBridge.ri_seqri` | ⇔ `SeqRI … Origin3` | `WellAnchored` |
| `IPSDBridge.ri_binary` | ⇔ `OExists` ∧ `OUnique` ∧ `OExcl` ∧ 源有效 ∧ 内容存在 ∧ `PairsInF Pol` | `WellAnchored` |
| `IPSDBridge.ri_lists` | `RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol` ⇔ `AttrWF (length X) (length Y)` ∧ `OExists (length Y)` ∧ `OUnique` ∧ `OExcl` ∧ `PairsIn Pol X Y`（全在 `OriginP` 上） | `WellAnchored`、`length X = length (hr H0)`、`length Y = length (hr Hn)` |
| `IPSDBridge.ri_lists_min` | 同上去掉 `OUnique` | 同上 |
| `IPSDBridge.ri_lists_seqcsi` | ⇔ `AttrWF` ∧ `IPSeqBridge.SeqCSI Pol X Y OriginP` ∧ `OExcl` | 同上 |

抽象对应：`IPSeqCSI.seqri_binary`（`WUnique` 下 `SeqRI` 是投影的性质）、`IPSeqCSI.seqri_lists`、`IPSeqCSI.seqri_lists_seqcsi`。主线 `SDConsolidate.ri_general`、`SDConsolidate.ri_anchored` 被直接复用：一般形式来自 `ri_general`，`WellAnchored` 下 `Exclusive` 的推出来自 `ri_anchored`（即 `SDConsolidate.integrity_exclusive`）。

**`Exclusive (hr Hn)`：可推出还是必须保留。**

- `WellAnchored` 下可推出（`SDConsolidate.ri_anchored`），所以 `ri_binary`、`ri_lists` 中没有它。
- 只有 `WUnique`（投影无损）时**必须保留**：`IPInstance7.hx_lossless_not_ri`：`Hx` 上 `WUnique` 成立、二元归属的全部性质与内容都成立、`CommitSemIntegrity` 与 `E2EExclusive` 成立，`Exclusive` 失败，`RequestIntegrity` 失败。
- 它**不能由三元归属表达**：`IPInstance7.ri_not_attributional`：对任何外延不变的 `P : Attr3 → Prop`，不存在「对所有两报文的最后一跳 Hn，`RequestIntegrity Hna Hn s2 c0r cf_good eq` ⇔ P (`Origin3 Hn s2`)」。见证：`Hna` 与 `Hx` 诱导**相同**的三元归属、长度与内容相同，`RequestIntegrity` 一真一假。`Exclusive` 是归属之下的边界事实（锚点），与 `IPBridge.csi_not_relational`、`IPSeqBridge.count_not_relational` 同一形状，下降了一层：关系层看不到归属，归属层看不到锚点。

**不需要 `OCover`、`OrderPres`。** `IPInstance7.ri_not_cover`：两条输入、一条输出（输入 1 被拒绝），`RequestIntegrity` 成立，`OCover` 失败；`IPInstance7.ri_not_order`：两条输入交换，内容随身份移动（[true; false] → [false; true]），`RequestIntegrity` 成立，归属是双射（`IPSeqCount.Bij`），`OrderPres` 失败。抽象：`IPSeqCSI.seqri_not_cover_order`。

## 10. IP69：携带身份的意图空间

### 10.1 定义

```
SeqSem S X (i, k)        := ∃ x, X[i] = x ∧ S x k                 （整个序列的带身份意图）
InducedId X Y R (i,x) (p,y) := R i p ∧ X[i] = x ∧ Y[p] = y        （带身份出现上的诱导关系）
AttrAuth R A (i, k) (p, k') := R i p ∧ A k k'                    （身份部分由归属给出的授权）
IdASound Q X Y R := ASound (AttrAuth R Q) (SeqSem (sself C)) (SeqSem (sself C)) X Y
```

即 `IPSeqIntent.SeqSem`、`IPSeqIntent.InducedId`、`IPSeqIntent.AttrAuth`、`IPSeqIntent.IdASound`；`ASound` 是 IP-III-B 的 `IPAuth.ASound`，没有新的保持概念。

### 10.2 不可表达性消失

- `IPSeqIntent.seqsem_inj`：带身份的自解释是单射（意图集合决定序列）；对比 `IPSeq.semat_blind`（只看内容时相同内容的出现不可区分）。`IPSeqIntent.seqsem_count`：意图提到的位置恰是序列的位置（消息都有意义时）。
- `IPSeqIntent.inducedid_attr`：在 `AttrWF` 下，带身份的诱导关系恢复归属本身；`IPSeqIntent.bij_relational_id`：`Bij` 是该诱导关系（经 `IPSeqIntent.attr_of`）的性质。
- `IPSeqIntent.inducedid_separates`：`IPSeqBridge.count_not_relational` 的两次执行（[true] 恒等到 [true]；[true] 复制到 [true; true]）内容诱导关系相同，带身份诱导关系不同。

### 10.3 主定理

`IPSeqIntent.asound_seqsem`：`ASound (AttrAuth R A) (SeqSem S1) (SeqSem S2) X Y` ⇔ 每个输出出现的每个意图都被某个**归属来源**出现的某个意图授权（意图层面的共享见证 `IPSeqIntent.IntentSrcAuth`）。自解释下（`IPSeqIntent.idsound_srcauth`）它恰是 IP-IV-A 的 `IPSeqAuth.SrcAuth`。

| 定理 | 陈述 | 前提 |
| --- | --- | --- |
| `IPSeqIntent.seqcsi_idsound` | `SeqCSI Q X Y R` ⇔ `OUnique R` ∧ `IdASound Q X Y R` | `AttrWF` |
| `IPSeqIntent.idsound_wf` | `OUnique` ∧ `IdASound` ⇒ `AttrWF`（源有效由授权可靠性给出） | 终点在界内 |
| `IPSeqIntent.binary_identity_iff` | `AttrWF ∧ OExists ∧ OUnique ∧ OExcl ∧ PairsIn` ⇔ `OUnique ∧ OExcl ∧ IdASound` | 终点在界内 |
| `IPSeqIntent.seqri_identity` | `SeqRI`（列表）⇔ `OUnique` ∧ `OExcl` ∧ `IdASound`（投影上） | 终点在界内、`WUnique` |
| `IPSDBridge.ri_identity` | `RequestIntegrity H0 Hn s (nth_error X) (nth_error Y) Pol` ⇔ `OUnique OriginP` ∧ `OExcl OriginP` ∧ `IdASound Pol X Y OriginP` | `WellAnchored`、两个长度、一种内容类型 C |
| `IPSDBridge.ri_identity_min` | ⇔ `OExcl OriginP` ∧ `IdASound Pol X Y OriginP` | 同上 |

读法：**内容策略、来源存在、源有效**三件事被一个意图保持性质（带身份意图上的授权可靠性，授权的身份部分固定为实际归属）统一表达；**排他性**（以及在 `WellAnchored` 之外的唯一性）是授权关系身份部分的结构条件——它必须是部分单射。

### 10.4 如实的范围

- **唯一与排他不是包含意义下的保持性质。** `IPSeqIntent.idsound_mono`：`IdASound` 对归属向上封闭；`IPSeqIntent.ounique_antimono`、`IPSeqIntent.oexcl_antimono`：唯一、排他向下封闭。`IPSeqIntent.idsound_not_excl`（重复输出）、`IPSeqIntent.idsound_not_unique`（合并）都是授权可靠的。意图集合是集合，没有重数；计数必须放在授权关系上。所以「统一」的准确说法是：SD 的请求完整性 = 一个 IP-III-B 授权保持 + 授权关系是部分单射，而不是单独一个保持性质。
- **与普通授权保持的区别。** `IPSeqIntent.ordinary_not_identity`：空归属时，诱导内容关系上的普通授权可靠性（`IPAuth.TASound`，即 `IPSeqAuth.AuthContent`）空真成立，带身份的不成立。前者是 IP-IV-A 关系层的「每个归属对都授权」，不含来源存在；后者含。完整性保持需要后者。
- **授权依赖于执行。** `AttrAuth R Q` 中的 R 是实际归属；授权「固定身份归属」意味着授权关系本身记录了哪个输出来自哪个输入。这是建模选择：SD 中这一信息由写方标识与来源映射在协议层携带，我们把它读作授权的身份部分。
- **一种内容类型。** IP-III-B 的 `Auth I` 是同一意图类型上的关系，所以 `ri_identity` 要求源内容与最终内容同类型（覆盖 `Preserve k`、`eq`）。源是编码 E、终点是请求的 `EPol Dec k` 需要以和类型 E + request 作意图空间，未做；但二元形式 `ri_binary`/`ri_lists` 对异类内容成立。

## 11. IP70：分离实例与最小性审计

### 11.1 SD 合取项与 IP 性质的分离

| 情形 | 成立 | 不成立 | 定理 |
| --- | --- | --- | --- |
| 投影损失（主人警告一） | 投影的 `OExists`、`OUnique`、`OExcl`、`AttrWF`、内容；`HopSI`、`Exclusive`、`E2EExclusive` | 双重唯一、`WUnique`、`WellAnchored`、`CommitSemIntegrity`、`RequestIntegrity` | `IPInstance7.proj_loss_sd`、`IPOrigin3.proj_loses` |
| 无损但非 `WellAnchored` | `WUnique`、全部归属性质与内容、`CommitSemIntegrity`、`E2EExclusive` | `Exclusive`、`RequestIntegrity` | `IPInstance7.hx_lossless_not_ri` |
| 来源越界 | `HopSI H0a`、`OExists`、`OUnique`、`OExcl`、内容存在 | 源有效、`E2EOrigin`、`CommitSemIntegrity` | `IPInstance7.srcvalid_needed` |
| 源跳无写方 | `OExists`、`OUnique`、源有效、`RequestIntegrity` | `HopSI H0`、`E2EOrigin` | `IPInstance7.oexists_not_e2e_anch` |
| 共享见证无唯一性 | `E2EOrigin` | 所有来源有效、所有来源锚定、`OUnique` | `IPInstance7.e2e_not_srcin` |
| 内容缺失 | 存在、双重唯一、源有效、排他、`PairsInF`（对恒假策略） | 内容存在、`CommitSemIntegrity` | `IPInstance7.cexists_needed` |
| 无来源 | `AttrWF`、`OUnique`、`OExcl`、`PairsIn` | `OExists`、`RequestIntegrity` | `IPInstance7.oexists_needed` |
| 一个来源两个终点 | `AttrWF`、`OExists`、`OUnique`、`PairsIn` | `OExcl`（= `E2EExclusive`）、`RequestIntegrity` | `IPInstance7.oexcl_needed`（SD 原例：`SDConsolidate.indep_e2e`） |
| 内容不符 | `AttrWF`、`OExists`、`OUnique`、`OExcl` | `PairsIn`、`RequestIntegrity` | `IPInstance7.policy_needed`（SD 原例：`SDConsolidate.corruption_strict`） |
| 合法拒绝 | `RequestIntegrity` | `OCover` | `IPInstance7.ri_not_cover` |
| 合法重排 | `RequestIntegrity`、`Bij` | `OrderPres` | `IPInstance7.ri_not_order` |
| 授权可靠 ⇏ 排他 / 唯一 | `IdASound` | `OExcl` / `OUnique` | `IPSeqIntent.idsound_not_excl`、`IPSeqIntent.idsound_not_unique` |

### 11.2 主对应定理的前提最小性

| 定理 | 前提 | 状态 | 证据 |
| --- | --- | --- | --- |
| `IPSDBridge.csi_seqcsi_plus`、`IPSDBridge.ri_ternary`、`IPSDBridge.e2e_origin_iff`、`IPSDBridge.e2e_exclusive_iff` | 无 | — | — |
| `IPSDBridge.ri_lists` | `WellAnchored` | **必要**（两种方式） | `IPInstance7.ri_lists_needs_wa`（= `proj_loss_sd`，唯一性丢失）、`IPInstance7.ri_lists_needs_wa_excl`（`Exclusive` 失败） |
| | `length X = length (hr H0)` | **必要** | `IPInstance7.ri_lists_needs_lx` |
| | `length Y = length (hr Hn)` | **必要** | `IPInstance7.ri_lists_needs_ly` |
| | 右边的 `AttrWF` | **必要**（不能去掉的合取项） | `IPInstance7.ri_lists_needs_wf` |
| | 右边的 `OUnique` | **冗余**（由 `WellAnchored` 推出） | `IPSDBridge.ri_lists_min`、`IPSDBridge.wa_ounique` |
| | 右边的 `OExists`、`OExcl`、`PairsIn` | 各自必要 | `IPInstance7.oexists_needed`、`IPInstance7.oexcl_needed`、`IPInstance7.policy_needed` |
| `IPSDBridge.ri_binary` | `WellAnchored` | 必要 | 同 `ri_lists` |
| `IPSDBridge.ri_wunique` | `WUnique` | 必要 | `IPInstance7.proj_loss_sd`（`WUnique` 失败；右边全部成立：`Exclusive`、投影的存在/唯一/排他、源有效、内容；`RequestIntegrity` 失败） |
| | 右边的 `Exclusive` | 必要 | `IPInstance7.hx_lossless_not_ri` |
| `IPSDBridge.oexists_e2e` | `HopSI H0` | 必要 | `IPInstance7.oexists_not_e2e_anch` |
| | 源有效 | 必要 | `IPInstance7.srcvalid_needed` |
| `IPSDBridge.e2e_unique_iff` | `OUnique` | 必要 | `IPInstance7.e2e_not_srcin` |
| `IPSDBridge.ri_identity` | `WellAnchored` | 必要 | `IPInstance7.ri_identity_needs_wa`；一般地，终点在界内时两种右边等价（`IPSeqIntent.binary_identity_iff`），第 11.2 节 `ri_lists` 的反例都满足这一条件 |
| | 一种内容类型 | 类型层面的限制，不是可反驳的命题前提 | 见第 10.4 节 |
| `IPSeqIntent.seqri_identity` | `WUnique` | 必要 | `IPOrigin3.proj_loses`（投影上的唯一、排他成立而 `O3Unique` 失败，所以 `SeqRI` 失败）；SD 版本 `IPInstance7.ri_identity_needs_wa` |
| | 终点在界内 | 未单独给出反例；SD 中总成立（`IPSDBridge.origin3_dst`） | — |
| `IPSeqCSI.seqcsi3_plus` | 终点在界内 | 未单独给出反例（界外的终点不被逐点形式约束，显然需要）；SD 中总成立 | — |

### 11.3 非空实例

`IPInstance7.ip7_nonvacuous`：在 `Hna`（两报文、`WellAnchored`）上，`s2` 为恒等来源，X = Y = [true; false]：`RequestIntegrity`、`SeqRI`、`SeqCSIPlus`、`IdASound` 都成立；把 Y 改成 [true; true]，`RequestIntegrity` 与 `IdASound` 都失败。

## 12. SD–IP 对应总表

| SD | 三元归属（无损） | 二元投影 | 额外条件 | 定理 |
| --- | --- | --- | --- | --- |
| `Own Hn p j` ∧ `s j = Some i` | `Origin3 Hn s i j p` | `OriginP Hn s i p` | — | 定义 |
| `Origin m i`（m 在位置 p） | ∃ j, `Origin3 i j p` | `OriginP i p` | 无 | `IPSDBridge.origin_at` |
| `E2EOrigin` | — | `OExistsIn _ Anch0 OriginP` | 无 | `IPSDBridge.e2e_origin_iff` |
| | — | `OExists` ∧ 所有来源有效 | `HopSI H0`、`OUnique` | `IPSDBridge.e2e_unique_si` |
| `E2EExclusive` | `O3Excl` | `OExcl` | 无 | `IPSDBridge.e2e_exclusive_iff`、`IPSDBridge.e2e_exclusive_o3` |
| `CommitSemIntegrity` 唯一性子句 | `O3Unique` | `OUnique` ∧ `WUnique` | `WellAnchored` 下自动成立 | `IPOrigin3.o3unique_iff`、`IPSDBridge.wa_o3unique` |
| `CommitSemIntegrity` 源有效 | `SrcIn (< len H0)` | 同 | — | `IPSDBridge.csi_wf` |
| `CommitSemIntegrity` 内容存在 | `CExists` | 同 | 列表时 = `AttrWF` | `IPSeqCSI.cexists_lists` |
| `CommitSemIntegrity` 的 `Pol a c` | `PairsInF Pol` | 同 | 列表时 = `PairsIn` | `IPSDBridge.pinf_linkt` |
| `CommitSemIntegrity` | `SeqCSIPlus` | `SeqCSI` ∧ `WUnique`（列表） | 无 | `IPSDBridge.csi_seqcsi_plus`、`IPSeqCSI.seqcsi_plus_lists` |
| `Exclusive (hr Hn)` | 不可表达 | 不可表达 | `WellAnchored` 下可推出 | `IPInstance7.ri_not_attributional`、`SDConsolidate.ri_anchored` |
| `HopSI Hn` | 由 `CommitSemIntegrity` 推出 | — | — | `SDAudit.integrity_si` |
| `RequestIntegrity` | `Exclusive` ∧ `SeqRI` | `OExists ∧ OUnique ∧ OExcl ∧ PairsIn ∧ AttrWF` | `WellAnchored`、长度 | `IPSDBridge.ri_ternary`、`IPSDBridge.ri_lists` |
| | | `OExcl` ∧ `IdASound`（带身份意图） | 同上、一种内容类型 | `IPSDBridge.ri_identity_min` |
| （无） | — | `OCover`、`OrderPres` | SD 不要求 | `IPInstance7.ri_not_cover`、`IPInstance7.ri_not_order` |

## 13. 定理表

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `IPOrigin3.attr3wf_proj`、`IPOrigin3.o3exists_proj`、`IPOrigin3.o3excl_proj` | 良构、存在、排他不受投影影响 | — |
| `IPOrigin3.o3unique_proj`、`IPOrigin3.o3unique_wunique`、`IPOrigin3.o3unique_iff`、`IPOrigin3.o3unique_jfun`、`IPOrigin3.proj_lossless`、`IPOrigin3.wunique_jfun`、`IPOrigin3.wunique_srcfun` | 双重唯一与投影唯一 | 见第 7 节 |
| `IPOrigin3.proj_loses`、`IPOrigin3.o3unique_not_proj`、`IPOrigin3.jfun_not_wunique`、`IPOrigin3.r3_diag_props` | 投影损失、不可表达、实例 | — |
| `IPOrigin3.attrwf_split`、`IPOrigin3.oexistsin_oexists`、`IPOrigin3.oexistsin_of`、`IPOrigin3.oexistsin_unique`、`IPOrigin3.srcin_mono`、`IPOrigin3.oexistsin_not_srcin` | 共享见证存在性 | — |
| `IPSeqCSI.pinf_lists`、`IPSeqCSI.cexists_lists`、`IPSeqCSI.pinf_mono` | 内容作为部分映射 | — |
| `IPSeqCSI.seqcsi3_plus`、`IPSeqCSI.seqcsi_plus_mono`、`IPSeqCSI.seqcsi_plus_lists` | `SeqCSIPlus` | 终点在界内 / `Attr3WF` |
| `IPSeqCSI.seqri_binary`、`IPSeqCSI.seqri_lists`、`IPSeqCSI.seqri_lists_seqcsi`、`IPSeqCSI.seqri_not_cover_order` | `SeqRI` | `WUnique` |
| `IPSeqIntent.seqsem_inj`、`IPSeqIntent.seqsem_count`、`IPSeqIntent.inducedid_attr`、`IPSeqIntent.bij_relational_id`、`IPSeqIntent.inducedid_separates` | 带身份意图：无损、不可表达性消失 | `AttrWF` |
| `IPSeqIntent.asound_seqsem`、`IPSeqIntent.idsound_srcauth`、`IPSeqIntent.seqcsi_idsound`、`IPSeqIntent.idsound_wf`、`IPSeqIntent.seqri_identity`、`IPSeqIntent.binary_identity_iff` | 授权可靠性 = 意图层共享见证；`SeqCSI`、`SeqRI` 的意图保持表达 | 见第 10 节 |
| `IPSeqIntent.idsound_mono`、`IPSeqIntent.ounique_antimono`、`IPSeqIntent.oexcl_antimono`、`IPSeqIntent.idsound_not_excl`、`IPSeqIntent.idsound_not_unique`、`IPSeqIntent.ordinary_not_identity` | 不捕获什么 | — |
| `IPSDBridge.own_pos`、`IPSDBridge.origin3_dst`、`IPSDBridge.origin3_wf`、`IPSDBridge.origin_at`、`IPSDBridge.anch0_valid`、`IPSDBridge.hopsi_anch0` | 桥接引理 | — |
| `IPSDBridge.e2e_origin_iff`、`IPSDBridge.e2e_oexists`、`IPSDBridge.oexists_e2e`、`IPSDBridge.e2e_unique_iff`、`IPSDBridge.e2e_unique_si`、`IPSDBridge.csi_e2e` | IP64 | 见第 5 节 |
| `IPSDBridge.e2e_exclusive_iff`、`IPSDBridge.e2e_exclusive_o3` | IP65 | 无 |
| `IPSDBridge.wa_wunique`、`IPSDBridge.origin3_srcfun`、`IPSDBridge.wa_o3unique`、`IPSDBridge.wa_ounique`、`IPSDBridge.wa_lossless`、`IPSDBridge.csi_o3unique` | IP66 | 见第 7 节 |
| `IPSDBridge.csi_seqcsi3`、`IPSDBridge.csi_seqcsi_plus`、`IPSDBridge.csi_wf`、`IPSDBridge.linkt_attr`、`IPSDBridge.pinf_linkt`、`IPSDBridge.boundary_plus` | IP67 | 无 |
| `IPSDBridge.ri_ternary`、`IPSDBridge.ri_wunique`、`IPSDBridge.ri_seqri`、`IPSDBridge.ri_binary`、`IPSDBridge.ri_lists`、`IPSDBridge.ri_lists_min`、`IPSDBridge.ri_lists_seqcsi` | IP68 | 见第 9 节 |
| `IPSDBridge.ri_identity`、`IPSDBridge.ri_identity_min` | IP69 | `WellAnchored`、长度 |
| `IPInstance7.proj_loss_sd`、`IPInstance7.hx_lossless_not_ri`、`IPInstance7.ri_not_attributional` | 投影损失、`Exclusive` | — |
| `IPInstance7.srcvalid_needed`、`IPInstance7.oexists_not_e2e_anch`、`IPInstance7.e2e_not_srcin` | IP64 分离 | — |
| `IPInstance7.cexists_needed`、`IPInstance7.oexists_needed`、`IPInstance7.oexcl_needed`、`IPInstance7.policy_needed` | 合取项独立 | — |
| `IPInstance7.ri_lists_needs_wf`、`IPInstance7.ri_lists_needs_lx`、`IPInstance7.ri_lists_needs_ly`、`IPInstance7.ri_lists_needs_wa`、`IPInstance7.ri_lists_needs_wa_excl`、`IPInstance7.ri_identity_needs_wa` | `ri_lists`、`ri_identity` 前提最小性 | — |
| `IPInstance7.ri_not_cover`、`IPInstance7.ri_not_order`、`IPInstance7.ip7_nonvacuous` | 不含覆盖与顺序；非空实例 | — |

## 14. 假设审计与如实评估

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。SD 文件未修改，主线定理陈述未修改（`scripts/check-sd.sh` 的冻结与签名检查通过）。
- **没有把 SD 定义嵌入新定义。** `SeqCSIPlus`、`SeqRI`、`IdASound` 都只用 IP 的归属性质、内容映射与 IP-III-B 的 `ASound` 定义；SD 只出现在桥接文件的定理陈述中。`SeqCSI3`（逐点形式）与 `CommitSemIntegrity` 同形状，`IPSDBridge.csi_seqcsi3` 因而是**展开**；这和 IP-IV-A 的 `IPSeqBridge.SeqCSI` 一样是抽象镜像，正式的对应结论应读 `IPSDBridge.csi_seqcsi_plus`（五个具名性质的合取）。
- **哪些接近定义展开。** `IPSDBridge.origin_at`、`IPSDBridge.e2e_exclusive_iff`、`IPSDBridge.csi_seqcsi3`、`IPSDBridge.ri_ternary` 是展开与重排；`IPSeqIntent.idsound_srcauth` 是展开。有内容的是：`IPSeqCSI.seqcsi3_plus`（唯一见证到一切归属对）、`IPOrigin3.o3unique_iff` 与反例（投影损失的精确界线）、`IPSDBridge.e2e_origin_iff` 揭示的共享见证结构及三个反例、`IPSDBridge.wa_o3unique`（唯一性在 `WellAnchored` 下自动成立）、`IPInstance7.ri_not_attributional`（`Exclusive` 在归属层不可表达）、`IPSeqIntent.seqri_identity`（源有效由授权可靠性推出）以及第 11.2 节的最小性反例。
- 反例都是一到两个报文的小跳上的有限检查，复用 `SDAudit.Hna`、`SDAudit.H0a`、`SDConsolidate.Hx`、`SDConsolidate.s2`、`SDConsolidate.c0r`、`SDConsolidate.cf_good`，新增 `IPInstance7.Hdup`、`IPInstance7.H0u`。

## 15. 限制

- 对应只覆盖 SD 的单段（源跳 H0、最后一跳 Hn、来源映射 s）形式，即 `CommitSemIntegrity` 与 `RequestIntegrity` 的陈述形式；多跳的 `SDTransMulti.Path` 与复合来源 `srcN` 未与三元归属的复合对应（IP-IV-C）。
- `Exclusive (hr Hn)` 与 `WellAnchored` 是锚点层面的事实，归属层看不到；本阶段只证明了这一点（`IPInstance7.ri_not_attributional`），没有把锚点纳入意图空间。
- IP69 的统一表达要求一种内容类型，且唯一与排他仍是授权关系的结构条件，不是保持性质；把它们表达成某种「带重数」的保持（例如多重集上的意图包含）未研究。
- 授权关系 `AttrAuth R Q` 依赖实际归属 R：它表达的是「按实际归属授权」，不是由策略独立给出的授权。
- 只有有限序列与静态归属；没有连接状态、调度与时间（ES 分支）。

## 16. 开放问题

**IP-IV-C：多跳归属与精确组合。**

1. 三元归属的复合：两段 `Origin3` 经中间跳的读方位置复合（`SDTransMulti.Path` 的形状），存在、双重唯一、排他、源有效在复合下的封闭性；`WellAnchored` 是否在每个中间跳都需要（`SDTransMulti.path_fun` 提示需要）。
2. 精确组合：IP-III-B 的 `IPAuthBridge.seq_not_chain` 说明 `seq` 是两跳链的严格过近似；带三元归属的两跳执行，其复合归属是否给出 `seq` 的精确版本（中间出现由归属确定，不再存在量化）。
3. `RequestIntegrity` 的多跳版本是否等于逐段 `SeqRI` 的复合加上中间跳的 `Exclusive`/`WellAnchored`。

**IP-V 与之后。**

4. 带重数的意图保持：能否用多重集意图把排他性也表达为保持性质，从而把 `RequestIntegrity` 完全写成单一保持性质。
5. 异类内容（`EPol`：源是编码、终点是请求）下的 IP69 版本（以和类型为意图空间）。
6. `FCompleteEq` 的结构刻画（IP-III-B 登记，仍开放）。
