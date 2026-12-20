# 意图保持（IP）：第四阶段 A 报告（IP51–IP60）：多消息意图与消息身份

> **IP v1.0 — Frozen**（IP-VI-B）：本报告是冻结基线的一部分，原文保留；总结、信息损失表、假设审计与开放问题登记见 [`intent-preservation-summary.md`](intent-preservation-summary.md)。

问题：此前 IP 研究单条消息及其可能的语义解释。本阶段问：**即使每条输出消息都有合法的语义解释和授权来源，整个消息序列是否仍然保持原始请求的身份、数量与归属？** 为此先建立有限消息序列模型：一次执行是输入序列 X = (x_0, …, x_{n-1})、输出序列 Y = (y_0, …, y_{m-1}) 与两者位置之间的归属关系 R。**不引入连接状态、异步调度和时间**（属于 ES 分支）。

各项性质分别研究，不捆绑成统一的安全定义：合法拒绝可以不满足覆盖性，合法重排可以不满足顺序保持。

所有结论都限定在形式化模型及其明确前提之内。新文件都是抽象的，只依赖 IP 文件与 Stdlib；本阶段没有新的 SD 桥接文件（与 SD 的形式对应留给 IP-IV-B），检查脚本的桥接白名单不变。

## 0. 结论摘要

| 问题 | 回答 | 定理 | 前提 |
| --- | --- | --- | --- |
| IP50 的「一条变两条」「两条并一条」证明了什么 | 只证明授权精确的**关系**可以一对多、多对一，不是一次执行实际产生了两条输出（更正，第 2 节） | `IPInstance5.taexact_duplicates`、`IPInstance5.taexact_merges` | — |
| 执行层面：内容授权 ⇒ 数量保持？ | 否：一次执行，一条输入、两条不同输出，每个归属对都授权精确 | `IPSeqAuth.seq_duplicates`、`IPSeqAuth.auth_not_count` | — |
| 执行层面：数量保持 ⇒ 内容授权？ | 否：一条输入、一条输出、恒等归属，内容未授权 | `IPSeqAuth.count_not_auth` | — |
| 存在性 ∧ 唯一性 ∧ 排他性 ⇒ m ≤ n | 成立，且**不需要唯一性** | `IPSeq.origin_le`、`IPSeq.origin_count_le` | R 在界内 |
| 再加覆盖性 ⇒ m = n | 成立；n ≤ m 只用覆盖性与唯一性 | `IPSeq.cover_le`、`IPSeq.origin_count_eq` | R 在界内 |
| 四个来源性质是否独立 | 是：每一个都可以在其余三个成立时不成立 | `IPSeq.indep_exists`、`IPSeq.indep_unique`、`IPSeq.indep_excl`、`IPSeq.indep_cover` | — |
| 四个性质合起来 | 恰是位置之间的双射（一对互逆的有界函数） | `IPSeqCount.bij_funs`、`IPSeqCount.funs_bij` | — |
| 双射 ∧ 顺序保持 | 归属就是位置上的恒等，m = n | `IPSeqOrder.idpres_diag`、`IPSeqOrder.order_diag` | — |
| 内容序列相等 ⇔ 身份保持？ | 互不蕴含；但身份保持 ∧ 归属对内容相等 ⇒ 序列相等 | `IPSeqOrder.swap_same_content`、`IPSeqOrder.same_content_dupdrop`、`IPSeqOrder.idpres_not_content`、`IPSeqOrder.idpres_content` | — |
| 分离见证 ⇒ 共享见证？ | 否，即使归属是恒等双射；单条输入时成立；有唯一性时共享见证 = 存在性 ∧ 每个归属对都授权 | `IPSeqAuth.sep_not_shared`、`IPSeqAuth.sep_shared_single`、`IPSeqAuth.srcauth_unique_iff` | — |
| 关系层能否表达数量、双射、身份 | 不能：诱导关系相同的两次执行在这些性质上不同 | `IPSeqBridge.count_not_relational`、`IPSeqBridge.bij_not_relational`、`IPSeqBridge.idpres_not_relational` | P 外延不变 |
| 关系层能表达什么 | 恰好是「每个归属对满足某性质」：`TAExact` 于诱导关系 = 沿归属的授权精确内容 | `IPSeqBridge.pin_induced`、`IPSeqBridge.taexact_induced` | 无 |

## 1. 文件与检查

| 文件 | 内容 |
| --- | --- |
| `theories/IPSeq.v` | IP52–IP55：出现位置 `occ`；序列解释 `SemAt`；归属关系 `Attr`、`AttrWF`；五个来源性质；独立性；计数定理 |
| `theories/IPSeqAuth.v` | IP56–IP57：沿实际归属的授权内容 `PairsIn`、`AuthContent`、`AuthExactContent`；共享见证 `SrcAuth` 与分离见证 `SomeAuth`；内容授权与数量保持互不蕴含 |
| `theories/IPSeqCount.v` | IP58：`Bij`；来源函数；双射与互逆函数 |
| `theories/IPSeqOrder.v` | IP59：`IdPres`；顺序保持与身份保持的分离；双射 ∧ 顺序 ⇒ 恒等 |
| `theories/IPSeqBridge.v` | IP60：诱导关系 `Induced`；关系层与序列层的桥接；不可由关系表达的性质；`CommitSemIntegrity` 形状的抽象镜像 |
| `theories/IPInstance6.v` | IP60：IP50 关系的执行实现、退化情形、非空实例 |

检查由 `scripts/check-ip.sh` 完成：所有 IP 文件中的 `Theorem`、`Lemma`、`Corollary`、`Example`（共 638 条，其中本阶段 89 条）在 `Print Assumptions` 下闭合；无 `Admitted`、公理、经典库、外延库；除桥接白名单中的 `IPBridge.v`、`IPAuthBridge.v` 外只依赖 IP 文件；本文与前五份 IP 文档引用的名字都存在。`theories/IPInstance5.v` 只改了注释（加入更正），定理陈述未变。

## 2. IP51：审计与更正

### 2.1 对 IP50 的更正

`docs/ip-v5.md` 第 9 节写「一条输入消息变成两条输出消息，每对都授权精确」「两条不同输入合并成一条输出」，以及「不说消息数量（一条消息可以变成两条），不说来源（两条消息可以合并）」。这些表述过强，已在原处加注「更正（IP-IV-A）」并保留原文（删除线）。

`IPAuth.TAExact A S1 S2 T` 的定义是 `∀ x y, T x y → AExact A S1 S2 x y`。因此：

- `IPInstance5.taexact_duplicates` 严格证明的是：授权精确的**关系**可以是一对多（同一输入消息与两个不同输出消息都相关）；
- `IPInstance5.taexact_merges`：授权精确的关系可以是多对一；
- `IPInstance5.aexact_not_bijective`：一个输入**意图**可以有两个授权的像（意图层面，与消息无关）。

关系中的两个**可能**输出，与一次执行中的两个**实际**输出是不同的东西：关系层面没有「一次执行」的概念，也就无法陈述「产生了两条」。本阶段在序列层面正式补上执行层面的证明：`IPSeqAuth.seq_duplicates`、`IPSeqAuth.seq_merges`（第 7 节）与 `IPInstance6.dup_realised`、`IPInstance6.merge_realised`（第 10 节：这两次执行诱导的关系正是授权精确的关系）。`docs/theorems.md` 与 `docs/roadmap.md` 中同样的表述也已改为「关系可以一对多、多对一」。`theories/IPInstance5.v` 的文件头注释与两处定理注释同样加注更正。

### 2.2 SD 的边界定义与来源性质（非形式对应）

SD 的相关对象（均未修改）：

- `SDGeneric.Owns m w`：读方报文 m 与写方报文 w 锚点相同且足迹包含；`SDGeneric.StructIntegrity W M`：每个读方报文都有写方属主；`SDGeneric.WellAnchored W`：写方报文由锚点确定；`SDGeneric.Exclusive M`：读方报文的锚点两两不同。
- `SDTrans.hop`：一跳的写方与读方报文列表；`SDTrans.Origin m i`：读方报文 m 的属主写方经来源映射 src 指向上一跳读方报文 i；`SDTrans.E2EOrigin`、`SDTrans.E2EExclusive`。
- `SDTransMulti.Own p j`：最后一跳第 p 个读方报文属于编号 j 的写方。
- `SDSemPolicy.CommitSemIntegrity`：每个最终提交 p 有来源 j、i，来源唯一，两端内容存在且满足策略；`IPBridge.LinkT` 是它诱导的内容关系，`IPBridge.Boundary` 是平凡策略下的 `CommitSemIntegrity`。
- `SDAudit.RequestIntegrity`：`HopSI`、`Exclusive`、`E2EExclusive`、`CommitSemIntegrity` 的合取。

把「输出位置」读成最后一跳读方报文的位置 p，「输入位置」读成源跳读方报文的位置 i，归属 R i p 读成「∃ j, `Own Hn p j` ∧ s j = Some i」，则：

| IP-IV-A | SD | 说明 |
| --- | --- | --- |
| `OExists`（每条输出有来源） | `E2EOrigin`；`CommitSemIntegrity` 中「∃ j i」的部分 | 结构完整性 + 来源映射全定义 |
| `OUnique`（来源至多一个） | `CommitSemIntegrity` 中「∀ j' i', … → j' = j ∧ i' = i」；`WellAnchored` 给出的属主唯一（`SDTransMulti.own_unique`） | |
| `OExcl`（一条输入至多一条输出） | `E2EExclusive`（同一来源的两条最终报文位置相同）；单跳内是 `Exclusive` | `RequestIntegrity` 在 `CommitSemIntegrity` 之外**另加**的条件 |
| `OCover`（每条输入都有输出） | SD 中没有对应条件 | 合法拒绝被允许（`SDGeneric.si_sublist`） |
| `OrderPres` | SD 中没有对应条件 | 合法重排被允许（`SDGeneric.si_perm`） |
| `PairsIn Pol`（沿归属的内容） | `CommitSemIntegrity` 中 `Pol a c`；`IPBridge.csi_decompose` 的关系部分 | |

抽象镜像：`IPSeqBridge.SeqCSI Q X Y R`（每个输出位置有来源、来源唯一、内容满足 Q）与 `CommitSemIntegrity` 同形状。`IPSeqBridge.seqcsi_decompose`：

```
AttrWF (length X) (length Y) R →
  (SeqCSI Q X Y R ⇔ OExists (length Y) R ∧ OUnique R ∧ PairsIn Q X Y R)
```

这是 `IPBridge.csi_decompose`（`CommitSemIntegrity` = `Boundary` ∧ `LinkT` 的每对在 `Pol` 中）在序列模型中的对应：`Boundary` 对应 `OExists ∧ OUnique`，关系部分对应 `PairsIn`。`IPSeqBridge.seqcsi_not_excl`：`SeqCSI` 允许重复输出与丢弃输入，所以 SD 在 `RequestIntegrity` 中另加 `E2EExclusive` 是必要的。以上只是非形式的对应：本阶段没有导入 SD，正式的对应定理是 IP-IV-B 的任务（第 13 节）。

> **更正（IP-IV-B）。** 上表是非形式的，其中两行不准确，已由 `docs/ip-v7.md` 的正式定理取代：
>
> 1. **`OUnique` 行。** 归属 R i p := ∃ j, `Own Hn p j` ∧ s j = Some i 消去了写方标识 j，而 `CommitSemIntegrity` 的唯一性子句要求 j' = j ∧ i' = i。两个不同写方标识可以指向同一来源位置：此时投影的 `OUnique` 成立而 SD 的双重唯一失败（`IPInstance7.proj_loss_sd`、`IPOrigin3.proj_loses`）。精确关系：双重唯一 ⇔ 投影唯一 ∧ 写方唯一（`IPOrigin3.o3unique_iff`）；`WellAnchored` 下两者都自动成立（`IPSDBridge.wa_o3unique`）。正式对应用保留 j 的三元归属 `IPSDBridge.Origin3`。
> 2. **`OExists` 行。** `E2EOrigin` 强于 `OExists`：它要求同一个来源同时有效且源读方报文在源跳有属主（共享见证，`IPSDBridge.e2e_origin_iff`）；反方向需要 `HopSI H0` 与源有效（`IPSDBridge.oexists_e2e`，两个前提都有反例：`IPInstance7.srcvalid_needed`、`IPInstance7.oexists_not_e2e_anch`）。另外 `RequestIntegrity` 不含 `E2EOrigin`（`IPInstance7.oexists_not_e2e_anch`）。
>
> `OExcl` 行是准确的，且无需前提：`IPSDBridge.e2e_exclusive_iff`。`CommitSemIntegrity` 与 `SeqCSI` 的正式对应是 `IPSDBridge.csi_seqcsi_plus` 与 `IPSeqCSI.seqcsi_plus_lists`（`SeqCSI` 加写方唯一），`RequestIntegrity` 的正式对应是 `IPSDBridge.ri_ternary`、`IPSDBridge.ri_binary`、`IPSDBridge.ri_lists`。

## 3. IP52：出现位置

```
Record occ M := Occ { o_pos : nat; o_msg : M }.
OccOf X o      := nth_error X (o_pos o) = Some (o_msg o)
SameOcc o o'   := o_pos o = o_pos o'
SameContent o o' := o_msg o = o_msg o'
```

即 `IPSeq.occ`、`IPSeq.OccOf`、`IPSeq.SameOcc`、`IPSeq.SameContent`。

- `IPSeq.occ_same_content`、`IPSeq.occ_pos_det`：在同一序列中，位置相同则内容相同、出现位置相同。
- `IPSeq.content_not_occ`：**出现位置的同一不是内容的同一**：对任意 x，[x; x] 中位置 0 与位置 1 内容相同，是两个不同的出现。
- `IPSeq.occ_bound`：X 的出现恰是 `length X` 以下的位置。

## 4. IP53：序列及其意图解释

`IPSeq.SemAt S X : Sem nat I`：位置 i 的意图是位置 i 上消息在 S 下的意图。把**位置当作新消息空间中的消息**，IP-I 的全部概念（`Interpretable`、`Seen`、`IEq`）原样适用，不需要新的意图理论。

- `IPSeq.semat_nth`：在出现位置上就是内容的解释；`IPSeq.semat_out`：序列之外的位置无意义。
- `IPSeq.SeqInterp S X`：每个位置都有意义；`IPSeq.seqinterp_iff`：等价于每条消息都有意义。
- `IPSeq.semat_blind`、`IPSeq.semat_ieq`：**内容相同的两个位置意图相同**，对任何观察者都意图等价。也就是说，只依赖内容的解释看不出两个出现的区别。这就是为什么身份、数量与归属必须在位置上陈述，而不能在意图上陈述（第 9、10 节的不可表达性由此而来）。
- `IPSeqBridge.semat_ieq_nth`：两个位置在 `SemAt` 下意图等价 ⇔ 两个内容意图等价；`IPSeqBridge.idpres_seqieq`：身份保持时，沿归属的 IP-I 精确保持就是两个序列逐位置意图等价。

## 5. IP54–IP55：归属关系与来源性质

归属关系 `IPSeq.Attr := nat → nat → Prop`，R i j 表示输出位置 j 由输入位置 i 产生；`IPSeq.AttrWF n m R`：R 只关联 n 个输入位置与 m 个输出位置（n = `length X`，m = `length Y`）。位置用带界的 `nat` 而不是 `Fin`：界作为显式前提出现，证明只需 `lia`。

| 性质 | 定义 | 含义 |
| --- | --- | --- |
| `IPSeq.OExists m R` | ∀ j < m, ∃ i, R i j | 每条输出都有输入来源 |
| `IPSeq.OUnique R` | R i j → R i' j → i = i' | 每条输出至多一个来源 |
| `IPSeq.OExcl R` | R i j → R i j' → j = j' | 每条输入至多产生一条输出 |
| `IPSeq.OCover n R` | ∀ i < n, ∃ j, R i j | 每条输入都有输出 |
| `IPSeq.OrderPres R` | R i j → R i' j' → i < i' → j < j' | 归属严格单调 |

### 5.1 独立性

见证归属：`IPSeq.r_one`（只有 0→0）、`IPSeq.r_fork`（0→0、0→1，重复输出）、`IPSeq.r_join`（0→0、1→0，合并）、`IPSeq.r_swap`（0→1、1→0，重排）、`IPSeq.rdiag n`（前 n 个位置的恒等）。

| 不成立的性质 | n、m、R | 其余三个 | 现实读法 | 定理 |
| --- | --- | --- | --- | --- |
| 存在性 | 1、2、`r_one` | 成立 | 输出 1 来历不明 | `IPSeq.indep_exists` |
| 唯一性 | 2、1、`r_join` | 成立 | 两条输入合并 | `IPSeq.indep_unique` |
| 排他性 | 1、2、`r_fork` | 成立 | 一条输入产生两条输出 | `IPSeq.indep_excl` |
| 覆盖性 | 2、1、`r_one` | 成立 | 输入 1 被拒绝（合法拒绝的形状） | `IPSeq.indep_cover` |

每个见证同时给出 m ≠ n，说明第 5.2 节计数定理中相应前提不能去掉。`IPSeq.rdiag_all`：恒等满足全部五个性质；`IPSeq.rempty_props`：空归属满足唯一性、排他性、顺序保持，存在性当且仅当 m = 0，覆盖性当且仅当 n = 0。

### 5.2 计数定理（构造性）

**引理**（`IPSeq.inj_le`，有界自然数上关系形式的鸽巢原理）：

```
(∀ j < m, ∃ i, i < n ∧ R i j) → (∀ i j j', R i j → R i j' → j = j') → m ≤ n
```

**如何做到构造性。** 不从关系中用选择公理抽取函数。目标是命题，所以可以对 m 归纳，逐个消去存在量词，构造一个来源列表 l（`IPSeq.srcs_list`：长度为 m，第 j 项是输出 j 的某个界内来源）；排他性说明 l 无重复（`NoDup_nth_error`）；l 的元素都在 `seq 0 n` 中；Stdlib 的 `NoDup_incl_length` 给出 `length l ≤ n`。不需要 R 可判定，也不需要把归属写成 `src : nat → option nat`。

| 定理 | 陈述 | 前提 |
| --- | --- | --- |
| `IPSeq.origin_le` | m ≤ n | `AttrWF`、`OExists`、`OExcl` |
| `IPSeq.origin_count_le` | m ≤ n（主人的陈述） | 另加 `OUnique`（未使用） |
| `IPSeq.cover_le` | n ≤ m | `AttrWF`、`OCover`、`OUnique`（对逆关系 `IPSeq.rflip` 用 `origin_le`） |
| `IPSeq.origin_count_eq` | m = n | 四个性质 |

即主人的第一个目标定理只需要存在性与排他性：唯一性对 m ≤ n 是多余的；它在反方向 n ≤ m 中与覆盖性配对。

## 6. IP56：基于实际归属的逐消息授权保持

```
PairsIn Q X Y R        := ∀ i j x y, R i j → X[i] = x → Y[j] = y → Q x y
AuthContent A S1 S2    := PairsIn (ASound A S1 S2)
AuthExactContent A S1 S2 := PairsIn (AExact A S1 S2)
SrcAuth Q X Y R        := ∀ j y, Y[j] = y → ∃ i x, R i j ∧ X[i] = x ∧ Q x y        （共享见证：来源本身授权）
SomeAuth Q X Y         := ∀ j y, Y[j] = y → ∃ i x, X[i] = x ∧ Q x y                （某个输入出现授权，不必是来源）
```

即 `IPSeqAuth.PairsIn`、`IPSeqAuth.AuthContent`、`IPSeqAuth.AuthExactContent`、`IPSeqAuth.SrcAuth`、`IPSeqAuth.SomeAuth`。IP-III-B 的授权保证只作用在执行**实际归属**的对上。

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 共享见证 ⇒ 分离见证（`OExists` ∧ `SomeAuth`） | `IPSeqAuth.srcauth_split` | 无 |
| `OExists` ∧ `PairsIn Q` ⇒ 共享见证 | `IPSeqAuth.srcauth_of_pairs` | `AttrWF` |
| 共享见证 ⇒ `PairsIn Q` | `IPSeqAuth.srcauth_pairs` | `OUnique` |
| 共享见证 ⇔ `OExists` ∧ `PairsIn Q` | `IPSeqAuth.srcauth_unique_iff` | `AttrWF`、`OUnique` |
| 分离见证 ⇒ 共享见证 | `IPSeqAuth.sep_shared_single` | 输入只有一条消息 |
| 分离见证 ⇏ 共享见证 | `IPSeqAuth.sep_not_shared` | 反例：恒等、双射、保序 |
| 无唯一性时共享见证 ⇏ `PairsIn` | `IPSeqAuth.srcauth_not_pairs` | 反例：合并 |

`IPSeqAuth.sep_not_shared`：X = [false; true]，Y = [true; false]，R 为恒等（全部来源性质与顺序都成立）；每条输出都等于**另一条**输入（`SomeAuth`），却没有一条输出由**自己的来源**授权。这是 IP-III-B 共享见证教训的序列版本：`IPInstance5.apres_not_asoundp`（授权与保护由输入的不同读法分别支撑）、`IPAuthBridge.econf_not_split`（`EPol` 与授权由不同解码分别满足）、这里（来源与授权由不同输入出现分别满足）。三者结构相同：两个性质各自有见证，但见证不同。在请求走私的读法中，这正是「每条输出都像某个合法请求，但不是它实际来源的那个请求」。单条输入（`IPSeqAuth.sep_shared_single`）对应无歧义输入（`IPAuth.apres_asoundp`）：见证只有一个可选。

空真：`IPSeqAuth.authcontent_uninterp`：输出都无意义时授权内容对任何 A 成立；应与 `IPSeq.SeqInterp` 一起使用。

## 7. IP57：内容授权与消息数量互不蕴含（执行层面）

| 方向 | 执行 | 定理 |
| --- | --- | --- |
| 内容授权 ⇏ 数量保持 | X = [false]，Y = [false; true]，R = `r_fork`：一次执行，一条输入、两条**不同**输出；每个归属对对 `IPInstance5.from_false` 授权精确；存在性、唯一性、覆盖性成立，排他性不成立，m = 2，n = 1 | `IPSeqAuth.seq_duplicates`、`IPSeqAuth.auth_not_count` |
| 内容授权 ⇏ 来源唯一 | X = [false; true]，Y = [true]，R = `r_join`：两条输入、一条输出，每对对 `IPInstance5.to_true` 授权精确；m = 1，n = 2 | `IPSeqAuth.seq_merges` |
| 数量保持 ⇏ 内容授权 | X = [true]，Y = [false]，恒等归属：全部来源性质与顺序成立，m = n，但 true → false 不被 `eq` 授权 | `IPSeqAuth.count_not_auth` |

所用解释是 `IPCompose.sid`（bool 上的恒等解释），每条消息都有意义（`IPInstance6.sid_seqinterp`）。

## 8. IP58：双射与数量保持

`IPSeqCount.Bij n m R := AttrWF n m R ∧ OExists m R ∧ OUnique R ∧ OExcl R ∧ OCover n R`。这只是把四个性质放在一起陈述它们合起来给出什么，不作为安全定义。

- `IPSeqCount.origin_fun`：`AttrWF`、`OExists`、`OUnique` 给出来源函数 f：对每个 j < m，f j < n 且 `R i j ⇔ f j = i`。f 同样由来源列表构造（f j 是第 j 项），不用选择公理。
- `IPSeqCount.bij_funs`：`Bij n m R` ⇒ m = n，且存在 f（输出→输入）与 g（输入→输出），分别是 R 在两侧的图，在有界位置上互逆：`g (f j) = j`（j < m）、`f (g i) = i`（i < n）。
- `IPSeqCount.funs_bij`：反过来，两个互逆的有界函数的图（`IPSeqCount.fgraph`）满足 `Bij`，并给出 m = n。所以 `Bij` 恰是 {0..n-1} 与 {0..m-1} 之间双射的关系形式。
- `IPSeqCount.bij_count`：`Bij n m R → m = n`；`IPSeqCount.bij_needs_each`：去掉任何一个性质都不再是 `Bij`。

## 9. IP59：顺序保持与身份保持

`IPSeqOrder.IdPres n m R := Bij n m R ∧ OrderPres R`：本阶段对「消息身份保持」的形式读法——每个输入出现恰对应一个输出出现，且名次相同。

**定理**（`IPSeqOrder.order_diag`）：

```
AttrWF n m R → OExists m R → OExcl R → OCover n R → OrderPres R →
  m = n ∧ ∀ i j, R i j ⇔ i = j ∧ i < n
```

唯一性是推论（`IPSeqOrder.order_unique`）。`IPSeqOrder.idpres_diag`：`IdPres` 下归属就是位置上的恒等；`IPSeqOrder.diag_idpres`：恒等满足 `IdPres`。证明：排他性与顺序保持使归属也反映顺序（`IPSeqOrder.order_reflect`）；对 j 归纳（用存在性）得 R i j → j ≤ i，对 i 归纳（用覆盖性）得 R i j → i ≤ j。

- `IPSeqOrder.idpres_pairs`：`IdPres` 下沿归属的性质就是逐位置的性质；`IPSeqOrder.idpres_content`：`IdPres` ∧ 每个归属对内容相等 ⇒ X = Y。

**分离。**

| 情形 | 执行 | 成立 | 不成立 | 定理 |
| --- | --- | --- | --- | --- |
| 重复内容、交换归属 | [a; a] → [a; a]，`r_swap` | 内容序列相等、归属对内容相等、双射 | 顺序、`IdPres` | `IPSeqOrder.swap_same_content` |
| 重复内容、复制并丢弃 | [a; a] → [a; a]，`r_fork` | 内容序列相等、归属对内容相等、存在性、唯一性、顺序 | 排他性、覆盖性 | `IPSeqOrder.same_content_dupdrop` |
| 重排 | [a; b] → [b; a]，`r_swap` | 双射、归属对内容相等 | 顺序 | `IPSeqOrder.reorder_not_order` |
| 丢弃 | [a; b] → [a]，`r_one` | 存在性、唯一性、排他性、顺序、归属对内容相等 | 覆盖性 | `IPSeqOrder.drop_order` |
| 重复输出 | [a] → [a; a]，`r_fork` | 存在性、唯一性、覆盖性、顺序、归属对内容相等 | 排他性 | `IPSeqOrder.dup_order` |
| 身份保持、内容不同 | [true] → [false]，恒等 | `IdPres` | 内容相等 | `IPSeqOrder.idpres_not_content` |

所以**内容序列相等既不蕴含也不被蕴含于身份保持**（对实际归属而言）。`IPSeqOrder.same_content_dupdrop` 最能说明问题：输出序列与输入序列逐字节相同，但第二条输出实际上来自第一条输入，第二条输入被丢弃——只看内容完全看不出。`IPSeqOrder.content_eq_diag` 如实说明另一面：内容相等时**存在**一个身份保持的归属（恒等），但这不说明**实际**的归属就是它。`IPSeqOrder.order_bij_indep`：顺序保持与双射互相独立。

## 10. IP60：关系层与序列层的桥接

一次执行诱导 IP-I 意义下的转换（`IPPreserve.Trans`）：

```
Induced X Y R a c := ∃ i j, R i j ∧ X[i] = a ∧ Y[j] = c
```

即 `IPSeqBridge.Induced`（与 `IPBridge.LinkT` 同形状）。

**关系层看得到的：恰好是逐对性质。**

- `IPSeqBridge.pin_induced`：`PairsIn Q X Y R ⇔ ∀ a c, Induced X Y R a c → Q a c`，无前提。
- `IPSeqBridge.taexact_induced`：`TAExact A S1 S2 (Induced X Y R) ⇔ AuthExactContent A S1 S2 X Y R`；`IPSeqBridge.tasound_induced` 同理；`IPSeqBridge.ipexact_induced`：`IPExact` ⇔ `PairsIn (IEq …)`。
- `IPSeqBridge.pin_of_trans`：诱导关系包含在 T 中的执行继承 T 在关系层证明的一切逐对保证（IP-I 到 IP-III 的结论由此作用到执行上）。`IPSeqBridge.induced_sub`：归属越小，诱导关系越小。

**关系层看不到的：数量、双射、身份**（`IPBridge.csi_not_relational` 的序列版本）。对 bool 上任何外延不变（`IPSeqBridge.ExtInv`）的关系性质 P：

| 定理 | 结论 | 见证（诱导关系都等于 {(true, true)}） |
| --- | --- | --- |
| `IPSeqBridge.count_not_relational` | 没有 P 使「`length X = length Y` ⇔ P(诱导关系)」对一切界内执行成立 | [true] →（恒等）[true]；[true] →（`r_fork`）[true; true] |
| `IPSeqBridge.bij_not_relational` | 没有 P 等价于 `Bij` | 同上 |
| `IPSeqBridge.idpres_not_relational` | 没有 P 等价于 `IdPres` | [true; true] → [true; true]，恒等与 `r_swap` |

诱导关系的计算：`IPSeqBridge.induced_one`、`IPSeqBridge.induced_fork`、`IPSeqBridge.induced_diag2`、`IPSeqBridge.induced_swap`。根源是 IP53 的 `IPSeq.semat_blind`：内容相同的出现无法由只看内容的对象区分。

**IP50 关系的执行实现**（`IPInstance6.dup_realised`、`IPInstance6.merge_realised`）：第 7 节两次执行的诱导关系都是授权精确的（`TAExact`），并且分别包含 IP50 所说的两对（false 与 false、true 都相关；false、true 都与 true 相关）；执行本身有 m = 2、n = 1（重复输出）与 m = 1、n = 2（合并），所有消息有意义。这就是 IP50 关系层结论的执行层面版本。

## 11. 退化情形与非空实例

`IPInstance6.degenerate_seq`：

- 空序列：任何界内的 R 都满足 `Bij 0 0` 与 `IdPres 0 0`（所有性质空真，m = n = 0）；
- 空归属：存在性 ⇔ Y 为空，覆盖性 ⇔ X 为空，`PairsIn` 对任何 Q 成立；
- 无意义输出：授权内容对任何 A 成立（所以使用时应同时要求 `SeqInterp`）。

`IPInstance6.ip6_nonvacuous`：`OExists`、`OUnique`、`OExcl`、`OCover`、`OrderPres`、`Bij`、`IdPres`、`AuthContent`、`AuthExactContent`、`SrcAuth`、`SeqInterp` 每个都在非空、有意义的执行上有成立与不成立的实例。

## 12. 定理表

| 定理 | 内容 | 前提 |
| --- | --- | --- |
| `IPSeq.occ_pos_det`、`IPSeq.occ_same_content`、`IPSeq.content_not_occ`、`IPSeq.occ_bound` | 出现位置与内容 | — |
| `IPSeq.semat_nth`、`IPSeq.semat_out`、`IPSeq.seqinterp_iff`、`IPSeq.semat_blind`、`IPSeq.semat_ieq` | 序列解释；内容相同的位置不可区分 | — |
| `IPSeq.indep_exists`、`IPSeq.indep_unique`、`IPSeq.indep_excl`、`IPSeq.indep_cover`、`IPSeq.rdiag_all`、`IPSeq.rempty_props` | 独立性；恒等与空归属 | — |
| `IPSeq.inj_le`、`IPSeq.origin_le`、`IPSeq.origin_count_le`、`IPSeq.cover_le`、`IPSeq.origin_count_eq` | 计数 | `AttrWF` |
| `IPSeqAuth.srcauth_split`、`IPSeqAuth.srcauth_of_pairs`、`IPSeqAuth.srcauth_unique_iff`、`IPSeqAuth.sep_shared_single`、`IPSeqAuth.sep_not_shared`、`IPSeqAuth.srcauth_not_pairs` | 共享见证与分离见证 | 见第 6 节 |
| `IPSeqAuth.seq_duplicates`、`IPSeqAuth.seq_merges`、`IPSeqAuth.auth_not_count`、`IPSeqAuth.count_not_auth` | 内容授权与数量互不蕴含 | — |
| `IPSeqCount.origin_fun`、`IPSeqCount.bij_funs`、`IPSeqCount.funs_bij`、`IPSeqCount.bij_count`、`IPSeqCount.bij_needs_each` | 双射 | — |
| `IPSeqOrder.order_reflect`、`IPSeqOrder.order_diag`、`IPSeqOrder.idpres_diag`、`IPSeqOrder.order_unique`、`IPSeqOrder.idpres_pairs`、`IPSeqOrder.idpres_content` | 顺序与身份 | — |
| `IPSeqOrder.swap_same_content`、`IPSeqOrder.same_content_dupdrop`、`IPSeqOrder.reorder_not_order`、`IPSeqOrder.drop_order`、`IPSeqOrder.dup_order`、`IPSeqOrder.idpres_not_content`、`IPSeqOrder.content_eq_diag`、`IPSeqOrder.order_bij_indep` | 分离 | — |
| `IPSeqBridge.pin_induced`、`IPSeqBridge.taexact_induced`、`IPSeqBridge.tasound_induced`、`IPSeqBridge.ipexact_induced`、`IPSeqBridge.pin_of_trans` | 关系层 = 逐对性质 | 无 |
| `IPSeqBridge.count_not_relational`、`IPSeqBridge.bij_not_relational`、`IPSeqBridge.idpres_not_relational` | 数量、双射、身份不可由关系表达 | P 外延不变 |
| `IPSeqBridge.seqcsi_decompose`、`IPSeqBridge.seqcsi_not_excl` | `CommitSemIntegrity` 形状的抽象镜像 | `AttrWF` |
| `IPSeqBridge.semat_ieq_nth`、`IPSeqBridge.idpres_seqieq` | 位置作为消息；逐位置意图等价 | 后者：`IdPres` |
| `IPInstance6.dup_realised`、`IPInstance6.merge_realised`、`IPInstance6.degenerate_seq`、`IPInstance6.ip6_nonvacuous` | IP50 的执行实现、退化情形、非空实例 | — |

## 13. 假设审计

- 无公理、`Admitted`、`Parameter`；无经典逻辑、函数外延、命题外延、证明无关（`scripts/check-ip.sh`）。
- 计数定理不用选择、不要求 R 可判定：只用 nat 的可判定序（`lia`、`lt_eq_lt_dec`）与 Stdlib 的 `NoDup_incl_length`。
- 前提都是定理的显式假设：
  - `AttrWF`（归属在界内）：计数、双射、`SeqCSI` 分解、共享见证的充分性。去掉它计数定理不成立（界外的来源不受 n 约束）。
  - 唯一性：只在 n ≤ m 与「共享见证 ⇒ 每个归属对」中需要；m ≤ n **不需要**唯一性。
  - 输入只有一条消息：只在 `IPSeqAuth.sep_shared_single`。
  - 外延不变：只在三个不可表达性定理（与 `IPBridge.csi_not_relational` 相同）。
- 退化情形（空序列、空归属、无意义消息）在第 11 节明确列出。
- 前五阶段的定理陈述未修改（`IPInstance5.v` 只改注释）；SD 文件未修改；新文件不依赖 `IPBridge.v` 或 `IPAuthBridge.v`。

## 14. 哪些是定义展开（如实评估）

- IP52–IP54 的定义与小引理是展开；有内容的观察是 `IPSeq.semat_blind`（内容相同的出现对任何解释不可区分），它是第 10 节不可表达性的根源。
- IP55 的独立性见证都是两三个位置上的有限检查。计数定理（`IPSeq.inj_le`）是本阶段主要的组合证明：需要构造性的鸽巢原理；一个小发现是 m ≤ n 不需要唯一性。
- IP56 的共享见证结论很短；有内容的是 `IPSeqAuth.sep_not_shared`：即使归属是恒等双射，「每条输出都被某条输入授权」也不推出「被自己的来源授权」。
- IP57 的反例是直接构造；有内容的是它们是**一次执行**，补上了 IP50 只在关系层面成立的结论。
- IP58 的双射刻画是标准的；有内容的是函数的构造性提取。
- IP59 的 `IPSeqOrder.order_diag` 是两次归纳，不平凡但标准；分离反例是有限检查。
- IP60 的 `IPSeqBridge.pin_induced` 是展开；`IPSeqBridge.seqcsi_decompose` 是 `IPBridge.csi_decompose` 的抽象重述；不可表达性定理的证明与 `IPBridge.csi_not_relational` 相同（两个诱导关系相同的执行）。

## 15. 限制

- 只有有限序列与静态的归属关系：没有连接、流、时间、调度；归属关系是给定的（谁产生了谁），本阶段不研究如何从实现中得到它。
- 只研究一跳（输入序列到输出序列）；多跳的归属复合与精确组合是 IP-IV-C。
- 消息身份读作位置；不研究消息的内部边界（字节层的分帧）——那是 SD 的 `Owns`、足迹与锚点的内容。
- `IdPres` 要求保序；对允许重排的协议（如 H2 的多路复用），身份保持应读作 `Bij` 加上协议给出的对应（流标识），本阶段没有形式化这一点。
- 与 SD 的对应（第 2.2 节）只是非形式的。

## 16. 开放问题

**IP-IV-B：SD 边界定义与多消息 IP 的形式对应。**

1. 从 SD 的配置（`H0`、`Hn`、s、`Own`）构造归属关系 R p i := ∃ j, `Own Hn p j` ∧ s j = Some i，在桥接文件中证明：`E2EOrigin` ↔ `OExists`，`CommitSemIntegrity` 的唯一性部分 ↔ `OUnique`，`E2EExclusive` ↔ `OExcl`，`CommitSemIntegrity Pol` ↔ `IPSeqBridge.SeqCSI Pol`（第 2.2 节的非形式对应）。（更正（IP-IV-B）：前两项与第四项不成立为无条件等价，见第 2.2 节末的更正与 `docs/ip-v7.md`。）
2. 主线问题（自 IP01 起）：当意图空间包含消息身份、位置与归属后，SD 的边界完整性与内容完整性能否统一表达为某种更一般的意图保持性质？候选做法：把一次执行解释成「(位置, 内容意图)」集合，取在位置上用归属关系、在内容上用 IP-III 授权的混合授权关系，看 `RequestIntegrity` 是否恰为它的某种精确/可靠保持；本阶段的不可表达性定理说明这一推广必须让意图携带位置，否则不可能成功。
3. 本阶段证明 `SeqCSI` 不含排他性；SD 的 `RequestIntegrity` 另加 `E2EExclusive`。需要确认：在形式对应下，`RequestIntegrity` 是否恰为 `OExists ∧ OUnique ∧ OExcl ∧ PairsIn`，以及结构部分 `HopSI`、`Exclusive` 在序列模型中是否多余。

**IP-IV-C：多跳归属与精确组合。**

4. 两跳的归属复合（关系复合）保持哪些来源性质：存在性、唯一性、排他性、覆盖性分别在复合下封闭（预计成立），顺序保持也封闭；`SomeAuth` 不封闭。
5. 精确组合：IP-III-B 的 `IPAuthBridge.seq_not_chain` 说明 `seq` 是两跳链的过近似；在序列层面，带归属的两跳执行的复合是否能给出 `seq` 的精确版本（中间出现由归属确定，不再存在量化）。

**其他。**

6. `FCompleteEq` 的结构刻画（IP-III-B 登记，仍开放）。
7. 带流标识的身份保持：用协议给出的对应替代 `OrderPres`。
