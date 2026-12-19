# 请求走私定义的载体充分性：第二阶段（DA11–DA20）

第一阶段（`da-independence-v1.md`）的替代定义都建立在同一个载体上：发送与接收各有一个起点（锚点）和一个单元集合（足迹）。这一阶段检验载体本身：

- 从不含锚点、足迹的事件表示出发，抽象到 SD 载体，看安全性质是否被保持和反射；
- 抽象丢掉了什么；
- 载体的每个成分是否都必要。

这一阶段不做执行语义（ES 分支的工作）。SD v1.0 冻结接口不变。

| 文件 | 内容 |
| --- | --- |
| `theories/DALogic.v` | DA11 前提层次，DA12 构造逻辑边界 |
| `theories/DAEvent.v` | DA14 事件表示（不依赖仓库里的任何定义） |
| `theories/DAAbs.v` | DA15 抽象映射，DA16 保持，DA17 反射，DA18 信息损失 |
| `theories/DAMinimal.v` | DA19 载体极小性 |

检查由 `scripts/check-da.sh` 完成：

- 所有结论闭合；
- `da-indep.py` 另外检查 `DAEvent` 的全部定义：它们的闭包不含 `DAEvent` 以外的任何 FvHttp 常量，连载体也不含。

类别标注同第一阶段：**定理**、**模型假设**、**规范选择**、**外部义务**。

## 1. DA11：前提层次闭合

| 结论 | 定理 |
| --- | --- |
| 起点相等可判定时，有限发送表上 `PairCover` ⇒ `MaxAt` | `cover_maxat_dec` |
| 于是两者等价 | `cover_iff_maxat` |
| 不假设可判定时，只得到双重否定形式 ¬¬(∃ 覆盖发送) | `cover_maxat_nn` |
| H1 的起点是自然数，两者等价 | `h1_cover_iff_maxat` |

用到可判定性的只有一步：对有限表逐个判断「这个发送是否从同一起点开始」。

完整层次是：`AnchorInj` ⇒ `WellAnchored` ⇒ `MaxAt` ⇔ `PairCover`（最后一步需要可判定的起点）。因此 `DAuth` 与 `DUnit` 需要的是同一个前提。

## 2. DA12：构造逻辑边界

- NoBV(H) ≡ `HopSI H` ∧ `Exclusive (hr H)` 是正面安全性质（`DALogic.NoBV`）。
- `BoundaryViolation H` ≡ ¬`HopSI H` ∨ ¬`Exclusive (hr H)` 是违反性质。

| 方向 | 条件 | 定理 |
| --- | --- | --- |
| `BoundaryViolation` ⇒ ¬NoBV | 无 | `bv_not_nobv` |
| ¬NoBV ⇒ ¬¬`BoundaryViolation` | 无 | `nobv_nn` |
| ¬NoBV ⇔ `BoundaryViolation` | `HopSI H` 可判定 | `not_nobv_bv` |
| 良构 H1 跳上 `HopSI` 可判定 | `DWF` | `h1_si_dec`（经布尔判定 `k3b`） |
| 良构 H1 跳上 `BoundaryViolation` ⇔ ¬NoBV，且每跳非安全即违反 | `DWF` | `h1_bv_iff`、`h1_bv_or_safe` |
| 有限链上，每跳可判定 ⇒ `ChainBoundary` ∨ `ChainSmuggling` | 每跳 NoBV ∨ BV | `chain_dec` |

第一阶段报告把 NoBV 写成 ¬`BoundaryViolation`，这是错的，已在原文加注更正。

## 3. DA13：S1–S3 审计

| 假设 | 引入的规范选择 | 丢失或冗余的信息 | 证据 |
| --- | --- | --- | --- |
| S1：一跳 = 发送表 + 接收表 | 安全性是两张表之间的关系，与时间无关 | 发送与接收的时间先后（事件表示同样没有时间，见第 9 节 O-c） | 无定理，属模型假设 |
| S2：报文 = 起点 + 足迹（写方另有编号） | 接收只看「从哪里开始、用了哪些单元」 | 接收内单元的顺序与重数（`lost_order`、`lost_mult`），对安全性无影响（`evsafe_factor`），在顺序流形状的历史上不存在（`seq_recv_set`）；空接收会被赋予一个虚构起点（`reflect_needs_drecv`）；写方编号冗余（`ids_irrelevant`） | 起点必要（`feet_only_insufficient`）；足迹必要（`anchors_only_insufficient`） |
| S3：接收在表中的位置即身份 | 两个相同的接收是两次接收 | 接收的顺序是冗余的，只有重数有用（`recv_perm_irrelevant`）；发送的位置与重复都冗余（`send_set_irrelevant`） | 重数必要（`recv_set_insufficient`） |

## 4. DA14：独立的事件表示

`DAEvent.hist` 由三部分组成：

- `tags`：第 q 个单元由发送 `tags[q]` 产生；
- `nsend`：发送个数；
- `recvs`：每个接收按顺序消费的单元列表。

表示里没有锚点、足迹，也没有授权关系。下面的概念都由历史计算得到：

- `Sent E i q`：单元 q 由发送 i 产生；
- `FirstOf E i q`：q 是发送 i 产生的第一个单元；
- `Attr E j i`：接收 j 以发送 i 的第一个单元开始，并且只消费发送 i 的单元。

安全性 `EvSafe E`：每个接收都归属于某个发送，并且该发送的单元不被任何其他接收消费。这是单元级的资源条件，不是起点级的唯一性；它与起点级 `Exclusive` 的关系要经过定理才能得到（第 6 节）。

**规范选择**：`Attr` 的内容（以首单元开始、只用同一发送的单元）与 `Owns` 相近。独立之处在于：

- 表示层：`Attr` 从产生关系计算出来，不是作为原语给出；
- 唯一性：用的是单元级资源条件，而不是起点相等。

`EvSafe` 本身是否就是「不走私」，仍属外部义务 O2。它的三条原则（从发送的首单元开始、只用同一发送的单元、发送不被多个接收消费）与 SD 高度一致；SD 能准确表达它们，不说明现实走私恰好由它们刻画。

域条件（良构性，不是安全性）：

- `DTags`：每个单元都属于 `nsend` 个发送之一；
- `DRecv`：每个接收至少消费一个单元。

一般历史与顺序流形状的历史（第三阶段更正：原文称「顺序流可达历史」，过强。`SeqHist` 不约束接收的先后、互不重叠与范围，只是形状；H1 可表示的历史是更小的 `H1Rep`，见 `da-h1-v1.md`）：

| 类 | 定义 | 结论 |
| --- | --- | --- |
| 一般抽象历史 | 任意 `hist` | DA15–DA18 的定理都在这一类上陈述 |
| 顺序流形状的历史 | `SeqHist`：发送是按顺序排列的非空连续段，接收消费一个区间 | 自动满足两个域条件（`seq_domain`）；接收由其单元集合决定（`seq_recv_set`） |
| 严格包含 | `interleaved_safe` | 一个交错发送（多路复用形状）的安全历史，满足域条件但不是 `SeqHist` |

## 5. DA15：抽象映射

`alpha E` 的构造：

- 发送 i 映成写方报文：编号 i，起点 `firstpos tags i`（i 产生的第一个单元），足迹 `Sent E i`；
- 接收 r 映成读方报文：起点 r 的首元素，足迹 r 的成员。

`alpha` 是全函数。定理只在域上陈述，域不预设结论：

- `domain_not_safety`：存在满足两个域条件、但不安全的历史。

第一阶段的发送方前提在像上是推出来的，不是假设：

| 前提 | 在 `alpha` 的像上 | 定理 |
| --- | --- | --- |
| `WDisjoint` | 总成立 | `alpha_wdisjoint` |
| `AnchorIn`（接收） | `DRecv` 下成立 | `alpha_anchor_in` |
| `AnchorInj` | 每个发送都产生过单元时成立；在 `SeqHist` 上总成立 | `alpha_anchor_inj`、`seq_anchor_inj` |
| `AnchorInj` 不由域条件推出 | 两个空发送的起点相同 | `empty_sends_collide` |

因此，在顺序流形状的历史上，第一阶段 `Matched` 与资源视角需要的前提都自动满足。

## 6. DA16–DA17：保持与反射

| 结论 | 前提 | 定理 | 前提的必要性 |
| --- | --- | --- | --- |
| `EvSafe E` ⇒ NoBV (`alpha E`) | `DTags` | `preserve` | `preserve_needs_dtags`：单元标给了不存在的发送 |
| NoBV (`alpha E`) ⇒ `EvSafe E` | `DRecv` | `reflect` | `reflect_needs_drecv`：空接收被赋予起点 0 |
| 两者等价 | 两个域条件 | `evsafe_iff` | — |
| 两者等价 | `SeqHist` | `seq_evsafe_iff` | 无额外前提 |

两个方向都不由 `alpha` 的定义直接得到，证明要经过两个论证：

- `firstof_iff`：把「第一个单元」与 `firstpos` 联系起来；
- 归属论证：一个共享单元迫使两个接收归属同一发送，进而起点相同。

保持方向由此把单元级唯一推到起点级 `Exclusive`。反射方向反过来：由 `HopSI` 得到每个接收的归属，再由起点级唯一推出单元级唯一。

## 7. DA18：信息损失

| 损失 | 例子 | 对安全性 | 在顺序流形状的历史上 |
| --- | --- | --- | --- |
| 接收内单元的顺序 | `lost_order`：[0;1;2] 与 [0;2;1] | 无影响（`evsafe_factor`） | 不存在（`seq_recv_set`） |
| 接收内单元的重数 | `lost_mult`：[0;1;1] 与 [0;1] | 无影响 | 不存在 |
| 空接收的起点 | `reflect_needs_drecv` | 有影响，所以要求 `DRecv` | 不存在（`seq_domain`） |

`HopEq` 指载体相等（足迹按外延比较），`nobv_respects` 说明 NoBV 在 `HopEq` 下不变。`evsafe_factor` 说明：在域上，`EvSafe` 经由 `alpha` 分解，不同历史只要映到同一载体，安全性就相同。

## 8. DA19：载体极小性

| 删去 | 结果 | 定理 |
| --- | --- | --- |
| 起点（只留足迹） | 足迹相同的两跳，安全性不同 | `feet_only_insufficient` |
| 足迹（只留起点） | 起点相同的两跳，一跳跨两个发送 | `anchors_only_insufficient` |
| 接收身份（只留接收集合） | 同一接收出现一次与两次 | `recv_set_insufficient` |
| 写方编号 | 任意重新编号不改变 NoBV | `ids_irrelevant` |
| 发送的顺序与重复 | 只有发送集合有用 | `send_set_irrelevant` |
| 接收的顺序 | 置换不改变 NoBV（经 `excl_nodup`：`Exclusive` ⇔ 接收起点无重复） | `recv_perm_irrelevant` |

在一般载体上，起点、足迹、接收重数都不能删去，发送可以取成（起点，足迹）对的集合，接收取成多重集。

> 第三阶段更正（最小性）：原文写「最小载体是……」，过强。上表证明的是一般载体上的**字段不可删除性**，不是全局最小性。在受限的域上结论会变：良构 H1 上起点是足迹的最小元，可以由足迹恢复，接收重数也不携带信息，有两个不同的极小充分字段组合。这里也没有讨论非字段形式的表示（安全判定本身就是最粗的充分统计量）。见 `da-h1-v1.md` 第 5–6 节。

第一阶段资源视角的两部分恰好落在这条分界上：

- `Exclusive` 只读接收起点（`excl_anchor_only`）；
- `UnitLinear` 只读接收足迹（`unitlinear_foot_only`）。

## 9. DA20：结论

| 类别 | 结论 |
| --- | --- |
| 定理 | 在两个良构域条件下，独立事件表示上的 `EvSafe` 与 SD 载体上的 NoBV 经 `alpha` 等价；每个域条件都必要；在顺序流形状的历史上无额外前提。第一阶段的发送方前提在像上是推出来的。一般载体上起点、足迹、接收重数都不能删去；写方编号、发送顺序与重复、接收顺序都冗余。DA08 层次在可判定起点下闭合 |
| 模型假设 | S1（无时间）；事件表示的单元是离散的，产生关系是函数（每个单元恰属一个发送） |
| 规范选择 | `EvSafe`：接收以发送的首单元开始、只用同一发送的单元、发送的单元不被其他接收消费；接收身份按多重集计 |
| 外部义务 | 见下 |

范围：只针对一跳。链级经 `chain_dec` 与第一阶段的逐跳转移得到，不另做事件表示。

开放义务：

- **O-a**：`SeqHist` 与良构 H1 跳（`h1_w`、`h1_r` 与 `DWF`）的对应没有在这里证明。H1 上的连接目前只经 K3（`h1_msg_boundary`）间接得到。（第三阶段已处理，见 `da-h1-v1.md`。）
- **O-b**：`EvSafe` 本身是否刻画了现实中的走私，仍是 O2（文献覆盖）的一部分。这一阶段只证明载体对它是充分的。
- **O-c**：S1 丢掉的时间顺序，属于 ES 分支的执行语义。DA 不重复这部分。
- **O-d**：多路复用协议的可达历史类没有定义。`interleaved_safe` 只说明一般历史类在形状上包含它们。

对复核提出的问题：

1. **独立性**：第一阶段的独立性是语法上的。`DToken` 的等价只说明重建一致（原文已更正）。本阶段的事件表示连载体都不用（脚本检查），等价要经过归属论证，不是由映射条件直接给出。
2. **前提层次**：`PairCover` ⇔ `MaxAt` 需要可判定的起点，不假设时只有双重否定形式。
3. **构造性**：NoBV 是正面性质，`BoundaryViolation` 只蕴含 ¬NoBV。反方向需要 `HopSI` 可判定，H1 上成立。
