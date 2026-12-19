# 请求走私定义的 HTTP/1.1 载体充分性与表示最小性：第三阶段（DA21–DA30）

第二阶段（`da-carrier-v1.md`）建立了独立的事件表示 `EvSafe`，并证明它经 `alpha` 与 SD 载体上的 NoBV 等价。那里的开放义务 O-a 是：事件表示与现有 HTTP/1.1 形式化的对应没有证明。这一阶段处理 O-a，并在 H1 限制域上重新研究最小性。

| 文件 | 内容 |
| --- | --- |
| `theories/DAH1.v` | DA21–DA27：审计、H1 可表示历史、双向映射、往返、交换图、`EvSafe` 与 K3 的直接等价 |
| `theories/DAH1Min.v` | DA28–DA29：H1 上的字段可恢复性与相对最小充分表示 |

约定：

- H1 一跳是 SDSyntax 的配置 `(cs, ce, me)`：
  - 写 i 占字节区间 [`prev cs i`, `cs_i`)；
  - 报文 j 占字节区间 [`ms ce j`, `me_j`)；区间 [`me_j`, `ce_j`) 被读方消费，但不属于报文；
  - `hs`、`gs` 是首部结束位置。
- 良构条件：`UWF`、`DWF`、`InRange`。
- 映射的前提只有这些良构条件，没有一条提到 `EvSafe`、K3 或 NoBV。

## 1. DA21：`SeqHist` 与 H1 良构条件

| H1 条件 | 在事件历史上的对应 | `SeqHist` 是否要求 |
| --- | --- | --- |
| `UWF` 的 `Incr cs` | 发送是按顺序排列的非空连续段 | 是 |
| `UWF` 的 `hs` | 不表示（首部结束位置） | — |
| `DWF` 的 `ms < gs ≤ me` | 接收非空 | 是（区间长度 > 0） |
| `ms ce 0 = 0` | 第一个接收从 0 开始 | **否** |
| `DWF` 的 `me_j ≤ ce_j = ms (j+1)` | 接收按顺序、互不重叠 | **否** |
| `InRange` | 接收不超出已发送的字节 | **否** |
| `DWF` 的 `ce_j` 与 `me_j` 之间的字节 | 不表示（被消费、不属于报文） | — |

定理：

- `h1rep_seq`：H1 可表示的历史都有顺序流形状；
- `seq_missing_start`、`seq_missing_order`、`seq_missing_range`：`SeqHist` 缺的三条约束，各有一个满足 `SeqHist` 但不是 H1 可表示的历史。

所以 `SeqHist` 只是形状。第二阶段报告称它为「可达历史」，过强，已加注更正。

## 2. DA22：H1 可表示的历史

`H1Rep E` 直接写在历史上，含四条：

- 发送是某个递增结束位置表的连续块；
- 每个接收是已发送字节范围内的非空区间；
- 第一个接收从 0 开始；
- 每个接收在前一个接收结束之后开始。

三个层次要分开：

| 层次 | 含义 | 与 `H1Rep` 的关系 |
| --- | --- | --- |
| 数学上可表示 | 良构配置的像 | 恰好等于 `H1Rep`（`ev_h1rep` 与 `h1rep_of`） |
| 执行可达 | `CompTrace` 执行产生的配置 | 包含于 `H1Rep`：`SDSynObs.exec_refexact` 证明在其合同下每次执行的配置都良构，再用 `ev_h1rep` |
| 反方向 | 每个 `H1Rep` 历史都由某次执行产生 | **不主张**；属于执行语义（ES 分支），这里不重复 |

## 3. DA23–DA25：双向映射与往返

| 映射 | 定义 | 定义域与像 | 定理 |
| --- | --- | --- | --- |
| H1 → 历史 | `ev cs ce me`：发送 i 的字节标为 i，报文 j 是区间 [`ms ce j`, `me_j`) | 良构配置 → `H1Rep` | `ev_h1rep` |
| 历史 → H1 | `cs_of`（按发送计数的累计长度）、`me_of`（区间终点）、`ce_of`（下一个区间的起点，最后一个取自身终点） | `H1Rep` → 良构配置 | `h1rep_of` |

往返：

- 历史 → H1 → 历史：在 `H1Rep` 上精确相等（`h1rep_of` 的最后一项）。
- H1 → 历史 → H1（`ev_roundtrip`）：
  - `cs`、`me` 精确恢复；
  - `ce` 除最后一项外精确恢复；
  - H1 读方载体 `h1_r` 精确相等。

丢失的信息：

| 信息 | 证据 | 对安全判定的影响 |
| --- | --- | --- |
| `hs`、`gs`（首部结束位置） | `ev` 不读它们 | K3 不读它们 |
| `ce` 的最后一项（最后一个报文之后消费的字节） | `ev_loses_ce`：两个良构配置只差这一项，映到同一历史 | 无（`ev_loss_harmless`） |
| 报文之后、下一报文之前被消费的字节 | `ev` 只记报文区间 | 无：K3 只看报文起点与终点 |

## 4. DA26–DA27：交换图

```mermaid
flowchart TD
    A["良构 H1 配置"] -->|ev| B["事件历史（H1Rep）"]
    A -->|h1_w, h1_r| C["SD 载体"]
    B -->|alpha| C
    A --> D["K3：SmugglingFree / K3Formula"]
    B --> E["EvSafe"]
    C --> F["NoBV"]
    D <-->|evsafe_k3| E
    E <-->|evsafe_iff| F
    D <-->|nobv_k3| F
```

| 结论 | 前提 | 定理 |
| --- | --- | --- |
| 两条到 SD 载体的路径一致（足迹按外延比较） | `UWF`、`DWF` | `h1_alpha_heq` |
| `EvSafe (ev …)` ⇔ K3 公式 | `UWF`、`DWF` | `evsafe_k3formula` |
| `EvSafe (ev …)` ⇔ `SDSpec.SmugglingFree` | 加 `InRange` | `evsafe_k3` |
| NoBV（H1 载体）⇔ K3 公式 | `DWF` | `h1_nobv_k3` |
| NoBV（H1 载体）⇔ `SmugglingFree` | `UWF`、`DWF`、`InRange` | `nobv_k3` |
| `EvSafe` ⇔ NoBV（`alpha` 之后） | 域条件，由 `UWF`、`DWF` 推出（`ev_domain`） | `evsafe_iff` |

`InRange` 的作用（`k3_needs_inrange`）：没有任何发送、只有一个报文的配置，满足 `UWF`、`DWF`，`SmugglingFree` 却空真成立，因为 `MClean` 只检查与写重叠的部分；`EvSafe` 与 K3 公式都不成立。所以连接到 `SmugglingFree` 必须要 `InRange`，SD 已有的 `smuggling_free_iff` 也是如此。不需要 `InRange` 的形式是 K3 公式。

## 5. DA28：H1 上的字段可恢复性

| 字段 | 一般载体（DA19） | 良构 H1 | 定理 |
| --- | --- | --- | --- |
| 接收起点 | 必要 | 冗余：是足迹的最小元，可由足迹恢复 | `h1_anchor_min`、`anchor_from_foot_r` |
| 发送起点 | 必要 | 冗余（给定发送足迹时） | `anchor_from_foot_w` |
| 发送足迹 | 必要 | 在 `InRange` 下冗余（给定发送起点时）：每个发送在下一个发送的起点结束，最后一个的终点只约束 `InRange` 已经约束的报文 | `h1_sendanchor_suffice`；没有 `InRange` 时不成立：`sendanchor_needs_inrange` |
| 接收重数 | 必要 | 冗余：H1 上 `Exclusive` 恒成立 | `SDConsolidate.h1_exclusive` |
| 写方编号、发送顺序、接收顺序 | 冗余 | 冗余 | DA19 |

DA19 的反例 `feet_only_insufficient` 用了一个起点不是足迹最小元的接收，不在 H1 域内。

## 6. DA29：相对最小充分表示

这里的「表示」限定为四个字段的选择：发送起点、发送足迹、接收起点、接收足迹。编号、顺序、重数在 H1 上都已冗余。

| 选择 | 在 H1 上是否充分 | 定理 |
| --- | --- | --- |
| {发送足迹, 接收足迹} | 充分 | `h1_feet_suffice`（经 `feet_suffice`、`ae_fe_nobv`） |
| {发送起点, 接收足迹} | 在 `InRange` 下充分 | `h1_sendanchor_suffice`（同一接收侧）；`h1_sendanchor_recvfeet_suffice`（两个独立配置，只要求接收足迹外延相等，经 `h1_recv_feet_determine`：H1 上接收足迹决定报文起点与终点；第四阶段补充） |
| 不含接收足迹 | 不充分：发送相同、接收起点相同，判定不同 | `h1_recv_foot_needed` |
| 不含任何发送字段 | 不充分：接收相同，判定不同 | `h1_sends_needed` |

结论：

- H1 上有两个极小充分选择，都不含接收起点。
- 一般载体上，这四个字段一个都不能少（DA19）。

两点限定：

- 这是相对于字段选择的最小性，不是任意表示的最小性。安全判定本身就是最粗的充分统计量，讨论任意表示的最小性没有意义。
- 「字段不可删除」「可由其他字段恢复」「极小充分选择」是三个不同的命题，上表分别给出。

## 7. DA30：结论与剩余义务

| 类别 | 结论 |
| --- | --- |
| 定理 | 良构 H1 配置与 `H1Rep` 历史之间有双向映射：历史一侧精确往返；配置一侧在载体上精确往返，丢失的 `hs`、`gs` 和最后一个 `ce` 不影响判定。两条到 SD 载体的路径一致。`EvSafe`、K3、NoBV 三者在 `UWF`、`DWF`（连接 `SmugglingFree` 时加 `InRange`）下两两等价，`InRange` 的作用有反例说明。H1 上起点、接收重数可恢复，有两个极小充分字段选择 |
| 模型假设 | SDSyntax 的配置表示（字节区间、首部结束位置）；`CompTrace` 执行到良构配置的合同（`exec_refexact` 的前提） |
| 规范选择 | `EvSafe` 的三条原则；K3 只看报文区间，不看报文之间被消费的字节 |
| 外部义务 | 见下 |

O-a 的评估：在数学上可表示的层次已经闭合。执行可达性只证明了一个方向（执行 ⇒ `H1Rep`）。

剩余义务：

- **O-a′**：每个 `H1Rep` 历史是否都能由某次执行产生（反方向的可达性）。属于 ES 分支的执行语义，这里不做。主问题已分层解决（ES v9）：H_RFC ⊊ HContract = ExactRep ⊊ H1Rep（`ESReachWitness.rfc_exactrep`、`ESReachWitness.rfc_strict`、`ESReach.contract_layer`、`ESReachWitness.exact_strict`）。HContract 对满足合同的实例取存在量化；对单个固定的合同实例 I，一般只有 H_I ⊆ ExactRep（`ESReach.exec_exactrep`）。余项留在 ES：RFC 参考模型可达集合的精确刻画、无合同实例并集的完整刻画、“不写空请求”前提与 `AccAll` 的最弱形式。见 [`execution-semantics-v9.md`](execution-semantics-v9.md) 第 9 节。
- **O-b**：`EvSafe` 的三条原则与 SD 高度一致。SD 能准确表达它们，并不说明现实中的走私恰好由它们刻画。这仍是 O2，不能提前宣布解决。
- **O-d**：多路复用协议（H2/H3）的可表示历史类与相应的最小性，留给下一阶段。

对第二阶段报告的更正（已在 `da-carrier-v1.md` 中加注）：

- 「顺序流可达历史」改为「顺序流形状的历史」；
- 「最小载体」收窄为一般载体上的字段不可删除性；
- O-b 的表述补充了上面这一点。
