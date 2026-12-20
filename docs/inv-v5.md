# INV-V：有序事件链与区间来源（INV41–INV50）

INV-IV（[`inv-v4.md`](inv-v4.md)）组合了事件之间的对应，但事件没有位置。本轮给事件加上位置与半开区间，证明区间的唯一归属、顺序与覆盖相互独立，补上 INV-IV 未闭合的三项（任意长度链上的至多一次、`Causal` 的组合、多层终态），并让观察保持的模拟可以复合。

新文件：`theories/INVInterval.v`。它只依赖 `INVCore`、`INVEvent`、`INVChain` 与 `SDGeneric`（SD 中与协议无关、只用 Stdlib 的部分），不提到 HTTP（`scripts/check-inv.sh` 检查）。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV41 审计 | 见第 1 节 | — |
| INV42 位置与区间 | 半开区间 `[a, b)`、索引处的区间、首尾相接的非空区间序列（tiling）、拼接各段的区间 | `INVInterval.IvAt`、`INVInterval.Tiling`、`INVInterval.segs` |
| INV43 区间与来源 | tiling 中范围内每个位置恰好属于一个区间，区间顺序与索引顺序一致；不重叠、覆盖、顺序三者互不蕴含；读方区间就是写方区间时得到 SD 的 `StructIntegrity` 与 `Exclusive`，写方唯一 | `INVInterval.tiling_unique`、`INVInterval.tiling_cover`、`INVInterval.tiling_order`、`INVInterval.tiling_owned`、`INVInterval.tiling_mono`、`INVInterval.overlap_not_unique`、`INVInterval.disjoint_not_cover`、`INVInterval.cover_not_tiling`、`INVInterval.tiling_anchored`、`INVInterval.tiling_si` |
| INV44 因果组合 | 中间事件用同一个时钟时，两段因果先后可以组合；两段各用自己的时钟时不能 | `INVInterval.causal_comp`、`INVInterval.causal_two_clocks` |
| INV45 任意链上的至多一次 | 每层至多一次，则任意有限长度的链至多一次 | `INVInterval.amo_chain` |
| INV46 多层终态 | 每层只在终态事件上至多一次（一层可以一对多，如中间与最终响应），只保留各层终态事件后，链上至多一次 | `INVInterval.amo_filter`、`INVInterval.amo_chain_terminal` |
| INV47 区间投影 | tiling 对扩展、前缀、平移稳定；拼接中的位置属于包含它的那一段；更粗的投影会丢失位置来自哪一段 | `INVInterval.tiling_app`、`INVInterval.tiling_prefix`、`INVInterval.tiling_shift`、`INVInterval.ivat_shift`、`INVInterval.segs_tiling`、`INVInterval.segs_app`、`INVInterval.segs_at`、`INVInterval.merge_not_reflect` |
| INV48 模拟复合 | 观察保持的前向模拟可以复合，观察迹性质跨两层迁移 | `INVInterval.obsfwdsim_compose`、`INVInterval.trace_transfer2` |
| INV49 应用 | 字节层到 ESGen 再到 ES-V-E 的复合模拟；槽位字节流的 tiling 与每个字节的唯一归属；读取恰好消耗一个区间 | `ESBytes.bytes_resp_proj`、`ESBytes.bytes_tiling`、`ESBytes.bytes_owned`、`ESBytes.bytes_unread`、`ESBytes.bread_exact` |
| INV50 汇总 | 第 5、6 节 | — |

## 1. INV41：已有定义

| 来源 | 已有 | 缺的 |
| --- | --- | --- |
| `INVChain` | 事件之间的来源、组合、链、终态唯一、观察映射 | 位置与区间；`Causal` 只有定义 |
| `SDGeneric` | 足迹（载体上的谓词）、`Owns`、`StructIntegrity`、`Exclusive`、`WellAnchored` | 足迹没有顺序与覆盖；不是 INV 的事件对应 |
| DA 历史载体 | 消息列表 | 消息之间的字节区间 |

本轮的做法是在 INV 中只定义位置与区间，并给出到 `SDGeneric` 的适配器（`iv_w`、`iv_r`），而不是重写一套与 SD 平行的足迹理论。`tiling_si` 说明区间 tiling 是 SD 结构完整性的一个充分条件，`tiling_anchored` 说明 tiling 的写方锚点互不相同，于是可以直接用 `SDGeneric.owner_unique`。

`tiling_si` 涉及三种不同的关系（INV-VI 中修正，原文写成“读方区间 ⊆ 写方区间”没有区分）：(1) 区间作为列表元素的包含 `forall r, In r rivs -> In r ivs`，这是它的前提，即每个读方区间就是某个写方区间；(2) 字节足迹的集合包含 `forall u, InIv u r -> InIv u w`；(3) 锚点一致且足迹包含，即 SD 的 `Owns`，它的结论 `StructIntegrity` 是每个读方区间都有这样的写方区间。1 ⇒ 3（`INVInterval.member_owns`），3 ⇒ 2，2 不推出 3（`INVInterval.foot_not_owns`），3 不推出 1（`INVInterval.owns_not_member`）。

## 2. INV42–INV43：区间

`Tiling s ivs`：第一个区间从 `s` 开始，每个区间非空，下一个从上一个的结尾开始。在 tiling 中：

- 唯一性：一个位置至多属于一个区间（`tiling_unique`）；
- 覆盖：`[s, tend)` 中每个位置属于某个区间（`tiling_cover`）；
- 两者合起来就是 `INVEvent.Owned`（`tiling_owned`）；
- 顺序：索引小的区间整个在前（`tiling_order`），位置靠前的属于索引不大的区间（`tiling_mono`）。

三者互不蕴含：重叠的区间覆盖但不唯一（`overlap_not_unique`）；不重叠的区间唯一但不覆盖（`disjoint_not_cover`）；覆盖且唯一但顺序颠倒的不是 tiling（`cover_not_tiling`）。

## 3. INV44–INV46：链

**因果。** `INVChain.Causal px py ys`：每个事件晚于它的来源。两段组合需要中间事件只有一个时钟（`causal_comp`）；如果第一段用 `pb` 衡量中间事件，第二段用另一个 `pb'`，两段各自成立而组合不成立（`causal_two_clocks`）。

**至多一次。** INV-IV 只有两层的 `amo_chain2`。`amo_chain`：每层至多一次，则任意有限长度链至多一次。

**终态。** `amo_filter`：只在终态事件上至多一次，则过滤后的事件序列至多一次。`amo_chain_terminal`：每层都这样，链在各层终态事件上至多一次。这正是响应方向的情况：一个请求可以有多个中间响应，但终态事件（最终响应）唯一。

## 4. INV47–INV48：投影与复合

`segs s ls` 是一个拼接中各段的区间；各段非空时它是 tiling（`segs_tiling`），终点是拼接长度（`segs_tend`）；拼接中第 i 段的第 q 个元素在第 i 个区间里（`segs_at`）。把两段并成一个区间后，就无法区分位置来自哪一段（`merge_not_reflect`），所以投影只能保持来源，不能反射来源（与 `INVChain.owned_map_not_reflect` 一致）。

`obsfwdsim_compose`：C 被 B 模拟、B 被 A 模拟，并且两段在 B 上用同一个观察，则 C 被 A 模拟，关系是“存在可达的 b”。`trace_transfer2` 是它与 `INVEvent.trace_transfer` 的组合。

## 5. INV49：在 ES-V-G 上的使用

- `ESBytes.bytes_resp_proj` 是 `obsfwdsim_compose` 的实例：字节层 → ESGen → ES-V-E。
- `ESBytes.bytes_tiling` 用 `segs_tiling`：每个合格写入非空，所以一个槽位的字节流按响应切成 tiling。
- `ESBytes.bytes_owned` 用 `tiling_owned`：字节流中每个位置恰好属于一个已生成的响应。
- `ESBytes.bytes_unread` 与 `ESBytes.bread_exact`：未读字节从读位置那个响应的区间起点开始，一次读取恰好消耗这个区间。

## 6. 蕴含与非蕴含，可信基

| 关系 | 结论 |
| --- | --- |
| 唯一 ⇒ 覆盖 | 不成立（`disjoint_not_cover`） |
| 覆盖 ⇒ 唯一 | 不成立（`overlap_not_unique`） |
| 覆盖且唯一 ⇒ 顺序 | 不成立（`cover_not_tiling`） |
| tiling ⇒ 唯一、覆盖、顺序 | 成立 |
| 读方区间列表的每个元素都是写方区间列表的元素（列表成员包含，不是足迹包含），读方区间不重复，写方是 tiling ⇒ SD 结构完整性（锚点一致且足迹包含）与排他性 | 成立（`tiling_si`） |
| 足迹包含 ⇒ 锚点一致且足迹包含 | 不成立（`foot_not_owns`） |
| 锚点一致且足迹包含 ⇒ 列表成员包含 | 不成立（`owns_not_member`） |
| 各段因果 ⇒ 组合因果 | 只在中间事件共用一个时钟时成立 |
| 各层至多一次 ⇒ 链至多一次 | 成立（`amo_chain`） |
| 一对多层 ⇒ 链至多一次 | 不成立（`INVChain.amo_comp_fails`）；限制到终态后成立（`amo_chain_terminal`） |
| 投影保持来源 ⇒ 投影反射来源 | 不成立（`merge_not_reflect`、`INVChain.owned_map_not_reflect`） |

`INVInterval` 的结论在全局上下文中闭合，没有假设。

跨分支复用接口：区间与 tiling（任何按字节或按位置切分的流）；`tiling_si`（到 SD 的适配）；`amo_chain_terminal`（多阶段响应）；`obsfwdsim_compose`（多层执行模型）。

## 7. 限制

- 区间只在一维位置（自然数）上；多条流需要先按流分开，或用 `tiling_shift` 平移拼接。
- 适配器只覆盖 `SDGeneric` 中与区间对应的部分：足迹是区间时才能用 tiling 推出 SD 的性质。
- 仍然只有安全性；没有反向模拟、双模拟、活性与公平性。
