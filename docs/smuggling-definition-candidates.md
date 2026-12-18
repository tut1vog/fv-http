# SD05：候选定义的比较

本阶段保留三条定义路线，不提前定出唯一答案。三条路线都已在 Rocq 中写成定义，评价中凡是「是/否」的结论都尽量给出证明它的定理；没有定理的地方标为「论证」。

## 三条路线

### A. 请求序列前缀（`SDCorrespondence.PrefixFree`）

```
PrefixFree P tr := prefix_by (λ d u, p_rel P (u_sem u) (d_sem d)) (commits tr) (forwarded tr)
```

接收方的提交，按位置、在声明的转换下，是授权转发序列的前缀。这是 `Refine.NoSmuggle` 的抽象形态：`SDRelations.refine_nosmuggle_encoded` 证明 `NoSmuggle F be` 恰是 `PrefixFree (one_to_one eq)` 在「位置即来源」编码 `encode` 下的实例。

### B. 消息边界完整性（`SDCorrespondence.CBoundary` / `Desync`）

```
CBoundary cs es := prefix_by eq es cs        （每次提交结束于对应写入的结束偏移）
Desync cs es    := ∃ j < |es|, es[j] ≠ cs[j]
```

这是 `CompSpec.Boundary`、`Security.BoundaryI`、`ChainSecure.BoundaryHop` 的形态。

### C. 请求事件对应与来源完整性（`SDCorrespondence.ProvFree`）

```
ProvFree P tr := Totality ∧ Purity ∧ Functionality ∧ Injectivity ∧ SourceAccepted ∧ OrderPres ∧ Causality
```

每个提交都必须有一个合法的、经授权、在提交之前被授权的上游请求作为其**消息**来源，不能取用上游请求的**数据**作为消息结构；单射、函数性、顺序由策略打开或关闭。参数化形式 `SDRelations.SmugglingFree Sys P Obs`。

## 评价

| 维度 | A 前缀 | B 边界 | C 对应与来源 |
| --- | --- | --- | --- |
| 协议无关 | **部分**。不依赖编码，但「位置即对应」只在单连接顺序协议上成立；多路复用下合法执行被判违反（`provfree_not_prefix_h2`）。 | **否**。偏移只在字节（或帧）载体上有意义；HTTP/2、HTTP/3 的流内边界由帧层给出，条件几乎平凡。 | **是**。来源是轨迹的一部分，H1 由字节区间算出（`csrc`），H2/H3 由流号给出；`s_h2_ok` 是跨协议的例子。 |
| 实现无关 | 是 | 是 | 是 |
| 多跳组合 | **部分**。前缀关系可以沿跳传递（`ChainTrace.chain_trace_safe` 就是这样组合的），但每跳必须是一对一。 | **否**（单跳性质）。两跳各自成立（`BoundaryI`）不说明端到端的对应。 | **部分**。来源可以沿跳复合（`CompSpec.id_preserving_compose` 是身份版本），但 SD 尚未证明 `ProvFree` 的组合定理：这是开放问题 O3。 |
| 允许合法转换 | 是（经 `p_rel`），但不允许改变条数与顺序（`provfree_not_prefix_retry`）。 | 不涉及内容，平凡允许；但不允许帧化方式改变（跨协议时无定义）。 | 是：改写（`s_rewrite_ok`）、跨协议（`s_h2_ok`）、重试（`s_retry_ok`）、自发请求（`s_health_ok`），都由策略声明。 |
| 允许拒绝与关闭 | 是（前缀允许提前停止）。 | **否**。半途停止是失步（`desync_without_smuggling`）。 | 是：`provfree_upstream`、`s_close_ok`、`s_refuse_ok`、`s_unread_ok`。 |
| 语义精确（是否混入其他完整性错误） | **否**。内容不一致（完整性）与多出请求（走私）都表现为前缀关系失败，无法区分。 | 是（只看边界）。但它把「失步而无走私」也判为违反，精确性在另一个方向上不足。 | 对内容完整性是：完整性单独为 `Integrity`，`integrity_provfree_independent` 证明两者互相独立。**SD09 修订：** 但它混入了策略违反（重复、重排），见 `SDLayers.classify_duplicate`、`classify_reorder`。 |
| 非循环 | 是（只用提交与转发两张列表）。 | 是（只用偏移）。 | 是，前提是来源 `d_src` 由执行计算而不是由「是否走私」定义。H1 实例 `csrc` 只用字节区间；这一点需要每个实例单独满足，是对实例的义务。 |
| 可观察性 | 是：只用内容与顺序。 | 是：只用偏移。 | **否**：`no_content_definition` 证明，只看事件顺序、来源标签和内容的观察者无法判定它；需要模型提供来源。 |

## 三者的已证关系

| 关系 | 结论 | Rocq |
| --- | --- | --- |
| A ⟹ C | 否 | `prefix_not_provfree`（内容相同的两条请求掩盖一个 `KData` 提交） |
| C ⟹ A | 否 | `provfree_not_prefix_retry`、`provfree_not_prefix_h2` |
| A ⟺ C 的语义部分 | 在位置来源下等价 | `positional_sem_iff_prefix`（`Positional` 前提下 `SemConsistent ↔ PrefixFree`） |
| B ⟹ C 的来源部分（H1 载体） | 是 | `no_desync_provenance`（无失步 ⟹ 每个提交恰好以 `KMsg` 实现自己的写入：全性、纯性、函数性、单射性、顺序；授权与因果由「写入即已授权转发」给出，载体模型里没有单独陈述） |
| C ⟹ B（H1 载体） | 否 | `desync_without_smuggling` |
| B 的两种形式 | 等价 | `not_desync_iff_boundary` |

## 取舍

- **A** 是现有定理的形状，易于观察、易于对实现证明；它把完整性和走私合在一起，且只适用于一对一、保序的转发。作为「可证明的充分条件」保留，不作为定义。
- **B** 是 HTTP/1.1 上走私的必要条件（`no_desync_provenance` 的逆否），也是 H1 上最便宜的检查。作为协议实例层的工具保留，不作为协议无关定义。
- **C** 是唯一满足协议无关、转换感知、生命周期感知三项的路线（**SD09 修订：** 原文还列了「语义精确」，删去，理由见上表），代价是可观察性：它需要模型给出来源，而且其判定依赖策略（`no_policy_independent_definition`）。作为第一版的工作定义，以参数化族 `SmugglingFree Sys P Obs` 的形式保留。

这三条都还是候选。SD08 的结论是 C 作为工作定义，A、B 分别作为它在附加前提下的充分条件与 H1 必要条件。
