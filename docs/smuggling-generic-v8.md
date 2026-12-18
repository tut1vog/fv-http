# 协议无关的请求结构完整性（v8，SD57–SD64）

目标：给出一个不依赖 HTTP/1.1 字节区间的结构安全规范，并让 v7 的 K3（`SDSpec.SmugglingFree`）成为它的严格实例。本阶段冻结 v7 的 K3、已有 H1 定理与 INT 的证明目标，没有修改它们。

## 1. 已有抽象审查（SD57）

| 抽象 | 说的是什么 | 能否直接当作通用结构规范 |
| --- | --- | --- |
| `CompSpec.lreq` / `Boundary` | 每个逻辑请求有身份、来源、在载体上的**终点**和含义 | 不能：终点是一维位置，默认报文占连续区间。身份词汇 `rid`、`IdPreserving` 可以复用 |
| `XSpec.XSecure` | 后端每个提交都是前端某个不同单元的像（经关系 `R`） | 不能：比较的是请求单元，看不到一个单元内部吃了谁的字节。它的单射部分对应下文的 `Exclusive` |
| `CrossOrigin` | 来源记录经提交列表对齐 | 不能：说的是来源，不是结构 |
| `SDExecution` | 上下游事件、`KMsg`/`KData` 来源角色（K2 的基础） | 不能：要求观察到「角色」，这比观察单元归属更强（A1 落在角色上） |
| `ChainSecure` 的 `B`（`BoundaryHop`） | H1/H2/H3 各自的边界条件 | 是本规范在各协议上的具体形态。H2/H3 实例应当证明 `B ⇒ StructIntegrity`（第 5 节） |

结论：没有一个已有抽象用「单元足迹」描述报文，所以需要新定义。新定义复用 `CompSpec` 的身份概念，不复制别的模型。

## 2. 定义（SD58–SD60，`theories/SDGeneric.v`）

- **载体**：任意单元类型 `U`。H1 是连接上的字节偏移；多路复用协议可以是（连接，流，偏移）或帧位置。
- **写方声明** `wmsg`：事件身份 `w_id`、锚点 `w_anchor`（报文从哪个单元开始）、足迹 `w_foot : U → Prop`（属于它的单元）。足迹不必连续。
- **读方报文** `rmsg`：锚点和足迹，在同一载体上。不属于任何足迹的单元（帧头、控制帧、填充）读方可以消耗，但不能归入报文。

```
Owns m w            := anchor(m) = anchor(w) ∧ foot(m) ⊆ foot(w)
StructIntegrity W M := ∀ m ∈ M, ∃ w ∈ W, Owns m w
```

**职责划分**：写方负责声明 `W`，读方负责给出 `M`，完整性是两者之间的关系。合法的语义改写（改头部、协议转换）不在本关系里，由下一跳另行声明 `W`。

**身份（SD59）**：
- 事件身份就是 `w_id`。
- 连接身份、流身份是单元的投影（`OnPart`）。
- 语义内容不在载体里，所以完整性与内容无关。

两条相关定理：
- `owner_unique`：写方锚点互不相同时，读方报文的属主唯一，事件身份因此有定义。
- `owned_part`：读方报文不会离开属主所在的连接或流。

## 3. H1 实例与保守扩展（SD61–SD62，`theories/SDGenericH1.v`）

H1 实例：写方报文 `i` 是 `[prev cs i, cs_i)`，读方报文 `j` 是 `[ms ce j, me_j)`。

| 定理 | 内容 |
| --- | --- |
| `h1_si_formula` | 读方报文非空时，`StructIntegrity` ⟺ K3 公式（`∃i, ms ce j = prev cs i ∧ me_j ≤ cs_i`） |
| `h1_conservative` | 在 `UWF ∧ DWF ∧ InRange` 上，`StructIntegrity (h1_w cs) (h1_r ce me) ⟺ SDSpec.SmugglingFree cs ce me` |
| `h1_offdomain` | 共同良构域之外两者不同。**SD65 更正**：见证的写方终点 `[5;3]` 不递增，违反的是 `UWF`。`SDGenericWF.h1_si_formula_incr` 证明只要写方终点递增，通用定义就等于 K3 公式，对读方没有要求；所以差异来自写方良构性，不来自 `DWF` |

通用定义里没有 K3。等价只用到一个事实：非空区间 `[a,b) ⊆ [a,c)` 当且仅当 `b ≤ c`。**SD65 更正**：原文说域外多出来的条件是 `DWF` 里的「报文非空」，这不对。读方报文为空时，写方递增已经保证 K3 公式成立，所以通用定义与 K3 公式之间只差写方递增；`DWF` 只在把 K3 公式换回 `SDSpec.SmugglingFree`（`smuggling_free_iff`）时用到。

## 4. 非空性与独立性（SD63）

| 性质 | 定理 |
| --- | --- |
| 正常拒绝（读方少提交）不违反 | `si_sublist` |
| 提前关闭（最后一条被截短）不违反 | `si_shrink` |
| 合法重排（多路复用下的完成顺序）不违反 | `si_perm`，`si_interleaved` 第一部分 |
| 跨报文与中途起读是违反 | `si_straddle_fails`、`si_midstart_fails`、`si_interleaved` 第二部分（吃进另一流的帧） |
| 与排他性（重试/镜像）独立 | `si_not_exclusive`、`exclusive_not_si` |
| 与完整性（每条都被读到）独立 | `si_not_complete`；反方向 `SDGenericWF.complete_not_si`（SD65 补齐） |
| 能表达不连续的足迹 | `si_interleaved` |

## 5. v8 基线（SD64）

**冻结**：`SDGeneric.StructIntegrity` 已加入 `docs/smuggling-candidates-frozen.txt`；`SDSpec.SmugglingFree` 的哈希不变。

**可信假设**：
- A1 的推广：写方的声明 `W`（锚点、足迹）就是写方意图。
- 单元可观察：读方报文的足迹能落到载体单元上。
- 每个协议的足迹模型由人建模（L1–L2）。

**H2/H3 实例化义务**（本阶段不做）：
1. 载体：`U = (连接, 流, 帧内偏移)`。写方的 HEADERS 起点作锚点，HEADERS/CONTINUATION/DATA 的负载作足迹；H3 用 QUIC 流偏移。
2. `WellAnchored`：同一连接内流 id 不重复。
3. 从 `ChainSecure` 的 `B` 推出 `StructIntegrity`：H2 要求后端正文恰为该流的 DATA，H3 要求提交的字节恰为该流的字节。
4. 协议转换（H2→H1 等）：每一跳单独套用本规范，中间方作为下一跳的写方。组合需要身份映射保持（`CompSpec.IdPreserving`），留给 SD81 起的阶段。
5. 对每个实例重复第 3 节：在该协议的良构域上给出与已有边界定理的等价或单向蕴含，并写明多出或缺少的条件。
