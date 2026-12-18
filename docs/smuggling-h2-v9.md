# HTTP/2 结构完整性实例（v9，SD65–SD72）

`SDGeneric.StructIntegrity` 没有改动。本阶段先在它下面补了良构层，再给出 HTTP/2 实例。结论先说：

- H2 实例得到的是**单向**结果。`H2Chain` 的每个可达状态都满足结构完整性（`h2_chain_si`）。这个结论来自执行记录 `hreach_inputs` 和 nginx 输入函数的路由性质，**不是**从 `ChainSecure` 的边界分量 `B` 推出来的。
- 它的保证比 H1 实例弱：HTTP/2 帧头里明写了流 id，所以帧层的结构完整性接近协议本身的结构。H2 真正的风险在别处，见第 4 节。

## 1. SD65：上轮的四个问题

| 问题 | 处理 | 定理（`theories/SDGenericWF.v`） |
| --- | --- | --- |
| SD-R26 载体良构 | `StructIntegrity` 不变。另立 `CarrierWF`：写方足迹非空、互不相交，读方足迹非空。`AnchorInFootW`、`AnchorInFootR` 单列，不作强制，因为 H2 的锚点是逻辑标识（流 id），不是载荷单元。投影充分性按实例证明：H1 由 `exec_smuggling_free` 的前提承担，H2 见第 2 节 | `h1_wf`：H1 实例满足以上全部条件，包括锚点属于足迹 |
| SD-R27 身份 | 拆成三个：`UniqueEventId`、`UniqueAnchor`（就是 `WellAnchored`）、`UniqueOccurrence`（`NoDup`），三者两两独立。另外，写方足迹互不相交时，非空读方报文的属主唯一，不需要锚点唯一 | `anchor_occ_not_id`、`id_occ_not_anchor`、`id_anchor_not_occ`、`owner_unique_disjoint` |
| SD-R28 独立性反方向；`h1_offdomain` | 补上 `Complete ⇏ StructIntegrity`。`h1_offdomain` 违反的是写方递增，不是 `DWF`：只要写方递增，通用定义就等于 K3 公式。v8 文档已更正 | `complete_not_si`、`h1_si_formula_incr` |
| SD-R29 `BoundarySecure2` | 审计结论：它只给出两样东西。一是 hop 2 的读位置等于写出字节的终点（`BoundaryHop`），这就是 H1 实例。二是后端正文等于记录中该流 DATA 的拼接，这是内容相等，不是来源。所以 H2 实例不从它出发，而是从 `hreach_inputs` 出发：每条提交都记录了它在运行的哪个前缀上、由哪个流的输入得到 | 第 2、3 节 |

## 2. 载体与投影（SD66–SD68，`theories/SDGenericH2.v`）

**单元**：逻辑锚点 `HStream s`，以及帧位置 `HFrame k`（运行中的第 k 帧）。

| 身份 | 在模型里是什么 | 作用域与唯一性 |
| --- | --- | --- |
| 连接 | 一次运行 | 模型只有一个连接 |
| 流 | `f_sid` | 连接内；`h2_w_ids` 证明写方的流各自唯一 |
| 帧 | 位置 `k` | 运行内 |
| 流内位置 | 该流各帧在运行中的先后 | 由帧位置导出 |
| 请求事件 | `w_id` = 流 id | 连接内一条流一个请求；跨连接要加连接身份（多连接留给后续）。**SD73（SD-R32）**：`h2_w_ids` 只是投影唯一性，部分来自 `nodup` 的构造；协议事件唯一性与投影忠实性分开陈述，见 `smuggling-h3-v10.md` 第 1 节 |

内容不在载体里。两条内容完全相同、身份不同的请求，在 `h2_benign` 里各有各的属主。

**两个投影，来源不同**：
- **写方** `h2_w`：客户端在帧头标为流 `s`、且携带报文部分（HEADERS、CONTINUATION、DATA）的帧。
- **读方** `h2_r`：到提交为止，**改变了读方对流 `s` 的输入状态**的帧（`Enter`）。这个定义只看读方自己的状态，不用流 id。

两者靠一个读方性质连起来：`Routed`，即一帧不改变其他流的输入。`ngx_routed` 对 nginx 的输入函数 `H2Chain.in_frame` 证明了这一点。由此得到 `enter_frame`：进入流 `s` 的帧一定携带报文部分，并且标的是 `s`。

**生命周期（SD68）**：
- 被流拒绝的帧（`ok = false`）只更新同一流的块缓冲，仍然满足 `Routed`；RST_STREAM 等不携带报文的帧不进入任何流。
- 提前结束的提交只用到它之前的前缀。
- 打开、结束、未重置由已有的 `ChainSecure.LifecycleSecure2` 给出。结构完整性不依赖这些条件，也推不出它们。

## 3. 定理（SD70–SD71）

| 定理 | 内容 |
| --- | --- |
| `h2_si` | 任意 `Routed` 读方，只要每条提交的输入非空，就满足 `StructIntegrity` |
| `h2_chain_si` | nginx H2 链（`HReach`）的每个可达状态：存在与 `h_log` 逐条对应的提交表（流、前缀长度、该前缀给出的输入），并且满足 `StructIntegrity`。**SD73（SD-R30）**：这里的前缀是选出来的。带实际提交时刻的版本见 `SDGenericH2T.h2_chain_si_timed` |
| `h2_r_nonempty`、`h2_w_ids` | 读方足迹非空；写方足迹非空、互不相交，事件 id、锚点、出现次数都唯一 |
| `naive_violates` | 一个把 CONTINUATION 交给「上一个 HEADERS 的流」的读方（不满足 `Routed`），在两帧上就违反完整性 |
| `h2_benign` | **读取器级见证**（SD-R33）：两条交错的流内容相同、按相反顺序提交、足迹不连续，仍满足完整性；属主不同。它不说明完整的 H2 链能走到这个场景；执行级见证见 `SDGenericH2T.h2_reach_witness` |

正常拒绝（少提交）、重排由 `SDGeneric.si_sublist`、`si_perm` 覆盖。

## 4. 与已有定理的关系（SD69）

| 模块 | 关系 |
| --- | --- |
| `H2Wire`（`frames_limit_irrelevant` 等） | **未连接**。本实例的单元是已解析的帧，默认「解析出的帧就是客户端发出的帧」。字节到帧这一层是 H2 实例的下一个义务 |
| `H2Glue`（`in_run_ok_hst`） | **独立**。HPACK 状态是连接级的，一条流的头部解码结果依赖其他流的帧。这是语义层的跨流耦合，结构完整性管不到 |
| `H2Chain.hreach_inputs` | **已证蕴含**：加上 `ngx_routed`，推出 `h2_chain_si` |
| `XSpec.h2_xsecure` | **独立**：它在请求层说「不同提交来自不同流」（对应 `Exclusive`），不涉及帧 |
| `CrossOrigin` | **独立**：说的是来源记录 |
| `ChainSecure.BoundarySecure2` | **不推出** H2 实例（内容相等不等于来源）。它的 hop 2 部分就是 H1 实例 |
| `ChainSecure.LifecycleSecure2` | **独立**，见第 2 节 |

## 5. v9 基线（SD72）

**冻结**：`SDGenericWF.CarrierWF`、`SDGenericH2.h2_w`、`SDGenericH2.h2_r` 已加入快照，旧哈希不变。

| 来源 | H1 实例 | H2 实例 |
| --- | --- | --- |
| 协议模型提供 | 边界可能漂移，K3 是实质性结论（`exec_smuggling_free`） | 按流 id 路由（`ngx_routed`）；提交与运行前缀对应（`hreach_inputs`） |
| 观察映射提供 | 区间投影；满足全部良构条件（`h1_wf`） | 写方取帧标签，读方取状态变化；锚点是逻辑的 |
| 未验证的假设 | A1；读方契约 `MsgFaithful` 等 | 解析出的帧就是发出的帧（H2Wire 层未连接）；nginx 的 C 代码与 `in_frame`、`H2State` 模型一致；HPACK 解码器是 `Hpack.hdecode_st`（A7） |
| 已知局限 | — | **SD73 修订（SD-R31）**：当前证明覆盖的是由流输入状态变化定义的足迹。这个足迹能否充分代表完整的消息来源，仍是观察模型的可信假设。原文「只会少算、不会漏掉违反」超出了已证结论，已删去。`SDGenericH2T.enter_undercount` 给出一帧标为该流、却不在读方足迹里的例子 |

**结论**：H2 实例成立，但只是单向结果，且保证有限。H2 相关的走私风险主要在三处：协议转换后的 hop 2（已由 H1 实例与 INT 覆盖）、HPACK 的跨流语义耦合、字节到帧的解析。下一步（H3 或跨协议转换）应优先处理后两处。
