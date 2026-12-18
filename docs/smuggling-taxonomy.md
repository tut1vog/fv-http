# SD04：请求走私相关概念的分类

本文给出八个概念的数学定义或候选定义，并说明它们之间的区别是由哪条已证定理支撑的。凡是不能严格形式化的地方，写明缺的是哪一块语义基础，不强行定义。

形式化都在 `theories/SDExecution.v`、`theories/SDCorrespondence.v`，关系证明在 `theories/SDRelations.v`、`theories/SDSanity.v`。

## 0. 三层对象

概念的区别首先是**对象**的区别。混用对象是现有讨论里大多数含混的来源。

| 层 | 对象 | 例子 |
| --- | --- | --- |
| 解析器对 | 两个解析函数在**一个输入**上的行为 | 解析差异、接受差异、边界差异 |
| 执行 | 一条**轨迹**：接受、授权转发、拒绝、提交、关闭的事件序列，带身份与来源 | 失步、请求对应、请求完整性、请求走私 |
| 系统与外部策略 | 轨迹的**集合**，以及系统之外的安全策略 | 「系统不走私」、安全影响 |

解析差异是解析器对的性质，走私是执行的性质，安全影响是执行与外部策略的关系。三者不能互相定义。

## 1. Parsing Discrepancy（解析差异）

**定义**（`SDCorrespondence.ParseDisc`）。解析器 `p : list A → option (Q × ℕ)` 返回读到的请求与消耗的长度，或拒绝。

```
ParseDisc p₁ p₂ x  :=  p₁ x ≠ p₂ x
```

**要点。** 只说两个解析器在一个输入上给出不同结果，不涉及任何执行、转发或后果。

## 2. Acceptance Discrepancy（接受差异）

**定义**（`AcceptDisc`）。一方接受、另一方拒绝：

```
AcceptDisc p₁ p₂ x  :=  (p₁ x ≠ None ∧ p₂ x = None) ∨ (p₁ x = None ∧ p₂ x ≠ None)
```

**已证。** `accept_disc_parse`：接受差异是解析差异。`boundary_disc_not_accept`：边界差异与接受差异互斥（边界差异要求两边都接受）。

## 3. Boundary Discrepancy（边界差异）

**定义**（`BoundaryDisc`）。两边都接受，消耗的长度不同：

```
BoundaryDisc p₁ p₂ x  :=  ∃ q₁ n₁ q₂ n₂, p₁ x = Some (q₁, n₁) ∧ p₂ x = Some (q₂, n₂) ∧ n₁ ≠ n₂
```

**已证。** `boundary_disc_parse`：边界差异是解析差异。`parse_disc_not_boundary`：反之不成立——两边消耗相同、读出不同请求，是解析差异但不是边界差异，也不是接受差异。

**区别于「消息划分一致性」。** 边界差异是单个输入上的；一跳上**整条连接**的划分是否一致是执行层的 `CBoundary`（第 4 节）。从「解析器对无边界差异」推出「连接上划分一致」还需要读取的稳定性（`CompTrace.accept_stable`）和忠实性（`CompTrace.faithful_tr`），这条已由 `CompTrace.trace_safe` 证明，不在 SD 中重复。

## 4. Desynchronization（失步）

**定义**（字节载体实例，`SDCorrespondence.Desync`）。发送方写入的结束偏移为 `cs`（严格递增），接收方提交的结束偏移为 `es`：

```
Desync cs es  :=  ∃ j < |es|, es[j] ≠ cs[j]
```

即：第 j 次提交后，接收方不站在第 j 个写入的末尾（或根本没有第 j 个写入）。这是**执行状态之间的对应**被破坏，即 `CompTrace.Inv` 的位置子句与 `ChainSecure.BoundaryHop` 的否定。

**已证。**
- `not_desync_iff_boundary`：`¬Desync ↔ CBoundary`，其中 `CBoundary` 就是 `CompSpec.Boundary` 在结束偏移上的形式。状态形式与列表形式的边界条件是同一个条件。
- `no_desync_provenance`：没有失步，则每个提交恰好以消息身份实现自己的写入（`csingle`）。
- `desync_without_smuggling`：反之不成立。接收方读了半个写入就停下（拒绝剩余部分或关闭），处于失步，但它唯一的提交来源完全正确。
- `split_write_smuggles`：接收方把一个写入拆成两次提交，第二次以 `KData` 角色取用了写入 0 的数据。

**结论。** 在 HTTP/1.1 字节载体上：走私 ⟹ 失步，失步 ⇏ 走私。失步与走私不等价。（**SD09 修订：** 以上两个定理只涉及字节区间来源 `csingle`。完整 `ProvFree` 上的同一结论见 `SDCarrier.h1_smuggle_desync`、`h1_desync_provfree`；精确的刻画见 `h1_provfree_iff`：`ProvFree` 等价于「除最后一次提交可以提前结束外没有失步」。）

**没有协议无关定义的部分。** HTTP/2、HTTP/3 中请求由流与帧界定，「站在写入末尾」没有对应的状态；多路复用下失步要换成流状态之间的对应（`ChainSecure2` 的 `L` 分量：流被打开并结束、未被半关闭或重置）。SD 没有给出一个覆盖两者的失步定义，缺的语义基础是：一个协议无关的「连接状态」抽象，能同时表达字节位置与流状态。这一项留作开放问题。

## 5. Request Integrity（请求完整性）

**定义**（`SDCorrespondence.Integrity`）。在声明的转换策略 `P` 下：

```
SemConsistent P tr  :=  ∀ j d i, commits(tr)[j] = d → (i, KMsg) ∈ d_src d →
                         ∃ u ∈ accepted tr, u_id u = i ∧ p_rel P (u_sem u) (d_sem d)
OriginConsistent tr :=  接收方记录的来源（若有）等于它所实现请求的来源
Integrity P tr      :=  SemConsistent P tr ∧ OriginConsistent tr
```

**要点。** 完整性比较的是**内容**，前提是对应关系已经给定（谁对应谁由来源给出）。字段改写错了、Host 被换了，是完整性错误，不是走私：`SDSanity.rewrite_needs_policy` 中同一条执行在相等策略下违反完整性而满足走私定义。

## 6. Request Correspondence（请求对应）

**定义**（`SDCorrespondence`）。来源 `d_src` 在提交与已接受请求之间诱导一个关系。逐条性质：

| 性质 | Rocq | 是否受策略控制 |
| --- | --- | --- |
| 全性 Totality | `Totality` | 否（但自发请求 `p_self` 由策略声明） |
| 纯性 Purity | `Purity` | 否 |
| 函数性 Functionality | `Functionality` | 是（`p_fanin`：声明的合并） |
| 单射性 Injectivity | `Injectivity` | 是（`p_fanout`：重试、镜像） |
| 来源已被接受 | `SourceAccepted` | 否 |
| 来源一致 Provenance consistency | `OriginConsistent` | 否 |
| 语义一致 Semantic consistency | `SemConsistent` | 关系 `p_rel` 由策略给出 |
| 顺序保持 Order preservation | `OrderPres` | 是（`p_order`） |
| 因果性 Causality | `Causality` | 否 |

`CorrLegal P tr := ProvFree P tr ∧ Integrity P tr`。

**一对一假设。** `one_to_one rel` 是所有受控性质都开启的策略。它误判合法重试（`SDSanity.retry_policy_dependent`）、合法的多路复用重排（`h2_order_policy_dependent`）、中间件自发请求（`s_health_ok`）。所以单射、函数性、顺序保持只属于受限的转发策略，不属于通用定义。

## 7. Request Smuggling（请求走私）

**候选定义**（`SDCorrespondence.ProvFree`，路线 C，见 SD05）（**SD09 修订：** 作为漏洞类别过宽，因为它包含策略违反。第二阶段的类别候选是 `SDLayers.StructViolation`，见 `smuggling-definition-v2.md`）：

```
ProvFree P tr := Totality ∧ Purity ∧ Functionality ∧ Injectivity ∧ SourceAccepted ∧ OrderPres ∧ Causality
```

不含语义一致与来源标签一致——它们属于完整性。直观地说：**接收方提交了一个请求，而它在这次执行中没有一个合法的、经授权的上游请求作为其消息来源**；或者它把某个上游请求的数据当成了自己的消息结构（`KData`）。

**作为概念边界。** 走私是一个**执行**的性质（存在违反的轨迹），「系统不走私」是系统全称性质（`SDExecution.SysSat`），并且是参数化的（`SDRelations.SmugglingFree Sys P Obs`）。

**已证的边界。**
- 不是空的：`SDSanity.smuggle_any_policy`（任何策略下都违反）；`provfree_nonvacuous`（有提交的执行在任何策略下都满足）。
- 安全性质（safety）：`provfree_prefix`（在良构轨迹上前缀封闭）。
- 不被生命周期误判：`provfree_upstream`（追加接受、授权、拒绝、关闭事件不会引入违反）。
- 依赖策略：`no_policy_independent_definition`。
- 依赖观察：`no_content_definition`。

## 8. Security Impact（安全影响）

**不能在本模型内严格定义。** 安全影响是走私执行与**外部**安全策略（访问控制、缓存一致性、会话隔离、WAF 规则）之间的关系。最小的候选形式是

```
Impact Pol tr  :=  ¬ProvFree P tr ∧ ¬Pol tr
```

其中 `Pol : trace → Prop` 是外部策略。但 `Pol` 需要知道：被走私的请求以谁的权限执行、它的响应交给了谁（响应队列）、哪些状态被它改变（缓存、会话）。本模型没有响应、没有权限主体、没有后端状态，所以这里**不给出定义**。缺的语义基础是：

1. 响应与请求的配对（响应队列），用于描述响应投毒、响应错配；
2. 权限主体与授权决策，用于描述「绕过前端访问控制」；
3. 后端与缓存的状态，用于描述缓存投毒。

仓库里已有的 WAF 不绕过、缓存键定理（`Waf.v`、`CacheKey.v`）是具体策略的实例，可以作为日后定义 `Pol` 的起点。

**唯一可以确定的是：** 走私与影响互相独立。走私不必有影响（被走私的请求是一个无害的 GET），有影响不必是走私（完整性错误也能绕过访问控制，例如 Host 被改写，`SDSanity.rewrite_needs_policy` 的执行在相等策略下就是这样一个「无走私、有完整性错误」的执行）。这一独立性需要 `Pol` 才能严格陈述，当前只记录为论证，不算已证明。

## 9. 关系总图

```
          解析器对层                         执行层                          外部
  BoundaryDisc ⟹ ParseDisc        Desync ⟸ ¬ProvFree（仅 H1 字节载体）     Impact
  AcceptDisc   ⟹ ParseDisc        Desync ⇏ ¬ProvFree                    （未定义）
  ParseDisc ⇏ BoundaryDisc         ProvFree ⫫ Integrity（互相独立）
                                   ProvFree ⫫ PrefixFree（互相独立）
                                   位置来源下：SemConsistent ⟺ PrefixFree
```

每一条箭头的 Rocq 名字见 `docs/smuggling-definition.md` 的关系矩阵。
