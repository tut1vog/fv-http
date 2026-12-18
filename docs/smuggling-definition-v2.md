# SD16：请求走私的形式化定义——基线 v2

第二阶段（SD09–SD16）回应第一版评审的 SD-R1 到 SD-R4。第一版的定义与定理一律保留、不改语义；新增的定义和关系定理放在新文件里。第一版文档中的过度陈述已在原处标注，逐条核对见 [`smuggling-claim-audit.md`](smuggling-claim-audit.md)。

| 任务 | 交付 |
| --- | --- |
| SD09 陈述核对 | [`smuggling-claim-audit.md`](smuggling-claim-audit.md)；第一版三份文档中的「SD09 修订」标注 |
| SD10 性质分解 | `theories/SDLayers.v`（`provfree_decompose`、`corrlegal_decompose`、`layers_independent`） |
| SD11 正常行为分类 | `theories/SDLayers.v`（`StructViolation`、`classify_*`、`struct_policy_free`、`no_content_struct`） |
| SD12 良构分层 | `theories/SDLayers.v`（`StructWF`、`LifecycleWF`、`wf_not_circular`、`provfree_not_lifecycle`、`benign_lifecycle`） |
| SD13 来源可信性 | `theories/SDCarrier.v`（派生来源 `csrc_list`、`ctrace`）、`theories/SDH1.v`（`closing_read_inadequate`） |
| SD14 H1 载体接入 | `theories/SDH1.v`（`RunRec`、`runrec_inv`、`h1_run_provfree_open`、`h1_run_provfree_closed`） |
| SD15 失步关系 | `theories/SDCarrier.v`（`h1_provfree_iff`、`h1_struct_iff`、`h1_smuggle_desync`、`h1_desync_provfree`、`almost_desync_last`） |
| SD16 基线 v2 | 本文 |

检查：`scripts/check-sd.sh` 对 `theories/SD*.v` 中全部 151 条 `Theorem`、`Lemma`、`Corollary` 运行 `Print Assumptions`，全部「Closed under the global context」。

## 1. 定义的层次

```
结构良构 StructWF        生命周期 LifecycleWF          （轨迹的良构，不是安全性质）
          │
   执行与来源语义（声明 / 派生 / 已验证来源，§3）
          │
 ┌────────┼──────────────┬───────────────┬────────────────┐
来源完整性  消息结构完整性   策略合规           内容完整性        来源标签一致
SourceIntegrity StructIntegrity PolicyCompliance ContentIntegrity LabelConsistency
 └────────┴──────┬───────┘                │                │
         ProvFree（综合来源完整性）          │                │
                 └─────────────┬──────────┴────────────────┘
                         CorrLegal（综合转发安全性质）
```

| 第一版分量 | 层 | 是否带策略参数 |
| --- | --- | --- |
| `Totality` | 来源完整性 | 是（`p_self`） |
| `SourceAccepted` | 来源完整性 | 否 |
| `Causality` | 来源完整性（因果授权） | 否 |
| `Purity` | **消息结构完整性** | 否 |
| `Functionality` | 策略合规（限于 `KMsg` 来源：`FunctionalityMsg`） | 是 |
| `Injectivity` | 策略合规（`InjectivityMsg`） | 是 |
| `OrderPres` | 策略合规（`OrderMsg`） | 是 |
| `SemConsistent` | 内容完整性 | 是（`p_rel`） |
| `OriginConsistent` | 来源标签一致 | 否 |

**已证明：**

- `provfree_decompose`：在 `StructWF` 下，`ProvFree P = SourceIntegrity P ∧ StructIntegrity ∧ PolicyCompliance P`。策略层必须限于 `KMsg` 来源：第一版的 `Injectivity` 把 `KData` 来源也算作一次使用，于是一个结构违反同时表现为策略违反。限定之后三层才互相独立（`layers_independent`）。前提 `StructWF` 是必需的：来源列表里重复出现同一项时，`Functionality`（按长度计）与 `FunctionalityMsg`（按身份计）不同。
- `corrlegal_decompose`：`CorrLegal` 是五层的合取。

## 2. 漏洞类别的候选

```
StructViolation tr := ∃ j d i, commits(tr)[j] = d ∧ (i, KData) ∈ d_src d
```

接收方提交的某个请求，把某个上游请求的**数据**当成了自己的**消息结构**。这正是审查意见中「消息来源纯性违反」一行。

> **SD17 修订**（[`smuggling-claim-audit-v2.md`](smuggling-claim-audit-v2.md) B8）：`KData` 由 `role_of` 决定，即提交起点是否等于写入起点。这是区间起点的判断，不是消息语法角色的判断；`SDSyntax.role_of_not_syntactic` 证明两者在两个方向上都不一致。准确的读法是「某次提交的区间与某个写入重叠，但不从该写入的起点开始」。

**分类边界（SD11，均已证明）：**

| 执行 | 结构 | 来源 | 策略 | 定理 |
| --- | --- | --- | --- | --- |
| 未授权的重复提交（一对一策略下） | ✓ | ✓ | ✗ | `classify_duplicate` |
| 未授权的重排（保序策略下） | ✓ | ✓ | ✗ | `classify_reorder` |
| 未声明的内部请求 | ✓ | ✗ | ✓ | `classify_internal` |
| 提交了从未授权转发的请求 | ✓ | ✗ | ✓ | `classify_unauthorized` |
| 拒绝、提前关闭 | ✓ | ✓ | ✓ | `classify_benign` |
| 以上游请求的数据作为消息（走私） | **✗** | ✓ | ✓ | `classify_smuggle` |

**性质：**

- **不带策略参数**。`StructViolation` 的类型里没有策略；`struct_policy_free`：结构违反在任何策略下都违反 `ProvFree`。所以第一版的 `no_policy_independent_definition` 不适用于它。该定理只说明 `ProvFree` 这一族依赖策略，并不说明所有走私定义都依赖策略（SD09 A2、A3）。
- **仍依赖观察语义**。`no_content_struct`：只看事件顺序、来源标签和内容的观察者无法判定它。
- **不遗漏（只在 H1 载体上）**。`h1_struct_iff`：在 H1 字节载体的派生轨迹上，`StructIntegrity` 与完整的 `ProvFree` 等价。也就是说，在这个执行域里，`ProvFree` 的每一个违反都是结构违反，`StructViolation` 不会漏掉任何一个。在多路复用协议上，这一点**尚未证明**。
  > **SD17 修订**（B2、B11）：这里的「不遗漏」只相对 `ProvFree P_h1`，且只在规范化的 `ctrace` 上。相对独立参照 `RefOK`，它会漏掉同一写入内的头部边界分歧（`SDSyntax.interval_misses_data_as_struct`），完整性恰好需要 `HeadAgree`（`headagree_iff`、`struct_ref_agree`）。
- **不误收（只在已枚举的场景上）**。上表的重复、重排、内部请求、未授权提交都不是结构违反。这是在具体场景上验证的，不是关于所有执行的全称定理。

本阶段把 `StructViolation` 定为**漏洞类别的工作候选**，`ProvFree` 定为**综合来源完整性性质**，`CorrLegal` 定为**综合转发安全性质**。

## 3. 来源的三个层次（SD13）

| 层 | 含义 | 本仓库中的对象 |
| --- | --- | --- |
| 声明来源 | 轨迹中由外部给出的 `d_src` | `SDExecution.dreq` 的字段；`SDSanity` 的场景 |
| 派生来源 | 由执行语义计算出的来源 | `SDCarrier.csrc_list`：从写入与提交的偏移计算；`ctrace` 把它接成轨迹（`ctrace_provenance`：轨迹的来源就是派生来源） |
| 已验证来源 | 证明了与执行语义一致的来源 | `SDH1.RunRec`：从 `CompTrace` 的一次运行中记录每次提交后的位置；`runrec_inv` 证明记录与写入边界一致（最后一次关闭读取除外） |

对声明来源证明的安全性质，只说明「给定的记录满足性质」。只有派生来源或已验证来源能把结论推到执行上。

**派生来源的可信条件（已证明的边界）：**

- 连接保持打开时，派生来源可信：`h1_run_provfree_open`。忠实且稳定的读取器，在任一可达的打开状态上，其运行的派生轨迹满足 `ProvFree P_h1`。
- 关闭读取时不可信：`closing_read_inadequate`。`faithful_tr` 允许读取器越过自己的写入多消耗一些字节然后关闭，这些字节被丢弃。按消耗区间派生的来源把下一个写入计为 `KData`，于是派生轨迹违反 `ProvFree`，而 `CompTrace.Inv` 仍然成立。**消耗区间是消息来源的过近似**。要让关闭读取也可信，读取器需要分别报告消息结束位置与消耗结束位置。这一点留作开放问题 O9。

> **SD17 修订**（B5、B6）：O9 已解决。`SDMsg.h1_exec_msg_provfree`：在 `MsgFaithful`、`MsgStable` 下，按消息结束位置派生的轨迹对每个执行（含关闭读取）满足 `ProvFree P_h1`。`RunRec` 的覆盖（`reach_runrec`）与唯一性（`runrec_unique` 在忠实且稳定时成立，`runrec_not_unique` 说明一般不成立）也已补上。

## 4. 九个问题（相对第一版的变化）

**4.1 走私属于哪一种安全性质的违反？** 消息结构完整性（`Purity`）的违反。来源完整性与策略合规的违反同样是转发安全问题，但不属于这个类别（§2 的表）。第一版的回答是「`ProvFree` 的违反」，已修订（SD09 A1）。

**4.2 走私与失步是否等价？** 不等价，现在在完整定义上证明了。在 H1 字节载体的派生轨迹上：

- `h1_smuggle_desync`：`Incr cs → ¬ProvFree P_h1 (ctrace cs es) → Desync cs es`（走私 ⟹ 失步）；
- `h1_desync_provfree`：存在满足 `Incr`、`Within`、`Desync` 且满足完整 `ProvFree` 的执行（失步 ⇏ 走私）；
- `h1_provfree_iff`：在 `Incr cs`、`Incr es`、`Within` 下，`ProvFree ⟺ AlmostBoundary`，即「除最后一次提交可以提前结束外没有失步」；
- `almost_desync_last`：没有走私的失步，恰好是最后一次提交提前结束。

这些结论的执行域是 `ctrace`：先列出全部写入，再列出全部提交。它是真实运行的一种线性化。`SDH1` 证明了 `CompTrace` 的打开状态满足同一结论，但 `ctrace` 中事件的先后与真实运行中的交错并不相同，这一点只影响 `Causality` 的读法（因为提交只消耗已写入的字节，所以对应的写入一定先于提交），没有单独形式化。

> **SD17 修订**（B1、B7）：已形式化。`SDObs.obs_normal_iff`：对 `CompTrace` 的每个执行（任意读取器），真实交错的轨迹与 `ctrace` 的 `ProvFree P_h1` 判定相同；`nc_transfer` 说明只有 `Causality` 对顺序敏感，`order_matters` 说明它确实敏感，`otr_causal` 说明真实轨迹总是因果的。

**4.3 边界是否不可缺少？** 通用定义中不需要；在 H1 上，边界与结构完整性之间的关系现在是精确的：结构完整 ⟺ 「除最后一次外边界一致」（`h1_struct_iff` 与 `h1_provfree_iff`）。

**4.7 哪些性质是通用的？** 结构完整性不带策略；来源完整性中只有 `p_self` 带策略；策略合规完全由策略决定（§1 的表）。

**4.8 现有定理支持哪些部分？** `CompTrace.trace_safe` 经 `SDH1` 推出单跳 H1 的 `ProvFree`（打开状态全部提交；关闭状态除最后一次外的全部提交）。`ChainTrace` 的每一跳都是 `CompTrace`，所以逐跳的结论可以得到；两跳合成的来源仍是开放问题 O3。

**4.9 未解决的问题：** 见 §7。

## 5. 良构分层（SD12）

| 层 | 内容 | 定义 |
| --- | --- | --- |
| 结构良构 | 接受身份唯一；先接受后转发；提交身份唯一；来源列表无重复项 | `StructWF` |
| 生命周期良构 | 上游关闭后没有接受；下游关闭后没有提交；被拒绝的请求从不被授权转发；同一请求至多授权一次 | `LifecycleWF` |
| 策略合规 | 多重性与顺序（限于 `KMsg`） | `PolicyCompliance` |

已证明：

- `wf_not_circular`：`StructWF` 与 `LifecycleWF` 都成立的执行仍可以有结构违反，即良构条件里没有提前放入安全性质；
- `provfree_not_lifecycle`：`ProvFree` 成立而生命周期违反（下游关闭后又提交），生命周期不是 `ProvFree` 的一部分；
- `benign_lifecycle`：七个正常场景都满足 `LifecycleWF`。

授权的有效期（例如超时后不得再提交）没有形式化，见 O10。

## 6. 逻辑关系矩阵 v2

第一版的 R1–R22 不变（见 `smuggling-definition.md` §3），下表是新增的。

| # | 关系 | 分类 | Rocq | 前提或备注 |
| --- | --- | --- | --- | --- |
| R23 | `ProvFree ↔ SourceIntegrity ∧ StructIntegrity ∧ PolicyCompliance` | 附加前提（等价） | `SDLayers.provfree_decompose` | `StructWF` |
| R24 | `CorrLegal ↔` 五层合取 | 附加前提（等价） | `corrlegal_decompose` | `StructWF` |
| R25 | 三层两两独立 | 独立 | `layers_independent` | |
| R26 | `StructViolation → ∀ P, ¬ProvFree P` | 蕴含 | `struct_policy_free` | |
| R27 | `StructViolation` 不能由内容观察判定 | 已证（不可定义性） | `no_content_struct` | |
| R28 | 重复、重排违反策略而不违反结构 | 已证（场景） | `classify_duplicate`、`classify_reorder` | |
| R29 | 内部请求、未授权提交违反来源而不违反结构 | 已证（场景） | `classify_internal`、`classify_unauthorized` | |
| R30 | 良构不排除走私 | 独立 | `wf_not_circular` | |
| R31 | `ProvFree` 与 `LifecycleWF` | 独立（一个方向） | `provfree_not_lifecycle` | |
| R32 | `ProvFree P_h1 (ctrace) ↔ AlmostBoundary` | 附加前提（等价） | `SDCarrier.h1_provfree_iff` | `Incr cs`、`Incr es`、`Within` |
| R33 | `StructIntegrity (ctrace) ↔ ProvFree P_h1 (ctrace)` | 附加前提（等价） | `h1_struct_iff` | 同上 |
| R34 | `¬ProvFree P_h1 (ctrace) → Desync` | 附加前提（蕴含） | `h1_smuggle_desync` | `Incr cs` |
| R35 | `Desync ∧ ProvFree P_h1 (ctrace)` 可同时成立 | 独立 | `h1_desync_provfree` | |
| R36 | `AlmostBoundary ∧ Desync →` 最后一次提交提前结束 | 蕴含 | `almost_desync_last` | |
| R37 | `CompTrace` 打开状态 → 派生轨迹 `ProvFree` | 附加前提（蕴含） | `SDH1.h1_run_provfree_open` | `faithful_tr`、`accept_stable`、写入非空 |
| R38 | `CompTrace` 任意状态 → 除最后一次外 `ProvFree` | 附加前提（蕴含） | `h1_run_provfree_closed` | 同上 |
| R39 | `CompTrace.Inv` ⇏ 关闭状态下派生轨迹 `ProvFree` | 独立（反例） | `closing_read_inadequate` | 消耗区间 ≠ 消息区间 |
| R40 | `ChainSecure → ProvFree` | 未定 | — | 单跳已由 R37、R38 部分覆盖；两跳来源合成未做（O3） |
| R41 | `StructViolation` 在 H2/H3 上的完备性 | 未定 | — | O2 |

> **SD17 修订**（[`smuggling-claim-audit-v2.md`](smuggling-claim-audit-v2.md) §1）：R32–R36 的执行域是规范化的 HTTP/1.1 字节区间轨迹 `ctrace`（写入全部在前、身份按位置、来源按区间派生、策略 `P_h1`）。应读作「在 `ctrace` 上，满足所列前提时」。R37–R38 的 `RunRec` 现在有覆盖定理 `SDMsg.reach_runrec`；R39 的缺口由消息记录关闭（`SDMsg.h1_exec_msg_provfree`）。

## 7. 开放问题 v2

| 编号 | 问题 | 状态 |
| --- | --- | --- |
| O1 | `CompTrace` 运行接到 SD 轨迹 | **部分完成**（R37、R38）；关闭读取的最后一次提交见 O9 |
| O2 | H2/H3 联合执行接到 SD 轨迹；`StructViolation` 在多路复用上的完备性 | 暂缓（按评审建议） |
| O3 | 多跳组合 | 暂缓 |
| O4 | 协议无关的失步 | 未动 |
| O5 | 安全影响 | 暂缓 |
| O6 | 合并（`p_fanin`）的语义一致 | 未动 |
| O7 | 来源的可观察性 | `no_content_struct` 加强了这一点：结构违反也不可由内容观察 |
| O8 | 前端误解析客户端是否归入走私 | 未动 |
| O9 | 关闭读取下的来源可信性：区分消息结束与消耗结束 | 新增（R39）。**SD17 修订：已解决**，见 `SDMsg` |
| O10 | 授权的有效期与次数 | 新增：`LifecycleWF` 只要求「至多一次」 |
| O11 | 「不误收」的全称形式：在什么执行类上，所有非结构违反的 `ProvFree` 违反都不是走私 | 新增：现在只有场景证明。**SD17 修订**：若「走私」即 `StructViolation`，命题循环（SD-R8）；v3 改为相对独立参照 `RefOK` 的比较 |
| O12 | 没有来源的提交（`Totality` 违反、凭空的请求）是否属于类别 | 新增：H1 载体上不会发生（每次提交都与某个写入重叠）；`CompTrace.abort_reuse_breaks` 那一类（中止后复用连接）需要单独研究 |

## 8. 结论

1. 第一版的 `ProvFree` 保留为**综合来源完整性性质**，它是三层的合取（R23），三层互相独立（R25）。
2. 漏洞类别的工作候选是**消息结构完整性的违反** `StructViolation`。它不依赖策略（R26），但依赖观察语义（R27）；在 H1 载体上不遗漏（R33）；在已枚举的场景上不误收（R28、R29）。不误收的全称形式（O11）与多路复用上的完备性（O2）是下一步的核心问题。 **SD17 修订**（B11）：「不遗漏」只相对 `ProvFree P_h1`、只在 `ctrace` 上；相对独立参照的结论见 v3。
3. 在 H1 的统一执行域上，失步与走私的关系现在是精确的（R32–R36）：走私 ⟹ 失步；没有走私的失步恰好是最后一次提交提前结束。 **SD17 修订**（B1）：执行域是规范化的 `ctrace`；`SDObs.obs_normal_iff` 证明对 `CompTrace` 的执行，规范化不改变判定。
4. 现有的 `CompTrace` 安全定理经由已验证的来源，推出单跳 H1 的 `ProvFree`（R37、R38）。唯一的缺口是关闭读取（R39），它暴露出按消耗区间派生的来源只是消息来源的过近似。 **SD17 修订**（B6）：这个缺口已由消息记录关闭（`SDMsg`）。
