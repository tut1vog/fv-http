# H2/H3 → H1 转换实例（v14，SD111–SD120）

目标：在 nginx H2/H3 → H1 的执行模型上，用同一次可达执行实例化 v13 的转换框架。所有已冻结定义不变。

## 1. v13 声明审计（SD111）

| 问题 | 处理 |
| --- | --- |
| SD-R44 `TransSource` 只保证映射存在 | v13 的 `e2e_origin` 应读作「相对给定的 `src`」。本轮 `src` 不再是外部给定的函数：`srcw` 是执行状态中写出列表的函数，并且证明了来源充分性（SD113，见下） |
| SD-R45 唯一性的范围 | `E2EExclusive` 是**输入提交级**唯一性（A 读方 → B 读方）。新增**写方级**唯一性 `SDTransChain.E2EWriterExclusive`（A 写方 → B 读方）：`e2e_writer_exclusive` 证明 A 读方 `Exclusive` 加上 `E2EExclusive` 可推出它。实例：`h2_writer_exclusive`、`h3_writer_exclusive`，A 读方的排他性来自前端提交互不相同 |
| SD-R46 `SemPres` 空真 | `sempres_vacuous` 是见证。新增 `InTotal`、`OutTotal`、`SemFull`，以及 `semfull_witness`：在 `SemFull` 下，每次输出写出都有相关的输入内容。实例中 `SemFull` 全部成立 |
| SD-R47 生命周期与结构来自不同执行 | 轨迹 `ctrace h X` 由同一次执行 `h` 导出（`SDTransChain.chain_life`），并证明轨迹事件指向的恰是结构模型中的提交与写出（见第 3 节最后两项） |
| SD-R48 重试 | 保持严格一对一（`TransInj`）。带重试的契约不在本轮范围 |

## 2. 通用部件（`theories/SDTransChain.v`）

- `h1hop`：一次 `CompTrace` 执行的 HTTP/1.1 后端跳。写方是前端写出，读方是执行记录的报文（`recf`、`recm`）。
  - `exec_hop_si`：满足 `HopSI`。
  - `exec_hop_excl`：没有空写出时，读方满足 `Exclusive`。
  - `exec_hop_indep`：与到达该状态的具体执行路径无关。
  - 前提是后端契约：`faithful_tr`、`accept_stable`、`MsgFaithful`。
- `ctrace`：执行 `h` 每一步贡献该步的提交、写出开始与结束、后端提交。`chain_life`：只要每一步要么是前端提交加写出、要么是后端提交，并且后端提交数不超过写出数，那么 `LifeSafe`、`SFProfile`、`BReaderOK`、`BWF`、`StartUnique` 都成立，事件编号就是状态中的提交与写出编号。

## 3. 两个综合定理（SD112–SD119，`theories/SDTransH23.v`）

`h2_h1_translation`（H2 链上的执行历史 `h`）和 `h3_h1_translation`（H3 带标签执行的历史 `h`）。两者都假设：`rt_ok`、后端契约（`faithful_tr`、`accept_stable`、`MsgFaithful`、无空写出）、链本身的前提（`Hhost`、`Hpart`）。

所有对象都是同一次执行的函数：

| 对象 | H2 | H3 |
| --- | --- | --- |
| A 跳 | `h2_w`/`h2_r`，输入位置取自同一历史（`ghost`） | `h3_w`/`h3_r`，标签取自同一历史 |
| B 跳 | `h1hop`（`h2B_indep`：与后端执行记录无关） | 同左（`h3B_indep`） |
| `src` | `srcw`：第 j 次写出承载第 j 个提交 | 同左 |
| 生命周期 | `ctrace _ ncm2 ngot2 h S` | `ctrace _ ncm3 ngot3 h X` |

两条定理的结论都包括：

1. `HopSI A` ∧ `HopSI B`。
2. `TransSource` ∧ `TransInj` ⇒ `E2EOrigin`。
3. B 读方 `Exclusive` ⇒ `E2EExclusive`（另有写方级排他性 `*_writer_exclusive`）。
4. **来源充分性（SD113）**：`src` 映射到第 i 个提交时，可以取出日志条目、流号、写出，并且该写出是 nginx 对该条目的翻译（H2 为 `h2tr`，H3 为 `ent_fwd`）。
5. **`SemFull`（SD117）**：输入内容是提交日志条目。H3 的条目包含提交时的 QPACK 状态，这正是 `SharedCtx` 契约。关系是「按该状态解码出的请求与写出满足 `NgxPolicy`」。此外，后端读到的每个请求与对应输入满足 `R_h2`。
6. **`LifeSafe`（SD118）**：轨迹中 `BStart j i` 满足 `src j = Some i`、`i < |hr A|`、`j < |hw B|`；`BCommit j` 满足 `j < |hr B|`。

## 4. 可信基（SD120）

| 类别 | 内容 |
| --- | --- |
| 后端契约 | `faithful_tr`、`accept_stable`、`MsgFaithful`、无空写出（作为定理前提，没有在 nginx 模型内证明） |
| 链前提 | `Hhost`、`Hpart`、`rt_ok`（与 `h2_chain_corresp`、`h3_chain_corresp` 相同） |
| 观察契约 | H2 头部来源是连接级的（`h2_header_nonlocal`）；H3 在 QPACK 解码前（v12） |
| 转发策略 | 提交即转发（store-and-forward）。流式转发需另证 `StreamProfile` |
| 无额外公理 | 无 Admitted，无新公理 |

## 5. v14 基线与多跳组合义务

**冻结的新根**：`SDTransChain.SemFull`、`h1hop`、`ctrace`、`E2EWriterExclusive`；`SDTransH23.srcw`、`h2A`、`h3A`、`Rel2`、`Rel3`。旧哈希不变。

**多跳组合（SD121 起）的义务**：
1. **组合 `src`**：两段转换的 `src` 复合后仍满足 `TransSource`、`TransInj`（参照 `CompSpec.id_preserving_compose`）。
2. **中间跳的双重角色**：中间跳的 B 读方是下一段的 A 读方，两段要用同一个跳对象。
3. **同一次执行**：多段的历史要合并成一条全局执行，轨迹拼接后仍满足 `LifeSafe`。
4. **语义关系复合**：`Rel` 沿链复合，共享状态（HPACK/QPACK）逐段作为输入。
5. **后端契约传递**：中间组件同时是读方与写方，它的 `MsgFaithful` 需要作为接口契约单独陈述。

上述义务的处理见 `smuggling-trans-v15.md`：1、2 由 `Own`/`Path` 处理（`src` 不能直接复合），3 由全局轨迹投影处理，4 由 `RelN`/`MidSafe` 处理；5 作为 `MidSafe` 与 `BridgeSafe` 陈述，尚未在具体组件上证明。
