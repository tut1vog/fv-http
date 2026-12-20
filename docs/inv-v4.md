# INV-IV：多段事件对应与组合（INV31–INV40）

INV-III（[`inv-v3.md`](inv-v3.md)）定义了两类事件之间的对应。一个响应与发出请求的客户端之间隔着派发、提交、生成、读取几段，每段是一个对应关系。本轮研究对应关系的组合：哪些性质经组合保持，哪些需要额外条件。目标用例是 ES-V-F（[`execution-semantics-v15.md`](execution-semantics-v15.md)）。

新文件：`theories/INVChain.v`（只依赖 Stdlib、`INVCore`、`INVEvent`）。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV31 审计 | `Owned`、`AtMostOnce`、`PartialMatch` 只说两类事件；多段需要中间事件列表与组合关系，见第 1 节 | — |
| INV32 组合与顺序 | `Comp bs r1 r2 a c`：存在 `bs` 中的中间事件 b，`r1 a b ∧ r2 b c`；`OrderPres`：先发生的来源有先发生的事件 | `INVChain.Comp`、`INVChain.OrderPres` |
| INV33 五个概念 | 来源存在 `HasSrc`、唯一 `Owned`、单射 `AtMostOnce`、完整 `Complete`、因果先后 `Causal`；互不蕴含 | `INVChain.owned_src`、`INVChain.owned_not_complete`、`INVChain.complete_not_owned`、`INVChain.amo_not_owned` |
| INV34 两段组合 | 唯一来源、至多一次、顺序保持、部分匹配都经组合保持 | `INVChain.owned_comp`、`INVChain.amo_comp`、`INVChain.order_comp`、`INVChain.partial_comp` |
| INV35 任意长度 | 每层事件被上一层唯一拥有，则最后一层被第一层唯一拥有；两层的至多一次 | `INVChain.CReach`、`INVChain.owned_chain`、`INVChain.amo_chain2` |
| INV36 一对多 | 一个来源有两个中间事件时至多一次失去；唯一来源仍保持；只取终态中间事件可以恢复至多一次 | `INVChain.amo_comp_fails`、`INVChain.owned_comp_many`、`INVChain.amo_terminal` |
| INV37 终态唯一 | 每个来源至多一个终态事件；追加非终态事件总保持，追加终态事件需要来源尚未终结 | `INVChain.TermUnique`、`INVChain.term_snoc`、`INVChain.term_snoc_nonterm`、`INVChain.term_snoc_fail` |
| INV38 跨观察 | 单射的观察映射保持唯一来源；非单射时像上唯一不推出源上唯一；观察迹上的部分匹配沿 `ObsFwdSim` 迁移 | `INVChain.owned_map`、`INVChain.owned_map_not_reflect`、`INVChain.partial_trace_transfer` |
| INV39 ES-V-F | 交付的唯一来源由“请求 → 后端提交 → 交付”两段组合得到 | `ESGen.gen_owned` |
| INV40 汇总 | 第 4–6 节 | — |

## 1. INV31：已有定义的表达能力

| 定义 | 能表达 | 不能直接表达 |
| --- | --- | --- |
| `INVEvent.Owned xs y` | 一个事件对应列表中唯一的来源 | 来源经过哪个中间事件 |
| `INVEvent.AtMostOnce ys` | 同一来源不对应两个位置 | 只限终态事件时的唯一 |
| `INVEvent.PartialMatch` | 两类事件之间的部分匹配 | 多段的复合 |

多段关系需要显式的中间事件列表：组合 `Comp bs r1 r2` 把中间事件限制在 `bs` 中，否则“唯一”在无界的中间事件类型上没有意义。

## 2. INV33–INV36：组合定理与条件

**唯一来源。** `INVChain.owned_comp`：c 在 `bs` 中有唯一的 b，且每个与 c 相关的 b 在 `xs` 中有唯一的 a，则 c 在组合关系下有唯一的 a。只要求 c 的中间事件唯一（`INVChain.owned_comp_many`），不要求 a 只有一个中间事件。

**至多一次。** `INVChain.amo_comp`：第一段至多一次（一个 a 不对应 `bs` 中两个位置）且第二段至多一次，则组合至多一次。第一段的条件是必要的：`INVChain.amo_comp_fails` 中一个请求有中间响应和最终响应两个中间事件，各自交付一次，组合后请求被交付两次。`INVChain.amo_terminal`：只取终态中间事件（`filter term bs`）时，第一段在终态上的至多一次就足够。这正是 ES-V-E 中“至多一个最终响应”与“可以有多个中间响应”并存的形式。

**顺序。** `INVChain.order_comp`：两段都保持位置顺序，则组合保持。

**任意长度。** `INVChain.owned_chain`：层列表上每层被上一层唯一拥有，则最后一层被第一层唯一拥有（归纳）。

## 3. INV37–INV38：终态与观察

`INVChain.term_snoc`：追加一个终态事件，只要它的来源没有已有的终态事件，终态唯一保持；`INVChain.term_snoc_fail` 是来源重复时的反例。

`INVChain.owned_map`：观察映射单射时唯一来源保持；`INVChain.owned_map_not_reflect`：映射把两个来源合成一个时，像上唯一而源上不唯一，所以跨观察的来源保持需要单射。`INVChain.partial_trace_transfer`：观察迹上的部分匹配是 `INVEvent.trace_transfer` 的一个实例。

## 4. INV39：在 ES-V-F 上的使用

`ESGen.gen_owned`：以后端提交日志为中间事件列表，第一段“请求 p 是提交的来源”，第二段“交付 m 读取的位置由该提交生成”（`ESGen.GenRel`）。第二段的唯一性来自生成记录的键唯一与 `ESRes.res_ids`（同一（槽位，代次，序号）只有一条提交），第一段来自读方合同下来源存在。组合由 `INVChain.owned_comp` 完成，结论与 `ESGen.gen_e2e` 的唯一性一致。

## 5. INV40：蕴含与非蕴含

| 关系 | 结论 |
| --- | --- |
| `Owned ⇒ HasSrc` | 成立（`INVChain.owned_src`） |
| `Owned ⇒ Complete` | 不成立（`INVChain.owned_not_complete`） |
| `Complete ⇒ Owned` | 不成立（`INVChain.complete_not_owned`） |
| `AtMostOnce ⇒ Owned` | 不成立（`INVChain.amo_not_owned`） |
| 两段至多一次 ⇒ 组合至多一次 | 成立（`INVChain.amo_comp`）；第一段只在终态上至多一次时需要限制到终态（`INVChain.amo_terminal`），否则不成立（`INVChain.amo_comp_fails`） |
| 像上唯一 ⇒ 源上唯一 | 不成立（`INVChain.owned_map_not_reflect`） |
| 追加事件后终态唯一 | 需要新终态事件的来源未终结（`INVChain.term_snoc`、`INVChain.term_snoc_fail`） |

## 6. 可信基、依赖与限制

**可信基。** `INVChain` 只依赖 Stdlib、`INVCore`、`INVEvent`，没有节假设与公理；全部结论在 `Print Assumptions` 下闭合（`scripts/check-inv.sh`）。

**依赖。** `INVCore` → `INVEvent` → `INVChain` → `ESGen.gen_owned`。

**限制。**

1. 至多一次的任意长度版本只写了两层（`INVChain.amo_chain2`）；一般长度需要逐层的终态限制，未写成一个定理。
2. 因果先后 `Causal` 只给了定义与概念区分，没有组合定理。
3. 只有安全性；完整性（每个请求都有响应）是活性的有限版本，没有在组合下研究。
4. 反向模拟与双模拟仍未做。
