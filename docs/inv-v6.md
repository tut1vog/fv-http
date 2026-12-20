# INV-VI：终止与未完成的义务（INV51–INV60）

INV-V（[`inv-v5.md`](inv-v5.md)）给事件加上了位置与区间。本轮处理“义务”的结局：一个请求（或任何义务）可能还没产生、在等待、部分履行、完成，或被显式终止。本轮在通用层定义这五个状态和它们的推进顺序，证明互斥与完备、终态稳定、部分匹配与终止的组合、多段链上的终止传播，并区分有限前缀上的安全性质与“最终完成”这样的活性义务；然后把 `ESAbort`/`ESClose` 的请求完成状态和 ES-V-H 的字节层生命周期（[`execution-semantics-v17.md`](execution-semantics-v17.md)）接进来。

新文件：`theories/INVOblig.v`（INV52–INV57，只依赖 `INVCore`、`INVEvent`、`INVChain` 与 Stdlib，不提 HTTP）、`theories/INVLife.v`（INV58–INV59，应用）。INV01–INV50 的定义没有改动；`INVInterval.v` 增加了三个区分包含关系的定理（第 7 节）。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV51 审计 | 已有的 `Open`/`Matched`/`Terminated`/`Complete` 与各 ES 生命周期的差距，见第 1 节 | — |
| INV52 状态 | 五个状态 `lst`（未产生、等待、部分、完成、终止）与推进顺序 `ladv`；由四个观察（已产生、已完成、已结束、已开始）计算状态的 `lclass`；历史上的状态 `ostat` | `INVOblig.lst`、`INVOblig.ladv`、`INVOblig.lclass`、`INVOblig.ostat` |
| INV53 互斥与完备 | 每个状态用 `INVEvent` 的 `Matched`、`Terminated`、`Open` 刻画；已产生的义务恰好处于完成、终止、部分、等待之一；终止不蕴含完成 | `INVOblig.ostat_spec`、`INVOblig.oblig_partition`、`INVOblig.obligation_cases_dec`、`INVOblig.term_not_done` |
| INV54 终态稳定 | 四个观察按方向变化时状态按 `ladv` 推进；历史扩展下，只要终止之后没有迟到的最终回答（`NoLate`），状态就推进；没有这个条件，终止的义务会被迟到的回答“复活”为完成；完成与终止是终态，没有状态回到等待 | `INVOblig.lclass_adv`、`INVOblig.ostat_ext`、`INVOblig.done_ext`、`INVOblig.ostat_revived`、`INVOblig.ladv_terminal`、`INVOblig.ladv_no_return`、`INVOblig.term_done_apart` |
| INV55 部分匹配与终止 | 部分匹配中每个回答都属于已产生的义务；每个义务至多一个最终回答时，完成的义务恰有一个；未结清义务列表为空当且仅当每个已产生的义务都处于终态 | `INVOblig.pm_answer_born`、`INVOblig.pm_done_unique`、`INVOblig.outstanding`、`INVOblig.settled_iff` |
| INV56 多段终止传播 | 两段链中，上游义务只去了一个下游义务时，下游的完成与终止都传到上游；去了两个时，一个终止、一个完成，上游是完成（终止不传播） | `INVOblig.chain_done`、`INVOblig.chain_term`、`INVOblig.chain_term_many` |
| INV57 有限前缀 | 至多一个最终回答、终止后无迟到回答是安全性质（对前缀封闭），并且后者使每个前缀到整个历史的状态推进；“所有义务都结清”不是安全性质；任何有限历史都能延长为结清的历史，同一个前缀也能延长到完成或终止：最终结清是活性，只能用有限前缀表示 | `INVOblig.Safety`、`INVOblig.final_amo_safety`、`INVOblig.nolate_safety`、`INVOblig.nolate_mono`、`INVOblig.settled_not_safety`、`INVOblig.settle_extend`、`INVOblig.next_decides` |
| INV58 接入 ESAbort 与 ESClose | `ESClose` 的七个完成状态映射到通用状态，`ESClose.adv` 蕴含 `ladv`；沿干净关闭的运行与带中止的运行，每个请求的状态按通用顺序推进；`ESClose` 的顺序严格更细 | `INVLife.rst_life`、`INVLife.adv_life`、`INVLife.close_life`、`INVLife.abort_life`、`INVLife.close_terminal`、`INVLife.adv_finer` |
| INV59 接入 ES-V-H | 字节层生命周期是 `lclass` 的实例；沿任何运行推进，终态保持；每个请求至多一个最终响应是 `INVChain.TermUnique` | `INVLife.bytes_life_star`、`INVLife.bytes_terminal_star`、`INVLife.bytes_term_unique`、`INVOblig.ladv_star`、`INVOblig.terminal_star` |
| INV60 总结 | 安全与活性的划分与依赖矩阵，见第 6 节 | — |

## 1. INV51：审计

| 已有 | 覆盖 | 差距 |
| --- | --- | --- |
| `INVEvent.Matched`、`INVEvent.Terminated`、`INVEvent.Open`、`INVEvent.obligation_cases` | 一个义务被回答、被终止或开放 | 没有“部分”与“完成”的区别；`obligation_cases` 需要排中律前提；没有时间方向 |
| `INVChain.Complete`、`INVChain.TermUnique` | 每个源都有回答；每个源至多一个终态回答 | 不涉及终止 |
| `ESClose` 的 `rstat`、`ESClose.adv` | 请求方向七个状态及其顺序 | 只在请求方向，不涉及响应 |
| `ESAbort.es_xstatus` | 五个状态（写出、中止、取消、排队、未入队） | 同上；经 `ESClose.es_y_embed` 进入 `ESClose` |
| `ESResp.Completed`、`ESResp.Unfinished` | 有最终交付与否 | 没有“终止”，未完成的请求不知道是否还能完成 |

本轮在通用层补上：五个状态、它们的推进顺序、可判定的刻画、终止与完成的分离，以及安全与活性的划分。

## 2. INV52–INV53：状态

`lclass born done ended started`：未产生；否则已完成为完成；否则已结束为终止；否则已开始为部分；否则等待。完成优先于终止：一个已经完成的义务之后的关闭不改变它（“关闭不改变已建立的归属”）。

历史上的状态 `ostat xs ys ts x`：`xs` 是产生的义务，`ys` 是回答（`relb` 关联义务与回答，`finb` 标出最终回答），`ts` 是终止事件（`endb`）。`ostat_spec` 用 `INVEvent` 的 `Matched`、`Terminated`、`Open` 刻画五个状态；`oblig_partition` 是互斥与完备；`obligation_cases_dec` 是在可判定关系下不需要前提的 `obligation_cases`。

## 3. INV54–INV55：推进与终态

`ladv` 的顺序：

```
未产生 → 任何状态
等待 → 部分、完成、终止
部分 → 完成、终止
完成、终止：不变
```

`lclass_adv` 给出状态推进的四个条件：已产生、已完成、已开始单调；已产生、未完成且已结束的义务在下一步仍未完成且已结束。ES-V-H 就是逐条证明这四个条件（`ESLife.blife_adv`）。

历史扩展下，前三条自动成立，第四条就是 `NoLate`：终止且未完成的义务在扩展部分没有最终回答。没有它，`ostat_revived` 给出一个终止后被迟到的最终回答变成完成的例子。所以 Terminated ⇏ Completed 不是定义自动给出的：静态上终止状态没有最终回答（`term_not_done`），动态上需要“终止后不再回答”，这在每个模型里都要证明（ES-V-H 中是 `ESLife.done_dead`）。

## 4. INV56：多段终止传播

`compb`：上游义务经某个下游义务得到回答；`cendb`：上游义务自己被终止，或它去了的某个下游义务被终止。`chain_done`：下游完成 ⇒ 上游完成。`chain_term`：上游只去了一个下游义务，且该下游义务终止 ⇒ 上游终止。`chain_term_many`：去了两个，一个终止、一个完成，上游是完成——一对多时终止不传播，与 `INVChain.amo_comp_fails` 同构。

## 5. INV57：有限前缀上的安全与活性

把历史写成事件列表（回答或终止）。`Safety P`：`P` 对前缀封闭。

| 性质 | 类别 | 结论 |
| --- | --- | --- |
| 每个义务至多一个最终回答 | 安全 | `final_amo_safety` |
| 终止后没有迟到的最终回答 | 安全 | `nolate_safety`；它使任何前缀到整个历史的状态都按 `ladv` 推进（`nolate_mono`）：完成不回到等待，终止不变成完成 |
| 每个已产生的义务都结清（完成或终止） | 不是安全性质 | `settled_not_safety` |
| 每个义务最终结清 | 活性 | 每个有限历史都能延长为结清的历史（`settle_extend`，只要每个义务都能被终止）；同一前缀既能延长到完成也能延长到终止（`next_decides`）。所以有限前缀既不能证伪也不能证实它；本框架只表示它的有限前缀，不证明它 |

## 6. INV58–INV60：应用与总结

INV58。`rst_life`：committed 是完成；cancelled、aborted 是终止；written、delivered 是部分（请求已经在路上）；queued 是等待；未入队是未产生。`adv_life`：`ESClose.adv` 蕴含 `ladv`；`close_life`（沿 `YStep` 运行，来自 `ESClose.es_rst_adv`）与 `abort_life`（沿 `ESAbort` 的运行，经 `ESClose.es_y_embed`）：每个请求的状态按通用顺序推进。`adv_finer`：`ESClose.adv` 更细，写出的请求不会被取消，而通用顺序允许部分到终止。

INV59。ES-V-H 的 `ESLife.blstat` 就是 `lclass`；`bytes_life_star` 与 `bytes_terminal_star` 由 `ladv_star`、`terminal_star` 从单步推进得到；`bytes_term_unique`：每个请求至多一个最终交付，是 `TermUnique`（来自 `ESResp.resp_amo_final`）。

INV60 依赖矩阵：

| 结论 | 依赖 | 被谁使用 |
| --- | --- | --- |
| `lst`、`ladv`、`lclass`、`lclass_adv` | 无 | `ostat_ext`、`ESLife.blife_adv`、`INVLife.adv_life` |
| `ostat_spec`、`oblig_partition` | `INVEvent.Matched`、`INVEvent.Terminated`、`INVEvent.Open` | INV55 |
| `ostat_ext`、`done_ext` | `lclass_adv` | `nolate_mono` |
| `pm_answer_born`、`pm_done_unique` | `INVEvent.PartialMatch`、`INVChain.TermUnique` | — |
| `chain_done`、`chain_term` | `ostat_spec` | — |
| `final_amo_safety`、`nolate_safety`、`settle_extend` | `INVEvent.AtMostOnce`、`ostat` | 文档中的安全与活性划分 |
| `ladv_star`、`terminal_star` | `INVCore.Reach`、`INVCore.Star` | `INVLife.bytes_life_star`、`INVLife.bytes_terminal_star` |
| `close_life`、`abort_life` | `ESClose.es_rst_adv`、`ESClose.es_y_embed` | — |
| `bytes_term_unique` | `ESResp.resp_amo_final` | — |

安全与活性的总表：

| 性质 | 类别 | 在哪里证明 |
| --- | --- | --- |
| 至多一个最终响应 | 安全 | `final_amo_safety`（通用）、`ESLife.final_unique`（字节层） |
| 完成不回到等待 | 安全 | `ladv_no_return`、`ESLife.blife_adv` |
| 终止不变成完成 | 安全，需要模型证明“终止后无迟到回答” | `ostat_ext` 的 `NoLate`、`ESLife.bterm_forever` |
| 最终得到响应或显式终止 | 活性 | 只有有限前缀表示：`settle_extend`、`next_decides`；ES-V-H 中有限执行可以停在等待（`ESTermWitness.ht_run_eof`），存在一直等待的无限执行见 INV-VII（`ESJoint.idle_forever`） |

`INVOblig` 与 `INVLife` 的结论在全局上下文中闭合，没有假设（`scripts/check-inv.sh`）。

## 7. 对 INV-V 的修正：`tiling_si` 的三种关系

`INVInterval.tiling_si` 的前提与结论涉及三种不同的关系，INV-V 文档里写成了“读方区间 ⊆ 写方区间”，没有区分：

1. 区间作为列表元素的包含：`forall r, In r rivs -> In r ivs`。这是 `tiling_si` 的前提：每个读方区间就是某个写方区间（逐个相等）。
2. 字节足迹的集合包含：`forall u, InIv u r -> InIv u w`：读方区间的字节都在某个写方区间里。
3. 锚点一致且足迹包含：SD 的 `Owns`（`r_anchor = w_anchor` 且 2）。`tiling_si` 的结论 `StructIntegrity` 是每个读方区间都有这样的写方区间。

关系：1 ⇒ 3（`INVInterval.member_owns`，取同一个区间）；3 ⇒ 2（定义）；2 不推出 3（`INVInterval.foot_not_owns`：读方区间在写方区间内部、起点不同）；3 不推出 1（`INVInterval.owns_not_member`：读方区间更短、起点相同）。[`inv-v5.md`](inv-v5.md) 已按此修正。

## 8. 限制

- 状态由可判定的观察计算（布尔关系）；一般的命题关系需要可判定性才能得到完备性。
- 活性只以有限前缀表示，没有公平性假设，也没有证明任何模型的活性。
- INV58 只接入请求方向的完成状态；它与 ES-V-H 字节层生命周期之间没有组合模型。
- 多段传播只处理两段；任意长度的链可以按 `INVChain.owned_chain` 的方式推广，本轮没有做。
