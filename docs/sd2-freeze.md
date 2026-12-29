# SD 2.0 冻结报告

**状态：已冻结，自本报告合入 main 起生效。** 用户 2026-12-29 通过冻结验收，批准下列冻结提交，并接受全部已登记的限制。

## 一、定位

> 一个跨 HTTP 版本、基于实际通信行为与事务因果关系的描述性失步定义，以及在声明执行域内与该定义等价、具有独立必要性证据的五项一致性规约。

## 二、冻结的内容

| 性质 | 定位 | 本次冻结 | 定义 |
| --- | --- | --- | --- |
| `Desync_u` | 独立的实际失步定义 | 是 | `TRUnits.Desync_u`，代理上为 `TRFreePair.nine_desync` |
| `Core` | 五项统一事务一致性条件 | 是 | `TRCommon.Core`，事实为 `TRFreePair.nine_facts` |
| `Breach` | 具体违反的形式化表达 | 是 | `TRBreach.Breach` |
| `Known` | 来源完整性条件 | 保留，不作为本次的保证 | `TRCommon.Known` |
| `Justified` | 决策依据充分性 | 保留，不作为本次的保证 | [`sd2-justified.md`](sd2-justified.md)、[`sd2-origin.md`](sd2-origin.md) |
| `Life` | 事务在一条线上只有一个最终响应 | 已移出核心，保留为独立性质 | `TRCommon.Life` |
| `Secure_b` | 预防性加强条件 | 否，用较早的事实提取 | `TRSecure.Secure_b` |
| `Integrity`、`Conform` | 其他独立安全性质 | 否 | 见 [`sd2-definition.md`](sd2-definition.md) |

完整定义见 [`sd2-definition.md`](sd2-definition.md)。

## 三、冻结提交

| 项目 | 值 |
| --- | --- |
| 冻结提交 | `4f51503e525283cc3dfd6dd337d8fc85eee083ea`（main，第一个同时包含下面两个 PR 的提交） |
| 核心迁移 | PR 990 |
| 历史评价与不可约性 | PR 989 |

定义所在文件在冻结提交上的内容标识（`git rev-parse <提交>:<文件>`）：

| 文件 | 内容 | 标识 |
| --- | --- | --- |
| `theories/TRCommon.v` | 事实、`Core`、`Known`、`Life` | `970f37387117d04afbc74db0dd98c9f1a0066673` |
| `theories/TRDesync.v` | 行为与 `Desync` | `0e6a70da6dfdf0f1120dd3fa689c632cecd1e2c0` |
| `theories/TRUnits.v` | `Desync_u`、无来源消费 | `dcbba2d68d2416812c8b3cf844c7d0d8184a0a95` |
| `theories/TRBreach.v` | `Breach` | `898cd55f23a67d2a62ec74ab865033f8ceee8a58` |
| `theories/TRPledge.v` | HTTP/1.1 请求方向的边界承诺 | `7a7d9b7accd4a0239793bd41965d47b888768a7b` |
| `theories/TRBreachVia.v` | 代理转交的登记 `Told` | `62527d399fef3577aef40f3da1c8e9867dfcb6fd` |
| `theories/TRDesyncVia.v` | 代理的行为 `Deeds` | `2df1b791c538ed36f6af8bf5cc9a1e504b3bb1a0` |
| `theories/TRCross.v` | 代理的事实 `Whole_run` | `7ffd9e0cb54ecb2cce52a0f320834a606325cf0e` |
| `theories/TRDesyncPair.v` | 两侧的提取 `facts_all` | `ab124758c602469dcec617368a85208c31a9846e` |
| `theories/TRUnitsPair.v` | 加入无来源消费的提取 | `48a75554106c5c3c8c56094dbc83c66d6b961df4` |
| `theories/TRFreeSide.v` | HTTP/2 两侧 | `98bbe3ceaf9e839e94046ae6cf031e9cc4676352` |
| `theories/TRFreePair.v` | `nine_facts`、`nine_desync` 与最终定理 | `3e2a5c9f0c2fefd16121f42e93df875314dc1e22` |
| `theories/TRPrefix.v` | 不可修复 | `f5bf4b68391a6df5a6030457d9843024b081b511` |
| `theories/TRFiveDomain.v` | 不可约性 | `21e16475b2528dacbd4a73018e47d77698a086f3` |

SD2-F55、F56、F57 是冻结提交之后的文档修订，随本报告合入；它们只改说明，没有改动任何理论文件。以本报告合入时的文档为准。

冻结的是第二节标为“是”的定义，以及第四节定理的陈述；证明可以改进。改动冻结的定义须发布新版本并重新评审。

## 四、定理入口

| 结论 | 定理 | 范围 |
| --- | --- | --- |
| 具体违反 ⇔ 具体失步 | `TRFreePair.nine_units` | 九种版本组合 |
| 核心成立 ⇔ 没有失步 | `TRFreePair.nine_units_core` | 同上 |
| 失步一经出现，后续通信不能修复 | `TRPrefix.desync_stays` | 同上 |
| 违反与核心不成立一经出现就保持 | `TRPrefix.nine_stays` | 九种组合的可达执行 |
| Core 与 Known 成立时，沿登记的关系归属逐跳一致 | `TRCommon.core_through` | 任意事实集合 |
| 加入无来源消费后五项成立，且每个行为都有相应的声明 ⇒ 没有失步 | `TRHistMade.five_enough_u`；不含无来源消费为 `TRTwice.five_enough` | 任意事实集合与行为集合，不依赖 `BRun`；前提是 `TRTwice.Backed` |
| 五项与原来的六项等价 | `TRFiveVia.six_nine` | 九种组合；HTTP/3 一侧读到的帧不为空 |
| 五项各有一个只违反它、且确为失步的执行 | `TRFiveDomain.each_needed` | 一个扩展的 HTTP/1.1 代理执行域 |

正式引用用 `nine_units` 与 `nine_units_core`，它们包含无来源消费；`nine_breach` 与 `nine_core` 不包含。

## 五、执行域

客户端、一个代理、任意多条上游连接的可达执行 `HFXBack.BRun`；下游与上游各为 HTTP/1.1、HTTP/2 或 HTTP/3，同一代理的上游使用同一版本。

- **HTTP/1.1：** 代理的读取规则满足 `Solid`、`Moves`、`Stops`，源站的读取规则满足 `Solid`。
- **HTTP/2：** 没有附加条件。
- **HTTP/3：** 每条连接满足 `Good3`，三项均只约束一端自身。

各项的含义见 [`sd2-scope.md`](sd2-scope.md) 第二节。

## 六、验收结果

| 标准 | 结果 |
| --- | --- |
| 独立历史失步机制识别 | 13/13 |
| 已确认历史失步单元识别 | 22/22（历史单元共 47 个） |
| 具体违反具有独立失步意义 | 已证，限第五节的执行域 |
| 核心成立足以排除独立失步 | 已证，同上 |
| 三个 HTTP 版本统一 | 九种组合已证 |
| 核心逐项不可删除 | 5/5，同一个扩展 HTTP/1.1 代理执行域 |
| 失步不可修复 | 已证，限第五节的执行域 |
| 完整历史因果重建 | 0/22，未完成，不阻碍冻结 |
| `Secure_b` 迁移到最终事实提取 | 未完成，不阻碍冻结 |
| 真实软件的安全性证明 | 由 IV 后续负责 |

历史数据见 [`sd2-x-a-report.md`](sd2-x-a-report.md)。三类结论的强度不同：历史识别针对机制，等价针对九种组合，不可约只针对一个执行域。**不可约不等于最小可能的定义。**

## 七、已知限制

- **`Secure_b`：** 迁移完成之前，任何研究线都不能单独引用它作为不存在 SD 2.0 失步的依据。IV 以最终事实提取上的 `Core` 为证明目标。
- **证明强度：** 从“核心不成立”直接构造具体违反，除 HTTP/1.1 单条连接的有条件形式外未证（SD2-F52 部分完成）。下游需要具体失步时，应给出具体违反。
- **来源登记：** 定理沿登记的关系成立，不证明实现的登记属实。
- **实现事实尚未对应到 `nine_facts`：** IV 从实现历史提取的事实与这里的 `nine_facts` 之间还没有定理（IV-O440）。在建立对应或满足第八节第二条路之前，对实现事实证明 `Core` 不能推出没有失步。
- **HTTP/1.1 的写出声明：** 是承诺，会早于实际发送，不能由它推出“已发送”。
- **HTTP/1.1 上游的来源：** 九种组合按位置取得，只在按次序作答时正确；任意次序作答由 `TRPrefix.made_told` 处理。
- **未覆盖：** 混用上游版本、乱序作答的 HTTP/1.1 下游、响应方向与 HTTP/3 的边界承诺、同一条流的多个最终响应、长度为零的消息边界、缓存复用与请求合并、HTTP/2 帧的线上格式。
- **不涉及：** 协议合规、内容正确，以及任何真实软件是否存在漏洞。

全文见 [`sd2-scope.md`](sd2-scope.md)。

## 八、如何使用

| 要说明的 | 需要证明的 |
| --- | --- |
| 某个执行没有失步，经九种组合 | 它对应到第五节的执行域并满足执行条件，且 `nine_facts` 满足 `Core` |
| 某个执行没有失步，不经 `BRun` | `TRTwice.Backed P D`，以及加入无来源消费事实后的 `Core (With_units P Took Unsent)`；用 `TRHistMade.five_enough_u` 得到 `~ Desync_u D Took Unsent` |
| 某个执行已经失步 | 给出一项具体违反（`Breach`），用 `nine_units` 得到具体失步 |
| 某个实现没有失步 | 实现的执行忠实对应到该执行域，并对所有执行证明 `Core`；或走第二条路，并承担下述三项义务（IV） |

`InStep`、`Known`、`Justified` 或 `Secure_b` 不成立，都不能写作“失步”。

**第二条路的精确条件。** 只证明 `Core P` 与 `Backed P D` 不够：它们只给出 `~ Desync D`（`TRTwice.five_enough`），不排除无来源消费。必须证明 `Core (With_units P Took Unsent)`，或另行证明没有无来源消费。

IV 另外独立承担三项义务，它们不能由上面的定理推出：

1. 实现行为 `D` 的提取忠实，且没有遗漏。
2. `Backed` 所要求的行为与事实的对应成立。
3. `Took` 与 `Unsent` 忠实反映实际通信单位的消费与来源。

第二条路只有“没有失步”这个方向，对正向的安全证明已经足够；反方向和具体违反用第一条路。按用户裁决，IV 优先用第二条路，第一条路留作模型对应与交叉验证。

## 九、冻结之后

| 工作 | 状态 |
| --- | --- |
| SD2-F52：从“核心不成立”构造具体违反 | 保留 OPEN |
| `Secure_b` 迁移到最终事实提取 | 后续独立任务，未启动 |
| IV-O440 与真实实现的 SD 2.0 安全证明 | 由 IV 线进行 |

改动冻结的定义须重新评审。改进证明、补充实例、扩大已证明的适用范围可以继续。
