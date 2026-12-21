# INV v1.0：统一不变量框架的最终总结、审计与冻结（INV01–INV240，INV-F01–INV-F05）

本文是统一不变量框架（INV）研究线的最终文档。INV01–INV240 在 [`inv-v1.md`](inv-v1.md) 到 [`inv-v24.md`](inv-v24.md) 中逐阶段给出；执行语义一侧的最终总结见 [`es-final.md`](es-final.md)。

## 1. 不变量分类与依赖（INV-F01）

| 阶段 | 编号 | 不变量 | 证明方式 | 主要结论 | 接入 |
| --- | --- | --- | --- | --- | --- |
| INV-I | INV01–INV10 | 框架：`Invariant`、`IndInv`、历史与事件、前向模拟 | — | `INVCore.inv_iff_strengthen`、`INVCore.inv_transfer_reach` | 全部 |
| INV-II 到 INV-VI | INV11–INV60 | 分类、模拟复合、多投影、事件对应、区间来源、义务 | — | `INVCompose.simultaneous_ind`、`INVPool.pinv_ind`、`INVRetry.zinv_ind` | ES-IV、ES-V |
| INV-VII | INV61–INV70 | `JInv`（两阶段义务） | 归纳 | `INVJLife.jinv` | ES180 |
| INV-VIII 到 INV-X | INV71–INV100 | `MInv` ⊂ `TInv` ⊂ `FInv` | 归纳，逐层包含 | `INVMux.minv_run`、`INVMuxTerm.tinv_run`、`INVFlow.finv_run` | ES190–ES210 |
| INV-XI、INV-XII | INV101–INV120 | 帧层 `XInv`，消息语义 `MsgInv` | 归纳 | `INVFrame.xinv_reach`、`INVMsg.msginv_reach` | ES220、ES230 |
| INV-XIII | INV121–INV130 | 双向 `BInv`（含响应方向 `XInv`） | 归纳 | `INVBi.binv_reach` | ES240 |
| INV-XIV | INV131–INV140 | 跨协议 `XInv`（含 `BInv`、`JInv`） | 对可达状态归纳 | `ESXMain.x_inv` | ES250 |
| INV-XV、INV-XVI | INV141–INV160 | 跨模型对应 `RInv`、模拟不变量 `Inv` | 归纳 | `ESBridgeRun.b1_run`、`ESBridgeSim.sim_run` | ES260、ES270 |
| INV-XVII 到 INV-XIX | INV161–INV190 | `SInv`、`LInv` ⊂ `RInv`（流式） | 归纳 | `ESStream.sinv_run`、`ESStreamLife.linv_run`、`ESStreamResp.rinv_run` | ES280–ES300 |
| INV-XX、INV-XXI | INV191–INV210 | `XRInv`、`YInv`（含 ES250 可达） | 相对归纳（借助 `XInv`、`JInv`） | `ESXRoute.xrinv_reach`、`ESXResp.yinv_reach` | ES310、ES320 |
| INV-XXII | INV211–INV220 | `CSync`（`YSync`） | 相对归纳（借助 `YInv`） | `ESXSync.ysync_reach` | ES330 |
| INV-XXIII | INV221–INV230 | `ZInv`（含 `SRInv`、`BInv`、`ZCore`、`CSync`） | 归纳 | `ESXStream.zinv_reach` | ES340 |
| INV-XXIV | INV231–INV240 | `VBody`；`EndToEndSafe` | `VBody` 相对归纳（借助 `ZInv`）；`EndToEndSafe` 是可达状态推论 | `ESE2EBody.body_reach`、`ESE2E.es350_buffered`、`ESE2E.es350_streaming` | ES350 |

包含关系：`MInv` ⊂ `TInv` ⊂ `FInv` ⊂ `XInv`（帧层）⊂ `BInv` ⊂ `XInv`（ES250）⊂ `YInv`；`LInv` ⊂ `RInv`（ES300）⊂ `SRInv` ⊂ `ZInv`；`BInv` ⊂ `ZInv`；`CSync` 同时属于 `YSync` 与 `ZInv`。统一入口 `ESFinal.inv_final` 给出两条路径上 `YInv`、`YSync`、`ZInv`、`VBody` 在每个可达状态上成立。

## 2. 独立归纳不变量、可达状态推论与模型守卫（INV-F02）

| 种类 | 成员 | 说明 |
| --- | --- | --- |
| 独立归纳不变量 | `JInv`、`MInv`、`TInv`、`FInv`、帧层 `XInv`、`MsgInv`、`BInv`、`SInv`、`LInv`、ES300 的 `RInv`、`ZInv` | 初态成立、每一步保持，证明不借助其他执行性质（`ZInv` 包含 `BInv` 等，作为合取一起归纳） |
| 相对归纳不变量 | `XRInv`、`YInv`、`YSync`（`CSync`）、`VBody` | 每一步保持需要已证的不变量（INV-II 的 `RelPreserved` 形状）：`YInv` 借助 ES250 的可达性，`YSync` 借助 `YInv`，`VBody` 借助 `ZInv` 的身份部分 |
| 可达状态推论 | `EndToEndSafe`、`Safe7` 的七项、`Deliv340`、`FinalSrc`、`EarlySrc`、ES-F01 的计数 | 从不变量与一步的定义推出，不单独归纳；ES-F01 只用 ES240 的步骤定义 |
| 模型守卫与约束 | `zguard`、`ZSend` 与 `YSSend` 的发送条件、`bx_ok`、`lift_ok`、保守策略 | 定义的一部分，不是不变量；见 [`es-final.md`](es-final.md) 第 5 节 |

## 3. 不变量与七项端到端保证的对应（INV-F03）

| 保证 | 完整缓冲路径依赖 | 流式路径依赖 |
| --- | --- | --- |
| Origin uniqueness | ES250 的 `XInv`（身份链单射，`ESXMain.x_inj`）、`YInv` 的路由 | `ZCore`（前端请求 ↔ 流键单射，`ESXStream.es332`） |
| Request integrity | `BInv`（`RequestMethod`）、`XInv`（`ESXMain.x_preserve`）、`JInv` | `ZCore`（方法与正文前缀）、`BInv`；完整正文另加 `VBody` |
| Response integrity | `YInv`、`CSync`（`ESXSync.es330`） | `ZCore` 的发送记录、`CSync`（`ESXStream.es340_deliv`） |
| Association integrity | `YInv` 的 `Entry` 与路由 | `ZCore` 的发送记录、ES306 的路由 |
| At-most-once delivery | `YInv`（每流一个最终项）；事件层不需要不变量（ES-F01） | `ZCore`（每流一项）；事件层同上 |
| Lifecycle isolation | `CSync`、ES240 的生命周期 | `CSync`、`SRInv` 的中止事实（`ESXStream.es338_abort`） |
| Early-response soundness | `JInv` 与 `XInv`（后端提交来自派发） | `LInv` 的 `BTile` 与 `NoDup`（`EarlySrc`、`FinalSrc`） |

## 4. 非空性、循环依赖、全局假设与适用范围（INV-F04）

- **非空性。** 每个联合不变量都有可达状态上的实例：`ESE2EWitness.es349` 的五个场景（完整缓冲正常交付、流式正常交付、提前响应、重置、重开）都是可达状态；`ESE2EWitness.es349_body` 说明 `VBody` 的完整相等分支实际出现；`ESE2EWitness.es_f01_witness` 说明交付计数能达到一；各阶段的实例见各自文档（例如 `ESXStreamWitness.zw_multi`、`ESXSyncWitness.hyr_sync`）。全部合同在一个实例上同时成立（`ESE2EWitness.contracts`）。
- **循环依赖。** 没有：每个归纳证明只引用更早证明的不变量（第 1 节的包含关系是一个偏序）；`scripts/check-inv.sh` 检查 INV 小节的前提不假设任何不变量、保持或模拟；守卫与合同都不提到待证结论（[`es-final.md`](es-final.md) 第 4、5 节）。
- **全局假设。** 没有公理：`scripts/check-inv.sh` 与 `scripts/check-es.sh` 对全部定理检查 `Print Assumptions` 为 “Closed under the global context”。
- **适用范围。** 只有安全性（有限执行），活性只以有限前缀上的义务表示（INV-VI）；模拟只有前向形式；适用范围与 ES 相同，见 [`es-final.md`](es-final.md) 第 7 节。

## 5. INV v1.0 冻结（INV-F05）

`scripts/es-freeze.py --set inv` 打印 INV 的核心定义（`INVCore.Invariant`、`INVCore.IndInv`、`BInv`、`YInv`、`YSync`、`CSync`、`ZInv`、`ZCore`、`VBody`）及其展开到的全部 ES、INV 定义，与主要定理（框架定理、各联合不变量的可达性定理、`ESFinal.inv_final`）的陈述，写入 [`inv-v1-freeze.txt`](inv-v1-freeze.txt)。`scripts/check-inv.sh` 运行 `--check`；改变需要 `--write` 并在文档中说明。
