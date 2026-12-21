# INV-XXIV：端到端不变量与依赖审计（INV231–INV240）

INV-XXII（[`inv-v22.md`](inv-v22.md)）与 INV-XXIII（[`inv-v23.md`](inv-v23.md)）分别在完整缓冲与流式联合模型上建立了编解码同步与联合不变量。本轮在 ES-VI-F3（[`execution-semantics-v35.md`](execution-semantics-v35.md)）的统一谓词上，把两条路径的不变量收拢为一个端到端结论，并审计它的全部依赖。

新文件：`theories/ESE2E.v`、`theories/ESE2EBody.v`、`theories/ESE2EBridge.v`、`theories/ESE2EWitness.v`。INV01–INV230 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV231 统一不变式 | `EndToEndSafe`：路径状态上的每个可能交付满足 `Safe7` 的七项性质，并且该路径的 `CSync` 成立；两条路径用同一个谓词 | `ESE2E.EndToEndSafe`、`ESE2E.Safe7` |
| INV232 原始提交唯一 | 交付的流只有一个原始请求：完整缓冲为 `xmap` 中的位置（身份链单射），流式为从该流开始的前端请求（单射） | `ESE2E.es342_buffered`、`ESE2E.es342_streaming`、`Safe7.s7_origin` |
| INV233 后端提交来源唯一 | 完整缓冲：每个后端提交经派发位置回到唯一的 `xmap` 位置；流式：前端请求在（连接，代）的提交序列中至多出现在一个位置 | `ESE2E.es342_buffered`、`ESE2E.es342_streaming` |
| INV234 正向与反向身份一致 | 反向：交付只有一个原始请求；正向：对该原始请求，交付是转发给它的回答的转换，且只有这一个回答 | `ESE2E.deliv_bidir` |
| INV235 请求语义 | 所保留的请求信息对交付方法成立，方法是流上已验证的 `RequestMethod`；流式正常路径：已验证请求的正文、前端正文与流上重组请求的正文都等于流已收的全部 DATA，除非流的请求已变坏，并且这一关系在每个可达状态上对每个已验证请求成立 | `ESE2E.es345`、`ESE2EBody.VBody`、`ESE2EBody.body_reach`、`ESE2EBody.inv235_body`、`ESE2EBody.es345_body` |
| INV236 响应语义与编解码同步 | `RespValid`、`cv_seq`、`RespPreserved`；`CSync` 在每个可达状态上成立 | `Safe7.s7_response`、`EndToEndSafe.e2e_iso` |
| INV237 至多一次最终交付 | 一个状态上一个流至多一个回答；沿任意延续，同一流上的验证交付都回答同一个转发项、同一个原始请求与方法 | `Safe7.s7_once`、`ESE2E.es347_once_buffered`、`ESE2E.es347_once_streaming` |
| INV238 提前响应、中止与跨代隔离 | 提前响应的来源请求没有后端提交、最终响应的有；中止请求的流此后不再有帧；只向可投递、当前代的流发送；没有流的（槽位，代）编码器为初始状态 | `Safe7.s7_early`、`ESE2E.es347_abort_streaming`、`ESE2E.es347_send_buffered`、`ESXSync.CSync` |
| INV239 有限执行保持 | 两条路径的每个可达状态都满足 `EndToEndSafe` | `ESE2E.es350_buffered`、`ESE2E.es350_streaming` |
| INV240 接到 ES350 与依赖审计 | `es350` 在一个合同记录 `E2EContracts` 下给出两条路径的结论；合同在一个实例上同时成立 | `ESE2E.E2EContracts`、`ESE2E.es350`、`ESE2EWitness.contracts` |

## 1. INV235 的证明结构

| 事件 | 改变 | 保持 `VBody` 的理由 |
| --- | --- | --- |
| ES240 的非发送步骤（`ZB`） | `zb` | `bstep_done`：`RDone` 或 `RBad` 的流，非 DATA 帧不改变已收 DATA；DATA 或迟到帧使请求变为 `RBad`；其他步骤不改变阶段与 DATA |
| 前端步骤（`ZW`） | `zw` | `sstep_qfact`：已验证的请求正文不变；只有该请求自己的 `LEnd` 设置 `l_q`，守卫给出 `RDone` 与正文相等；新开始的请求未验证 |
| `ZSend` 发送 | `zb`、`zrt`、`zen` | `brun_done` |
| `ZSend` 丢弃 | `zrt` | `zb` 不变 |

`inv235_body` 再用 `FinC`（验证请求的正文就是前端正文）与 ES334（流的请求不坏时重组正文等于已收 DATA）得到三者相等。

## 2. 依赖审计

| 依赖 | 种类 | 来源 |
| --- | --- | --- |
| `zguard`、`ZSend` 与 `YSSend` 的发送条件 | 模型约束 | ES331、ES320 的定义 |
| `Sy`、`sy_init`、`sy_step` | 合同（编解码） | ES321 |
| `info = info_st` | 合同（接收端信息判定） | ES328 |
| `faithful_tr`、`accept_stable`、`RdOnline`、上下文一致 | 合同（完整缓冲路径） | ES180、ES250 |
| `Mono`、`PrefixC`、`FinC`、`IVSound`、`LimC`、`Faith`、`Stab`、`ef [] = None` | 合同（流式路径） | ES290、ES300 |
| `HvC` | 合同（首部方法一致） | ES333 |
| `BridgeScope` | 适用范围（只由帧日志与配置决定） | ES270 |
| `ZInv`、`BInv`、`CSync`、`LInv`、身份链单射 | 已证不变量 | INV221–INV229、ES250、ES330 |

没有一项依赖提到交付、路由结果、后端提交或转换结果；七项性质全部由已证不变量与执行推出。全部合同在 HTTP 实例上已证（`ESE2EWitness.contracts`），`Print Assumptions` 对 `es350`、`es349`、`es348`、`es345_body`、`es349_body` 都是“Closed under the global context”。

## 3. 依赖的已有结论

ES250（`x_chain`、`x_inj`、`x_preserve`、`es250`）、ES270（`es270`、`y_lift2`）、ES320（`deliv_source`）、ES330（`es330`、`CSync`、`deliv_plan`、`fold_items`）、ES334（`es334`）、ES338（`es338_abort`）、ES340（`es340_deliv`、`FinalSrc`、`EarlySrc`、`zinv_reach`）、ES240（`qrecv_shape`、`qsend_shape`、`qfind_qset_same`）。
