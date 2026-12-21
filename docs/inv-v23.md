# INV-XXIII：流式执行与 HTTP/2 帧执行的联合不变量（INV221–INV230）

INV-XXII（[`inv-v22.md`](inv-v22.md)）在完整缓冲联合模型上建立了编解码同步不变量。本轮在 ES-VI-F2（[`execution-semantics-v34.md`](execution-semantics-v34.md)）的联合模型上建立流式前端与 ES240 帧执行之间的不变量，同步部分直接复用 `CSync`。

新文件：`theories/ESXStream.v`、`theories/ESXStreamWitness.v`。`ESXSync` 增加 `deliv_plan`（`es330` 的前半段），INV01–INV220 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV221 联合不变式 | `ZInv`：ES306 的 `SRInv`、ES240 的 `BInv`、`ZCore`（身份、方法、正文、发送记录）、以 `zplan` 为计划的 `CSync` | `ESXStream.ZInv`、`ESXStream.ZCore`、`ESXStream.zinv_init`、`ESXStream.zinv_step` |
| INV222 提交身份与流式请求身份唯一对应 | 每个前端请求有流键，每个流键是 ES240 的流；请求 ↔ 流键为单射；流的提交在执行中不变 | `ESXStream.ZCore`、`ESXStream.es332`、`ESXStream.bstep_kept` |
| INV223 方法上下文一致 | 前端验证过的首部的方法等于 ES240 在同一流上验证的方法，并且一经验证不再改变 | `ESXStream.ZCore`、`ESXStream.es333` |
| INV224 正文推进与 DATA 投影一致 | 前端取到的正文是本流已收 DATA 的前缀；已收帧只增长 | `ESXStream.ZCore`、`ESXStream.es334`、`ESXStream.Kept` |
| INV225 正常响应转换保持来源与语义 | 交付消息是按已验证方法的转换，`RespPreserved` 成立；来源请求经前端最终验证并被后端在同一位置提交 | `ESXStream.es335`、`ESXStream.FinalSrc` |
| INV226 提前响应来源唯一且不产生伪提交 | 来源请求唯一；它在任何（连接，代）的提交序列中都没有提交；不声称验证 | `ESXStream.es336`、`ESXStream.EarlySrc` |
| INV227 流式路径上的编解码同步 | 每个可达状态上 `CSync (zplan zrt) zen`；每个已发送项带已验证的方法与它的帧 | `ESXStream.es337`、`ESXStream.ZCore` |
| INV228 重置与跨代交付隔离 | 中止请求的流此后不再收到帧；帧只发往可投递、当前代、请求未中止的流；没有流的（槽位，代）编码器为初始状态 | `ESXStream.zabort_step`、`ESXStream.es338_abort`、`ESXStream.es338_send`、`ESXStream.es338_fresh` |
| INV229 有限执行保持不变量 | 每个可达状态满足 `ZInv` | `ESXStream.zinv_reach`、`ESXStream.zrun_reach` |
| INV230 接到 ES340 | `Concl340`：`ZInv`、前端的 ES300 结论（`Concl300`）、任意下一步的验证交付满足 `Deliv340`；复用 ES300、ES306（ES310 阶段的流式路由）与 ES330 的 `deliv_plan`、`fold_items`、`csync_*` | `ESXStream.Concl340`、`ESXStream.es340` |

## 1. 证明结构

| 事件 | 改变 | 保持 `ZInv` 的理由 |
| --- | --- | --- |
| ES240 的非发送步骤（`ZB`） | `zb` | `binv_step`；`bstep_kept`：流保持、提交与方法不变、已收帧只增长；`csync_step2` |
| 前端步骤（`ZW`） | `zw` | `srinv_step`；`sstep_rfact` 与守卫：新首部的方法等于流的方法，新正文仍是 DATA 的前缀；新请求的流键来自守卫 |
| `ZSend` 发送 | `zb`、`zrt`、`zen` | `binv_run`、`brun_kept`；`csync_sends`，计划多出该响应的事件（`zplan_some`） |
| `ZSend` 丢弃 | `zrt` | 计划不变（`zplan_none`） |

## 2. 依赖

ES300（`es300`、`RInv`、`LRI`）、ES306（`srinv_step`、`early_route`、`final_route`、`r_keep_abort`）、ES240（`binv_step`、`binv_run`、`meth_rm`、`shared_identity`、`qmsg_meth`）、ES330（`CSync`、`csync_init`、`csync_step2`、`csync_sends`、`deliv_plan`、`fold_items`）、ES316（`cv_seq`、`cv_preserved`）。
