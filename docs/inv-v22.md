# INV-XXII：字段块编解码同步的联合不变量（INV211–INV220）

INV-XXI（[`inv-v21.md`](inv-v21.md)）把每个流发出的帧与代理为路由到它的条目发出的帧逐帧对应，但没有联系代理的字段块编码器与客户端的解码器。本轮在 ES-VI-F1（[`execution-semantics-v33.md`](execution-semantics-v33.md)）的模型上建立同步不变量，并由它推出客户端交付的整个消息是转换结果。

新文件：`theories/ESXSync.v`、`theories/ESXSyncWitness.v`。`ESXResp` 的编码器状态改为按（槽位，代）索引，类型 `Ex` 与解码器状态类型分开。INV01–INV210 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV211 同步不变式 | `CSync pl en s`：每个活的连接上重放在途帧成功，结束状态与这一（槽位，代）的编码器状态满足 `Sy`；每个流的已折叠事件加在途事件等于计划；没有流的（槽位，代）编码器为初始状态。`YSync`：联合状态上以 `planx` 为计划、`yen` 为编码器状态的 `CSync` | `ESXSync.CSync`、`ESXSync.YSync` |
| INV212 已编码字段块有唯一来源 | 计划只由转发项计算：每个已发送项按位置对应唯一交出的响应与原始请求，它的事件只出现在目标流的计划中；每个字段块只为这个响应编码一次 | `ESXSync.itx`、`ESXSync.planx`、`ESXSync.itx_in`、`ESXSync.planx_some` |
| INV213 在途字段块保持连接顺序 | 在途事件按队列顺序重放；每个流的计划是“已折叠 ++ 按连接顺序在途的本流事件” | `ESXSync.CSync`（`cs_conn`）、`ESXSync.rpc` |
| INV214 分片不改变解码 | 把队列分成两段重放等于整体重放；DATA 帧不改变解码器状态；其他流的帧插在中间不改变本流的事件 | `ESXSync.rpc_app`、`ESXSync.rpc_sids` |
| INV215 共享状态不破坏字段归属 | 每个重放事件带它所在帧的流号；接收一帧只改变这个流的折叠，其他流的“已折叠 + 在途”不变 | `ESXSync.rpc_sids`、`ESXSync.sid_other`、`ESXSync.csync_recv` |
| INV216 丢弃与重置路径保持必要的状态更新 | 解码失败时连接重置为初始解码器、没有在途帧；丢弃、重置、GOAWAY 等提升事件保持不变量；转发时丢弃的响应不编码，编码器状态不动 | `ESXSync.csync_recv`、`ESXSync.csync_lift`、`ESXSync.csync_step2` |
| INV217 新连接代从初始状态开始 | 新一代的解码器为 `d0`；编码器状态按（槽位，代）索引，没有流的（槽位，代）为 `en0` | `ESXSync.CSync`（`cs_fresh`）、`ESXSync.keys_fresh`、`ESXSync.csync_lift` |
| INV218 交付保持状态码、正文、字段与 trailers | 交付的消息 M 等于 `cv_seq` 的结果：信息字段块、最终字段、正文、trailers 全部确定，`RespPreserved` 成立 | `ESXSync.es330`、`ESXSync.fold_items` |
| INV219 有限执行保持不变量 | 每条有限执行满足 `YSync` | `ESXSync.ysync_reach` |
| INV220 接到 ES330 并加强 ES320 | `Concl330`：ES320 的 `Concl320`，加上 `YSync`，加上任意下一步的验证交付满足 `Deliv330` | `ESXSync.Concl330`、`ESXSync.es330_main` |

## 1. 证明结构

| 事件 | 改变 | 保持 `YSync` 的理由 |
| --- | --- | --- |
| ES240 `XRecv`（响应方向） | 解码器、队列头、一个流的折叠 | `csync_recv`：解码器沿重放前进；解码失败时连接重置 |
| 提升事件（打开、关闭、丢弃、开始、重置） | 槽位、连接、流 | `csync_lift`：被重置的连接为初始状态；新流无计划 |
| 请求方向的步骤 | 请求连接 | `csync_step2`：响应连接与流不变 |
| `YSSend` | 编码器（目标流的槽位与代）、队列 | `csync_sends`：重放多出这个响应的事件，`Sy` 由 `sy_step` 保持 |
| `YSDrop`、`YSNone` | 只有 `yrt` | 没有帧，计划不变（`planx_none`） |

## 2. 依赖

`ESXResp`（`YR`、`yinv_reach`、`deliv_source`、`es320`）、ES240（`bresp_sound`、`xstep_del`）、ES228（`es228_step`）、ES230（`canon`、`mfold`）、ES311–ES317（`cv_seq`、`cv_preserved`）。
