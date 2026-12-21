# ES v1.0：执行语义的最终总结、审计与冻结（ES01–ES350，ES-F01–ES-F08）

本文是执行语义（ES）研究线的最终文档。ES01–ES350 的证明主体在 [`execution-semantics-v1.md`](execution-semantics-v1.md) 到 [`execution-semantics-v35.md`](execution-semantics-v35.md) 中逐阶段给出；本文回答研究问题，给出统一定理入口与依赖图，审计全部合同、守卫与适用范围，登记开放问题，并说明 ES v1.0 的冻结方式。不变量一侧的最终总结见 [`inv-final.md`](inv-final.md)。

## 研究问题与回答

> 在 HTTP/2 多路复用前端与 HTTP/1.1 顺序后端组成的系统中，能否通过形式化执行语义与归纳不变量，证明请求和响应在并发、协议转换、流式传输及异常终止过程中保持端到端的身份与语义一致性？

**回答：可以，在明确的执行模型、转换合同、资源约束与连接生命周期策略下，已经建立了条件性的端到端安全证明。** 统一入口是 `ESFinal.es_final`：在一个合同记录 `ESE2E.E2EContracts` 下，完整缓冲与流式两条路径的每个可达状态都满足同一个七项性质谓词 `ESE2E.EndToEndSafe`，并且每条执行在每个流上至多做出一次验证的最终交付。这个结论只在模型中成立，四个层次必须分开：

| 层次 | 当前结论 | 依据 |
| --- | --- | --- |
| 数学模型内部的安全性 | 已建立 | `ESFinal.es_final`、`ESFinal.es_final_body`、`ESFinal.inv_final`；全部定理闭合，没有公理 |
| 协议参考语义的实例 | 已建立，有明确范围 | `ESE2EWitness.contracts` 在 HTTP 实例上证明全部十六项合同；`ESE2EWitness.es349` 的五个场景非空；RFC 参考读写方、HTTP/2 帧语义、规范分帧与一项动态表的编解码 |
| 具体实现与模型的对应 | 部分建立，依赖其他研究线 | `ESE2EBridge.es348` 在 ES270 的 `BridgeScope` 内把 IP 的字节级 HTTP/2 执行接到完整缓冲路径（只覆盖请求方向、一条前端连接）；其余对应由 IP、IL、PS 等研究线处理 |
| 真实部署系统的安全性 | 不能由 ES350 单独推出 | 守卫与发送条件是模型给代理的规定，真实实现是否遵守需要另外检查；响应方向、完整 HPACK、自动重试、活性都在范围外 |

## 1. 统一定理入口与依赖图（ES-F03）

`theories/ESFinal.v` 在一组参数（两条路径共用）与一个合同记录下给出三条入口定理：

| 定理 | 内容 |
| --- | --- |
| `ESFinal.es_final` | 完整缓冲路径（`ESXResp.YR`）的每个可达状态满足 `SafeB`，流式路径（`ESXStream.ZR`）的每个可达状态满足 `SafeS`，两者都是 `EndToEndSafe`（ES350）；两条路径的每条执行在每个流上至多一次验证的最终交付（ES-F01） |
| `ESFinal.es_final_body` | 流式正常响应回答的请求，其验证请求正文、前端正文与流上重组请求的正文都等于该流已收的全部 DATA，除非流的请求已变坏（INV235） |
| `ESFinal.inv_final` | 这些结论背后的不变量在每个可达状态上成立：`YInv`、`YSync`、`ZInv`、`VBody` |

核心定理的依赖（箭头指向使用者）：

```mermaid
graph LR
  ES180["ES180 HTTP/1.1 双向联合<br/>ESJointMain.es180_joint"] --> ES250
  ES190["ES190 多路复用"] --> ES200["ES200 终止"] --> ES210["ES210 流量控制"] --> ES220["ES220 帧层"] --> ES230["ES230 响应消息"] --> ES240["ES240 双向帧执行<br/>ESBiMain.es240"]
  ES240 --> ES250["ES250 跨协议联合（完整缓冲）<br/>ESXMain.es250"]
  ES250 --> ES260["ES260 IP 桥接"] --> ES270["ES270 完整执行桥接<br/>ESBridgeJoint.es270"]
  ES250 --> ES310["ES310 响应路由"] --> ES320["ES320 响应转换与交付"] --> ES330["ES330 编解码同步<br/>ESXSync.es330"]
  ES280["ES280 流式前缀"] --> ES290["ES290 中止与生命周期"] --> ES300["ES300 流式请求与响应<br/>ESStreamResp.es300"]
  ES300 --> ES306["ES306 流式路由"]
  ES306 --> ES340["ES340 流式接入帧执行<br/>ESXStream.es340"]
  ES240 --> ES340
  ES330 --> ES340
  ES330 --> ES350["ES350 端到端<br/>ESE2E.es350"]
  ES340 --> ES350
  ES340 --> BODY["INV235 完整正文<br/>ESE2EBody.es345_body"]
  ES270 --> ES348["ES348 IP、SD、ES 衔接<br/>ESE2EBridge.es348"]
  ES330 --> ES348
  ES240 --> F01["ES-F01 至多一次交付事件<br/>ESE2EOnce.es_f01_*"]
  ES350 --> FINAL["ESFinal.es_final"]
  F01 --> FINAL
  BODY --> FINAL
```

完整的逐文件依赖由 `scripts/dep-graph.py` 生成；冻结清单（第 8 节）列出每条主要陈述及其展开到的全部 ES、INV 定义。

## 2. ES-F01：实际最终交付事件至多一次

ES347 与 `Safe7.s7_once` 说同一流上的验证交付都回答同一个转发项；它们还没有说“交付事件本身”只发生一次。ES-F01 在执行历史上直接计数：

- `ESE2EOnce.Tr S Ev St lab s L s'`：从 `s` 到 `s'` 的一条执行，`L` 是它按顺序做出的验证交付（每一步的标签 `lab`）；`ESE2EOnce.dcount x L` 是其中流 `x` 上的个数。
- 关键事实在 ES240 层：客户端在一个流上的消息一旦完整（`RDone`）或变坏（`RBad`）就保持如此，任何步骤都不再在该流上交付（`ESE2EOnce.xstep_fin`、`ESE2EOnce.bstep_fin`、`ESE2EOnce.brun_fin`）；一次交付使该流的消息完整（`ESE2EOnce.bstep_deliv_fin`，复用 ES217 的 `recv_deliver`）。证明只用 ES240 的步骤定义，不需要任何不变量。
- `ESE2EOnce.tr_once` 是一般的计数论证；`ESE2EOnce.es_f01_streaming` 与 `ESE2EOnce.es_f01_buffered` 分别对 ES340 的 `zstep` 与 ES330 的 `YStep` 实例化：任意执行（从任意状态开始，特别是从初态开始）中，每个流上的验证最终交付至多一次，并且交付之后该流的消息处于完整状态。
- `ESE2EWitness.es_f01_witness`：场景 2 的交付步骤被实际执行，执行历史在流 3 上恰有一次交付。

## 3. ES01–ES350 阶段总结（ES-F02）

| 阶段 | 编号 | 主要结论 | 主定理 | 文档 |
| --- | --- | --- | --- | --- |
| ES-I、ES-II | ES01–ES20 | 异步 FIFO 执行被同步执行模拟；链级安全迁移到异步执行 | `ESChainAsync.es_h2_async` | v1、v2 |
| ES-III、ES-III-B | ES21–ES40 | 部分写入、中止与关闭下的边界安全与终态完整性 | `ESAbortChain.es_h2_xboundary` | v3、v4 |
| ES-IV-A 到 ES-IV-D | ES41–ES80 | 逻辑请求身份、重试授权、可观察性、最大可靠重试策略的可执行精确判定 | `ESRetryConc.es_z_safe`、`ESObsDec.es_exec_o01` | v5–v8 |
| ES-R-I | ES81–ES90 | HTTP/1.1 历史的反向可达性按层级回答 | `ESReach.contract_layer` | v9 |
| ES-V-A 到 ES-V-D | ES91–ES130 | 连接池组合、有限资源精化、跨客户端共享、两者统一 | `ESPool.es_pool_safe`、`ESRes.res_safe`、`ESUnify.unify_safe` | v10–v13 |
| ES-V-E 到 ES-V-G | ES131–ES160 | 请求响应对应、后端生成来源、响应字节流 | `ESResp.resp_owner`、`ESGen.gen_e2e`、`ESBytes.bytes_e2e` | v14–v16 |
| ES-V-H、ES-V-I | ES161–ES180 | 终止与未完成的交换、HTTP/1.1 双向联合闭合 | `ESJointMain.es180_joint` | v17、v18 |
| ES-VI-A 到 ES-VI-C | ES181–ES210 | 多路复用流模型、终止与处理证据、流量控制 | `ESMuxMain.es190_mux`、`ESMuxTermMain.es200`、`ESFlowMain.es210_es200` | v19–v21 |
| ES-VI-D1 到 ES-VI-D3 | ES211–ES240 | 帧与字段块、响应消息语义、请求方向与双向帧执行 | `ESFrameMain.es220`、`ESMsgMain.es230`、`ESBiMain.es240` | v22–v24 |
| ES-VI-E1 到 ES-VI-E1-C | ES241–ES270 | 跨协议联合执行（完整缓冲）、与 IP 的语义与完整执行桥接 | `ESXMain.es250`、`ESBridgeJoint.es270` | v25–v27 |
| ES-VI-E2-A 到 ES-VI-E2-C | ES271–ES300 | 流式转发、中止与连接生命周期、流式请求与响应的联合生命周期 | `ESStream.es280`、`ESStreamLife.es290`、`ESStreamResp.es300` | v28–v30 |
| ES-VI-E3-A、ES-VI-E3-B | ES301–ES320 | 响应到原始流的路由、响应转换、分帧与实际交付 | `ESXRoute.es310`、`ESXResp.es320` | v31、v32 |
| ES-VI-F1、ES-VI-F2 | ES321–ES340 | 字段块编解码同步、流式执行接入 HTTP/2 帧执行 | `ESXSync.es330`、`ESXStream.es340` | v33、v34 |
| ES-VI-F3 | ES341–ES350 | 双向跨协议端到端定理、联合合同可满足、IP 衔接 | `ESE2E.es350`、`ESE2EWitness.es349`、`ESE2EBridge.es348` | v35 |
| ES-FINAL | ES-F01–ES-F08 | 交付事件至多一次、统一入口、审计与冻结 | `ESE2EOnce.es_f01_buffered`、`ESE2EOnce.es_f01_streaming`、`ESFinal.es_final` | 本文 |

## 4. 合同审计（ES-F04）

`ESE2E.E2EContracts` 的十六项都是关于模型参数（函数）的性质，没有一项提到交付、路由、提交或转换结果。HTTP 实例上的证明都在 `ESE2EWitness.contracts` 中：

| 合同 | 路径 | 含义 | HTTP 实例 |
| --- | --- | --- | --- |
| `c_sy_init`、`c_sy_step` | 共用 | 编解码契约：初始状态相关，编码后解码得到原字段并保持相关 | `ESXSyncWitness.hsy_init`、`ESXSyncWitness.hsy_step`（一项动态表） |
| `c_info` | 共用 | 接收端的信息响应判定是 `info_st` | 定义相等 |
| `c_faithful`、`c_stable` | 完整缓冲 | ES180 读方忠实于写方、接受稳定 | `CompInst.spec_view_faithful`、`CompInst.spec_view_stable` |
| `c_online` | 完整缓冲 | 响应读方在线分帧 | `ESBytesRFC.rfc_online` |
| `c_ctx` | 完整缓冲 | 后端读取上下文与派发请求一致 | `ESXHttp.hx_hcx` |
| `c_mono`、`c_prefix` | 流式 | 部分翻译单调、前缀合同 | `ESStreamLifeH2.contract2` |
| `c_fin` | 流式 | 最终验证保持首部与正文 | `ESStreamLifeH2.fin2_ok` |
| `c_iv` | 流式 | 增量验证可靠 | `ESStreamLifeH2.iv2_sound` |
| `c_lim` | 流式 | 扣留上限合同 | `ESStreamLifeH2.lim2_ok` |
| `c_faith`、`c_stab` | 流式 | 后端读取器忠实、稳定 | `ESStreamLifeH2.faith2`、`ESStreamLifeH2.stab2` |
| `c_ef` | 流式 | 空字节不产生提前响应 | `ESStreamRespH2.efc2` |
| `c_hv` | 流式 | 前端首部验证与 ES240 验证的方法一致 | `ESXStreamWitness.hvc2` |

## 5. 守卫、范围与模型内置约束审计（ES-F05）

| 约束 | 位置 | 性质 | 必要性见证 |
| --- | --- | --- | --- |
| `zguard` 的五条（开始、首部、正文、最终验证、中止） | ES331 | 模型约束：只比较前端状态与 HTTP/2 状态 | `ESXStreamWitness.zw_guards` 给出被拒绝的步骤 |
| `ZSend` 的发送条件（`el`、前端仍服务、可投递、当前代、方法已验证） | ES331 | 模型约束（代理的发送策略） | `ESXStream.es338_send` 说明它们在发送时成立 |
| `YSSend` 的发送条件（可投递、当前代） | ES320 | 模型约束 | `ESE2E.es347_send_buffered` |
| `bx_ok`、`lift_ok`（ES240 的步骤前提） | ES240 | 模型约束：响应帧只为已验证方法的流发送，`MEnd` 只在方法已知时 | — |
| 保守策略：最终验证前扣留、部分写入后关闭、新连接代 | ES290 | 模型约束（代理策略） | `ESStreamLifeH2.no_withhold_commit`、`ESStreamLifeH2.no_close_misattribution` |
| `BridgeScope`：每帧被接受、字段块连续、没有 RST_STREAM、DATA 不超过 ES 窗口、并发不超过 ES 槽位 | ES270 | 适用范围，只由帧日志与配置决定（`ESBridgeJoint.bscope_iff`） | `ESBridgeJoint.bound_rst` 等三个边界实例 |
| 规范分帧 | ES230、ES330 | 范围：重放只接受规范分帧 | — |
| 每个前端请求只对应一个 HTTP/2 流 | ES306 | 模型约束 | — |

审计结论：没有一项约束或合同包含待证结论（交付、路由、来源、提交或模拟）；七项性质与 ES-F01 都由执行推出。`Print Assumptions` 对全部 ES 定理为 “Closed under the global context”（`scripts/check-es.sh`）。

## 6. 三类执行的保证差异（ES-F06）

| 性质 | 完整缓冲（正常） | 流式正常响应 | 流式提前响应 |
| --- | --- | --- | --- |
| 原始请求唯一 | 是（`xmap` 位置） | 是（前端请求） | 是（前端请求） |
| 方法是流上已验证的方法 | 是 | 是 | 是 |
| 请求正文 | 派发正文 = HTTP/2 重组正文 | 前端正文 = 验证请求正文 = 已收全部 DATA，除非流的请求变坏 | 只是已收 DATA 的前缀 |
| 前端最终验证 | 是（HTTP/2 交付即完整请求） | 是 | 不声称 |
| 后端提交 | 有 | 有，同一位置 | 在任何连接代上都没有 |
| 响应转换与 `RespPreserved` | 是，带信息响应 | 是，没有信息响应 | 是，没有信息响应 |
| 每流至多一个回答 | 是 | 是 | 是 |
| 交付事件至多一次（ES-F01） | 是 | 是 | 是 |
| 编解码同步与代隔离 | 是 | 是 | 是 |
| 与 IP 的衔接 | 在 `BridgeScope` 内（ES348） | 无 | 无 |

## 7. 开放问题、限制与形式化边界（ES-F07）

冻结后统一登记，不再扩充当前研究线：

| 开放问题 | 说明 |
| --- | --- |
| 一般活性与公平性 | 只有有限执行上的安全性；不声称交付一定发生 |
| 自动重试与复杂恢复 | 端到端模型中没有自动重试（重试只在 ES-IV 的 HTTP/1.1 模型中） |
| 完整 HPACK 与任意字段块分片 | 编解码是抽象契约，实例只有一项动态表；重放只接受规范分帧 |
| 多连接与更宽范围的字节级精化 | ES348 只在 `BridgeScope` 与一条前端连接内；RST/GOAWAY、反方向精化、具体响应方向未桥接 |
| 流式路径的信息响应 | 流式后端对每个请求只有一个响应 |
| “请求变坏”分支的排除 | 需要客户端发送方自动机的结论（END_STREAM 之后不再发送） |
| 代理自行生成的响应 | 例如 502；没有翻译或不可投递的响应只被丢弃 |
| 具体实现与端到端执行模型的全面对应 | 只有 ES348 的请求方向衔接 |

其余限制见各阶段文档的限制一节，入口在 [`limitations.md`](limitations.md)。

## 8. ES v1.0 冻结（ES-F08）

`scripts/es-freeze.py` 与 IL、PS 的冻结机制相同：核心定义（`EndToEndSafe`、`Safe7`、`E2EContracts`、两条路径的关系、`YStep`、`zstep`、`zguard`、`CSync`、`cv_seq`、`RespPreserved`、`bstep`、`RequestMethod`、`BridgeScope`、`Tr`、`dcount` 等）及其展开到的全部 ES、INV 定义用 `Print`（`Set Printing All`）打印，主要定理（`ESFinal` 的入口、ES341–ES350、ES-F01、各阶段主定理）只用 `Check` 打印陈述，每段文本连同 SHA-256 写入 [`es-v1-freeze.txt`](es-v1-freeze.txt)。`scripts/check-es.sh` 运行 `scripts/es-freeze.py --check`：任何核心定义、其展开或主要陈述的改变都会失败。证明、注释、辅助引理、新实例与新文件不受影响。有意解冻需要 `scripts/es-freeze.py --write` 并在文档中说明。
