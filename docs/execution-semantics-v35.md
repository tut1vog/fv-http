# ES-VI-F3：双向跨协议端到端定理（ES341–ES350）

ES-VI-F1（[`execution-semantics-v33.md`](execution-semantics-v33.md)）在完整缓冲路径上证明了字段块编解码同步与交付语义保持（ES330），ES-VI-F2（[`execution-semantics-v34.md`](execution-semantics-v34.md)）把流式路径接到 HTTP/2 帧执行（ES340）。两条路径各有自己的交付定理，结论的形状不同。本轮是最后一个证明阶段：用同一个谓词陈述两条路径的端到端结论，证明它在两条路径的每个可达状态上成立，在一个实例上同时满足两条路径的全部合同，并把 IP、SD 与 ES 在 ES270 的同一组见证上接起来。

本轮的原则：
1. **不新建执行模型。** 完整缓冲路径就是 ES330 的联合执行 `ESXResp.YR`，流式路径就是 ES340 的联合执行 `ESXStream.ZR`，两者原样组合。ES01–ES340、INV01–INV230、IP v1.0 没有改动。
2. **同一条执行上的见证。** `EndToEndSafe` 是关于一个路径状态的谓词：它对该状态上客户端下一步可能做出的每个验证交付，给出同一组七项性质，其中的原始请求、所保留的请求信息、转发的回答与后端提交都从这个状态的记录读出。七项性质不是几个独立存在性结论的合取：它们共用同一个原始请求 `o`、同一个回答 `r` 与同一个种类 `k`（`Safe7` 的参数）。
3. **不做循环证明。** 模型约束（守卫、发送策略、合同）与从执行推出的性质分开列出（第 2 节）。四个关系（`orig`、`reqi`、`ans`、`commit`）都只是状态中记录的查找，没有一个提到交付；七项性质把它们与客户端的验证交付联系起来，而交付是 ES240 的一步，由定理全称量化。
4. **不能统一的保留为分路径推论。** 完整缓冲路径上的信息响应与完整正文、流式路径上的提前响应与正文前缀，分别作为分路径推论陈述（ES346、`ESE2EBody.es345_body`）。

新文件：
- `theories/ESE2E.v`：七项性质与 `EndToEndSafe`、两条路径的关系与主定理、沿执行的隔离与至多一次、统一合同记录与总定理（ES341–ES347、ES350，INV231–INV234、INV236–INV240）；
- `theories/ESE2EBody.v`：流式正常响应路径上的完整正文相等（INV235，`es345_body`）；
- `theories/ESE2EBridge.v`：ES270 的同一组见证上的 IP、SD、ES 衔接（ES348）；
- `theories/ESE2EWitness.v`：一个实例上的全部合同与五个场景（ES349）。

不变量见 [`inv-v24.md`](inv-v24.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES341 统一端到端观察关系 | `Safe7 b orig reqi ans commit x mt M o ins r k`：对路径状态的 HTTP/2 一侧 `b` 上流 `x` 的一个验证交付 `(x, mt, M)`，原始请求 `o`、信息响应 `ins`、最终回答 `r`、种类 `k`（`true`：提前响应）满足七项性质；`DelivSafe` 对它取存在；`EndToEndSafe` 对每个可能的下一步交付要求 `DelivSafe`，并要求该路径的编解码同步 `CSync` | `ESE2E.Safe7`、`ESE2E.DelivSafe`、`ESE2E.EndToEndSafe` |
| ES342 身份链 | 完整缓冲：HTTP/2 提交 → 流键 → `xmap` 位置 → 派发位置 → 后端连接位置，每一环单射（复用 ES250）。流式：前端请求 ↔ 流键单射，后端提交位置唯一（由 `LInv` 的 `NoDup` 推出） | `ESE2E.es342_buffered`、`ESE2E.es342_streaming` |
| ES343 正常响应的双向对应 | 正向：流 `x` 的原始请求 `o` 的最终回答 `r` 转换为交付的消息；反向：交付的消息只有这一个原始请求与回答；`o` 有后端提交 | `ESE2E.es343`、`ESE2E.deliv_bidir` |
| ES344 提前响应的对应 | 同样的双向对应；`o` 没有后端提交；不声称前端最终验证 | `ESE2E.es344` |
| ES345 请求与响应语义保持 | 请求：所保留的请求信息对交付所用的方法成立，该方法是流上已验证的 `RequestMethod`；响应：`RespValid`、`cv_seq`、`RespPreserved`。流式正常路径上前端正文、前端验证的请求正文与流上重组请求的正文都等于流已收的全部 DATA，除非流的请求已变坏；提前路径只到前缀 | `ESE2E.es345`、`ESE2EBody.es345_body`、`ESE2EBody.inv235_body` |
| ES346 两条路径的共同保证与差异 | 共同：`EndToEndSafe`。完整缓冲：回答总是最终响应，带之前转发的信息响应，派发的正文是整个 HTTP/2 正文。流式：没有信息响应，可以是提前响应（此时来源请求没有后端提交） | `ESE2E.es346` |
| ES347 重置、中止、关闭、重开后的隔离 | 状态部分：`CSync`（没有流的（槽位，代）编码器为初始状态，计划只在已有流上）。执行部分：沿任意延续，同一流上的两次验证交付回答同一个转发项、同一个原始请求与方法；前端中止的请求，其流此后不再有帧；完整缓冲路径只向可投递、当前代的流发送 | `ESE2E.es347_once_buffered`、`ESE2E.es347_once_streaming`、`ESE2E.es347_abort_streaming`、`ESE2E.es347_send_buffered` |
| ES348 IP、SD、ES 的衔接 | 在 ES270 的前提与 `BridgeScope` 下，同一条具体字节级执行上：IP 的结论（`ESBridgeIP.Concl`）、`xmap` 到具体流的归属（ES267）、IP 提交到 `xmap` 的归属（ES268），以及从这个联合状态出发的响应路径：每个延续都是 `EndToEndSafe`，并且 `xmap` 只在末尾增长 | `ESE2EBridge.es348`、`ESE2EBridge.SafeJ` |
| ES349 联合合同可满足的非空实例 | 一组参数同时满足两条路径的全部合同（`E2EContracts`）；在这组参数下五个执行：完整缓冲的正常交付，流式的正常交付（来源请求有后端提交），流式的提前响应（来源请求没有后端提交、首部已验证、正文未完整），重置后不再交付，重开后新一代从初始编码器状态编码；另有流式正常交付上完整正文相等的左分支实际成立 | `ESE2EWitness.contracts`、`ESE2EWitness.es349`、`ESE2EWitness.es349_body` |
| ES350 主定理 | 在一个合同记录 `E2EContracts` 下，完整缓冲路径的每个可达状态满足 `SafeB`，流式路径的每个可达状态满足 `SafeS`，两者都是 `EndToEndSafe` | `ESE2E.es350_buffered`、`ESE2E.es350_streaming`、`ESE2E.es350` |

## 1. 七项性质

`Safe7` 的七个字段，以及两条路径上关系的含义：

| 性质 | 字段 | 完整缓冲（`orig_b`、`reqi_b`、`ans_b`、`commit_b`） | 流式（`orig_s`、`reqi_s`、`ans_s`、`commit_s`） |
| --- | --- | --- | --- |
| Origin uniqueness | `s7_origin`：`orig x o`，且 `x` 的原始请求只有 `o` | `o` 是 `xmap` 中流键为 `x` 的位置 | `o` 是从 `x` 开始的前端请求 |
| Request integrity | `s7_request`：`reqi o mt`，且 `mt` 是 `x` 上已验证的 `RequestMethod` | HTTP/2 请求对重组消息合法，方法为 `mt`；`o` 的每次派发都是降级结果，方法与正文保持；每个后端提交与写出一致 | 前端验证的首部方法为 `mt`，等于流上验证的方法；前端正文是流已收 DATA 的前缀 |
| Response integrity | `s7_response`：`RespValid`、`cv_seq mt ins r = Some M`、`RespPreserved` | 同 | 同（`ins = []`） |
| Association integrity | `s7_assoc`：`ans x o mt ins r k` | 转发记录第 n 项已发送、是第 n 个后端响应、最终、路由到 `x`、属于 `o`；`ins` 是转发到 `x` 的信息响应；`k = false` | 转发记录第 n 项已发送、来自 `sfw` 第 n 项（种类 `k`）、属于从 `x` 开始的请求 |
| At-most-once delivery | `s7_once`：`x` 上满足 `ans` 的回答只有这一个 | 同 | 同 |
| Lifecycle isolation | `e2e_iso`：`CSync`；沿执行的部分见 ES347 | 同 | 同 |
| Early-response soundness | `s7_early`：`k = true` ⇒ `o` 没有后端提交；`k = false` ⇒ 有 | 只有 `k = false` | 两种都有 |

`EndToEndSafe` 的交付部分对 ES240 的每一步 `step2 b e2 = Some (s', l)`、`bresp l = Some (x, mt, M)` 成立：客户端在这个状态上能做出的任何验证交付都被覆盖，而不只是某一条执行实际做出的交付。

## 2. 模型约束与从执行推出的性质

**模型约束**（定义的一部分，不是定理）：

| 约束 | 位置 | 内容 | 不提到的东西 |
| --- | --- | --- | --- |
| `zguard` | ES331，流式联合步骤 | `SStart` 只用已有流；`LHead` 只接受流上已处理的首部；`LData` 只取到流已收 DATA 的前缀；`LEnd` 只在流的请求为 `RDone`、正文等于已收 DATA、trailers 相同时；`LAbort` 只在流已不可投递时 | 交付、响应、后端提交、转换结果、七项性质中的任何一项 |
| `ZSend` 的发送条件 | ES331 | 只发送 `el` 为真、前端仍服务、可投递、当前代、方法已验证的项；否则丢弃且不编码 | 同上 |
| `YSSend` 的发送条件 | ES320 | 只发送路由到可投递、当前代的流的项 | 同上 |
| `BridgeScope` | ES270 | 只由帧日志与配置数决定（`ESBridgeJoint.bscope_iff`）：每帧被接受、字段块连续、没有 RST_STREAM、DATA 不超过 ES 窗口、并发上限不超过 ES 槽位 | 执行对应、来源一致性、模拟结论 |
| `E2EContracts` | ES349、ES350 | 编解码契约 `Sy`、`sy_init`、`sy_step`；`info = info_st`；ES180 的 `faithful_tr`、`accept_stable`、`RdOnline` 与上下文一致；ES300 的 `Mono`、`PrefixC`、`FinC`、`IVSound`、`LimC`、`Faith`、`Stab`、`ef [] = None`；首部方法一致 `HvC` | 交付、路由、提交、转换结果 |

**从执行推出的性质**（定理）：七项性质的全部内容。特别是：
- 原始请求唯一来自 ES250 的身份链单射（完整缓冲）与 ES332 的单射（流式）；
- 方法是流上已验证的方法来自 ES240 的 `meth_rm` 与 `ZCore`；守卫只要求首部相同，方法一致由 `HvC` 与 ES240 推出；
- 正文：完整缓冲路径上派发的正文等于重组消息的正文（`x_preserve`）；流式路径上前端正文是 DATA 前缀（`ZCore`，由 `LData` 守卫逐步维持），正常路径上的完整相等由 `LEnd` 守卫在验证那一步给出、由 `body_reach` 沿执行保持（之后流的请求只可能保持或变坏，`bstep_done`）；
- 回答与转换来自 `deliv_plan`、`fold_items` 与 `CSync`；
- 后端提交的有无来自 `FinalSrc`、`EarlySrc`（ES335、ES336）与 `deliv_source`；
- 隔离来自 `CSync`、`es338_abort` 与发送记录的前缀关系。

审计结论：`zguard` 的五条约束与发送条件只比较前端状态与 HTTP/2 状态，不含任何待证结论；`BridgeScope` 满足 E1-C 的规则；`E2EContracts` 的十六项都是关于参数函数的性质，在 HTTP 实例上全部已证（`ESE2EWitness.contracts`）。没有一项定理把自己的结论作为前提。

## 3. 证明结构

- `es350_buffered_deliv`：`deliv_source` 给出路由项与身份链，`es330` 给出转换与 `RespPreserved`，`x_h2`、`es250`、`x_preserve` 给出方法与正文，`bytes_queue` 给出后端提交与写出一致；`es350_buffered` 再加 `CSync`。
- `es350_streaming_deliv`：`es340_deliv` 给出 `Deliv340`；`FinalSrc` 给出提交，`EarlySrc` 给出没有提交；`zitems` 至多一项给出至多一次。
- `es347_once_*`：转发记录沿执行只在末尾增长（`ypath_prefix`、`zrt_run`），两次交付由 `es350_*_deliv` 指向同一项。
- `body_reach`：对 `ZR` 归纳。HTTP/2 步骤与发送只让 `RDone` 的流保持 DATA 或变为 `RBad`（`bstep_done`、`brun_done`：非 DATA 帧不改变 DATA；`RDone` 或 `RBad` 上的任何消息事件得到 `RBad`；迟到帧得到 `RBad`）；前端步骤只由 `LEnd` 设置 `l_q`，已验证的请求正文不再改变（`lstep_qfact`、`sstep_qfact`）；`LEnd` 守卫给出 `RDone` 与正文相等。
- `es350`：拆开 `E2EContracts`，分别调用两条路径的主定理，参数相同。
- `es348`：`es270` 给出具体执行、`xmap` 与 IP 归属；客户端帧中没有发送事件（`bevs_nosend`），具体运行提升为完整缓冲联合执行的初始片段（`y_lift2`）；每个延续由 `es350_buffered` 得到 `SafeJ`。

## 4. ES349：联合合同可满足

同一组参数：一条连接的 ES240，`mdec` 请求解码器，`ESXSyncWitness` 的有状态响应编解码 `henc`/`hdec` 及其契约 `hsy`，配置 `pS`；完整缓冲后端为 ES180 的 RFC 写方与读方、nginx 式转发；流式前端为 `ESXStreamWitness` 的实例。`contracts : C349` 证明这一个记录。在这个记录下，由 `es350` 得到：

| 场景 | 执行 | 结论 |
| --- | --- | --- |
| 1 完整缓冲正常交付 | 流 3 的 GET 得到 200（流 1 的 POST 被重置、回答被丢弃） | `SafeBw` |
| 2 流式正常交付 | 流 3 的 GET 得到 200 | `SafeSw`，来源请求 3 有后端提交；`es349_body`：其请求 `RDone`，前端正文 = 验证请求正文 = 重组正文 = 已收 DATA |
| 3 流式提前响应 | 流 1 的 POST 在正文不完整时得到 413 | `SafeSw`，来源请求 1 没有后端提交，流的请求处于 `RBody` |
| 4 重置后不再交付 | 客户端重置流 1，前端中止请求 1，已转发的回答被丢弃 | `SafeSw`，此后任何执行都不再向流 1 发送 |
| 5 重开后的代隔离 | 流 (0,1,3) 的 GET 已回答后连接被丢弃并重开，新一代流 (0,2,1) 的 GET 被回答并交付 | `SafeSw`；新一代的帧从初始编码器状态编码，旧一代的编码器状态不是初始状态 |

## 5. 适用范围

- **有限执行上的安全性。** 所有结论都是对 `YR`、`ZR` 的可达状态（有限执行）陈述的：交付若发生则正确。不声称交付一定发生，没有活性与公平性。
- **抽象编解码契约与规范分帧。** 响应字段块的编解码只由 `Sy`、`sy_init`、`sy_step` 约束；有状态实例只有一项动态表；重放只接受 ES230 的规范分帧，CONTINUATION 分片的字段块不在范围内。
- **分路径的资源与转换前提。** 完整缓冲路径依赖 ES180 的读写合同与上下文一致；流式路径依赖 ES300 的六条合同、`EfC` 与 `HvC`；两条路径共用 `info = info_st`。这些都在 `E2EContracts` 中显式列出，HTTP 实例中全部已证。
- **IP 衔接的范围。** ES348 只在 ES270 的 `BridgeScope` 与一条前端连接内成立，具体执行只覆盖请求方向；响应方向仍是 ES330 的模型，不是具体的字节级执行。
- **模型结论与实现结论。** 这里的定理说明模型中的代理满足七项性质；它们不说明任何真实实现满足它们。守卫与发送条件是模型给代理的规定，真实实现是否遵守是需要另外检查的事情。
- **正文完整相等的边界。** 流式正常路径上的完整相等有一个“流的请求变坏”分支：模型没有约束客户端在 END_STREAM 之后不再发送，迟到的 DATA 或 HEADERS 会使服务端流上的请求变为 `RBad`。排除这一分支需要客户端发送方自动机的进一步结论，未证明。提前响应路径只有前缀关系。

## 6. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **END_STREAM 之后的帧。** `es345_body` 的第二个分支正是：前端已经按完整正文验证并写出请求，HTTP/2 流上又到达了帧，服务端的流请求变坏。模型中这些帧不会进入前端已验证的请求，也不会进入其他请求（DATA 只按流归属）。检查实现：END_STREAM 之后到达的 DATA 是否被当作流错误处理（RFC 9113 第 5.1 节的 half-closed (remote)），还是被追加到已转发的请求或下一个请求的缓冲。
- **提前响应与提交的区分。** 七项性质中“提前响应 ⇒ 没有后端提交”与“最终响应 ⇒ 有后端提交”都由执行推出。实现若把提前响应当作请求完成（例如释放后端连接、把剩余正文当作新请求读入），模型中的这一区分在实现中就不存在。
- **每个流至多一个最终回答。** 模型中一个流只对应 `sfw` 中的一项，提前响应之后不会再有最终响应。实现若在提前响应之后仍转发后端对同一请求的另一个回答，客户端会在同一流上收到两个最终响应，或者把第二个回答错配到其他流。
- **重开后的编码器状态。** 场景 5 说明新一代必须从初始编码器状态开始。实现若在连接重建后沿用旧的 HPACK 动态表，客户端的解码会与代理失步。
- **守卫是检查清单。** `zguard` 的每一条都对应一个实现必须做到的检查：前端使用的首部就是 HTTP/2 层验证过的首部（不重新解析出不同结果）；前端正文只来自本流的 DATA；最终验证只在流完整之后；中止只在流不再可投递之后。

## 7. 证明状态与开放问题

| 项目 | 状态 | 说明 |
| --- | --- | --- |
| 统一端到端谓词与主定理 | 已证（本轮） | `ESE2E.es350`，两条路径同一个谓词 |
| 联合合同可满足 | 已证（本轮） | `ESE2EWitness.contracts`、`ESE2EWitness.es349` |
| 流式正常路径完整正文 | 已证，带“请求变坏”分支 | `ESE2EBody.es345_body`；分支在实例中不发生（`es349_body`） |
| IP、SD、ES 的衔接 | 已证，在 `BridgeScope` 内 | `ESE2EBridge.es348` |
| 一般活性、公平性 | 开放问题 | 只有安全性 |
| 自动重试与恢复 | 开放问题 | 模型中没有自动重试 |
| 完整 HPACK、CONTINUATION 分片的字段块 | 开放问题 | 编解码是抽象契约 |
| 更宽的适用域 | 开放问题 | 多条前端连接、RST/GOAWAY 的桥接、反方向精化、具体的响应方向、流式路径上的信息响应、代理自己生成的回答（例如 502） |
| “请求变坏”分支的排除 | 开放问题 | 需要客户端发送方自动机的结论 |

ES 的证明阶段到此结束，下一步是 ES / INV v1.0 的最终审计与冻结。

## 8. 限制

- 编解码契约、`info_st`、ES180 与 ES300 的合同、`HvC` 都是显式前提，见第 2 节；
- 两条路径的关系按路径定义，`EndToEndSafe` 相同而 `orig`、`reqi`、`ans`、`commit` 的含义不同（第 1 节）；
- 每个前端请求只对应一个 HTTP/2 流；
- 只有有限执行上的安全性。
