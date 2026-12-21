# ES-VI-F2：流式执行接入 HTTP/2 帧执行（ES331–ES340）

ES-VI-F1（[`execution-semantics-v33.md`](execution-semantics-v33.md)）证明了字段块编码器与解码器同步，客户端实际重组并验证交付的消息就是转发响应序列的转换；但这只在 ES250 的完整缓冲联合模型上成立。流式前端（ES300 的请求与后端响应、ES306 的转发记录 `sfw`）的客户端一侧仍是抽象的：请求首部、正文、提前响应都没有连到 ES240 的真实帧。这是 ES-VI-F 的第二个桥接义务（F2）。本轮把它消除：建立流式前端与 ES240 双向帧执行的联合状态，证明联合不变量，并分别证明正常响应与提前响应的交付保证。

本轮的原则：
1. **不新建编解码同步理论。** 同步不变量直接用 ES330 的 `CSync`，只换计划：`zplan` 由本轮的发送记录计算；`csync_step2`、`csync_sends`、`csync_init`、`fold_items`、`cv_preserved` 原样复用。为此把 ES330 中与来源无关的部分抽成 `ESXSync.deliv_plan`（任何计划下，同步成立时，验证交付的消息是对该流整个计划的折叠），`es330` 改为调用它，结论不变。
2. **提前响应在真实帧上。** ES339 的提前响应实例中，HTTP/2 请求首部已验证、请求体只收到一部分、后端提前回答 413，代理按 POST 转换、编码、用 ES240 的发送步骤发出，客户端接收、验证并交付；此时原始请求没有任何后端提交，也没有通过前端最终验证。
3. **两类保证分开，不补造提交见证。** 正常响应：请求身份唯一、方法正确、语义保持、编解码同步、后端完整提交、前端最终验证。提前响应：前四项相同；后两项不声称，并证明该请求在任何连接代上都没有后端提交（`EarlySrc`）。

模型改动：`ESXSync` 增加 `deliv_plan`（`es330` 的证明前半段原样移入）。ES01–ES330 的其余定义与结论、INV01–INV220、IP v1.0 没有改动。

新文件：
- `theories/ESXStream.v`：联合状态与步骤、联合不变量、身份、方法、正文、交付、中止与代隔离、主定理（ES331–ES338、ES340，INV221–INV230）；
- `theories/ESXStreamWitness.v`：HTTP 实例上的提前响应、两流交错、中止、守卫边界（ES339）。

不变量见 [`inv-v23.md`](inv-v23.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES331 联合状态 | `zst`：流式前端 `zw`（ES306 的 `srs`，键是 ES240 的流键）、ES240 的双向执行 `zb`、发送记录 `zrt`、按（槽位，代）的编码器状态 `zen`。`zstep`：ES240 的步骤（响应帧只经 `ZSend` 发出）；ES306 的前端步骤，受 `zguard` 约束；`ZSend` 处理下一个转发项 | `ESXStream.zst`、`ESXStream.zstep`、`ESXStream.zguard`、`ESXStream.ZR` |
| ES332 请求身份对应 | 前端请求 j ↔ HTTP/2 流键 x 一一对应；x 是 ES240 的流，其核心流带原始提交 | `ESXStream.es332` |
| ES333 请求首部 ↔ 已验证方法 | 前端验证过的首部 h 满足 `qmeth y = Some (hm h)`：方法就是 ES240 在同一流上验证的方法，且是该流的 `RequestMethod` | `ESXStream.es333` |
| ES334 正文接收 ↔ DATA | 前端取到的正文是该流已收 DATA 的前缀；流的请求不坏时等于重组消息的正文 | `ESXStream.es334`、`ESXStream.sstep_rfact` |
| ES335 正常响应 | 交付的是发往该流的唯一响应按已验证方法的转换并满足 `RespPreserved`；它回答的请求通过了前端最终验证（`sfin`）、写完，并在同一位置被后端提交 | `ESXStream.es335`、`ESXStream.FinalSrc` |
| ES336 提前响应 | 同样的转换与保持；来源请求唯一；该请求在任何连接代上都没有后端提交；不声称前端验证 | `ESXStream.es336`、`ESXStream.EarlySrc` |
| ES337 复用编解码同步 | 联合执行的每个可达状态上 `CSync (zplan zrt) zen` 成立 | `ESXStream.es337`、`ESXStream.zplan_some`、`ESXSync.csync_sends` |
| ES338 中止、重置、关闭 | 前端中止的请求，其流此后不再收到任何帧；帧只发往仍可投递、属于当前代、请求未中止的流，使用该（槽位，代）的编码器状态与 ES240 的发送步骤；没有流的（槽位，代）编码器为初始状态 | `ESXStream.es338_abort`、`ESXStream.es338_send`、`ESXStream.es338_fresh` |
| ES339 实例 | 提前响应：首部已验证、2 字节正文只收到 1 字节（`RBody`）时，后端提前回答 413，代理转换、编码、发送，客户端验证交付（POST）；没有后端提交、没有前端验证，经 ES336 得到 `EarlySrc`。两流交错：流 1 的 POST 提前得到 413（后端连接 0），流 3 的 GET 正常得到 200（后端连接 1），共用一个 HTTP/2 连接与解码器，两个都交付，经 ES335 得到 `FinalSrc`。中止：客户端重置流 1、前端中止请求 1，已转发的提前响应被丢弃，此后任何执行都不再向流 1 发送。守卫边界：未验证的首部、超出已收 DATA 的正文、流未完成时的最终验证、流仍可投递时的中止都被拒绝 | `ESXStreamWitness.zw_early`、`ESXStreamWitness.zw_early_es336`、`ESXStreamWitness.zw_multi`、`ESXStreamWitness.zw_multi_es335`、`ESXStreamWitness.zw_abort`、`ESXStreamWitness.zw_guards` |
| ES340 主定理 | 每个可达状态上：联合不变量、前端的 ES300 结论，以及任意下一步的验证交付满足 `Deliv340`（正常与提前分开） | `ESXStream.Deliv340`、`ESXStream.es340_deliv`、`ESXStream.Concl340`、`ESXStream.es340` |

## 1. 联合步骤

`zguard` 给出前端步骤与 HTTP/2 执行之间的对应（以下“流”指 `look sm i` 给出的 ES240 流）：

| 前端事件 | 守卫 |
| --- | --- |
| `SStart i x` | x 是 ES240 已有的流（ES306 另外要求 i 与 x 都未用过） |
| `LHead i fs` | 流的首部已处理（`qph ≠ RHead`），`fs` 就是重组消息的首部 |
| `LData i d` | 前端已取正文接上 `d` 仍是流已收 DATA 的前缀 |
| `LEnd i t` | 流的请求完整（`RDone`），正文等于已收 DATA，`t` 等于 trailers |
| `LAbort i` | 流已不可投递（重置、关闭或丢弃） |
| 其他 | 无 |

`ZSend` 取 `sfw` 中下一项 `(x, r, 提前?, el)`：若 `el`、前端仍服务 x（`zalive`）、x 可投递（`elig`）、x 属于当前代（`gen_ok`），且 x 的方法已验证为 m，则按 m 把 `rof r` 转换为最终响应、按 `zen` 分帧、用 ES240 的发送步骤发出，记录 `(x, Some (m, r, F))` 并更新该（槽位，代）的编码器状态；转换不存在时记录 `None`；条件不满足时丢弃（不编码，编码器状态不动）。

## 2. 证明结构

- `zinv_step`（INV221–INV229）：`ZB`：`binv_step`；`bstep_kept`（流保持、提交不变、方法保持、已收帧只增长）给出身份、方法、正文与发送记录；`csync_step2`。`ZW`：`srinv_step`；`sstep_rfact` 说一个请求的首部与正文只因它自己的开始、首部、正文事件改变，守卫给出新值与 ES240 状态的关系；同步不变量不动。`ZSend`：`binv_run`、`brun_kept`、`csync_sends`，计划多出这个响应的事件（`zplan_some`）；丢弃时计划不变（`zplan_none`）。
- `es340_deliv`：`deliv_plan` 给出对流计划的折叠为 `(RDone, M)`；计划中每项都是最终项，`fold_items` 推出恰好一项，于是 `M = cv_seq m [] (rof r)`；发送记录给出该项在 `sfw` 中的位置；`early_route` 或 `final_route`（ES306）给出来源请求 j 及其唯一性；`LRI` 推出 j 的首部已验证，`ZCore` 推出它的方法等于 ES240 的方法；提前分支由 `LInv` 的连接归属与 `NoDup` 推出 j 在任何连接代上都没有提交。
- `es340`：`zr_rrun` 把联合执行的前端部分投影为 ES300 的运行，套用 `es300`。

## 3. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **提前响应之后的剩余请求体。** 在 `zw_early` 中，客户端已经交付了 413，而流 1 的请求仍在 `RBody`：客户端可以继续发送正文。模型中后端连接的这一代在提前响应后冻结（ES300 的 `early_frozen`），前端不会再把字节写进去，也不会把它分配给下一个请求。检查实现：提前响应之后，后端连接是否被复用，剩余的请求体是否可能被当作下一个请求读出。
- **转换所用的方法来自 HTTP/2 流本身。** ES333 与 `ZSend` 使用 ES240 在同一流上验证的方法，而不是前端改写后的请求行或其他流的状态。若实现按其他来源取方法（例如 HEAD 与 GET 混淆），响应正文的分帧会与客户端的期待不一致。
- **前端正文只来自本流已收的 DATA。** INV224 的守卫保证前端写出的正文是本流 DATA 的前缀。共享连接的实现若按连接而不是按流缓冲正文，或在 END_STREAM 之前就做最终校验（如 content-length），正文与请求的归属可能错位。
- **中止后的转发在编码之前丢弃。** `ZSend` 对中止或重置的流不编码；若实现先编码再发现流已重置而不发送，编码器状态前进而解码器不知道（ES330 的线索），后续其他流的字段块错位。

## 4. 证明状态与剩余义务

| 义务 | 状态 | 说明 |
| --- | --- | --- |
| F1 编解码同步 | 已证（ES-VI-F1） | 本轮原样复用 |
| F2 流式路径连到 HTTP/2 帧 | 已证（本轮） | `es340`；守卫 `zguard` 是联合模型的定义，不是外部合同 |
| 前端首部验证与 ES240 验证的方法一致 | 显式前提 `HvC` | HTTP 实例中两者是同一个函数（`hvc2`） |
| 前端最终验证时流已完整 | 只在验证时检查 | 不变量不跨步携带“完整”；正文对应只到前缀（INV224） |
| 流式路径上的信息响应 | 不在模型中 | 后端对每个请求只有一个响应 |
| 自动重试、完整 HPACK、一般活性与公平性 | 开放问题 | 只有安全性 |

ES340 之后原则上不再新增独立执行模型；下一步是端到端总定理（ES-VI-F3）与最终冻结（ES-F/INV-F）。

## 5. 限制

- 编解码契约 `Sy`、`sy_init`、`sy_step` 与 `Hinfo` 沿用 ES330；重放只接受规范分帧；
- 流式前端的六条合同与 `EfC` 沿用 ES300，HTTP 实例中全部已证；
- 每个前端请求只对应一个 HTTP/2 流，`SStart` 不复用流键；
- 只有安全性。
