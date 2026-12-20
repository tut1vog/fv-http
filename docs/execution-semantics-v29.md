# ES-VI-E2-B：部分写入、中止与连接生命周期（ES281–ES290）

ES-VI-E2-A（[`execution-semantics-v28.md`](execution-semantics-v28.md)）只覆盖正常完成路径。它的审阅留下两条边界：
1. `PrefixC` 是前缀保持，不是前缀可实现性（∃q. p ≼ q ∧ Valid(q)）；
2. `ECommit` 是模型条件，不是独立的后端解析提交。

本轮研究请求最终没有合法完成时的情况：已经写出的字节、后端的提交、连接的去留。验收标准是：即使请求最终没有合法完成，执行模型也能对这三件事给出精确保证。

本轮的做法：
- 三条性质分开定义：前缀保持（`PrefixC`）、前缀可实现性（`Realizable`，由增量验证 `IVSound` 维持）、中止安全（`AbortSafe`）；
- 后端有自己的读取器 `bp`，读的是连接上的字节，自己决定提交。状态里没有任何规定说“后端提交 ⇒ 前端合法”，这一条是定理（`backend_commit_sound`），而且有前提；
- 先证明保守策略：写入之前可以取消；部分写入之后关闭连接；重新打开得到新的连接代；后端提交不可撤销；
- 两条反例说明策略的两半各自必要。

新文件：
- `theories/ESStreamLife.v`：通用模型、三条性质、不变量与主定理（ES281–ES288、ES290，INV171–INV180）；
- `theories/ESStreamLifeH2.v`：HTTP/2 → HTTP/1.1 实例，后端是 RFC 参考读取器；合同的证明、ES289 的执行与两条分离结果。

ES01–ES280、INV01–INV170 与 IP v1.0 都没有改动。不变量见 [`inv-v18.md`](inv-v18.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES281 可完成性 | `Realizable h b`：存在正文 b′ ⪰ b 与尾部段，使最终验证接受（h, b′）。它是独立于 `PrefixC` 的性质。两者合起来（`pp_pr`）：可实现的部分请求，其部分翻译是某个合法请求完整翻译的前缀 | `ESStreamLife.Legal`、`ESStreamLife.Realizable`、`ESStreamLife.pp_pr`、`ESStreamLife.fin_realizable` |
| ES282 增量验证合同 | 增量验证 `iv` 在首部和每个正文块上检查。合同 `IVSound`：`iv h b` 为真 ⇒ `Realizable h b`。另一个方向 `IVFin`（最终接受的正文的每个前缀都通过 `iv`）单独定义，保守策略不需要它。实例：把已接收正文补到声明长度，再跑最终验证 | `ESStreamLife.IVSound`、`ESStreamLife.IVFin`、`ESStreamLifeH2.iv2`、`ESStreamLifeH2.iv2_sound` |
| ES283 三种完成，外加后端提交 | 前端验证完成（`l_q`）、写入完成（`l_wr` = 完整翻译）、前端提交记录（`l_fc`，`LFCommit`，要求前两者），三者分开。后端提交是另一回事：它在 `s_bc` 中，由 `LRead` 产生 | `ESStreamLife.lr`、`ESStreamLife.ls`、`ESStreamLife.lstep` |
| ES284 独立的后端读取 | `LRead b g`：后端用自己的读取器 `bp`（`CompStream.mreader`）读连接 b 第 g 代上尚未读的字节；接受就记录（消息，起点，终点）。实例的 `bp` 是 `InstH1.spec_full_mr strict`，即 HTTP/1.1 的 RFC 参考读取器，与前端无关 | `ESStreamLife.lev`、`ESStreamLife.lstep`、`ESStreamLifeH2.bp2` |
| ES285 中止、拒绝与关闭 | 客户端中止（`LAbort`）、增量验证拒绝（`LReject`）、最终验证拒绝（`LRejEnd`）都走同一个 `kill`：什么都没写的请求离开连接（取消）；写过字节的请求留在原处，只做中止标记。关闭（`LClose b`）把当前代标为关闭，连接进入新的一代 | `ESStreamLife.kill`、`ESStreamLife.lstep` |
| ES286 部分写入与中止 | 中止的请求：前端不提交；要么没写任何字节、不在任何连接上，要么是它所在连接代上的最后一个请求，此前的请求都已完整写入并提交，连接字节 = 此前请求的完整翻译拼接 ++ 它的已写字节（`ESAbort.es_xinv` 的形状）。它的已写字节要么是完整翻译，要么是某个合法请求完整翻译的真前缀。此后它的记录不再改变 | `ESStreamLife.abort_shape`、`ESStreamLife.member_output`、`ESStreamLife.abort_frozen` |
| ES287 连接安全复用的充分条件 | 一个连接代只在其上每个请求都有前端提交时才接受新请求（`busy` 为假，代未关闭）；这时它的字节是若干完整合法翻译的拼接，边界确定 | `ESStreamLife.busy`、`ESStreamLife.reuse_boundary`、`ESStreamLife.stream_head_done` |
| ES288 关闭与重新打开后的代隔离 | 关闭的代保持关闭，任何一步都不改变它的字节；新请求只进入当前未关闭的代；更新的代在使用前全空；后端读取按代分开，读一代不影响另一代 | `ESStreamLife.closed_frozen`、`ESStreamLife.LInv`、`ESStreamLife.close_inv`、`ESStreamLife.read_inv` |
| ES289 三个执行 | 正常完成：POST 与 GET 在同一连接上，后端提交区间 (0,48) 与 (48,75)。写入前中止：POST 被取消、离开连接，GET 复用连接从 0 开始提交 (0,27)。部分写入后关闭：POST 的 47 字节留在第 0 代，那一代关闭、没有后端提交、不能再读；GET 在第 1 代从 0 开始提交 | `ESStreamLifeH2.es289_normal`、`ESStreamLifeH2.es289_cancel`、`ESStreamLifeH2.es289_close` |
| ES290 主定理 | 在保守策略（`chk`、`wh`、`cl` 都开）与六条合同下，从初始状态出发的每条有限执行：不变量；中止安全；未完成的请求不会被后端提交；每个请求的输出是完整翻译或合法翻译的真前缀；连接代的形状；此后每一步保持不变量，中止的记录不变，关闭的代不变，复用只在边界上发生。实例：HTTP/2 → HTTP/1.1，后端是 RFC 参考读取器 | `ESStreamLife.Concl290`、`ESStreamLife.AbortSafe`、`ESStreamLife.es290`、`ESStreamLifeH2.es290_h2` |

INV171–INV180 见 [`inv-v18.md`](inv-v18.md)。

## 1. 三条性质及其关系

| 性质 | 定义 | 在模型中由谁维持 |
| --- | --- | --- |
| 前缀保持（PP） | `PrefixC`：p ≼ q ⇒ Tp(p) ≼ Tf(q)，对合法完成 q | 翻译合同（ES274），实例由首部决定推出（`ESStreamLifeH2.contract2`） |
| 前缀可实现性（PR） | `Realizable h b` | 增量验证：每个首部与正文块都要通过 `iv`，`IVSound` 推出 PR（`LRI` 第七项） |
| 中止安全（AS） | `AbortSafe`：后端每个提交都是一个通过前端验证、合法、完整写入的请求，区间恰好是它的字节；每个中止的请求，输出留在原处，是所在代最后的东西，形状见 ES286 | 定理 `abort_safe`，在保守策略与全部合同下 |

蕴含与前提：
- **PP ∧ PR ⇒ 未完成输出是合法翻译的前缀**（`pp_pr`）。只要 FinC。
- **PP ∧ PR ∧ 扣留（`wh`，`LimC`） ⇒ 未完成输出是合法翻译的真前缀**（`unfinished_strict`）。扣留指最终验证之前最多写 `lim h` 字节，`LimC` 要求它小于每个合法完整翻译的长度。
- **真前缀 ∧ 读取器忠实且稳定（`Faith`、`Stab`） ⇒ 后端不接受**（`no_accept_strict`）。
- **以上 ∧ 不复用（`cl`） ⇒ AS**（`abort_safe`、`es290`）。不复用使未完成的请求永远是所在代的最后一个，后端读到它时只剩一个真前缀。

不成立的方向：
- **PP 不推出 PR**：`ESStreamH2.stream_outruns`（E2-A）写出的字节对任何合法完成都不是前缀，而翻译本身满足 PP。
- **PP ∧ PR 不推出 AS，缺扣留时**：`ESStreamLifeH2.no_withhold_commit`。没有前端验证完成，完整翻译就可以写出；客户端中止后，后端照样提交了这个请求。打开扣留，同一串事件被拒绝。
- **PP ∧ PR ∧ 扣留 不推出 AS，缺不复用时**：`ESStreamLifeH2.no_close_misattribution`。部分写入后中止，连接被下一个请求复用；后端唯一的提交覆盖中止请求的 47 字节与下一个请求的第一个字节，正文 "hG" 两个请求都没有，而下一个请求已经带有前端提交。打开 `cl`，同一串事件被拒绝。

## 2. 后端提交的独立语义

后端提交不是状态里的标记，而是 `LRead` 的结果：`bp` 读 `skipn (已读位置) (这一代的字节)`，接受就前移已读位置并记录。`lstep` 不看前端验证，`ls` 也没有任何把两者连起来的字段。`backend_commit_sound` 是在下面的前提下证出来的：

| 前提 | 内容 | 实例中的证明 |
| --- | --- | --- |
| `Mono`、`PrefixC` | 翻译合同 | `ESStreamLifeH2.contract2`（由 `ESStreamLifeH2.hdet2`） |
| `FinC` | 最终请求的首部与正文就是记录里的 | `ESStreamLifeH2.fin2_ok` |
| `IVSound` | 增量验证可靠 | `ESStreamLifeH2.iv2_sound` |
| `LimC` | 扣留长度小于每个合法翻译 | `ESStreamLifeH2.lim2_ok`（声明长度减一，加首部长度） |
| `Faith` | 读取器在空输入上不接受；在合法请求的完整翻译后接任意字节时，读出的就是这个请求，剩余恰是后接的字节 | `ESStreamLifeH2.faith2`，由 `InstH1.spec_full_exact` 与 `ESStreamLifeH2.legal_ok` |
| `Stab` | 接受在延长下保持 | `ESStreamLifeH2.stab2`，即 `InstH1.spec_full_stable` |

不变量里的 `BTile` 一项说明：每一代上前 k 个请求都已验证、完整写入，第 n 个后端提交就是第 n 个请求，区间恰是它的字节，已读位置是前 k 个请求字节的总长。`read_next` 证明下一次读取只能读到第 k+1 个请求，而且它必须已完整写入：如果它未完成，它一定是这一代的最后一个（不复用），剩下的字节是合法翻译的真前缀，读取器不接受。

## 3. 保守策略

| 规则 | 模型中的形式 | 作用 |
| --- | --- | --- |
| 写入之前可以取消 | `kill`：已写为空时清空连接，移出连接列表 | `es289_cancel`：连接不受影响，下一个请求从 0 开始 |
| 部分写入之后关闭连接 | `busy`（`cl` 开时，中止的请求也算忙）：这一代永远不再接受新请求，只能 `LClose` | `es289_close`、`no_close_misattribution` |
| 重新打开得到新的连接代 | `LClose` 使 `s_gen` 加一，旧代标为关闭；`LAssign` 只进入当前代 | `closed_frozen`、`es289_close` |
| 后端提交不可撤销 | `s_bc` 只追加；中止不改变 `s_bc` 与已写字节 | `abort_frozen`、`read_inv`、`BTile` |
| 最终验证之前扣留 | `LWrite` 在 `l_q = None` 时要求已写 ≤ `lim h` | `unfinished_strict`、`no_withhold_commit` |

不在本轮：自动重试、复杂恢复、连接池迁移、新编码。提前响应属于 E2-C。

## 4. 与 ESAbort、ESClose 的对应

`ESAbort.es_xinv` 说：中止后，后端连接上的字节 = 承载者的字节 W ++ 被中止请求的真前缀；`ESAbort.es_x_received`：后端从不收到被中止的请求。本轮的 `abort_shape` 给出同样的形状，承载者换成“这一代此前已提交的请求”；`no_reattribution` 与 `backend_commit_sound` 给出后者：被中止且未完整写入的请求从不是任何后端提交的对象。不同之处：
- 本轮的真前缀是合法翻译的前缀（借助 PR），ESAbort 只说是被中止请求自己的前缀；
- 本轮有连接代：中止后连接必须关闭，后续请求在新的一代，这与 `ESClose` 的关闭后不再写入对应。

## 5. 正常路径回到 ES280（INV180）

没有中止、拒绝、关闭与后端读取的执行，投影 `pr`（去掉中止标记，连接取第 0 代）是 ES-VI-E2-A 模型中的一条执行：`proj_step`、`proj_run`。因此 `Concl280` 对投影成立（`inv180`，实例 `ESStreamLifeH2.inv180_h2`）。这一方向只要求 `cl` 开（两边的 `busy` 才一致），`chk` 与 `wh` 只会让生命周期模型更严格。

## 6. 证明状态与剩余义务

| 义务 | 状态 | 说明 |
| --- | --- | --- |
| 前缀可实现性与前缀保持分开 | 已证 | `Realizable`、`IVSound`、`pp_pr`；PP 不推出 PR 见 `stream_outruns` |
| 后端提交 ⇒ 前端合法 | 已证（条件性） | `backend_commit_sound`，前提见第 2 节；两条前提各有反例 |
| 中止后的输出、连接与后端提交 | 已证 | `abort_shape`、`abort_frozen`、`no_reattribution`、`closed_frozen` |
| `IVFin`（合法请求的前缀都通过增量验证） | 只定义 | 保守策略的安全性不需要它；它是活性方向（合法请求不会被误拒） |
| 实例的增量验证与最终验证的关系 | 部分 | `iv2` 由最终验证构造，`iv2_sound` 已证；补齐正文后的请求是否总被接受没有证明 |
| 后端在连接上流水线 | 不建模 | 一代上一次只有一个未提交的请求 |
| 自动重试、恢复、连接池迁移 | 不在范围 | |
| 分块编码 | 未做 | 实例只用 content-length 分帧（`ReqFwd.QLen`） |
| 提前响应 | 未做 | E2-C |
| 活性 | 未做 | 只有安全性 |

## 7. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **不扣留时，后端提交不等于前端合法**（`no_withhold_commit`）。流式前端若在最终验证之前就把完整的翻译写出，客户端随后取消（RST_STREAM）也拦不住后端处理这个请求。检查实现在 END_STREAM 与尾部段验证之前，是否会写出最后一个正文字节。
- **部分写入后复用连接会错配**（`no_close_misattribution`）。前端认为一个请求被取消、下一个请求已经完成，后端却把两者拼成一个请求，正文是两者都没有的字节。检查实现在取消一个已经写出部分字节的请求之后，是否关闭后端连接而不是放回连接池。
- **前缀保持不够**（`stream_outruns`）。翻译能流式，不代表写出的字节可以完成；累计长度超过声明长度是最直接的例子。增量检查的切入点是每个 DATA 帧写出之前。
- **扣留的长度**（`lim2_ok`）。在 content-length 分帧下，最终验证之前少写一个字节就足以让 RFC 读取器不接受；检查实现是否有类似的“最后一字节等待最终验证”的行为。
- **代的概念**（`closed_frozen`）。连接关闭后的任何读取与写入都只属于旧的一代；实现若在关闭与重连之间复用读取缓冲，就没有这一隔离。

## 8. 限制

- 通用模型的正文是任意字节块，没有与 HTTP/2 帧、流量控制相连；
- 实例的翻译是 `ReqFwd.qwrite`（content-length 分帧，首部复制自 HTTP/2 首部段），不是 `H2Trans.serialize`，也不是 ES250 的 nginx 转发；
- 实例只证明了合同，执行只有 ES289 的五条；
- 一代上一次只有一个未提交的请求；
- 只有安全性，没有活性；
- 只在模型中证明，没有在任何实现上运行。

## 9. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-E2-C | 提前响应与完整缓冲模型的条件等价 |
| ES-VI-E3 | HTTP/1.1 响应 → HTTP/2 流的反向映射 |
| ES-VI-F | 双向跨协议端到端 |
| ES-F | 总结、假设审计、冻结 |
