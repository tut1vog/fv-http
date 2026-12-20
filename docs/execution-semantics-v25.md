# ES-VI-E1：HTTP/2 前端到 HTTP/1.1 后端的跨协议联合执行（ES241–ES250）

ES-VI-D3（[`execution-semantics-v24.md`](execution-semantics-v24.md)）给出了 HTTP/2 一侧的双向执行 ES240：每个交付的请求满足 `ReqValid`，方法来自同一流上已验证的首部。ES180（[`execution-semantics-v18.md`](execution-semantics-v18.md)）给出了 HTTP/1.1 一侧的字节级联合执行：提交、派发、多后端连接、写出、后端解析与响应归属。本轮把两者放进同一条执行：

- 联合状态 = HTTP/2 前端的双向状态 + HTTP/1.1 侧的 ES180 状态 + 代理的翻译记录（ES241）；
- 联合步骤交错两侧的事件；HTTP/2 一侧交付请求的那一步，代理在同一步把翻译结果作为新的 HTTP/1.1 提交（ES242）；
- 从原始提交到 HTTP/2 流、再到 HTTP/1.1 派发位置与后端连接位置的身份链由执行推出，没有假设跨协议归属函数（ES243）；
- 翻译、写出与 IP 的意图保持接入同一条执行（ES244、ES245、ES248）；
- 联合执行投影到 ES240 与 ES180 的执行（ES246、ES247）；
- 实例：两个流乱序完成、顺序派发、两个后端连接（ES249）；
- 总定理 ES250。

第一轮采用完整缓冲：请求在 HTTP/2 一侧交付（重组完成、`H2Msg.accept` 接受）之后才提交给 HTTP/1.1 侧。流式转发、部分写入与提前响应留给 ES-VI-E2。

新文件：
- `theories/ESXJoint.v`：联合状态、事件与步骤，两个投影与两个提升（ES241、ES242、ES246、ES247）；
- `theories/INVX.v`：HTTP/1.1 侧单连接上的派发顺序（INV137 的核心引理）；
- `theories/ESXMain.v`：身份链、单射、保持、顺序、联合不变量与总定理（ES243、ES250，INV131–INV140）；
- `theories/ESXHttp.v`：完整 HTTP 实例与 IP 接入（ES244、ES245、ES248）；
- `theories/ESXWitness.v`：实例（ES249）。

ES01–ES240 与 INV01–INV130 的定义没有改动，IP v1.0 没有改动。HTTP/2 一侧直接复用 `ESBi.bstep`，HTTP/1.1 一侧直接复用 `ESBytes.BStep`。不变量见 [`inv-v14.md`](inv-v14.md)。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES241 联合执行状态 | `xst` 有三个部分：HTTP/2 前端状态 `xh2`（ES240 的 `bstate`）、HTTP/1.1 侧状态 `xh1`（ES180 的 `bstate`，请求类型取 `Spec.request`）、代理的翻译记录 `xmap`（按 HTTP/1.1 提交编号排列的 `(流键, HTTP/2 请求)`）。初态是两侧各自的初态与空记录 | `ESXJoint.xst`、`ESXJoint.XInit`、`ESXJoint.XReach` |
| ES242 事件与共享调度 | 三类联合步骤：HTTP/2 一侧不交付请求的步骤（`XS2`）；HTTP/2 一侧交付请求 `(x, q)` 的步骤，同一步在 HTTP/1.1 侧提交 `UESubmit (length xmap) (h1_req t q)`，并把 `(x, q)` 追加到 `xmap`（`XS2d`）；HTTP/1.1 侧不是提交的步骤（`XS1`）。两侧各自的全局顺序不要求一致；新提交使用新的客户端编号，所以没有跨后端连接的全局 FIFO | `ESXJoint.XStep`、`ESXJoint.xsubmit`、`ESXJoint.bstep_sub`、`ESXJoint.dels_once` |
| ES243 身份链 | 每个 HTTP/1.1 派发位置 `pp = (g1, r)` 都有唯一的来源：`xmap` 第 `g1` 项是 `(x, q)`，`r = h1_req t q`，`q` 满足 `ReqValid`，流 `x` 的 `RequestMethod` 是 `q` 的方法，派发写在后端连接 `(k, gn)` 的第 `j` 个位置（`JId`）。链 `g2 → x → g1 → pp → (k, gn, j)` 的每一环都由执行推出 | `ESXMain.x_chain`、`ESXJoint.x_sub_src`、`ESJoint.JId` |
| ES244 接入 `H2Msg.accept` | 每个派发的请求都是某个被 `H2Msg.accept` 接受的 HTTP/2 请求的降级 `h1_req t q`；翻译干净且由 DATA 定界时，每个 HTTP/1.1 配置读降级自己的序列化，都恰好读出这个请求 | `ESXHttp.hx_accept`、`ESXHttp.hx_down`、`DowngradeAgree.from_data_reads_one` |
| ES245 翻译结果 ↔ ES180 写出 | 派发的写出是 nginx 转发器 `fwd_of (h1_req t q)`：携带翻译的方法、目标与消息体，满足 nginx 的转发策略；后端对它的每一次提交都等于这个视图 | `ESXHttp.hx_write`、`ESXHttp.fwd_view`、`ChainTrace.fwd_of_policy` |
| ES246 投影到 ES240 | 联合可达状态的 HTTP/2 部分是一条 ES240 执行的末状态，`xmap` 恰是这条执行交付的请求序列；反向，任意 ES240 执行都能提升为联合执行 | `ESXJoint.x_proj2`、`ESXJoint.x_lift2`、`ESXJoint.dels` |
| ES247 投影到 ES180 | 联合可达状态的 HTTP/1.1 部分是 ES180 可达状态，其提交序列恰是 `xmap` 的翻译；反向，HTTP/1.1 侧不提交的执行都能提升为联合执行 | `ESXJoint.x_proj1`、`ESXJoint.x_lift1`、`ESXJoint.tsub` |
| ES248 接入 IP 意图保持 | 后端的提交与派发的请求在 IP 的观察量 `obs_method`、`obs_target`、`obs_body` 上一致；ES180 的响应上下文前提 `Hcx` 由 IP 的意图等价消去 | `ESXHttp.hx_ip`、`ESXHttp.view_obs`、`ESXHttp.hx_hcx`、`ESTermRFC.ht_hcx_ip` |
| ES249 实例 | 流 1（POST，先开）与流 3（GET，后开）中流 3 先完成；代理先派发流 1 的请求到后端连接 0，再派发流 3 的请求到后端连接 1；两个后端各自提交写给它的请求。开流顺序、完成顺序、派发顺序互不相同，请求分布在两个后端连接上 | `ESXWitness.xw_run`、`ESXWitness.xw_chain` |
| ES250 总定理 | 任意有限联合执行：`XInv` 成立；HTTP/2 一侧是一条 ES240 执行，带 ES240 的响应校验结论；HTTP/1.1 一侧带 ES180 的完成响应归属结论；每个派发都有 ES243 的身份链，并带方法与消息体保持、方法唯一、提交位置；同一后端连接上的派发顺序等于写出顺序 | `ESXMain.es250`、`ESXHttp.hx_es250` |

INV131–INV140 见 [`inv-v14.md`](inv-v14.md)。

## 1. 联合执行

| 部分 | 来源 | 说明 |
| --- | --- | --- |
| `xh2` | `ESBi.bstate` | HTTP/2 前端，客户端连接上的请求与响应两个方向 |
| `xh1` | `ESBytes.bstate` | HTTP/1.1 侧：提交队列、派发、后端连接槽位、写出字节、后端解析、响应 |
| `xmap` | 新增的翻译记录 | 第 `g1` 项是 HTTP/1.1 第 `g1` 个提交的来源 `(x, q)` |

`xmap` 只在 `XS2d` 中追加，追加的正是这一步 HTTP/2 一侧交付的 `(x, q)`。它是一个幽灵记录：任何步骤都不读取它作出决定，它只记录执行中已经发生的交付。归属不是由 `xmap` 定义的：ES243 证明的是 `xmap` 的每一项与执行的其他部分（HTTP/2 一侧的 `RequestMethod`、HTTP/1.1 侧的提交与派发）一致。

`dels ls` 是 ES240 执行标签中的请求交付序列。`dels_once` 证明同一条 ES240 执行中每个流键至多交付一次，所以 `xmap` 的流键互不相同。

## 2. 调度

- HTTP/2 一侧的步骤与 HTTP/1.1 一侧的步骤任意交错，没有要求两侧的事件顺序一致；
- HTTP/2 一侧交付请求的顺序决定 HTTP/1.1 提交编号；之后的派发顺序由 HTTP/1.1 侧的调度决定（ES180 的派发规则），可以与提交顺序不同；
- 每个提交的客户端编号是新的，ES180 的“同一客户端按提交顺序派发”约束在这里不起作用，所以不同 HTTP/2 流之间没有派发顺序约束；
- 不同后端连接之间没有全局顺序；只有同一后端连接上派发顺序等于写出顺序（INV137）。

## 3. 身份链与它的来源

```
HTTP/2 提交 g2 ──(RequestMethod)── 流键 x ──(xmap)── HTTP/1.1 提交 g1 ──(jdisp)── 派发位置 pp ──(v_sent)── (后端连接 k, 代次 gn, 位置 j)
```

| 环节 | 由什么推出 |
| --- | --- |
| `g2 ↔ x` | ES240 的 `RequestMethod`，`rm_unique` 给出唯一性 |
| `x ↔ g1` | `XS2d` 把交付的 `(x, q)` 放在第 `length xmap` 项，同时以同一个编号提交；`dels_once` 给出流键不重复 |
| `g1 ↔ pp` | ES180 的派发记录；没有重试时每个提交至多派发一次（`ESJoint.id_sub_unique`） |
| `pp ↔ (k, gn, j)` | ES180 的 `v_sent` 与 `JId`（`ESJoint.id_key_unique`） |

`ESXMain.x_inj` 把四个环节合在一起：两个派发位置相等 ⇔ HTTP/1.1 提交相等 ⇔ 流键相等 ⇔ HTTP/2 提交相等；后端位置相等 ⇔ 派发位置相等。

## 4. 两个投影

- `x_proj2`：存在 ES240 初态与事件序列，`brun` 的结果恰是 `xh2 J`，交付序列恰是 `xmap J`。所以 ES240 的所有结论（`BInv`、响应校验、方法唯一）直接作用于联合执行的 HTTP/2 部分。
- `x_proj1`：`xh1 J` 是 ES180 可达状态，提交序列是 `tsub 0 (xmap J)`，即 `xmap` 每一项的翻译依次编号。所以 ES180 的所有结论（`JInv`、`es180_joint` 的完成响应归属）作用于 HTTP/1.1 部分。
- `x_lift2` 与 `x_lift1` 给出反方向：ES240 的执行与 HTTP/1.1 侧不提交的执行都能嵌入联合执行。实例 ES249 用这两个引理构造。

## 5. 实例（`ESXWitness`）

HTTP/2 一侧使用 `ESBiWitness` 的配置（一个客户端连接、玩具解码器 `mdec`、配置 `mprof`），HTTP/1.1 一侧使用 ES180 的完整 HTTP 实例与两个后端槽位，翻译用 `H2Trans.t_base`，转发用 nginx 的 `fwd_of`。

| 步骤 | 内容 |
| --- | --- |
| HTTP/2 | 提交 0 打开流 1，提交 1 打开流 3；客户端依次发送流 1 的 POST 首部、流 3 的 GET 首部（带 END_STREAM，流 3 完成）、流 1 的 DATA “h”、流 1 的 DATA “i”（带 END_STREAM，流 1 完成） |
| 翻译记录 | `xmap = [(流 3, GET); (流 1, POST)]`：HTTP/1.1 提交 0 是 GET，提交 1 是 POST |
| HTTP/1.1 | 打开两个后端连接；先把提交 1（POST）派发到连接 0，再把提交 0（GET）派发到连接 1 |
| 后端 | 连接 0 提交 `(POST, /, "hi")`，连接 1 提交 `(GET, /, "")` |

`xw_chain` 通过 `hx_es250` 读出：派发 0 的来源是流 `(0, 1, 1)`，`RequestMethod` 为 POST；派发 1 的来源是流 `(0, 1, 3)`，`RequestMethod` 为 GET。

## 6. 与 IP v1.0 的关系与桥接义务

本轮复用了 IP 的以下内容，IP 的文件没有改动：
- 转发器：HTTP/1.1 侧的写出就是 IP 链定理使用的 nginx 转发器 `ChainTrace.fwd_of`（同一个函数，同一组 `hostv`、`buffering`、`part` 参数）；
- 观察量：ES248 的结论用 IP 的 `obs_method`、`obs_target`、`obs_body` 陈述；
- 意图等价：ES180 的响应上下文前提 `Hcx` 通过 `ESTermRFC.ht_hcx_ip`（经 IP 的 `ESTermRFC.hcx_of_ieq`）消去，所以 ES250 的 HTTP 实例没有未消去的 ES180 合同。

IP 的链定理 `IPXUnify.ipu_h2`、`IPH23Bridge.h2lin_sound`、`IPXJoint.xj_h2_chain`、`SDChainInt.h2_joint_chain_integrity` 陈述在 `H2Joint` 的字节级前端（`HStep`，具体 HPACK 与 nginx 前端）上，来源见证是字节位置 `srcN (src3 ...)`。它们不能直接实例化到本轮的联合执行。以下是把它们陈述到同一条执行上所需、尚未证明的桥接义务：

| 义务 | 内容 | 现状 |
| --- | --- | --- |
| B1 前端精化 | 当 ES240 的请求方向解码器取具体 HPACK 时，`ESBi.bstep` 的执行精化为 `H2Joint` 的 `HStep` 执行（或反之），使两侧的“交付请求”对应 | 未证明；两者的帧层与状态划分不同 |
| B2 来源见证 | IP 的 `OriginP` 字节位置来源见证与本轮的 `xmap` / 派发链对应：同一个后端提交在两边指向同一个原始提交 | 未证明；本轮的来源是结构化的提交编号与流键，IP 的是字节位置 |
| B3 解码 | IP 的 `Dec2` 与 `ESReq.req_of` 加 `h1_req` 的组合一致 | 未证明 |
| B4 提交粒度 | IP 的链定理使用完整请求提交 `spec_full_mr`，本轮使用三元视图提交 `spec_view_mr`；需要在两者之间转换 | 未证明；`ESXHttp.view_obs` 只覆盖方法、目标与消息体三个观察量 |

所以 ES250 与 IP 共享的是转发器、观察量与意图等价，没有共享 IP 链定理的执行与来源见证。IP v1.0 保持冻结。

## 7. 给安全专家的线索

以下结论只在模型中成立，没有在任何实现上运行。

- **流键必须随请求一起进入后端队列**（ES243、`x_inj`）。模型中 HTTP/1.1 提交编号由交付顺序决定，派发顺序由后端调度决定，两者可以不同（`xw_run` 中先派发的是后提交的 POST）。实现若按“派发顺序 = 流完成顺序”或“= 开流顺序”把后端响应映射回 HTTP/2 流，而不是记录每个派发的流键，在实例这样的执行中就会把 GET 的响应交给 POST 的流。
- **多后端连接之间没有全局顺序**（INV137、INV138）。只有同一后端连接上的写出顺序与派发顺序一致。实现若用一个全局计数器或全局 FIFO 匹配多个后端连接上的响应，就与模型不一致。
- **降级的语义保持依赖 `H2Msg.accept`**（ES244）。派发的请求只来自被 `accept` 接受的 HTTP/2 请求；`hx_down` 还要求翻译干净（`h1_ok`）且由 DATA 定界。实现若在 HTTP/2 一侧接受 `accept` 会拒绝的首部（例如带 `transfer-encoding` 或不一致的 `content-length`），或在降级时重新计算定界方式，就处在这些定理的前提之外。
- **方法与消息体保持**（INV135、INV136）。HTTP/1.1 侧写出的方法与消息体就是 HTTP/2 一侧验证过的方法与 DATA 拼接；后端提交的方法、目标与消息体等于写出的视图。在模型外，任何对请求体的改写（例如重新分块）都需要单独论证这三个观察量不变。
- **桥接义务 B1–B4 是模型与 IP 字节级结论之间的缺口**。在具体 HPACK 与具体帧层上，本轮的结构化身份链没有被证明与 IP 的字节位置来源一致；如果要在实现中寻找跨协议归属错误，B2（来源见证）是最直接的切入点。

## 8. 外部合同与剩余假设

| 假设 | 内容 |
| --- | --- |
| HTTP/2 一侧 | ES240 的全部假设：抽象解码器、`H2Msg.accept`、固定初始窗口 |
| 翻译 | `H2Trans` 的 `h1_req t`，配置 `t` 是参数 |
| HTTP/1.1 侧 | ES180 的合同；HTTP 实例中全部由 RFC 解析器、`RSer.rser`、`Response.spec_resp` 与 IP 的意图等价消去 |
| 后端响应内容 | 仍由环境给出（见限制） |

## 9. 限制

- 只有完整缓冲：请求在 HTTP/2 一侧交付之后才提交，没有流式转发、部分写入与提前响应（ES-VI-E2）；
- 没有响应方向的映射：HTTP/1.1 响应如何回到 HTTP/2 流没有建模，ES250 只携带两侧各自的响应结论（ES-VI-E3）；
- 没有重试：INV133 的“至多派发一次”只在无重试的执行上成立；
- 与 IP 链定理之间的桥接义务 B1–B4 未证明；
- 已登记的开放问题：后端响应内容由环境给出；完整双向模型没有一般的可实现性证明（只有实例）；
- 只有有限前缀上的安全性质，没有活性；
- 只在模型中证明，没有在任何实现上运行。

## 10. 后续

| 阶段 | 方向 |
| --- | --- |
| ES-VI-E2 | 流式转发、部分写入、提前响应 |
| ES-VI-E3 | HTTP/1.1 响应 → HTTP/2 流的反向映射 |
| ES-VI-F | 双向跨协议端到端 |
| ES-F | 总结、假设审计、冻结 |
