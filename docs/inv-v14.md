# INV-XIV：跨协议联合执行的身份不变量（INV131–INV140）

INV-XIII（[`inv-v13.md`](inv-v13.md)）在 HTTP/2 双向执行上建立了 `BInv`。本轮在 ES-VI-E1（[`execution-semantics-v25.md`](execution-semantics-v25.md)）的 HTTP/2 → HTTP/1.1 联合执行上建立 `XInv`，证明它在任意有限联合执行上成立，并接入 ES250。

新文件：`theories/INVX.v`；其余命名结论在 `theories/ESXJoint.v`、`theories/ESXMain.v`、`theories/ESXHttp.v`、`theories/ESXWitness.v`。INV01–INV130 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV131 联合身份不变量 | `XInv` 有七项：<br>1. HTTP/2 一侧的 `BInv`；<br>2. HTTP/1.1 一侧是 ES180 可达状态；<br>3. HTTP/1.1 一侧的 `JInv`；<br>4. HTTP/1.1 提交序列 = `xmap` 的翻译依次编号（`tsub 0 xmap`）；<br>5. `xmap` 的流键互不相同；<br>6. `xmap` 的每一项 `(x, q)` 都有满足 `ReqValid` 的消息，流 `x` 的 `RequestMethod` 是 `q` 的方法；<br>7. 每个派发 `(g1, r)` 的来源是 `xmap` 第 `g1` 项 `(x, q)`，且 `r = h1_req t q` | `ESXMain.XInv`、`ESXMain.x_inv` |
| INV132 每个派发有唯一的 HTTP/2 来源 | 派发位置 `pp` 推出 `xmap` 项、流键、HTTP/2 提交与后端位置；这些都由执行推出，没有归属函数 | `ESXMain.x_chain`、`ESXJoint.x_sub_src` |
| INV133 无重试时至多派发一次 | 同一个 HTTP/1.1 提交（即同一个原始 HTTP/2 请求）至多出现在一个派发位置：派发位置相等 ⇔ 提交相等 | `ESXMain.x_inj` |
| INV134 不同 HTTP/2 流不合并 | 提交相等 ⇔ 流键相等 ⇔ HTTP/2 提交相等；来源是 `ESXJoint.dels_once`（同一条 ES240 执行中每个流键至多交付一次）与 ES240 的 `RequestMethod` 唯一性 | `ESXMain.x_inj`、`ESXJoint.dels_once` |
| INV135 方法保持 | 派发的请求方法等于 HTTP/2 请求方法，而它是流的 `RequestMethod`；后端提交的方法等于写出的方法 | `ESXMain.x_preserve`、`ESXHttp.hx_write` |
| INV136 消息体保持 | 派发的请求消息体等于 HTTP/2 请求的消息体，也等于 `ReqValid` 消息的 DATA 拼接；后端提交的消息体等于写出的消息体 | `ESXMain.x_preserve`、`ESXHttp.hx_write` |
| INV137 单连接上派发顺序 = 写出顺序 | 同一后端连接、同一代次上，先写出的派发位于更前的连接位置 | `INVX.SentOrd`、`INVX.sent_order`、`ESXMain.x_order` |
| INV138 多后端连接之间的归属隔离 | 后端位置 `(k, gn, j)` 相等 ⇔ 派发位置相等，所以不同连接上的派发不会共享来源；不同连接之间没有顺序约束 | `ESXMain.x_inj`、`ESXWitness.xw_run` |
| INV139 任意有限联合前缀 | `XInv` 在任意可达联合状态上成立 | `ESXMain.x_inv` |
| INV140 接入 ES250 | ES250 的第一项是 `XInv`；HTTP/2 部分带 ES240 的结论，HTTP/1.1 部分带 ES180 的结论，HTTP 实例中 ES180 的合同全部消去，IP 的观察量与意图等价直接复用 | `ESXMain.es250`、`ESXHttp.hx_es250`、`ESXHttp.hx_ip` |

## 1. 证明结构

`x_inv` 不对联合步骤逐步归纳 `XInv` 全体，而是由两个投影得到（HTTP/2 部分汇总在 `x_h2`，HTTP/1.1 部分在 `x_b`）：

| 项 | 来源 |
| --- | --- |
| 1 | `x_proj2` 给出 ES240 执行，`INVBi.binv_reach` |
| 2、4 | `x_proj1` |
| 3 | ES180 的 `jinv` |
| 5 | `x_proj2` 与 `dels_once` |
| 6 | `x_proj2` 与 ES240 总定理的请求交付项（每个交付满足 `ReqValid`，方法是末状态中该流的 `RequestMethod`） |
| 7 | ES180 的“派发来自提交”（`disp_sub`）与 `x_sub_src`（第 4 项的逐项形式） |

`x_proj2` 与 `x_proj1` 本身对联合步骤归纳：`XS2` 与 `XS1` 只改变一侧，`XS2d` 同时在 ES240 执行上追加一步、在 HTTP/1.1 侧追加一个提交、在 `xmap` 上追加一项，三者使用同一个 `(x, q)`，所以第 4 项（`tsub_snoc`）保持。

`INVX.sent_order` 在 ES180 的 `VReach` 上归纳：新写出的派发位置是该连接的下一个位置（ES180 的 `SlotOK`），所以同一连接上的位置随写出顺序严格递增。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `x_chain` | `disp_sub`、`x_sub_src`、`x_h2`、ES180 的 `sent_of_disp` |
| `x_inj` | `id_sub_unique`、`id_key_unique`、`nodup_fst_nth`、`rm_unique`、核心的 `owner_unique` |
| `x_preserve` | `x_chain`、`req_of_body`、`unify_safe`、ES180 的 `id_commit` |
| `x_order` | `sent_order`、`vreach_b` |
| `es250` | `x_inv`、`x_proj2`、ES240、`es180_joint`、`x_chain`、`x_inj`、`x_preserve`、`x_order` |

## 3. 限制

- 只有安全性，没有活性；
- 无重试：INV133 不覆盖重试后的重新派发（ES-VI-F 处理基于处理证据的重试）；
- 完整缓冲，没有流式转发；
- 没有响应方向的映射；
- 与 IP 链定理之间的桥接义务 B1–B4 见 [`execution-semantics-v25.md`](execution-semantics-v25.md) 第 6 节；
- 只在抽象模型上，没有在任何实现上运行。
