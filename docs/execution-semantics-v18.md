# ES-V-I：HTTP/1.1 双向执行的联合闭合（ES171–ES180）

ES-V-A 到 ES-V-H 分别建立了请求方向（提交、派发、后端提交）、响应方向（队列、生成、字节、读取）与终止。本轮把它们放到同一条执行轨迹上：不建新模型，字节层的 `ESBytes.BStep` 本来就同时携带请求提交与派发（`ESUnify`）、槽位与后端提交（`ESRes`）、响应队列与交付（`ESResp`）、响应生成（`ESGen`）与字节；本轮从两个方向读同一条执行，给出每个提交的六状态生命周期（未提交、排队、等待、部分、完成、终止），证明两个方向在正常关闭、异常终止与重开下一致，并以 `ESJointMain.es180_joint` 为 ES-V 与 INV 的 HTTP/1.1 部分的总入口。

新文件：`theories/ESJoint.v`（ES171–ES178）、`theories/ESJointWitness.v`（ES179）、`theories/ESJointMain.v`（ES180）。联合不变量在 INV-VII（[`inv-v7.md`](inv-v7.md)，`theories/INVJoint.v`、`theories/INVJLife.v`）。SD、DA 与 ES01–ES170 的定义没有改动。

同时收紧 ES-V-H 中“永远等待”的表述（第 10 节）。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES171 共享轨迹 | 一条字节层执行的历史同时投影为请求方向（`ESUnify.UStep`）与响应方向（`ESResp.VStep`）的历史，终点是同一个最终状态的两个分量；请求方向的历史恰是响应方向历史中的请求事件 | `ESJoint.joint_trace`、`ESJoint.joint_req_resp` |
| ES172 身份映射 | 提交 `g` 在派发位置 `p`，作为（槽位 `k`，代次 `gn`）连接上的第 `j` 个请求写出；提交 ↔ 派发 ↔（槽位，代次，序号）每一段双向单射；后端提交、生成的响应、交付各自指向唯一的 `p` | `ESJoint.JId`、`ESJoint.id_exists`、`ESJoint.id_sub_unique`、`ESJoint.id_key_unique`、`ESJoint.id_commit`、`ESJoint.id_delivery`、`ESJoint.id_generated` |
| ES173 状态投影 | 提交的状态 `jstat`（`INVJoint.jst` 的六个状态）；“未提交”与“排队”只由请求方向投影决定；派发之后由派发位置的 `ESLife.blstat`（响应方向与停止标志）决定；各状态用 `Completed`、派发记录与存活刻画 | `ESJoint.jstat`、`ESJoint.jstat_req`、`ESJoint.jstat_resp`、`ESJoint.jstat_spec` |
| ES174 归属唯一 | 每个交付的响应恰属于一个提交，该提交已派发，且由收到响应的客户端发出；每个提交至多一个最终响应 | `ESJoint.joint_owner`、`ESJoint.joint_final_unique` |
| ES175 排队与派发互斥 | 排队的提交没有派发记录、没有后端提交、没有交付；派发的提交恰处于等待、部分、完成、终止之一 | `ESJoint.queued_excl`、`ESJoint.dispatched_partition` |
| ES176 正常关闭 | 请求方向关闭、回收与后端关闭不改变任何提交的状态；请求方向关闭后，重开前不会再向该槽位派发 | `ESJoint.quiet_close`、`ESJoint.close_bidir` |
| ES177 异常终止 | 清除槽位恰好终止派发到该槽位的未完成请求（完成的保持完成），其他状态不变；使槽位停止的读取使派发到该槽位的请求全部完成或终止；之后保持 | `ESJoint.wipe_bidir`、`ESJoint.stop_bidir`、`ESJoint.terminal_stays` |
| ES178 跨代隔离 | 重开槽位后，旧连接上的请求在任何延续中都保持完成或终止；重开后该槽位上的新交付的代次不低于新代次，不属于任何旧请求 | `ESJoint.reopen_bidir` |
| ES179 实例 | 完整 HTTP：正常流水线（含排队与未提交）；停止读取后仍向同一连接派发，请求从排队直接终止；提前 EOF：请求等待，任何不重开的有限延长中都不完成，并且存在一条一直等待的无限执行 | `ESJointWitness.jt_run_normal`、`ESJointWitness.jt_run_stopped`、`ESJointWitness.jt_run_eof` |
| ES180 总定理 | 在外部合同下，每个可达状态（任意有限执行前缀）满足联合不变量；完成的提交的最终响应从字节解析、为它生成、交给发出它的客户端；每个后端提交指向唯一的派发与提交；任何延续中状态单调；完整 HTTP 实例中所有合同已证 | `ESJointMain.es180_joint`、`ESJointMain.ht_joint_main` |

## 1. ES171：一条轨迹，两个方向

`ESBytes.BStep` 的事件是请求方向事件 `BReq e`（提交、打开、派发、释放、后端读写与提交、关闭、回收、清除）与响应方向事件（`BGen` 生成、`BFlush` 刷出、`BClose` 后端关闭、`BRead` 前端读取）。已有的三个观察模拟（`ESBytes.bytes_proj`、`ESGen.gen_proj`、`ESResp.resp_proj`）逐层隐藏响应步骤。`ESJoint.joint_trace` 把三者的观察迹定理（`INVEvent.obs_trace_sim`）串起来：

- 任一字节层历史 `h` 到达 `b`，存在请求方向历史 `hu` 到达 `b` 的请求分量 `v_u (f_v (b_f b))`，`evs hu = proj breq (evs h)`；
- 存在响应方向历史 `hv` 到达 `f_v (b_f b)`，`evs hv = proj bresp (evs h)`；
- `ESJoint.joint_req_resp`：`hv` 中的请求事件恰是 `hu`。

所以本轮所有结论都作用于同一条执行：请求方向的状态、响应方向的状态、字节与停止标志是同一个状态 `b` 的分量。

## 2. ES172：身份映射

`JId b g p k gn j`：派发记录第 `p` 项是提交 `g`，`v_sent` 第 `p` 项是 `(k, gn, j, p)`。

| 链接 | 方向 | 定理 |
| --- | --- | --- |
| 提交 → 派发 | 每个提交至多派发一次（`dpos` 是第一次派发的位置，可达状态上唯一） | `ESJoint.disp_nodup`、`ESJoint.id_sub_unique` |
| 派发 → 提交 | 派发记录的请求就是提交的请求 | `ESJoint.disp_sub` |
| 派发 ↔（槽位，代次，序号） | 每个派发有连接记录；连接记录唯一确定派发 | `ESJoint.id_exists`、`ESJoint.id_key_unique` |
| 后端提交 → 派发 | 后端提交的来源 `p` 有连接记录（槽位、代次、序号与提交一致） | `ESJoint.id_commit` |
| 生成 → 派发 | 生成来源（`ESGen.GeneratedFor`）是同一连接位置上的派发 | `ESJoint.id_generated`（需要 `faithful_tr`、`accept_stable`） |
| 交付 → 派发 → 提交 | 交付对应的派发，其提交由收到交付的客户端发出 | `ESJoint.id_delivery` |

## 3. ES173：状态投影

`jstat b g = jclass (g < |提交|) (option_map (blstat b) (dpos g 派发))`：未提交（`JNone`）、排队（`JQueued`，已提交未派发）、派发之后取 `ESLife.blstat` 的四个状态（`JWait`、`JPart`、`JDone`、`JTerm`）。

- `ESJoint.jstat_req`：`JNone` 当且仅当 `g` 超出提交列表；`JQueued` 当且仅当已提交且不在派发记录中。两者只读请求方向分量。
- `ESJoint.jstat_resp`：派发之后 `jstat b g = jlift (blstat b p)`，且 `blstat b p` 不是“未派发”。`blstat` 只读响应方向分量（`v_sent`、`v_dl`、槽位存活）与停止标志。
- `ESJoint.jstat_spec`：完成当且仅当 `ESResp.Completed`；终止当且仅当未完成且连接不再存活或读方已停止；部分、等待按有无对应交付区分。

## 4. ES174–ES175

- `ESJoint.joint_owner`：任一交付 `d`（中间或最终）恰有一个提交 `g`：`g` 已派发、`d` 对应 `g` 的派发、`g` 由 `d` 的客户端发出。
- `ESJoint.joint_final_unique`：同一提交的两个最终交付是同一个位置。
- `ESJoint.queued_excl`：排队的提交不在任何派发记录中，没有后端提交的来源是它，没有交付的身份链回到它。
- `ESJoint.dispatched_partition`：派发的提交不会是未提交或排队。

## 5. ES176：正常关闭

| 事件 | 请求方向 | 响应方向 | 定理 |
| --- | --- | --- | --- |
| 请求方向关闭 `UEClose` | 连接不再接受派发，直到槽位重新打开 | 状态不变，已派发的请求仍可读到响应 | `ESJoint.close_bidir` |
| 回收 `UEReclaim` | 连接不再持有 | 状态不变 | `ESJoint.quiet_close` |
| 后端关闭 `BClose` | 不变 | 状态不变（EOF 标志置位） | `ESJoint.quiet_close` |

`close_bidir` 的第二部分沿任意不重开该槽位的运行成立：关闭后的连接 `r_open` 为假，只有打开槽位会再给出打开的连接（`ESJoint.closedk_step`）。

## 6. ES177：异常终止

联合模型里的异常终止有两种：清除槽位（`UEWipe`，连接被丢弃）与使槽位停止的读取（读方返回“不再按 HTTP 读”：`Connection: close`、协议切换、隧道）。

- `ESJoint.wipe_bidir`：派发到该槽位（任何代次）的提交，清除后处于终态，并且完成当且仅当清除前完成；其他提交状态不变。
- `ESJoint.stop_bidir`：读取使槽位停止后，派发到该槽位的提交全部完成或终止，并在任何延续中保持。
- 排队的提交不受影响，可以派发到别的槽位。

`ESAbort` 的“请求写到一半中止”不在联合模型中：联合模型的派发写出整个请求。它在 INV-VI 中经 `ESClose` 的完成状态接入（`INVLife.abort_life`），与联合模型之间没有组合，登记为开放问题（第 11 节）。

## 7. ES178：重开后的跨代隔离

`ESJoint.reopen_bidir`：槽位 `k` 以新代次 `g0` 重新打开后：

1. 旧连接上的提交处于终态，并在任何延续中保持（`ESJoint.terminal_stays`）；
2. 旧连接记录的代次都小于 `g0`；
3. 之后该槽位上的每个新交付的代次不小于 `g0`（槽位代次单调，`ESJoint.gen_above_run`）；
4. 所以没有新交付对应旧请求。

## 8. ES179：完整 HTTP 实例

实例与 ES-V-H 相同：请求是 `ReqFwd.qwrite`，由 RFC 序列化写出、RFC 解析器提交；响应由 `RSer.rser` 写、`Response.spec_resp` 按请求方法读。

| 运行 | 过程 | 结果 |
| --- | --- | --- |
| `jt_run_normal` | HEAD 与 GET 流水线，第三个请求提交但不派发 | 0、1 完成；2 排队；3 未提交 |
| `jt_run_stopped` | 两个 GET，第一个的响应带 `Connection: close`；读方停止后，请求方向仍打开，前端把第三个请求派发到同一连接 | 第三个请求从排队直接变为终止，从未处于等待（一般形式 `INVJLife.jdispatch_stopped`） |
| `jt_run_eof` | 一个 GET 被后端提交后，后端未回答就关闭；第二个请求排队 | 第一个等待；任何不重开该槽位的有限延长中都不完成、不再读取（`ESJoint.drained_never_done`）；存在一条无限执行（空刷出，`ESJoint.idle_forever`），其中它在每一步都等待 |

`jt_run_stopped` 给安全研究的线索：模型允许在响应读方已经停止（例如读到 `Connection: close`）之后、请求方向关闭之前，继续向同一连接写出流水线请求。这些请求在模型中立即终止，永远得不到属于它们的响应；连接上残留的字节不再被读（`ESLife.stop_residual`）。实现中，如果前端在这个窗口里仍写出请求，或在停止后仍读取残留字节，就值得检查。这是模型中的现象，不是关于任何实现的结论。

## 9. ES180：总定理

`ESJointMain.es180_joint`（外部合同见第 10 节）：对每个可达状态 `b`：

1. `INVJLife.JInv b`（INV70）：派发记录与提交一致；六状态分类；每个交付恰有一个所有者；每个提交至多一个最终响应；排队的提交没有交付；
2. 完成的提交 `g`（派发位置 `p`）有最终交付 `m`：对应 `g`、为 `p` 生成、交给发出 `g` 的客户端，前端从字节解析的结果与生成的响应满足 `eqv`；
3. 每个后端提交的来源 `p` 有身份链 `JId`，指向唯一的提交；
4. 沿任何延续，每个提交的状态按 `INVJoint.jadv` 推进：终止的不会完成，完成的不变，不回到排队或等待。

`ESJointMain.ht_joint_main`：完整 HTTP 实例，所有合同由 RFC 参考语义证明（`CompInst.spec_view_faithful`、`CompInst.spec_view_stable`、`ESBytesRFC.rfc_online`、`ESTermRFC.ht_hcx`），`eqv` 取 `rsp_sim`。

这是有限前缀上的安全性质。没有“每个请求最终得到响应”的结论（第 10 节）。

## 10. 外部合同、证明层次与“永久等待”的收紧

外部合同与剩余假设：

| 合同 | 内容 | 用在 | 完整 HTTP 实例 |
| --- | --- | --- | --- |
| `faithful_tr` | 后端提交的请求与转发的请求相关 | ES172 的 `id_generated`，ES180 第 2 项 | `CompInst.spec_view_faithful` |
| `accept_stable` | 请求读方接受后不撤回 | 同上 | `CompInst.spec_view_stable` |
| `RdOnline` | 响应读方在线分帧 | ES180 第 2 项 | `ESBytesRFC.rfc_online` |
| `Hcx` | 前端读响应所用的上下文是请求的上下文 | ES180 第 2 项 | `ESTermRFC.ht_hcx`；IP 形式 `ESTermRFC.hcx_of_ieq` |
| `RdEof` | 以关闭定界的响应只在 EOF 时接受 | ES-V-H 的 EOF 结论 | `ESTermRFC.rfc_eof` |
| 空输入不读出响应 | `rd cx eof [] = None` | `ESJoint.drained_never_done` | `ESBytesRFC.rd_rfc_nil` |
| 写方合同 `wok` | 后端只写合格响应（RFC 实例中排除 101 与 CONNECT 的 2xx） | `BGen` 的守卫 | 模型前提 |
| 后端按提交生成 | 后端回答它读到的提交 | `BGen`/`FGen` 的守卫 | 模型前提 |
| 观察可信 | 交付、关闭、提交确认按可信建模 | 全部 | 模型前提 |

ES171–ES179 的其余结论不需要合同（只用可达性）。

证明层次：

| 层次 | 本轮 |
| --- | --- |
| 模型证明 | ES171–ES178、ES180 的 `es180_joint`、INV61–INV69 |
| 协议参考实例 | ES179、ES180 的 `ht_joint_main`：请求与响应都是 RFC 参考语义 |
| 实现证明 | 无新增；ImplRR 的对应仍是 `ImplRRCorr` 中的唯一归属、至多一次、交换读方与停止判定 |

“永久等待”的收紧。ES-V-H 的 `ESTermWitness.ht_run_eof` 只证明了有限执行可以停在等待，`ESTerm.drained_run` 只说任何不重开该槽位的有限延长中不再读取。v17 中“永远等待”的说法已改为这两点。本轮补充：

- `ESJoint.drained_never_done`：后端关闭且线上无字节时，派发到该槽位而未完成的请求，在任何不重开该槽位的有限延长中都不会完成；
- `ESJoint.idle_forever`：从任何状态出发都存在一条无限执行（每一步是空刷出），所有提交的状态不变；`ESJointWitness.jt_run_eof` 中这条执行里请求在每一步都等待。

没有证明“每条无限执行中请求都等待”：清除槽位会终止它。也没有公平性假设。

## 11. 开放问题登记

暂缓，单独登记：

| 问题 | 现状 |
| --- | --- |
| 分块编码与以关闭定界的响应写方 | 读方一侧已证（`RdEof`），RFC 写方实例不写它们 |
| 响应写到一半时断开 | 模型中写入是整个响应，后端只在缓冲为空时关闭 |
| 请求写到一半中止与联合模型的组合 | `ESAbort`/`ESClose` 经 INV-VI 接入，与字节层联合模型没有组合 |
| 重试 | 联合模型中没有；重试模型（`ESRetry`、`ESRetryConc`）是单独的 |
| 无限执行上的活性与公平性 | 只有有限前缀上的安全性质与一条无限执行的存在 |
| HTTP/2 多路复用与跨协议语义 | 下一阶段 ES-VI |

## 12. 限制

- 联合模型就是 `ESBytes.BStep`：前端每槽位一条连接、流水线、整个响应写入；没有 HTTP/2。
- 状态是有限前缀上的安全性质；活性只以一条无限执行的存在表示。
- 停止后派发的请求立即终止（`jt_run_stopped`）是模型允许的行为；模型不规定前端必须在读到 `Connection: close` 后停止派发。
- 只在模型中证明，没有在任何实现上运行。
