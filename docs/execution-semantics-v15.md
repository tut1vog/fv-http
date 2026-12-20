# ES-V-F：响应生成来源与端到端对应（ES141–ES150）

ES-V-E（[`execution-semantics-v14.md`](execution-semantics-v14.md)）证明了响应按前端队列交给正确的客户端。但它的后端可以在任何存活连接上写任意响应（`VResp`（`ESResp.VStep` 的构造子）），所以 `ESResp.resp_owner` 说的是“队列解释与交付一致”，不是“交付的响应是为该客户端的请求生成的”。本轮补上后端生成这一段。

新文件：`theories/ESGen.v`（ES141–ES149、INV39）、`theories/ESGenWitness.v`（ES150）。ES01–ES140、SD、DA 的定义没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| ES141 审计 | ES-V-E 中生成、关联、交付各由什么支撑，见第 1 节 | — |
| ES142 生成记录 | 后端生成记录 `f_gen`：（槽位，代次，响应流位置，所回答的已提交请求的连接内序号）；后端正在回答的序号 `f_bn`；每次交付读取的流位置 `f_rd`。前端调度不读这三项 | `ESGen.fstate`、`ESGen.FStep` |
| ES143 后端合同 | `FGen` 的前提：响应回答序号为 `f_bn k` 的请求，该请求已在本（槽位，代次）提交（来源存在）；按提交顺序回答（生成顺序）；中间响应不推进序号，最终响应推进（中间与最终） | `FGen`（`ESGen.FStep` 的构造子） |
| ES144 投影 | 忘掉三项记录是到 ES-V-E 的 `INVEvent.ObsFwdSim`；ES-V-E、ES-V-D 的全部结论成立 | `ESGen.gen_proj`、`ESGen.gen_vreach`、`ESGen.gen_vinv` |
| ES145 生成来源 | 每条生成记录有对应的后端提交，来源唯一 | `ESGen.gen_src` |
| ES146 流对应 | 当前代次的生成记录恰好给响应流编号：第 i 个响应回答的请求序号等于它之前的最终响应个数；每次交付读取的位置有生成记录，其序号等于交付的连接内序号 | `ESGen.gen_stream`、`ESGen.gen_read` |
| ES147 生成与队列一致 | 读方合同下，交付的生成来源恰是前端队列为它确定的请求 | `ESGen.gen_queue` |
| ES148 端到端 | `Delivered m c ⇒ ∃! p, GeneratedFor m p ∧ Origin p c`；完整链：提交、派发、后端提交（读到的请求与转发的请求相关）、生成、读取、交付 | `ESGen.gen_e2e`、`ESGen.gen_e2e_full` |
| ES149 依赖 | 见第 5 节；去掉合同（ES-V-E 的 `VResp`）时，交付的响应可以根本没有后端提交（`ESRespWitness.resp_multi`） | — |
| ES150 完整实例 | 两个客户端，请求派发、后端提交、生成中间与最终响应、读取、交付，另一请求未完成 | `ESGenWitness.gen_full_run` |
| INV39 | 同一唯一性由 `INVChain.owned_comp` 以后端提交为中间事件组合得到 | `ESGen.gen_owned` |

## 1. ES141：ES-V-E 的证明范围

| 环节 | ES-V-E 的支撑 | 缺口 |
| --- | --- | --- |
| 生成 | 无：`VResp` 只要求槽位有连接 | 响应为哪个请求生成 |
| 关联 | 队列：读响应时取队首的连接内序号，经派发记录得到请求（`ESResp.Corresponds`） | 关联来自前端自己的队列 |
| 交付 | 队首客户端（`ESResp.resp_owner`） | — |
| 内容 | `ESResp.resp_commit` 需要先给出同位置的后端提交 | 不保证这样的提交存在 |

`ESRespWitness.resp_multi` 中没有任何后端提交，响应照样交付：ES-V-E 的结论在那里成立，但不涉及生成。

## 2. ES142–ES144：模型

状态 `ESGen.fstate`：ES-V-E 的状态 `f_v`，加生成记录 `f_gen`、后端序号 `f_bn`、读取位置 `f_rd`。迁移 `ESGen.FStep`：

| 构造子 | 含义 |
| --- | --- |
| `FOpen` | ES-V-E 的开启；后端序号归零 |
| `FReq` | 其余请求方向步骤 |
| `FGen k x` | 后端在槽位 k 写响应 x：前提是本（槽位，代次）上序号 `f_bn k` 的请求已经提交（提交日志中有这条记录）；记下（k，代次，流位置，`f_bn k`）；x 为最终响应时序号加一 |
| `FRead k` | ES-V-E 的读取；记下读取的流位置 |

后端不再有不受约束的写入（没有 `VResp` 的对应构造子）。前端的读取与交付仍只看队列与响应流，生成记录不参与前端调度。

`GeneratedFor f m p`：交付 m 的读取位置 → 该位置的生成记录 → 同（槽位，代次，序号）的后端提交 → 其来源 p。定义中不出现队列与交付目标。

`ESGen.gen_proj`：每一步对应 ES-V-E 的一步（`FGen` 对应 `VResp`），观察相同；所以 `ESGen.gen_vinv` 给出 ES-V-E 的全部不变量，ES-V-D 的结论也经 `ESResp.resp_unify_reach` 成立。

## 3. ES145–ES147：不变量

`ESGen.GInv`（证明见 `ESGen.ginv_step`，以 ES-V-E 的不变量为相对前提，`INVCore.rel_invariant`）：

1. 当前代次：生成记录 `(k, g, i, idx)` 存在当且仅当 `i < |rin|` 且 `idx = fc i rin`（`fc i` 为前 i 个响应中的最终响应数）；`f_bn k = fc |rin| rin`。
2. 队列：`map fst rq = seq (fc rpos rin) (|reqs| − fc rpos rin)`，即等待中的请求序号从“已读到的最终响应数”开始连续。
3. 生成记录的键不重复；每条生成记录有对应的提交；每次交付读取的位置有生成记录，其序号等于交付的连接内序号。

第 1、2 条把后端的流编号和前端的队列编号连起来：两边都按最终响应计数，读到第 `rpos` 个响应时，生成方的序号 `fc rpos` 就是队首序号。这是 `ESGen.gen_queue` 的依据。

## 4. ES148：端到端

`ESGen.gen_e2e`（读方合同）：交给 c 的交付 m 恰有一个生成来源 p，p 是 c 发出的。存在性：读取位置有生成记录（`ESGen.gen_read`），生成记录有提交（`GInv` 第 3 条），提交有来源（`ESRes.res_src`），该来源就是队列确定的请求（`ESGen.gen_queue`），再由 `ESResp.resp_owner` 得到客户端。唯一性：生成记录的键唯一，同一（槽位，代次，序号）的提交来源唯一（派发记录的键唯一）。

`ESGen.gen_e2e_full`：把整条链写出来，包括后端提交读到的请求与该客户端转发的请求相关（`R`，来自 `ESUnify.unify_safe`）。

## 5. ES149：依赖分析

| 结论 | 安全性前提 | 顺序前提 | 活性 |
| --- | --- | --- | --- |
| `gen_stream`、`gen_read` | 无 | 生成按提交顺序（`FGen` 的序号） | 不需要 |
| `gen_src`、`gen_queue`、`gen_e2e` | 读方合同（提交有来源） | 同上 | 不需要 |
| `gen_e2e_full` | 读方合同 | 同上 | 不需要 |

合同的各部分：

- 来源存在（只回答已提交的请求）：去掉它，`GeneratedFor` 可以没有提交；ES-V-E 本身就是这种情形（`ESRespWitness.resp_multi`）。
- 生成顺序（按提交顺序、中间响应不推进、最终响应推进）：去掉它，后端的序号与前端队列的序号可以错开，`gen_queue` 不再成立。
- 不需要“每个请求最终都有响应”：有限前缀上请求可以一直等待（`ESGenWitness.gen_full_run` 中客户端 1 的请求）。“至多一个最终响应”是安全性（`ESResp.resp_final_unique`），“最终获得响应”是活性，本轮不涉及。

## 6. ES150：完整实例

`ESGenWitness.gen_full_run`：一个槽位，两个客户端各提交一个请求；两个请求先后派发到同一连接（中间释放一次）；后端读到并提交客户端 0 的请求；后端生成一个中间响应和一个最终响应；前端读两次，都交给客户端 0。两次交付的生成来源都是请求 0，`Origin 0 0`；客户端 1 的请求仍在等待。

## 7. 限制

1. 响应仍是抽象的 `Rsp`；字节层分帧与 `Response.Exchange` 的精化留到下一阶段。
2. 后端合同是模型的前提（`FGen` 的守卫），不是从某个实现推出的；ImplRR 中对应的是 `r_ans` 与 `rr_read`，没有在本轮连接。
3. 只有安全性；没有“每个请求最终得到响应”的活性。
4. 没有 HTTP/2、重试、响应失败后的恢复与应用层权限；槽位清除后队列中的请求不再得到响应。
