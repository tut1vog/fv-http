# INV-XIX：请求与响应生命周期的联合不变量（INV181–INV190）

INV-XVIII（[`inv-v18.md`](inv-v18.md)）是请求侧生命周期的不变量。本轮在 ES-VI-E2-C（[`execution-semantics-v30.md`](execution-semantics-v30.md)）的联合模型上建立不变量：后端可以给出最终响应或提前响应，前端投递，连接代可以在响应之后关闭。不变量说明每个投递的响应属于哪个请求，响应事件不改变请求侧的任何事实，复用与关闭对两侧同时生效。

新文件：`theories/ESStreamResp.v`、`theories/ESStreamRespH2.v`。INV01–INV180 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV181 联合不变量 | `RInv`：请求侧满足 `LInv`；每一代的最终响应数 ≤ 后端提交数，第 n 个响应是第 n 个提交消息的 `rf`；投递数 ≤ 响应数；代上请求数 ≤ 投递数 + 1；有提前响应时，这一代已停止、之前的提交都已回答、恰有一个未提交的请求且它写过字节；停止 ⇒ 有提前响应；已投递提前响应 ⇒ 有提前响应；未来的代两侧全空 | `ESStreamResp.RInv`、`ESStreamResp.rinv_init` |
| INV182 请求—响应归属稳定 | 投递的最终响应属于这一代第 n 个请求，它已验证、合法、完整写入，后端提交的消息与它对应；投递的提前响应属于正在读取、写过字节、未被提交的请求。此后每一步，投递与它的请求都不变 | `ESStreamResp.Deliv`、`ESStreamResp.deliv_owner`、`ESStreamResp.deliv_step` |
| INV183 响应开始不改变已写前缀的归属 | 响应事件（`RGen`、`REarly`、`RDel`、`RDelE`）不改变请求侧状态：已写字节、连接成员、后端提交都不变 | `ESStreamResp.resp_no_request` |
| INV184 响应完成不会隐式产生请求提交 | 同上：响应事件之后后端提交与前端提交记录不变；最终响应反过来需要已有的后端提交 | `ESStreamResp.resp_no_request`、`ESStreamResp.resp_needs_commit` |
| INV185 提前响应后的中止保持提交事实 | 请求侧事件（包括中止与关闭）不改变任何响应事实，后端提交只会延长 | `ESStreamResp.rl_keeps` |
| INV186 复用需要两侧的生命周期条件 | 分配进入一代时：后端未停止，代上每个请求的响应都已投递，每个请求都已前端提交、验证、完整写入并被后端提交 | `ESStreamResp.reuse_both`、`ESStreamResp.early_no_reuse` |
| INV187 关闭与重新打开后的双向代隔离 | 关闭的代在任何一步之后：仍关闭，字节、最终响应、提前响应、投递数、提前投递都不变 | `ESStreamResp.closed_both`、`ESStreamLife.stream_frozen` |
| INV188 IVFin | HTTP 实例上 `IVFin` 对每个配置成立：最终验证只看正文长度，补齐后的前缀长度恰是声明长度 | `ESStreamLifeH2.ivfin2`、`ESStreamLifeH2.clv_eq`、`ESStreamLifeH2.pad_len`、`ESStreamLifeH2.cl_consistent_len`、`ESStreamLifeH2.cl_ok_len` |
| INV189 有限交错保持不变量 | 每一步保持 `RInv`；从初始状态出发的每条有限执行满足 `RInv` | `ESStreamResp.rinv_step`、`ESStreamResp.rinv_run`、`ESStreamResp.rinv_reach` |
| INV190 接入 ES300，恢复 ES290 | 每条执行的请求侧是 E2-B 的执行，`Concl290` 对它成立；ES300 合取以上结论 | `ESStreamResp.proj_rrun`、`ESStreamResp.inv190`、`ESStreamResp.es300`、`ESStreamRespH2.es300_h2` |

## 1. 证明结构

| 事件 | 改变 | 保持 `RInv` 的理由 |
| --- | --- | --- |
| `RL e`（请求侧） | `r_l` | `rguard`：停止的代上不写不读；分配要求投递数 = 代上请求数。`LInv` 由 `linv_step`；后端提交只延长（`bc_step`），已回答的位置不变；提前响应那一代的成员与字节由 `stopped_rl` 冻结；取消只移走未写的最后一个请求（`cancel_last`） |
| `RGen b g` | 追加 `rf m`，m 是下一个提交 | 代未关闭；位置 = 响应数 < 提交数 |
| `REarly b g` | 设置 `r_er`、`r_stop` | 之前的提交都已回答；`ef [] = None`（`EfC`）使未读字节非空，于是恰有一个写过字节、未被提交的请求（`remainder`） |
| `RDel b g` | 投递数加一 | 投递数 < 响应数 |
| `RDelE b g` | 设置 `r_ed` | 有提前响应 |

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `rinv_step`、`rinv_run`、`es300` | E2-B 的全部前提（`Mono`、`PrefixC`、`FinC`、`IVSound`、`LimC`、`Faith`、`Stab`，保守策略），加 `EfC` |
| `resp_equiv`、`es298` | 以上，加 `RespC` |
| `fb_early_validated` | 以上 |
| `ivfin2` | 无（实例定义） |
| `es300_h2` | `ESStreamLifeH2.contract2`、`ESStreamLifeH2.fin2_ok`、`ESStreamLifeH2.iv2_sound`、`ESStreamLifeH2.lim2_ok`、`ESStreamLifeH2.faith2`、`ESStreamLifeH2.stab2`、`ESStreamRespH2.efc2` |

## 3. 限制

- 只有安全性，没有活性（`IVFin` 只是活性的一个前提）；
- 一代上一次只有一个未回答的请求；
- 响应是值，没有字节层面的序列化；
- 只在抽象模型上，没有在任何实现上运行。
