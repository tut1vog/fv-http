# INV-XVII：流式联合不变量（INV161–INV170）

INV-XVI（[`inv-v16.md`](inv-v16.md)）是完整缓冲下的模拟不变量。本轮在 ES-VI-E2-A（[`execution-semantics-v28.md`](execution-semantics-v28.md)）的流式联合执行上建立不变量：请求的接收、翻译、写入与提交可以交错，不变量说明每个已写出的字节来自哪里，以及哪些量只会增长。

新文件：`theories/ESStream.v`、`theories/ESStreamH2.v`。INV01–INV160 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV161 流式联合不变量 | `SInv`：每条记录满足 `RInvq`（首部验证前没有任何进度；已翻译是某个已接收前缀的部分翻译；已写入 ≼ 已翻译；未分配连接时没有写入、没有提交；最终请求的首部与正文是记录中的首部与已接收正文，且由最终验证得到；提交时已写入 = 完整翻译）；连接满足 `CnInv`（连接上的请求恰是分配到它的请求，不重复，除最后一个外都已提交） | `ESStream.RInvq`、`ESStream.CnInv`、`ESStream.SInv`、`ESStream.sinv_init`、`ESStream.sinv_step` |
| INV162 接收进度单调 | 每一步、每条执行只延长已接收正文 | `ESStream.RMono`、`ESStream.step_mono`、`ESStream.run_mono` |
| INV163 翻译进度与输入前缀一致 | 已翻译 = Tp(首部, b′)，b′ 是已接收正文的前缀；在 `Mono` 下 ≼ Tp(首部, 已接收) | `ESStream.RInvq`、`ESStream.progress` |
| INV164 已写入内容有确定来源 | 连接上的每个请求都有验证过的首部，写入 ≼ Tp(首部, 已接收)；除最后一个外都已提交，写入 = Tf(最终请求)；连接字节 = 已提交请求的完整翻译拼接 ++ 最后一个请求的写入 | `ESStream.cstream_src` |
| INV165 写入不超过可翻译内容 | 已写入 ≼ 已翻译 ≼ Tp(首部, 已接收)；完整后 ≼ Tf(最终请求) | `ESStream.progress` |
| INV166 已写入前缀不可修改 | 每一步只延长已写入字节，已提交的记录不再改变；连接字节只延长 | `ESStream.step_mono`、`ESStream.cstream_step`、`ESStream.cstream_run` |
| INV167 不同请求的写入归属独立 | 一步只改变一个请求的记录；连接只追加尚未写入的请求；连接上没有两个未提交的请求交错写入；派发身份唯一且稳定 | `ESStream.step_mono`、`ESStream.CnInv`、`ESStream.disp_unique`、`ESStream.disp_stable` |
| INV168 正常完成后的内容一致 | 已提交请求的写入 = Tf(最终请求)，最终请求是合法完成；实例中最终请求就是 `accept` 对整条消息给出的请求 | `ESStream.commit_full`、`ESStreamH2.inv170` |
| INV169 任意有限交错执行保持不变量 | 从初始状态出发的每条有限执行满足 `SInv`；后续执行保持 `RMono` 与连接字节的前缀关系 | `ESStream.sinv_run`、`ESStream.run_mono`、`ESStream.cstream_run` |
| INV170 接入 ES280，与 ES250 的条件对应 | ES280 合取上述不变量；完整缓冲是特例且完成前不写；完成后观察只由提交序列与最终请求决定；`t_verbatim` 一类翻译下已提交写入 = `serialize t (accept …)`；ES250 实例的 `t_base` 不满足前缀合同 | `ESStream.es280`、`ESStream.fb_is_stream`、`ESStream.fb_no_early`、`ESStream.obs_equiv`、`ESStreamH2.inv170`、`ESStreamH2.base_not_prefixc` |

## 1. 证明结构

| 事件 | 改变 | 保持 `RInvq` 的理由 |
| --- | --- | --- |
| `EStart` | 新记录 | 全空 |
| `EHead` | 首部，已翻译 := Tp(h, []) | 前缀 b′ = [] |
| `EData` | 已接收延长 | 旧的 b′ 仍是前缀 |
| `EConv` | 已翻译 := Tp(h, 已接收) | `Mono` |
| `EAssign` | 分配连接 | 连接空闲（`busy` 为假），`CnInv` 的第三项 |
| `EWrite` | 已写入 := 已翻译的更长前缀 | `prefix_firstn`、`prefix_firstn_ext` |
| `EEnd` | 最终请求 | `FinC` |
| `ECommit` | 提交 | 守卫要求已写入 = Tf(最终请求) |

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `sinv_step` | `Mono`、`FinC` |
| `progress` | `Mono`、`PrefixC` |
| `finish` | `Mono`、`CompleteC` |
| `es280` | 三条翻译合同、`FinC` |
| `es280_h2`、`inv170` | `ESStreamH2.verbatim_contract`、`ESStreamH2.fin_ok`、`ESStreamH2.fin_accept` |

## 3. 限制

- 只有安全性，没有活性；
- 只覆盖正常完成路径，中止与拒绝后的连接状态不在其中；
- 正文是任意字节块，没有与 HTTP/2 帧和流量控制相连；
- 与 ES250 只有条件对应，没有逐步投影；
- 只在抽象模型上，没有在任何实现上运行。
