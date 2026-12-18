# SD46：证据等级

v5 的「覆盖」把几种性质不同的证据放在了一起。本文把它们分开，给每个类别标出：**K3 判定**的证据到了哪一级；**攻击机制本身**在仓库其他部分有哪一级证据。

## 1. 等级

| 等级 | 含义 | 由谁完成 | 例子 |
| --- | --- | --- | --- |
| L0 | 文献描述 | 原作者 | E0–E4 |
| L1 | 人工编码：类别属性 a1–a5 | 本项目（人工） | [`review/coding-v5.csv`](review/coding-v5.csv) |
| L2 | 人工归约：类别 → 标准配置 | 本项目（人工） | SD39 §5 的 a3 → 配置表 |
| L3 | 配置判定：配置 → K1–K5 | Rocq（`vm_compute` 与 `classify_sound`） | `ctl_*` |
| L4 | 由字节级模型的读法**计算出**配置，再判定 | Rocq | `SDBridge.bridge_cl0`、`bridge_0cl` |
| L5 | 字节级模型上攻击的见证：固定字节上，某个读法或偏差确实读出走私请求 | Rocq | `BodyDev.cl0_backend_smuggles` |
| L6 | 一般定理：对所有输入或所有 profile 成立，通常是「不出事」或「出事必须来自哪个偏差」 | Rocq | `Ambiguity.req_unique`、`TwoHop.validation_each_safe` |
| L7 | 实现精化：模型与真实实现源码之间的精化证明 | Rocq | nginx 等 profile（见 [`kettle-mapping.md`](kettle-mapping.md)） |

L1、L2 是人工判断；L3 起是机器检查。（**SD53 修订**：L3–L7 不是严格线性的可信度排名：具体见证、全称定理与实现精化承担不同的证明责任，编号只表示离文献描述越来越远、离代码越来越近。）L3 只证明「如果归约正确，判定是这样」。L4 把归约中的一步交给模型：配置不再手写，而由读取器在具体字节上算出。仍然留给人工的是「这个读取器就是该类别中的那一跳」。

## 2. 逐类别

| 类别 | K3 判定的最高等级 | 依据 | 机制证据（等级） |
| --- | --- | --- | --- |
| C1 CL.CL | L3 | `ctl_p_clte`、`ctl_p_0cl` | `Ambiguity.req_unique`：两个 RFC profile 边界相同，所以必有一方偏离 RFC（L6） |
| C2 CL.TE、TE.CL | L3 | 同上 | 同上（L6） |
| C3 TE.TE | L3 | 同上 | 同上（L6） |
| C4 H2.CL | L3 | 同上 | `H2Trans.ex_cl_verbatim_smuggles`（L5） |
| C5 H2.TE | L3 | `ctl_p_clte`、`ctl_p_split` | 见证（L5，见 kettle-mapping 第 4 行） |
| C6 H2.X | L3，并依赖假设 A1 | `ctl_p_split` | 无直接见证；同族的请求行注入见证是 `DowngradeUnchecked.ex_method_ws_smuggles`（L5） |
| C7 请求隧道 | L3 | 同 C4、C5 | 同 C4（L5） |
| C8 响应队列投毒 | L3（请求方向） | `ctl_p_cl0` | `RespWriters.node_cl_poison`（L5，响应方向） |
| C9 CL.0、H2.0 | **L4** | `SDBridge.bridge_cl0` | `BodyDev.cl0_backend_smuggles`（L5）；`Kettle.cl0_needs_a_deviation`（L6） |
| C10 client-side desync | L3 | `ctl_p_cl0` | `Browser.csd_smuggles`（L5）；`Browser.pair_browser_*`（L6） |
| C11 pause-based | L3 | `ctl_p_cl0` | `ConnState.pause_desync`（L5）；`ConnState.tstream_rfc_prefix`（L6） |
| C12 first-request validation | L3（判为非违反） | `ctl_n_pipe` | `TwoHop.first_request_validation_bypass`（L5）；`validation_each_safe`（L6） |
| C13 first-request routing | L3（判为非违反） | `ctl_n_pipe` | `TwoHop.first_request_routing_pair`（L5）；`routing_first_safe`（L6） |
| C14 0.CL | **L4** | `SDBridge.bridge_0cl` | `Kettle.zero_cl_stream_takes_two`（L5） |
| C15 Expect | L3 | `ctl_p_0cl`、`ctl_p_cl0` | `ExpectTiming.expect_abort_reuse_desyncs`、`expect_skip_smuggles`（L5）；`expect_timing_safe`（L6） |
| C16 V-H、H-V | L3（部分） | `ctl_p_cl0`、`ctl_p_head` | `TwoHop.hap_ngx_vh`（L5）；`two_hop_no_hv`（L6） |

## 3. 读法

- **K3 判定上，16 个类别中 2 个到 L4，14 个停在 L3。** 也就是说，12 个「覆盖」中有 10 个依赖人工归约 L2。
- **机制证据**与 K3 判定是两条独立的链：L5 说明模型能产生这种攻击，L3/L4 说明这种攻击的效果被 K3 判为违反。两者之间的连接（「L5 见证产生的执行，其配置满足 K3」）目前只对 C9、C14 做到了，就是 L4。
- 把其余类别提升到 L4 的方法与 `SDBridge` 相同：把 L5 见证中的两个读取器写成 `rd`，在见证字节上计算配置。需要的是每个读取器报告头部结束与消耗结束。chunked 分帧下正文不连续，`rd` 要改写（O23）。
- 所有等级都**不含真实环境的测试**（项目约定）。L7 只对仓库中有精化证明的实现成立，而且不覆盖这里的 SD 判定。
