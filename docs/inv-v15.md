# INV-XV：跨模型桥接不变量（INV141–INV150）

INV-XIV（[`inv-v14.md`](inv-v14.md)）建立了跨协议联合执行的身份不变量。本轮在 ES-VI-E1-B（[`execution-semantics-v26.md`](execution-semantics-v26.md)）中建立两个模型之间的对应不变量：一边是 IP 所用的 `H2Chain` 字节级执行，一边是 ES 的请求接收方。

新文件：`theories/ESBridgeRun.v`、`theories/ESBridgeIP.v`、`theories/ESBridge.v`。INV01–INV140 的定义没有改动，IP v1.0 没有改动。

## 0. 结论摘要

| 编号 | 结论 | 定理 |
| --- | --- | --- |
| INV141 跨模型对应不变量 | `RInv`：ES 接收方的解码器状态等于具体执行的 HPACK 状态；对每个流，具体输入与 ES 事件折叠出的输入在首部段、DATA 列表、尾部段上相同；ES 正在组装的字段块就是具体输入正在组装的那一块 | `ESBridgeRun.RInv` |
| INV142 初始对应 | 两边的初始状态满足 `RInv` | `ESBridgeRun.rinit_inv` |
| INV143 字节消费与帧重组保持对应 | 被接受的一帧保持 `RInv`，且只要具体的一步存在、帧满足字段块纪律，ES 的一步就存在。在帧序列上推广为 `rrun_rel` | `ESBridgeRun.rinit_step`、`ESBridgeRun.rrun_rel`、`ESBridgeRun.glue_dok` |
| INV144 字段块解码保持请求语义 | ES 消息完整时，具体输入的首部段是它的首部，DATA 拼接是它的正文。在共同域上，nginx 的解码与 ES 的降级在方法、目标、正文上一致 | `ESBridgeRun.msg_rel`、`ESBridgeRun.b1_msg`、`ESBridge.dec_agree` |
| INV145 提交位置与来源区间一致 | 第 i 次提交、第 i 个写、第 i 个日志项是同一位置。IP 的足迹（帧位置）恰是 ES 路由到该流的帧 | `ESBridgeIP.b2_pos`、`ESBridgeIP.b2_foot`、`ESBridgeIP.b2_commit` |
| INV146 来源见证唯一 | 没有流被提交两次。ES260 中每个最终提交的 IP 来源唯一 | `ESBridgeIP.b2_unique`、`ESBridgeIP.es260` |
| INV147 完整请求投影保持观察量 | 只依赖 `(方法, 目标, 正文)` 的性质在两种读方之间迁移，两种读方的消费边界相同。字段不保持 | `ESBridge.view_transfer`、`ESBridge.same_boundary`、`ESBridge.view_loses` |
| INV148 跨连接与跨代的映射隔离 | 适用范围内只有一条连接，流号到 ES 键（一个槽位、一个代次）的映射是单射。一般情况下 ES 的流号是重命名：ES 核心在槽位内按 1、3、5… 编号，而具体连接接受 ID 为 3 的第一个流 | `ESBridgeIP.b2_iso`、`ESBridgeRun.sid_sep` |
| INV149 任意有限联合执行保持桥接不变量 | 适用范围内，每个可达状态的每个前缀上，ES 接收方都存在且与具体执行满足 `RInv` | `ESBridgeRun.b1_prefix`、`ESBridgeRun.b1_run` |
| INV150 接入 ES260 与 B1–B4 的证明状态 | ES260 在同一条执行、同一组见证上合取 `ipu_h2` 与桥接结论。B1–B4 的状态见 v26 第 6 节 | `ESBridgeIP.es260`、`ESBridgeIP.es259`、`ESBridgeIP.es260_nonempty` |

## 1. 证明结构

`rinit_step` 按帧类型分四种情况：

| 帧 | 具体（`in_frame0`） | ES（`rstep`） | 对应的理由 |
| --- | --- | --- | --- |
| HEADERS，带 END_HEADERS | 解码片段，设首部段或尾部段 | `qrout` 解码，事件 `DBlk` 记到该流 | 同一 HPACK 状态、同一字节（`close_rel`） |
| HEADERS，不带 END_HEADERS | `i_blk` 设为片段 | 打开字段块 `(sid, es, 片段)` | 不变量的第三项 |
| CONTINUATION | 用该流的 `i_blk` 加载荷 | 用打开的字段块加载荷；`cstep` 要求同一流 | 第三项给出两者相同 |
| DATA | 追加内容 | 事件 `DDat` | `fe_sev` |
| 其他 | 不变 | 不变（要求没有打开的字段块） | — |

纪律 `dok` 由 `glue` 推出（`glue_dok`、`cont_dok`），并且对前缀封闭（`dok_app`）。`msg_rel` 对 ES 消息阶段做归纳：在 `RHead` 时输入为空；在 `RBody` 时首部已设、正文是 DATA 拼接；进入 `RBad` 后不再要求。

## 2. 依赖

| 结论 | 依赖 |
| --- | --- |
| `b1_prefix` | `H2Chain.hreach_inputs`、`H2Glue.in_run_app2`、`H2Glue.in_frame_true`、`glue_dok`、`rrun_rel` |
| `b2_foot` | `glue_dok`、`dok_absf`、`absf_sid` |
| `es260` | `IPXUnify.ipu_h2`、`SDObsH23.h2_joint_iff`、`b1_run`、`b1_log`、`b2_foot`、`b2_commit`、`b2_unique`、`ESBridge.dec_obs`、`IPFieldObs.obs_O_oeq` |

## 3. 限制

- 只有单向精化；
- 适用范围是每一帧都被接受、字段块连续；
- `RInv` 关联的是 ES 的请求接收方，不是完整的 `ESBi.bstep` 状态（没有核心、窗口与发送方自动机）；
- 只有安全性，没有活性；
- 只在抽象模型上，没有在任何实现上运行。
