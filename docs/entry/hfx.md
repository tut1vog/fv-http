<!-- HTTP 执行语义 HF-X：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1492 -->

- **HTTP 执行语义 HF-X-I（HFX01–HFX10），已按第一次评审整改，待复审。** HTTP/1.1 一条连接两端的通信执行历史。`HFXRun.XRun` 在 HF 的双端步骤 `JStep` 上记录事件，每个事件带着所指动作的全部条件，因此历史里的事件都确实发生过（`HFXEvents.xrun_authentic`）；不以 `Steady` 为准入条件；去掉事件得到原来的运行（`HFXRun.xrun_jrun`），原来的每条运行都能补上事件并保留具体路径（`HFXRun.xlift`、`HXRead.jtr_xrun`）。请求与响应各有实例记录，提前响应并入响应组前后是同一实例（`HFXInst.early_kept`），连接自己的 408 不归于任何请求（`HFXInst.idled_alone`）。应用于 HS610：在以指定客户端响应读取事件结束的执行上，额外满足五个条件，即可重新建立它的条件性结论（`HXTail.tail_run_noviol_own`）；原来的十八项运行前提中十四项推出、两项由定义成立、两项不再需要。见 [`hf-x-i-v1.md`](hf-x-i-v1.md)。

<!-- entry results-proved 1692 -->

- HF-X-I：带事件的 HTTP/1.1 双端执行，其擦除、提升与前缀性质；执行中每个事件的动作条件都在当时成立，反过来由这样的事件组成的序列就是执行（`HFXEvents.xrun_iff`）；消息实例记录与状态一致；在 `SteadyT`、`Framings` 与 `reads` 之下，客户端读到的每条响应的区间就是服务器生成的同组同次序实例的区间（`HXRead.read_gen`），去掉条件有反例执行（`HXRead.cross_apart`）；在以读取连接自己的 408 结束、满足 `HXTail.TailRun` 的执行上重新建立 HS610 的条件性结论（`HXTail.tail_facts`、`HXTail.tail_run_noviol_own`）。全部不含公理。

<!-- entry theorems-lines 3892 -->

## HTTP 执行语义 HF-X-I（HFX01–HFX10）

见 [`hf-x-i-v1.md`](hf-x-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `HFXRun.xrun_jrun`、`HFXRun.xlift`、`HFXRun.xlift_from` | 带事件的执行与 HF 的运行互相转换，提升可以接在给定前段之后 | 无 |
| `HXRead.jtr_xrun`、`HXRead.xrun_jtr` | 转换保留逐步的状态与标签 | 无 |
| `HFXRun.xstep_jstep`、`HFXEvents.xrun_authentic`、`HFXEvents.authentic_xrun` | 每个事件所指动作的条件在发生时成立，且该步就是那条 HF 规则；由这样的事件组成的序列是执行 | 无 |
| `HFXEvents.no_false_event` | 没有把读头部记成越过字节、没有零长度的越过响应、没有「未结束」的结束事件 | 无 |
| `HFXInst.gens_layout`、`HFXInst.gens_one` | 生成的响应实例就是服务器各组，文本首尾相接为已写与待写的字节，一个位置只有一个实例 | 无 |
| `HFXInst.early_kept`、`HFXInst.answer_new` | 提前响应并入响应组前后是同一实例，回答时只生成其后的响应 | 无 |
| `HFXInst.idled_alone`、`HFXInst.dropped_not_taken`、`HFXInst.closed_unsent` | 连接自己的 408 不对应已提交的请求；被放弃的请求不会再被提交；客户端关闭后没发完的请求不会发完 | 无 |
| `HXRead.steady_begun`、`HXRead.begun_steady` | `Steady` 对执行的要求就是连接自己的 408 在同编号请求开始之后生成 | 无 |
| `HXRead.read_gen` | 读取区间等于同组同次序的生成区间 | `SteadyT`、`Framings`、`reads` |
| `HXRead.cross_apart` | 有一条执行，客户端记录的读取区间不属于任何生成的响应 | 宽松档客户端 |
| `HXTail.tail_facts` | 以客户端读取连接自己的 408 结尾的执行，给出前段、两侧事实与布局事实 | `TailRun` |
| `HXTail.tail_run_noviol_dom`、`HXTail.tail_run_noviol_own` | 在满足 `TailRun` 的执行上重新建立 HS610 的条件性结论，状态表由执行算出；后者的域直接使用执行自己的服务器路径 | `TailRun`、`DomRange`、`HCCI(strip)`、`Agree` |
| `HXEx.after_run`、`HXEx.after_run_noviol` | 上一条的条件在 HS516 的执行上全部成立，状态表与手写的相同 | 实例 |
| `HXEx.early_run` | 先写 100、再读正文、再回答的执行，全程两个实例 | 实例 |

<!-- entry limitations-scope 3792 -->

- **HTTP 执行语义（HF-X-I）**：只覆盖一条 HTTP/1.1 连接的两端，协议切换之后的字节、代理、HTTP/2 与 HTTP/3 不在内。HS610 的条件性结论只在以指定读取事件结束、且满足五个条件（`HXTail.TailRun`）的执行上重新建立，不等于在任意执行上与原定理等价；其中「408 在同编号请求开始之后生成」在 `DomRange` 内是否必需尚未判定；`HCCI(strip)` 与 `Agree` 未处理。请求的消费与提交在 HF 里是同一步，这里没有拆开。

<!-- entry roadmap-done 2292 -->
| HTTP 执行语义 HF-X-I（HFX01–HFX10），整改后待复审 | HTTP/1.1 双端执行的事件、消息实例、提前响应、连接级事件，与 `STRun` 和响应区间的关系，应用于 HS610。后续：HTTP/2、HTTP/3、代理与统一接口 | [`hf-x-i-v1.md`](hf-x-i-v1.md) |

<!-- entry architecture-relations 7352 -->
| HF 连接 → HF-X 执行历史 → HS 运行级条件定理 | 已证：`HFXRun.XRun` 每步是事件所指的那条 `HFConn.JStep` 规则，`SORead.STRun` 是满足 `HXRead.SteadyT` 的执行，在满足 `HXTail.TailRun` 的执行上重新建立 HS610 的条件性结论；执行层不依赖安全定义 | `theories/HFXRun.v`、`theories/HFXEvents.v`、`theories/HFXInst.v`、`theories/HXRead.v`、`theories/HXTail.v`、`theories/HXEx.v` | 归属定理需要 `SteadyT` 与 `Framings` |

<!-- entry guide-paths 8612 -->
- 想从一条执行得到请求、响应与归属的事实：读 [`hf-x-i-v1.md`](hf-x-i-v1.md)（HF-X-I）。先读第五节看应用于 HS610 时各项前提的去向；定义从 `theories/HFXRun.v` 的 `xev`、`Occurs` 与 `XRun` 读起，再读 `theories/HFXInst.v` 的四张记录表，最后读 `theories/HXTail.v` 的 `TailRun` 与 `tail_facts`。
