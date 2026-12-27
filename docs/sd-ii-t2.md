# SD-II-T-II：HCC-X1，带消息实例、生命周期与观察来源的跨版本候选

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 SD-II-T-I 定向复审第三节进行（T21–T40），叠加在 T-I（`claude/sd-ii-t1`）之上。HCC v1 继续冻结，HCC-X0 保留为回归对象。交付物是 HCC-X1：`theories/XOne.v`（定义与一般定理）、`theories/XOneView.v`（消息视图）、`theories/XOneDec.v`（判定过程）、`theories/XOneEx.v`（T24 矩阵）、`theories/XOneH2.v`、`theories/XOneH13.v`（HF 执行上的裁决）、`theories/XOneSem.v`（语义回归）。所有新定理闭合于全局上下文。

## 六个问题

1. **本轮是否实际改进了安全定义候选？** 是。HCC-X1 回答了 HCC-X0 缺的第一个和第三个问题：双方处理的是不是同一条消息实例，这条消息是否用于正确的通信事务。每条消息分开记录四件事：写方生成的实例及其所属事务（`XOne.w`），读方实际取得的实例（交付证据 `src`），读方把它归给哪个事务（读方记录的键），双方各自的内容视图。HCC-X0 无法区分的两个历史，在 HCC-X1 上一个判 Safe、一个判 Viol（`XOneEx.x0_collapse`）。另外两项改进：生命周期进入观察（进行中、结束、中止），镜像的一侧不能得到 Safe（`XOne.mirror_not_safe`）。
2. **新增了哪些能够被候选实际解释的 HTTP 通信行为？**
   - 内容相同的响应被交换归属：有交付证据时判 Viol，在 HF 的 H2 执行（`XOneH2.h2_same_proxy`）和 HF 的 H1 执行（`XOneH13.h1_swapped`）上都成立；没有交付证据时判 Gap（`XOneEx.m_same_nosrc`）。
   - 内容被改与错误归属分开判定（`XOneEx.m_changed`、`XOne.misattr_changed_apart`）。
   - 提前响应后重置判 Safe；同一提前响应、请求仍在发送时，判截至当前一致（`XOne.PrefixOK`）但不是完成的事务（Gap）（`XOneH2.h2_early`、`XOneH2.h2_early_open`、`XOneH2.lifecycle_apart`）。
   - 中间响应与最终响应各是一个实例（`XOneH2.h2_interim`）；只有中间响应的流不完整（`XOneSem.s_only_interim`）。
   - 服务器自己的记录与客户端不一致时判 Viol（`XOneH2.h2_server_changed`）；同一记录标为镜像时判 Gap（`XOneH2.h2_mirrored`）。
3. **哪些历史现象的解释能力得到提高、保持或退化？** 本轮不做历史回归（T-III）。HCC v1 的基线 14/47、9/24、12/20 不变。与历史相关：F026（代理把上游响应队列错位）与 PH-42（流水线响应次序）的本质是响应实例与事务的对应，HCC-X1 第一次在跨版本候选里直接表示了这一点（`XOne.Misattr`）。字节区间类机制（请求边界、内容起点、部分读取）HCC-X1 仍不表示，是相对 HCC v1 的退化（第三节）。
4. **哪些 H1 特有假设被识别、消除或证明必须保留？** 消除：归属不再取自全局顺序，而是取自交付证据与写方记录的比较。在 H1 上交付证据就是位置，所以 H1 的顺序作为证据保留，但不再是定义的一部分（`XOneH13.h1_delivered` 是计算得出的，不是假设）。保留：H1 的位置同时是事务键与实例序号，这是协议性质（报告第二节）。
5. **新发现了哪些误判、漏判或表达缺口？** 见“限制”。主要有三项：HTTP/2 的服务器一侧仍是外部输入；HTTP/3 的内容与写出一侧仍来自事务行；消息边界的字节区间不在 HCC-X1 中。
6. **距离下一个可实际使用的候选还缺少什么？** 消息边界与部分读取的跨版本表示（T29 只完成了流内实例划分），转发关系（T-III），以及把 HCC v1 的历史机制翻译到 HCC-X1 的观察上做回归。

## T21–T40 对照

| 任务 | 内容 | 依据 |
| --- | --- | --- |
| T21 | H1、H2、H3 各自的响应实例身份 | H1：服务器输出中的位置（`XOneH13.h1_sw`）；H2：流与流内序号 `16 s + 1 + n`（`XOneH2.rw`）；H3：同 H2，流来自接收端 QPACK 日志（`XOneH13.h3_cr`） |
| T22 | 分离实例来源、内容、归属、交付 | `XOne.dir`：写方 `(i, k, v)`，读方 `(k, src, v)`；`XOne.Misattr`、`XOne.Changed`、`XOne.Unwritten`、`XOne.Unmatched` |
| T23 | 实例身份接入统一候选，修复 `x0_instance_gap` | `XOne.Conflict`、`XOne.Complete`；`XOneEx.x0_collapse`；`XOne.unsourced_not_safe` |
| T24 | 回归矩阵 | `XOneEx.m_diff_ok`、`m_diff_bad`、`m_same_ok`、`m_same_bad`、`m_same_nosrc`、`m_changed`、`m_inorder`（见下表） |
| T25 | 各观察分量来自哪一端、哪项 HF 事实 | 第一节 |
| T26 | 减少 H2 镜像，建立可独立变化的端点观察 | 服务器记录是外部输入 `XOneH2.srv`；`XOneH2.h2_server_changed`、`XOneH2.h2_mirrored` |
| T27 | 区分 H3 接收日志、事务行、正文、发送方证据 | `XOneH13.h3_journal_headers`；读记录只为日志交付了字段节的流生成；内容与写出一侧来自事务行（第一节） |
| T28 | 缺失、镜像、独立记录上的裁决 | 缺失：`XOneH13.h3_missing`、`XOneH2.h2_cancel_unrecorded`、`XOneEx.m_same_nosrc`（Gap）；镜像：`XOneH2.h2_mirrored`（Gap）；独立：`XOneH13.h1_pipeline`（Safe） |
| T29 | 消息区间与流内消息边界 | 流内实例划分：`XOneView.rinst`；字节区间未表示（T2-3） |
| T30 | 中间与最终响应各自的实例身份 | `XOneView.rinst`、`XOneH2.h2_interim`、`XOne.OneFinal` |
| T31 | 进行中、完成、提前响应、中止、取消、单向终止 | `XOne.st`；每侧每方向一份记录（`cq`、`cr`、`sq`、`sr`）；`XOne.EndConflict`；`XOne.PrefixOK` |
| T32 | 正常关闭、提前响应、重置、部分读取、连接级事件的回归 | `XOneH2.h2_early`、`h2_early_open`、`h2_cancel`、`h2_cancel_unrecorded`；部分读取与连接级事件未做（T2-4） |
| T33 | 请求与响应角色、方法与状态码 | `XOneView.role1`；`XOneSem.s_role`、`s_status`、`s_method` |
| T34 | 目标身份 | `XOneView.target_of`（带 `:scheme`）；`XOneSem.s_target`、`s_unknown`、`s_class` |
| T35 | 字段、尾部字段、内容 | `XOneView.vok1` 用 `RField5.fsame`；`XOneSem.s_field`、`s_content` |
| T36 | 最小回归 | `XOneSem` 全部；`XOneSem.s_normal` |
| T37 | HCC-X1 与四类裁决 | `XOne.Safe`、`Viol`、`Gap`、`Ill`；`XOne.verdicts_disjoint`、`XOne.verdicts_cover` |
| T38 | 主要违反有独立的来源、语义或归属冲突事实 | 第二节 |
| T39 | 三个版本上的正常、违反、证据缺失 | 第四节 |
| T40 | X0 与 X1 的能力变化，是否进入跨协议研究 | 第三节 |

**T24 最低验收矩阵。**

| 行为 | 预期 | HCC-X1 |
| --- | --- | --- |
| 不同内容，正确归属 | Safe | Safe（`XOneEx.m_diff_ok`） |
| 不同内容，错误归属 | Viol | Viol（`XOneEx.m_diff_bad`） |
| 相同内容，正确归属 | Safe | Safe（`XOneEx.m_same_ok`） |
| 相同内容，错误归属且来源证据充分 | Viol | Viol（`XOneEx.m_same_bad`；HF 执行上 `XOneH2.h2_same_proxy`、`XOneH13.h1_swapped`） |
| 相同内容，来源证据不足以判断归属 | Gap | Gap（`XOneEx.m_same_nosrc`） |
| 相同实例，内容被不允许地改变 | Viol，与归属冲突区分 | Viol，`Changed` 成立而 `Misattr` 不成立（`XOneEx.m_changed`） |
| H2/H3 合法逆序完成 | Safe | Safe（`XOneEx.m_diff_ok`、`XOneH2.h2_reverse`、`XOneH13.h3_joint`） |

## 一、定义与观察来源（T22、T25–T28）

**避免循环论证。** 实例身份由写方给出：H2、H3 是写出它的流与流内序号，H1 是它在服务器输出中的位置。读方的 `src` 是交付证据：H2、H3 是它到达的流与流内位置，H1 是它在连接上被读到的位置。读方的键是读方自己的归属决定。判定比较的是“读方归给的键”与“写方为交付到的那个实例记录的键”，所以正确归属不是由身份推出的：按完成顺序归属的客户端，`src` 与写方记录照实，键不同，于是判 Viol（`XOneH2.h2_order_proxy`）。交付证据缺失时只能判 Gap（`XOne.unsourced_not_safe`），不会从内容相等推出归属正确。

**观察分量的来源（T25）。**

| 版本 | 分量 | 来源 | 证据类别 |
| --- | --- | --- | --- |
| H1 | 客户端写出的请求、读到的响应及其归属、位置 | HF 客户端连接 `c_sent`、`c_got` | HF 执行 |
| H1 | 服务器读到的请求、写出的响应 | HF 服务器连接 `s_log`、`s_said` | HF 执行，独立于客户端 |
| H1 | 生命周期 | 客户端：`c_sent` 与 `c_got` 中的最终响应；服务器：`s_log` 与 `s_said` | HF 执行 |
| H2 | 客户端写出的请求、读到的响应实例、到达的流 | `HFH2AuditSession` 客户端审计的 `half Local`、`half Remote` | HF 执行 |
| H2 | 客户端的生命周期 | END_STREAM 标志与客户端自己的重置 | HF 执行 |
| H2 | 服务器读到的、写出的、服务器的生命周期 | `XOneH2.srv`，外部输入 | 外部；`XOneH2.faithful` 是与执行对应的记录 |
| H3 | 服务器读到的请求字段节及其流 | 服务器端点的 QPACK 日志 `XH3J.sjournal` | HF 执行 |
| H3 | 客户端读到的响应字段节及其流 | 客户端端点的 QPACK 日志 `XH3J.cjournal` | HF 执行 |
| H3 | 内容（DATA）、写出一侧 | 事务行 `XH3J.rows` | 外部（`HFH3Audit.data_frame` 不从日志确定内容） |

**禁止复制取得一致（T26）。** H2 的服务器记录是参数。`XOneH2.faithful` 是在同一连接按序交付下与执行对应的记录，取它得到 Safe（`XOneH2.h2_inorder` 等）；换成说自己在流 1 写了 `yo` 的记录，同一客户端执行判 Viol（`XOneH2.h2_server_changed`）；同一记录标为镜像，判 Gap（`XOneH2.h2_mirrored`）。H1 的两侧都来自各自的 HF 记录，两侧一致是计算出来的（`XOneH13.h1_delivered`）。

## 二、违反的独立事实（T38）

HCC-X1 的每种冲突都要求两侧各自的记录：

- `XOne.Misattr`：读方记录 `(k, Some i, v)` 与写方记录 `(i, k', v')`，`k ≠ k'`。归属冲突，与内容无关。
- `XOne.Changed`：读方记录 `(k, Some i, v)` 与写方为同一键记录的同一实例 `(i, k, v')`，视图不相容。语义冲突。
- `XOne.Unwritten`：读方取得写方从未写出的实例。来源冲突。
- `XOne.Unmatched`：没有交付证据，且写方为该键写出的实例没有一个视图相容。
- `XOne.EndConflict`：读方看到写方没有做出的结束。

`XOne.misattr_changed_apart`：同一条读方记录不会同时是归属冲突与内容改变，所以两类违反可以分开引用。HCC-X0 的 `XStream.Misattributed` 只说明同一键下视图不相容（`XInst.misattributed_ambiguous`）。

## 三、X1 相对 X0 与 HCC v1 的能力变化（T40）

| 能力 | HCC v1 | HCC-X0 | HCC-X1 |
| --- | --- | --- | --- |
| 多路复用的合法逆序完成 | 依赖 H1 全局顺序 | Safe | Safe |
| 相同内容响应的实例互换 | 响应实例区间（H1） | 无法区分（`XInst.x0_instance_gap`） | 有交付证据时 Viol，无证据时 Gap |
| 内容改变与错误归属的区分 | 分别由区间与视图给出（H1） | 不区分 | 区分（`XOne.misattr_changed_apart`） |
| 生命周期 | `rend`、`rclose`（H1） | 不表示（`XRun.x0_lifecycle_gap`） | 每侧每方向的进行中、结束、中止；前缀一致与完成分开 |
| 中间响应 | 视图分量 `rrole` | 每键一条记录 | 每个中间响应一个实例 |
| 观察来源 | 不区分 | 镜像可得 Safe（`XH2.hf_safe`） | 镜像不能得 Safe |
| 目标身份 | 整个视图比较（S3-5） | 只比较已确定身份，带 scheme | 同 X0 |
| 字段与尾部字段 | `RField5.fsame` | 不比较 | `RField5.fsame` |
| 请求边界、内容起点、部分读取（字节区间） | 有（PH-01、PH-23、PH-24 等） | 无 | 无（退化） |
| 408 例外与连接级响应 | 有 | 无 | 无 |
| 转发关系（两跳） | 有 | 无 | 无 |

结论：HCC-X1 在多路复用表达、实例归属、生命周期、观察来源上优于 HCC-X0；在字节区间类机制、408 例外、两跳转发上仍弱于 HCC v1。建议进入 T-III，但 T-III 的回归第一步应当把 HCC v1 的字节区间事实翻译到 HCC-X1 的 H1 观察上，确认这部分退化的范围，再做跨协议组合。是否进入由用户决定。

## 四、三个版本上的实际裁决（T39）

| 版本 | 正常 | 违反 | 证据缺失 |
| --- | --- | --- | --- |
| H1 | `XOneH13.h1_pipeline`（Safe，两侧都来自 HF） | `XOneH13.h1_swapped`（同内容交换归属，Viol） | — |
| H2 | `XOneH2.h2_inorder`、`h2_reverse`、`h2_same`、`h2_interim`、`h2_early`、`h2_cancel`（Safe） | `XOneH2.h2_order_proxy`、`h2_same_proxy`、`h2_server_changed`（Viol） | `XOneH2.h2_mirrored`、`h2_cancel_unrecorded`、`h2_early_open`（Gap） |
| H3 | `XOneH13.h3_joint`（Safe） | `XOneH13.h3_swapped`（Viol） | `XOneH13.h3_missing`（Gap） |

## 限制

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| T2-1 | H2 的服务器一侧是外部输入；与执行的对应 `XOneH2.faithful` 建立在同一连接按序交付上，不是 HF 定理 | 记录 |
| T2-2 | H3 的内容与写出一侧来自事务行；`HFH3Audit.data_frame` 不从日志确定内容；HF 的审计没有发送方日志 | 记录 |
| T2-3 | 消息边界只到流内实例划分，H1 的字节区间、内容起点不在 HCC-X1 中 | OPEN（T-III 回归前） |
| T2-4 | 部分读取与连接级事件（GOAWAY、连接错误、H1 的 408）的生命周期没有回归 | OPEN |
| T2-5 | H1 的目标身份用未加密连接的上下文（`SNTarget.cxh`） | 记录 |
| T2-6 | `XOne.EndConflict` 只检查读方看到结束而写方没有结束；写方中止而读方仍在进行属正常 | 记录 |
| T2-7 | 判定过程 `XOneDec` 只判定良构与完整性；无冲突用 `XOne.noconf_dir`（照实交付）证明，违反给出见证 | 记录 |
| T2-8 | 只有一跳；转发事务一致属 T-III | OPEN |
