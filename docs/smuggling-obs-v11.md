# 三协议观察语义充分性审计（v11，SD81–SD90）

目的：让同一个 `StructIntegrity` 在 H1、H2、H3 上有可以比较的解释。每个实例都要回答四个问题，答不上的写成可信假设，不放进通用定义。

## 1. 上轮问题（SD81）

| 问题 | 处理 |
| --- | --- |
| SD-R34 H3 写方非空 | `SDObsInst.h3_wn` 只保留发过字节的流：满足 `NonEmptyW`、`DisjointW`（`h3_wn_wf`）。`si_wn`：对非空读方报文，完整性从 `h3_w` 传到 `h3_wn`。`h3_carrier_wf`：nginx H3 链满足完整的 `CarrierWF`。`h3_w_not_nonempty`：原 `h3_w` 确实可能不满足。v10 文档已注明 |
| SD-R35 时刻的层次 | 区分两种位置。**输入位置**是提交时已读的帧数或块数（`HReachT`、`J3T` 的 `ks`），可能重复。**执行位置**是追加该日志条目的那一步及其在该步内的序号（`SDObsPos.ReachP`）。`reachp_pos`：日志只增长的系统中，执行位置与日志条目一一对应、两两不同。`h2_exec_positions`、`h3_exec_positions` 是两条链上的实例。H2 一帧可能同时完成几条流的提交，所以执行位置要带步内序号 |
| SD-R36 唯一性的范围 | 你说得对：`h2_chain_corresp`、`h3_chain_corresp` 只覆盖后端已读的提交，并且要 `rt_ok`。全部前端提交的唯一性其实已由 `CrossId.h2_downgrade_id`、`h3x_downgrade_id` 给出，不需要 `rt_ok`；新的引用接口是 `h2_front_commits_nodup`、`h3_front_commits_nodup`。v10 文档已更正 |
| SD-R37 标签接口 | `SDObsInst.j3t_alltags`：一条流的标签恰好是标为该流的所有块的单元，按到达顺序（`alltags`）；提交的标签是提交前那些块的单元。`alltags_nodup`：没有重复。这些从实现细节升级成了可直接引用的定理 |

**三个集合（SD82）**：看到的流（`sids3`）、有字节单元的流（`sids3n`）、已提交的流（`t_cm`）。`NonEmptyW` 不作为所有协议的强制要求：H2 的单元是帧，空载荷的帧也算一个单元，所以 H2 自然满足；H3 的单元是字节，要按 `h3_wn` 过滤。

**三种唯一性（SD83）**：

| 唯一性 | H2 | H3 |
| --- | --- | --- |
| 投影对象 | `h2_w_ids` | `h3_w_ids` |
| 全部前端提交 | `h2_front_commits_nodup` | `h3_front_commits_nodup` |
| 后端已读提交 | `h2_chain_corresp` 第二部分（要 `rt_ok`） | `h3_chain_corresp` 第二部分（要 `rt_ok`） |

## 2. 通用的充分性规范（SD85，`theories/SDObsPos.v`）

对一条提交，记读方观察到的单元为 `tg`，它解析的字节为 `x`，写方在提交前于该流发出的单元（按到达顺序）为 `avail`。

| 问题 | 形式 |
| --- | --- |
| 1. 观察到的单元是否参与了该消息？ | `Participates`：`map val tg = x` |
| 2. 有意义的来源信息是否完整保留？ | `Covers`：`tg = avail`（全部，并且按序） |
| （无重复） | `NoDup avail` |
| 3. 观察是否忠实对应原执行？ | 每个实例一条 `_iff`：幽灵记录不约束执行 |
| 4. 观察层的证明能否传到原执行？ | 由 3 得出：原执行的每个可达状态都有对应的观察（SD91：这只传递观察定义的性质；观察保持的区分见 `docs/smuggling-obs-v12.md` 第 4 节） |

`ObsAdequate` 是前两项加无重复。

## 3. 三个实例（SD86–SD88）

| 问题 | H1 | H2 | H3 |
| --- | --- | --- | --- |
| 1 参与 | 读方区间 `[ms_j, me_j)` 就是第 j 次写出的字节（`SDContract.exec_ends_nms`、`SDH1.runrec_inv`），要求 `MsgFaithful` | 进入足迹的帧都标为该流、携带报文部分（`enter_frame`）；读方输入的内容没有按单元记录 | **已证**：`h3_obs_adequate` |
| 2 覆盖 | 区间连续，按定义覆盖；终点的正确性来自 `MsgFaithful` | **部分**：已接受的 DATA 帧一定在足迹里（`h2_data_covered`）；HEADERS/CONTINUATION 片段可能漏掉（`enter_undercount`） | **已证**：标签 = 提交前该流全部单元，按序（`j3t_alltags`） |
| 无重复 | 区间 | 帧位置 | `alltags_nodup` |
| 3 忠实 | `SDMsg.exec_runrec`（记录是执行的函数） | `hreach_timed_iff` | `j3t_iff` |
| 4 传递 | `SDSpec.exec_smuggling_free` | `h2_chain_si_timed` | `h3_chain_si`、`h3_carrier_wf` |

## 4. 三协议保证矩阵（SD89）

| 维度 | H1 | H2 | H3 |
| --- | --- | --- | --- |
| 通用规范的关系 | 双向等价 | 单向 | 单向 |
| 足迹 | 区间 | 状态变化（已接受 DATA 帧覆盖性已证，头部块可能少算；SD91 更正：原写「DATA 精确」过强，精确性见 v12 的 `h2_data_adequate`） | 来源标签（`ObsAdequate`） |
| `CarrierWF` | `h1_wf`（含锚点在足迹内） | `h2_w_ids` + `h2_r_nonempty` | `h3_carrier_wf`（用 `h3_wn`） |
| 输入位置 / 执行位置 | 写出序号 / — | `HReachT` / `h2_exec_positions` | `J3T` / `h3_exec_positions` |
| 未验证的观察假设 | A1；`MsgFaithful` | A1（帧头标签）；头部块的状态变化足迹能代表消息来源 | A1（STREAM 块的流 id）；块即解析出的 QUIC 数据（无乱序重组） |
| 语义依赖（不在足迹里） | 无 | HPACK 动态表 | QPACK 解码状态 |
| 实现精化 | INT（nginx C 模型） | 无 | 无 |

## 5. v11 基线（SD90）

**冻结的观察接口**：`SDObsPos.ReachP`、`SDObsPos.ObsAdequate`、`SDObsInst.h3_wn`、`SDObsInst.alltags`；旧哈希不变。

**跨协议转换的前提清单**：
1. 每一跳都有一个实例，回答了第 2 节的四个问题。答不上的项写入该跳的可信假设。目前只有 H2 的第 1、2 项是部分的。
2. 前一跳的提交身份（全部前端提交唯一）要能映射到后一跳的写方身份（`CompSpec.IdPreserving`）。
3. 共享状态（HPACK、QPACK）的语义依赖单独列出，由语义层定理承担，不放进结构足迹。

**建议**：进入跨协议阶段前，先给 H2 补上与 `in_frame` 同步的来源标签，做法同 H3。这样第 1、2 项在三个协议上都是「已证」，转换定理就不必继承 H2 的观察假设。
