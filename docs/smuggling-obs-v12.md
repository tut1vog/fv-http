# 统一观察保证（v12，SD91–SD100）

目标：三个协议各自写明「协议假设 ⇒ 观察保证 ⇒ 结构保证」，每个箭头标明是已证、按定义成立，还是可信假设。不要求三个协议有同一条观察定理。

## 1. 上轮问题（SD91）

| 问题 | 处理 |
| --- | --- |
| SD-R38 两个存在量词不一定是同一次执行 | `SDObsJoint.ReachH X h`：`h` 是同一次执行中 `X` 之前的全部状态。执行位置（`posof`）、逐条目幽灵（`ghost`）都是 `h` 的函数，所以必然来自同一次执行。`h2_joint`、`h3_joint`：从一次执行同时得到 `HReachT`/`J3T` 的输入位置、`ReachP` 的执行位置，以及每个条目「由哪一步产生」。`reachh_iff`、`h2_joint_iff`、`h3_joint_iff`：执行历史不约束执行 |
| SD-R38 长度单调 ≠ 内容追加 | 见 SD93 |
| SD-R39 观察定义 ≠ 观察保持 | 见 SD98 |
| SD-R40 「DATA 精确」措辞过强 | v11 矩阵已改为「已接受 DATA 帧覆盖性已证」。完整的精确性（内容、顺序、无重复）这轮由 `h2_data_bytes`、`h2_data_adequate` 单独证明 |

## 2. 联合执行记录与日志内容（SD92–SD93，`theories/SDObsJoint.v`）

- `ghost_eq`：如果状态里保存的记录每步只追加「新状态的 `g`」，那么它就等于 `ghost g h X`。H3 的 `ks` 用的就是这条（`h3_joint` 第三项）。
- `mono_not_append`：只有长度单调时，执行位置照样存在，但它指向的条目在产生那一步的值可能和现在不同。
- `fixed_at`：如果每步只追加，执行位置 `(j, r)` 指向的条目第一次出现在第 `j` 步：上一步之后还没有它，第 `j` 步之后有了，序号是上一步的日志长度加 `r`，并且之后一直不变。`fixed_from`：从第 `j` 步到最后，各状态里这个条目的值都相同。
- 实例：H2 的 `h_log` 只追加（`h2_append`）。H3 的 `t_log`、标签列表 `lt` 只追加（`g3_append_log`、`g3_append_lt`）。
- `h3_joint` 的最后一项：第 `i` 次提交的标签就是产生它那一步状态里，该流全部块的单元（`alltags (g_evs Y) s`）；那时的块序列是最终块序列的前缀。

## 3. 三个实例（SD94–SD97）

| | H1（`SDObsH1.v`） | H2（`SDObsH23.v`） | H3 |
| --- | --- | --- | --- |
| 单元 | 连接上的字节偏移 | DATA：（帧序号，去填充后载荷内偏移） | （块序号，块内偏移） |
| `ObsAdequate` | **已证**：`h1_obs_adequate`，对所有提交成立，包括最后一次因关闭读取而多读的提交 | **DATA 已证**：`h2_data_adequate`、`h2_commit_data`（在实际输入位置上）；**头部：不适用** | **已证**：`h3_obs_adequate` |
| 解析内容 | `exec_recx`：第 j 次提交解析的字节就是第 j 次写出 | `h2_data_bytes`：DATA 内容 = 该流已接受 DATA 帧去填充后的载荷，按序 | `j3t_inv` |
| 范围说明 | 观察的是报文区间 `[prev recf j, recm_j)`；消费区间 `[prev recf j, recf_j)` 对关闭读取不充分（`SDH1.closing_read_inadequate`） | `h2_header_nonlocal`：流 3 的帧完全相同（一个 HEADERS 帧，只有 HPACK 索引字节 `0xbe`），解码出的头部字段却不同，因为字段来自流 1 的帧，经过连接级动态表 | 标签在原始 STREAM 字节层；解码后的头部依赖连接级 QPACK 状态，不在标签里 |
| 同一次执行 | `Exec` 本身就是状态历史，`recf`/`recm`/`recx` 都是它的函数 | `h2_joint` | `h3_joint` |

**H2 观察契约（SD95）**：DATA 的来源由流内单元完整给出，已证。头部字段的来源是连接级的：HPACK 动态表里的条目可能来自其他流的帧。`h2_header_nonlocal` 说明，没有任何只由本流单元构成的来源能还原解码后的头部字段字节。因此 H2 头部的来源保持为可信契约，而不是把 H2 强行套进字节级 `ObsAdequate`。

**H3 接口审计（SD97）**：H3 的 `ObsAdequate` 在 QPACK 解码之前的字节层成立。解码语义依赖共享的 QPACK 状态（`t_c`），这和 H2 的 HPACK 是同一类边界。两者都属于语义依赖，不属于结构足迹。

## 4. 安全性质的两个层次（SD98）

- **观察定义**（`ObsDefined`）：性质直接写在观察上。结论的意义依赖对观察语义的信任。
- **观察保持**（`ObsPreserved`）：执行上的性质独立陈述，由观察推出。`transfer` 把两者组合起来；`defined_not_preserved` 说明没有充分性前提时，前者推不出后者。SD101：`transfer` 只是逻辑组合，承担证明责任的是 `ObsPreserved` 本身；下表三条内容定理还没有包装成 `ObsPreserved` 的实例，留到第一次实际使用时再做。

| 定理 | 层次 |
| --- | --- |
| `SDSpec.exec_smuggling_free`、`h1_conservative`、`h2_chain_si_timed`、`h3_chain_si` | 观察定义（写在记录的端点或足迹上） |
| `SDObsH1.exec_recx` | 观察保持：解析字节 = 写出字节，不提区间 |
| `SDObsH23.h2_data_bytes` | 观察保持：DATA 内容 = 已接受 DATA 帧载荷，只依赖帧序列 |
| `SDObsH23.h3_stream_bytes` | 观察保持：提交字节 = 客户端在提交前于该流发出的字节，按序；不提标签，由 `h3_obs_adequate` 推出 |

## 5. 统一保证矩阵（SD99）

记号：**证** = 已证定理；**定** = 按定义成立；**假** = 可信假设。

| 箭头 | H1 | H2 | H3 |
| --- | --- | --- | --- |
| 协议假设 | `faithful_tr`、`accept_stable`、`MsgFaithful`（定理前提）；A1 | A1（帧头的流标签）；**假**：头部来源由 HPACK 连接状态承担 | A1（STREAM 块的流 id）；**假**：块即解析出的 QUIC 数据（无乱序重组）；QPACK 状态 |
| 假设 ⇒ 观察 | **证** `h1_obs_adequate` | DATA **证** `h2_commit_data`（SD101：内容、顺序、无重复是实质证明；覆盖分量 `tg = avail` 两边都是 `dtags`，**定**）；头部 **假**（`h2_header_nonlocal` 说明无法流内化） | **证** `h3_obs_adequate` |
| 观察 ⇒ 结构 | **证** `exec_smuggling_free`、`h1_conservative` | **证** `h2_chain_si_timed`；足迹是状态变化，**定**（SD101：这里的观察是 `Enter`，上一行是 `dtags`，两个观察函数不同；结构保证不是由 `h2_commit_data` 推出，二者只是通过 `h2_joint` 落在同一次执行上） | **证** `h3_chain_si`、`h3_carrier_wf` |
| 同一次执行 | **定**（`Exec`） | **证** `h2_joint` | **证** `h3_joint` |
| 日志内容追加 | **定**（`recf`/`recm`/`recx`） | **证** `h2_append` + `fixed_at` | **证** `g3_append_log` + `fixed_at` |
| 观察保持性质 | **证** `exec_recx` | **证** `h2_data_bytes` | **证** `h3_stream_bytes` |
| 实现精化 | 部分（INT） | 无 | 无 |

## 6. v12 基线（SD100）

**冻结的观察接口**（`scripts/sd-freeze.py`）：`SDObsJoint.ReachH`、`posof`、`ghost`、`ObsPreserved`；`SDObsH1.h1_tg`、`recx`；`SDObsH23.dtags`、`J3TS`、`sbytes`。旧哈希不变。

**跨协议转换的证明义务**：
1. **身份**：前一跳的全部前端提交唯一（`h2_front_commits_nodup`、`h3_front_commits_nodup`），并映射到下一跳的写出（`CompSpec.IdPreserving`）。
2. **内容**：转换写出的字节要由观察保持性质刻画（H1 `exec_recx`、H2 `h2_data_bytes`、H3 `h3_stream_bytes`），不能只依赖观察定义的结构性质。
3. **头部**：H2/H3 头部经 HPACK/QPACK 解码，来源是连接级的。转换定理必须把头部字段作为语义层输入，并显式继承这条契约。
4. **时序**：涉及输入位置、执行位置与来源的联合论证，统一用 `ReachH` 上的同一次执行（`h2_joint`、`h3_joint`）。

单跳观察语义到此收口。剩余的条件项都已写成上面的显式契约，下一阶段可以在这些条件下推进跨协议转换。
