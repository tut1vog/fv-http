# 执行语义 ES-III-B：关闭语义与终态完整性（ES31–ES40）

ES-III（`docs/execution-semantics-v3.md`）加入了部分写入后中止、后端关闭和请求取消，并在关闭状态上证明了 ES28 的边界安全与 ES29 的终态完整性。它留下三个缺口：第一，前端只能通过中止某个请求来关闭写端，没有「队列为空时的干净关闭」；第二，`ChainIntegrityFull` 的 `GlobalCoherence` 与 `CommitCover` 没有在关闭执行上重新证明；第三，ES26 的清理只证明了路径存在。ES-III-B 补上这三处，并回答本阶段的核心问题：`Written`、`Delivered`、`Committed`、`Aborted`、`Cancelled` 之间，哪些蕴含可证，哪些需要额外假设，哪些在模型中没有定义。

SD v1.0、ES-I、ES-II、ES-III 的定义与定理一处未改：`sd-freeze.py --check` 照旧通过，ES-I 到 ES-III 的文件都没有改动。`GlobalCoherence`、`CommitCover`、`ChainIntegrityFull` 用的都是原定义，没有为凑出完整性而削弱。依旧单连接、FIFO、无重试，没有连接池。后端的协议提交不等于应用成功；本阶段不引入应用语义。

文件：
- `theories/ESClose.v`：ES32、ES34、ES35
- `theories/ESCloseTrace.v`：ES33，ES36–ES38 的通用部分，ES39
- `theories/ESCloseChain.v`：ES36–ES38 在 H2/H3 链上
- `theories/ESWitness4.v`：ES40

检查：`scripts/check-es.sh`。它确认没有 `Admitted`、没有公理，`Print Assumptions` 全部闭合，并且本文引用的名字都存在。

## 0. 结论摘要

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| 干净关闭（ES32） | 新步 `YZ`：队列为空、没有被中止的请求、写端未关闭时，前端可以直接关闭写端，不需要中止任何请求。关闭后不能再写或中止，队列中的请求只能取消 | `ESClose.YStep`、`ESClose.es_yinv`、`ESClose.es_wclosed_frozen` |
| 连接事件（ES33） | 连接自己的事件与请求事件分开：`CWAbort j`（中止第 j 个请求以关闭写端）、`CWClean`（干净关闭写端）、`CRClose`（后端关闭读端）。每侧的事件至多一次，出现当且仅当该侧已关闭，并说明关闭方式 | `ESCloseTrace.ctrace`、`ESCloseTrace.es_ctrace` |
| 完成状态（ES34） | 每个请求在每个可达状态上恰有一个状态：未入队、已入队、已取消、中止于第 k 字节、已写出（未全部投递）、已投递（未提交）、已提交。每个状态都由执行中的量刻画 | `ESClose.rst`、`ESClose.es_rst_spec` |
| 分类性质（ES35） | 完备且互斥（`rst` 是函数）；沿任何执行只前进不后退，三种结局（提交方向、中止、取消）互斥且是终态；可证的蕴含见第 5 节 | `ESClose.es_rst_adv`、`ESClose.es_rst_impl` |
| CommitCover（ES36） | 在关闭执行的完整轨迹 `ytrace` 上，原定义的 `CommitCover` 成立 | `ESCloseChain.es_h2_yfull`、`ESCloseChain.es_h3_yfull` |
| GlobalCoherence（ES37） | 原定义在完整轨迹上成立当且仅当没有请求被中止。取消事件不影响它。中止的唯一影响是被中止请求的 `GStart 2 j j` 在原来源映射 `srcw (s_fwd)` 下没有来源；把来源映射扩展到被中止的请求（`srcx`），`GlobalCoherence` 在完整轨迹上成立 | `ESCloseTrace.es_abort_unsourced`、`ESCloseTrace.es_x_sourced`、链上同上 |
| ChainIntegrityFull（ES38） | 原定义（原跳、原来源映射）在关闭执行的写出投影 `ywtrace` 上成立。`ywtrace` 就是完整轨迹去掉中止和取消事件（`filter keepW`）。在含中止的完整轨迹上，原定义不成立，定理如实说明这一点，并给出上面的保守扩展 | `ESCloseChain.es_h2_yfull`、`ESCloseChain.es_h3_yfull`、`ESCloseTrace.es_wtrace_filter` |
| 前缀与兼容（ES39） | 关闭执行的轨迹前缀稳定；关闭后写端状态冻结；在 ES-I/ES-II 的执行上，ES-III 的轨迹和写出投影都等于 ES-II 的 `gtrace` | `ESCloseTrace.es_ytrace_prefix`、`ESClose.es_wclosed_frozen`、`ESCloseTrace.es_xtrace_gtrace` |
| 清理（ES32/ES36） | 从每个关闭状态都有一条长度为 \|Q\| + 2\|U\| 的清理路径，走完后没有请求处于已入队或未入队状态。但清理不是被迫的：执行可以再走任意多步而不改变任何请求的状态 | `ESCloseTrace.es_y_cleanup`、`ESCloseTrace.es_y_idle` |
| 非空性（ES40） | 计数前端上：干净关闭、部分写入后关闭、已写未投递、已投递未消费、读端关闭后仍有未消费请求，全部出现。真实 H2/H3 前端上：干净关闭和部分写入后中止两种关闭状态都满足 ES36–ES38 的前提 | `ESWitness4.es_witness4`、`ESWitness4.es_witness4_abort`、`ESWitness4.es_h2_ynonvacuous`、`ESWitness4.es_h3_ynonvacuous` |

## 1. ES31：GFin、GAbort、GCancel、后端提交与 ChainIntegrityFull 的语义关系

| 对象 | 含义 | 不是什么 |
| --- | --- | --- |
| `GFin 2 j` | 中间节点把请求 j 的全部字节写进了第 2 跳连接（`s_fwd` 增长，`kind = KWr`） | 不是投递，不是后端提交，更不是应用成功 |
| `GAbort 2 j` | 中间节点写出请求 j 的一个严格前缀（可以是 0 字节）后关闭写端 | 不是「没写」：前缀字节在线路上，可以被投递 |
| `GCancel 1 j` | 写端关闭后，已提交但未写出的请求 j 被显式丢弃 | 只在写端关闭后出现，不产生第 2 跳的任何字节 |
| `GCommit 2 p j` | 第 2 跳后端读出第 p 个请求，并归属到第 j 个写出 | 是协议层的提交；不表示后端在应用层处理成功 |
| `ChainIntegrityFull` | `ChainIntegrity3` ∧ `GlobalCoherence` ∧ 两段 `LifeSafe` ∧ `CommitOnce` ∧ `CommitCover` | |

审计结论：

1. **`GlobalCoherence = CommitOwned ∧ StartSourced`。** `GCancel` 既不是 `GCommit` 也不是 `GStart`，所以对 `GlobalCoherence` 没有影响。`GAbort` 本身也没有影响，但同一个块里被中止请求的 `GStart 2 j j` 有影响：`j = |s_fwd|`，原来源映射 `srcw (s_fwd)` 在 j 处无定义（`ESCloseTrace.es_abort_unsourced`）。所以原 `GlobalCoherence` 在完整轨迹上成立当且仅当 `xa = None`。
2. **`CommitCover` 只要求每个提交都出现在轨迹里。** 中止和取消都不删除提交，所以它在完整轨迹上照常成立。
3. **`ChainIntegrity3` 和生命周期部分** 只关心写出与提交。在写出投影上（去掉中止和取消事件），它们和 ES-II 的证明对象相同，原定义直接成立。
4. **干净关闭** 是连接层事件，不产生请求事件。`CompTrace` 没有干净关闭（FIN）事件，而 SD 冻结不允许改它，所以干净关闭记在 `ESClose.yst` 的 `yz` 标志上，不在 `CompTrace` 状态里。

## 2. ES32：干净关闭模型

`ESClose.YStep` 在 ES-III 的 `XStep` 上加一个连接标志 `yz`：

- `YN`：未干净关闭时，任何 `XStep`；
- `YZ`：`xq = []`、`xa = None`、`s_fclosed = false` 时，置 `yz := true`，不产生事件；
- `YC`：干净关闭后，只允许不含写出和中止的 `XStep`（`NoWA`）；
- `YK`：干净关闭后，取消队首请求。

写端关闭：`ESClose.wcl y := s_fclosed || yz`。读端关闭：`ESClose.bcl y := s_bclosed`。两者独立。

- `ESClose.es_yinv`：请求级守恒照旧（已写出 ++ 已中止 ++ 已取消 ++ 队列 = 已入队），并且中止与干净关闭互斥；关闭前没有取消。
- `ESClose.es_wclosed_frozen`：写端关闭后，`wcl` 保持，`s_fwd`、`xa`、`yz` 不再变化，也没有写出或中止标签。
- `ESClose.es_y_embed`、`ESClose.es_y_restrict`：每个扩展执行都是 `YRunH`；`yz = false` 的 `YRunH` 就是扩展执行。ES-III 的全部定理因此原样适用。

## 3. ES33：显式的连接关闭事件

`ESCloseTrace.ctrace hs y` 按执行顺序列出连接事件。`ESCloseTrace.es_ctrace` 证明：

- 读端事件恰为 `if bcl y then [CRClose] else []`；
- 写端事件恰为 `if wcl y then [wev y] else []`；
- 写端已关闭时：`wev y = CWClean` 当且仅当 `yz = true`；`wev y = CWAbort j` 当且仅当有请求被中止且 `j = |s_fwd|`。

连接事件与请求事件分列两条轨迹。两者之间的先后顺序没有并入一条合并轨迹（第 9 节）。

## 4. ES34–ES35：请求完成状态

`ESClose.rst y j` 是请求 j 的状态，由 `rstp` 从 `|s_got|`、`s_fwd`、`s_dlv`、`xa`、`|s_tail|`、`nres`、`xn` 计算：

| 状态 | 刻画（`ESClose.es_rst_spec`） |
| --- | --- |
| `SCommitted` | `j < \|s_got\|` |
| `SDelivered` | 已写出，`carrier (firstn (j+1) s_fwd)` 不超过 `s_dlv`，未提交 |
| `SWritten` | `j < \|s_fwd\|`，未全部投递，未提交 |
| `SAborted k` | `xa = Some r`，`j = \|s_fwd\|`，`k < \|wbytes (fwd r)\|`，`s_tail = firstn k (wbytes (fwd r))` |
| `SCancelled` | `\|s_fwd\| + \|olist xa\| ≤ j < nres` |
| `SQueued` | 在队列 `xq` 中 |
| `SUnenq` | `xn ≤ j` |

`rst` 是函数，所以分类完备且互斥。`ESClose.es_rst_adv`：沿任何执行，每个请求的状态只按偏序前进：未入队 < 已入队 < {已写出 < 已投递 < 已提交，中止 k，取消}。三种结局互斥，进入后不再离开。

## 5. 核心问题：五个谓词之间的蕴含

记 `W = Written`、`D = Delivered`、`C = Committed`、`A = Aborted`、`K = Cancelled`。

### 可证（在每个可达状态上，`ESClose.es_rst_impl`、`ESClose.es_rst_adv`）

| 蕴含 | 说明 |
| --- | --- |
| `D(j) → W(j)` | 由定义 |
| `W(j) → C[j]` 的身份 | `s_fwd[j] = fwd (C[j])`：写出的就是第 j 个前端提交 |
| `A(j) → ¬W(j) ∧ ¬C(j) ∧ ¬K(j)` | 并且 `C[j] = xa`，写端已关闭，`yz = false` |
| `K(j) → ¬W(j) ∧ ¬A(j) ∧ ¬C(j)` | 并且写端已关闭，`C[j]` 就是 `xc` 中对应的那个 |
| 至多一个被中止的请求，且中止与干净关闭互斥 | `ESClose.es_yinv` |
| 已结束的状态不再改变 | `ESClose.es_rst_adv` |

### 需要读方合同（`faithful_tr`、`accept_stable`，ES-II 起的标准前提）

| 蕴含 | 为什么需要 |
| --- | --- |
| `C(j) → D(j)` | 后端提交 j 意味着它至少消费了前 j+1 个写出的全部字节（`ESClose.read_consumes`、`ESClose.committed_delivered`）。没有合同，读方可以在字节到达之前就「接受」一个请求 |
| `C(j)` 时提交的内容 q 满足 `R3 q (view3 (s_fwd[j]))` | 读方读出的就是写出的那个请求 |
| 被中止的请求永不被提交 | `ESAbortTrace.XIntegrity` 的 `BReaderOK` 条款；同样依赖合同，并依赖中止后不复用连接（`CompTrace.abort_reuse_breaks`） |

### 没有活性假设就不可证

| 断言 | 反例或依据 |
| --- | --- |
| `W(j)` 最终 `D(j)` | 投递由 `SDeliver` 驱动，没有公平性假设；`es_y_idle` 给出不改变任何状态的任意长延续 |
| `D(j)` 最终 `C(j)` | 后端可以关闭读端（`CRClose`）；`es_witness4` 中请求 1 已投递、读端已关闭；此后 `SReadAcc` 不再发生，它永不会被提交 |
| 已入队最终写出或取消 | 同 `es_y_idle` |
| 关闭后所有请求最终有结局 | 只证明了清理路径存在（`es_y_cleanup`），没有证明它必然被执行 |

### 模型中没有定义

| 概念 | 说明 |
| --- | --- |
| 应用层成功、后端处理完成 | 后端只有协议层的 `SReadAcc`；没有响应、没有应用语义 |
| 被中止请求的前缀是否被「看到」 | 前缀字节可以被投递（`s_dlv` 覆盖它们），但没有对应的请求状态，也不会成为提交 |
| 干净关闭在线路上的表示（FIN） | `CompTrace` 没有这个事件；只在连接层记录（ES32） |
| 连接事件与请求事件之间的全序 | 两条轨迹分列（ES33） |

## 6. ES36–ES38：关闭执行上的 CommitCover、GlobalCoherence 与 ChainIntegrityFull

通用部分（`ESCloseTrace`）：

- `ESCloseTrace.es_xintegrity_gen`：ES29 的 `XIntegrity` 只依赖两点：计数器构成分层执行（`LRun`），且后端提交数不超过写出数。因此它对 `YRunH` 同样成立（`ESCloseTrace.es_y_integrity`）。
- `ESCloseTrace.wlife`：写出投影上两段 `LifeSafe`、`BReaderOK`、`CommitOnce` 成立。
- `ESCloseTrace.gshapes`、`ESCloseTrace.wshapes`、`ESCloseTrace.gcover`、`ESCloseTrace.wcover`：完整轨迹和写出投影里每个事件的形状与范围，以及每个提交都出现。

链上（`ESCloseChain`）：`ESCloseChain.es_h2_yfull`、`ESCloseChain.es_h3_yfull` 对 H2/H3 链上的每个 `YRunH`（含干净关闭、中止、取消、读端关闭）给出：

1. `XIntegrity`，以及 `ywtrace = filter (keepW |s_fwd|) ytrace`；
2. 对第 1 跳的每个记录 `t1`：
   - ES38：原定义的 `ChainIntegrityFull`，原跳、原来源映射 `srcw (s_fwd)`，在 `ywtrace` 上；
   - ¬`ChainSmuggling`；
   - ES36：`CommitCover` 在完整轨迹 `ytrace` 上；
   - ES37：`GlobalCoherence` 在完整轨迹上，用扩展来源映射 `srcx`；以及原来源映射下的 `GlobalCoherence` 在完整轨迹上成立 **当且仅当** `xa = None`。

`srcx` 是保守扩展：它在每个写出的请求上与 `srcw (s_fwd)` 一致，只在被中止的那个位置多给出一个来源；没有中止时两者相同。

`ESCloseChain.es_h2_yboundary`、`ESCloseChain.es_h3_yboundary`：ES28 在含干净关闭的执行上照旧成立。

前提与 ES-II/ES-III 的链定理相同：两跳读方合同、`Hhost`、`Hpart`、`rt_ok`，以及链的规格假设 `HF`、`HR3`。没有新增前提。`XBd`/`YBd` 由链安全推出，不是假设。

## 7. ES39：前缀稳定性与兼容

- `ESCloseTrace.es_ytrace_prefix`：关闭执行延长时，已发出的事件、顺序和身份不变。
- `ESClose.es_wclosed_frozen`：写端关闭后，写端相关的状态冻结。
- `ESCloseTrace.es_xtrace_gtrace`：在 ES-I/ES-II 的异步执行上，嵌入后的 `xtrace` 与 `wtrace` 都等于 ES-II 的 `gtrace`。ES-II 的结论不受影响。

## 8. ES40：实例与审计

### 实例

`ESWitness4.es_witness4`：计数前端、nginx 的 `fwd_of`、RFC 后端，三个已提交请求 `[r1; r2; r1]`。

| 时刻 | 请求 0 | 请求 1 | 请求 2 | 连接 |
| --- | --- | --- | --- | --- |
| `y_w`：两个请求已写出，只投递第一个 | 已投递 | **已写出未投递** | 未入队 | 写端开 |
| `y_r`：全部投递，后端读出一个 | 已提交 | **已投递未消费** | 未入队 | 两侧开 |
| `y_end`：后端关闭读端；前端在空队列上干净关闭；第三个请求入队后被取消 | 已提交 | 已投递，永不消费 | 已取消 | `ctrace = [CRClose; CWClean]` |

在 `y_end` 上，没有任何请求处于中止状态（干净关闭没有伪造中止），`s_fclosed = false`（关闭只记在连接层）。`y_w`、`y_r` 的历史是 `y_end` 历史的前缀。

`ESWitness4.es_witness4_abort`：ES30 的执行（请求 1 只写 1 个字节后中止、读端关闭、取消请求 2）嵌入 `YRunH`：请求 0 已投递未消费，请求 1 为 `SAborted 1`，请求 2 已取消；`wev = CWAbort 1`，`ctrace = [CWAbort 1; CRClose]`。

`ESWitness4.es_h2_ynonvacuous`、`ESWitness4.es_h3_ynonvacuous`：在 SD140 的真实 nginx H2/H3 前端上，两个关闭状态：两个请求都写出后干净关闭（`CWClean`），以及第二个请求只写 1 个字节后中止（`CWAbort 1`）。两者都满足 `es_h2_yfull`/`es_h3_yfull` 的执行前提（`YRunH` 与 `rt_ok`），并且 ES28 的结论在两者上成立。

### 依赖审计

- 无 `Admitted`、无公理；`check-es.sh` 对全部 ES 结果运行 `Print Assumptions`，均为 closed。
- 执行（`YRunH`）是定理前提，不是 `Hypothesis`。
- 关闭语义的约束：
  - 区分请求终态与连接终态：请求有 `rst`，连接有 `ctrace`；
  - 区分「存在清理路径」与「必须完成清理」：`es_y_cleanup` 与 `es_y_idle` 分别陈述；
  - 原定理没有削弱：在原定义不成立的地方（含中止的完整轨迹），定理用「当且仅当」说明，而不是改定义；
  - 无重试、无多连接、无连接池。

### 回归

- SD 冻结：`sd-freeze.py --check` 通过；
- `check-sd.sh`、`check-es.sh` 与 `check-readme-theorems.py` 通过；
- ES-I、ES-II、ES-III 的文件未改。

## 9. 限制

1. **无公平性与活性**：没有任何定理说写出的请求最终被投递、投递的最终被提交，或关闭后清理最终完成（第 5 节）。
2. **`XA` 仍是单步**：写出前缀与关闭写端在同一次迁移中发生，中间没有可观察的状态。这与 `CompTrace.SAbort` 一致，本阶段没有拆分它。
3. **干净关闭只在连接层**：`CompTrace` 没有 FIN 事件，SD 冻结不允许修改它。所以干净关闭不改变第 2 跳的状态，`s_fclosed` 仍为 `false`；写端不再写由 `YStep` 的形状保证。
4. **连接事件与请求事件没有合并成一条轨迹**：两者的相对顺序只能从执行历史推出，没有专门的定理。
5. **第 1 跳记录 `t1`**：与 ES-II 相同，对它全称量化。
6. 单连接、FIFO、无重试这一类执行模型的生命周期结论到此为止。重试、连接池与复用迁移、并发与多路复用都不在本阶段。
7. 本文全部结论都是模型内的证明和见证，没有在任何真实实现或环境中运行。
