# HTTP 标准安全性 HS-III-C（HS61–HS70）：从报文完整性与连接管理义务出发

HS-III-B 把动态边界保证归约到一条接收方义务 `HSLife.CommitsComplete`：每次提交所消费的字节恰好构成一条完整的规范请求，并且保留其后的剩余字节。HS-O10 问的是这条义务从哪里来。本轮把它拆成两条**各有独立规范依据**的义务，证明两条合起来推出它，并证明其中一条单独不够。

Rocq 文件是新增的 `theories/HSConn.v`（29 条结果）。HS 八个文件<!-- hs-count: HSConn HSDomain HSExec HSLife HSMain HSRecv HSSend HSSpec = 267 -->共有 267 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。`HSConn` 只导入 RFC 层、RFC 写方、冻结的 SD 载体、`INVCore` 与 HS 自己的文件，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 与 `theories/Spec.v`、`theories/Grammar.v` 都没有修改。

## 0. 结论

1. **提交义务可以拆成两条，各有自己的规范依据**（HS61、HS62）。接收方在提交时报告两件事：它**归于**这条已收到请求的字节 `c`，以及它**消费**的字节数 `n`。模型不强制两者一致。
   - (A) `ClaimsComplete`：归于一条已收到请求的字节是本域的一条完整规范请求，且是已到达字节的前缀。规范依据：RFC 9110 §6.1（报文在其分帧所指示的全部字节可用后即为完整），而「已收到的请求」就是一条报文。
   - (B) `ConsumesClaim`：一次提交消费的字节数恰好等于它所归字节的长度。规范依据目前**两个方向都没有建立**：「不少于」与 RFC 9112 §9.3（服务器必须读取完整请求正文，或者在发送响应后关闭连接）有关，但那是对连接生命周期的要求，不是对单次提交的瞬时约束；「不多于」没有直接条文——RFC 9112 §9.3.2 允许服务器并行处理由安全方法组成的流水线请求，只要求响应按请求接收顺序发送，所以响应顺序既推不出顺序处理，也推不出消费上界（HS-F28）。两个方向分别登记为 HS-O10b、HS-O10c。
2. **(A) + (B) 推出 HS-III-B 的义务**（`claims_commits_complete_on`、`claims_commits_complete`，HS68）。(B) 的量化范围比 (A) 宽（它约束所有内部状态与所有输入，(A) 只约束 `Arrival P` 的输入），所以全部边界结果都从**限定到 `Arrival P` 的形式** `ConsumesClaimOn` 证出，全局形式是它的特例（`consumes_claim_on`）；相应的更宽的域 `H1v7On` 上同样成立 NO（`hs_h1v7_on_no`，`z_compliant_on` 给出 H1-v7 ⊆ H1-v7On，HS-F32）。于是 H1-v7 的每条执行都是 H1-v6 的执行（`z_to_y`），边界不变量与 NO 一起传递过来（`z_boundary`、`zpi_boundary`、`hs_h1v7_no`、`hs_h1v7_not_yes`，HS67、HS69）。
3. **(A) 单独不足以建立动态边界安全性**（`claim_without_consume_violates`，HS68 的反面）。一个归于请求的字节完全正确、却多消费一个字节的接收方（`zr_greedy`）满足 (A)、违反 (B)，并且能到达一个观察不满足 `SDGeneric.StructIntegrity` 的状态。这条结论的确切内容是 **(A) 推不出安全性**：它**没有**证明安全性反过来要求 (B)，也没有声称这个见证在其他方面都符合 RFC（HS-F29）。准确的说法是：当前归属义务不足以单独建立动态边界安全性，`ConsumesClaim` 是一项**足以补足当前证明**的条件，它的必要性与规范来源都仍然开放。
4. **消费进度与完整请求边界逐条对齐**（`z_boundary_on`、`z_consumed_exact`，HS65）。任意可达状态下，已消费的字节恰好是前 k 条完整请求的拼接，未消费的恰好是其余请求的拼接：既不会留下半条请求，也不会跳过一条。
5. **发送、交付与消费是三件事**（HS62、HS66）。`ZDeliver` 是独立步骤，写出的字节不等于已到达的字节；写方观察按写入完成计数、读方观察按提交计数，两者由 `xfull_mono` 的单调性对齐。边界结论不依赖交付的快慢，于是 HS-III-B 的 HS-O12 中「发送与交付的区别」一项闭合。
6. **不是每条执行都要跑完**（HS63）。`ZAbort` 让接收方在不提交的情况下停止，中止不产生读方观察，所以不影响边界结论。它是「中止执行」的抽象表达；本轮**没有**响应发送事件，所以它与 `ZClose` 在状态上的区别只在事件标签与前提，不能说它完整表达了 RFC 9112 §9.3 中「发送响应后关闭连接」的规定（HS-F31）。
7. **H1-v7 非空**（`hs_h1v7_nonvacuous`，HS69）。形式化接收方族落在域内（`zr_of_backend_claims`、`zr_of_backend_consumes`），并且存在一条每跳有两条读方报文的具体可达执行，安全定理在它上面不是空真。
8. 仍然**没有**建模：响应方向与响应内容、Expect 与提前响应、升级与 CONNECT、关闭与写入的竞争、依据先前事件决定后续写入的发送方。

## 1. HS61：独立核对的规范义务

本会话的网络白名单不含 RFC 原文站点，**没有**重新抓取条文。本节记录的条款内容来自评审方对 RFC 9110 §6.1、RFC 9110 增量处理规定与 RFC 9112 §9.3 的独立核对，以及 HS-I/HS-II 阶段的人工审计清单。核对结论：

| 条文 | 内容 | 本轮用在哪里 |
| --- | --- | --- |
| RFC 9110 §6.1 | 报文完整性的判断依据是分帧所指示的全部字节均已可用 | (A) `ClaimsComplete` 的「完整请求」 |
| RFC 9110（增量处理） | 允许流式解析、增量处理以及向下游转发 | `ZProcess` 为独立步骤，不消费字节 |
| RFC 9112 §6 | 消息正文长度与分帧（HS-I、HS-II 已形式化为 `SpecFrames`） | 完整请求语言与前缀唯一性 |
| RFC 9112 §9.3 | 服务器必须读取完整请求正文，或者在发送响应后关闭连接 | 与 (B) 的「不少于」方向有关，但它是对连接生命周期（复用／关闭）的要求，不是对单次提交的瞬时约束，二者之间没有建立推出关系（HS-O10b） |
| RFC 9112 §9.3.2（流水线） | 允许服务器并行处理由安全方法组成的流水线请求，要求响应按请求接收顺序发送 | **不**支持 (B) 的「不多于」方向：响应顺序推不出顺序处理，更推不出消费上界（HS-F28、HS-O10c） |

**仍未建立的对应**（本轮没有消除）：「模型中的提交事件」对应哪个规范事件；(A) 从「完整性定义」到「归属字节是当前未消费输入的前缀」这一步；(B) 的两个方向。HS-O10a、HS-O10b、HS-O10c 都保持 OPEN。

## 2. HS62：五件事分别表示

| 概念 | 模型表示 | 说明 |
| --- | --- | --- |
| 报文完整性 | `HSSpec.SpecFrames` / `HSSend.SpecSends`（复用） | 与消费、提交无关的纯语言性质 |
| 处理进度 | `rz_process : St -> bytes -> St -> Prop` | 任意内部状态上的关系，不改变 `z_pos`、`z_ends`、`z_deliv`、`z_sent` |
| 逻辑消费进度 | `z_pos`，提交步骤里的 `n` | **`z_pos` 是逻辑消费位置**：提交事件从当前协议输入中逻辑移除的累计字节数。它不是物理读取位置，也不是解析进度（HS-F30）。「消费」在模型里的含义只有 `n <= length (z_in ws s)`，不是规范假设 |
| 物理读取与解析进度 | 未建模 | 接收方可以预读多条请求的字节、或解析得比提交更远；本模型对这两件事不作任何陈述，登记为 HS-O14 |
| 提交 | `rz_commit : St -> bytes -> bytes -> nat -> St -> Prop`，事件 `ZCommit c` | 同时报告归于请求的字节 `c` 与消费量 `n` |
| 连接生命周期 | `z_sent`、`z_deliv`、`z_open`，事件 `ZWrite`、`ZDeliver`、`ZAbort`、`ZClose` | 写入、交付、中止、关闭 |

关键点是 `c` 与 `n` 在模型里是两个独立的量：`ZS_commit` 只要求 `n <= length (z_in ws s)`，没有任何一步强制 `n = length c`。这样「归属」与「消费」的不一致是模型里可以表达的事情，第 7 节的反面见证才有意义。

## 3. HS63：连接持久化与正常关闭

`ZStep` 的六个事件：

- `ZWrite n`：发送方把 `n` 个字节写到连接上（`z_sent` 单调增长，上界是全部报文的总长）。
- `ZDeliver n`：已写出的字节中有 `n` 个对接收方可见（`z_deliv <= z_sent`）。
- `ZProcess`：增量处理，不消费字节。
- `ZCommit c`：提交。
- `ZAbort`：接收方不再提交（`z_open := false`）。它是「中止执行」的抽象表达，**不是** RFC 9112 §9.3「发送响应后关闭连接」的模型。
- `ZClose`：连接关闭。

`z_open = true` 是提交的前提，所以中止之后不再有读方观察。中止不改变 `z_ends`，于是**执行可以不跑完而结论仍然成立**（本轮研究约束之一）。需要限定的是：本文件没有响应发送事件，所以 `ZAbort` 与 `ZClose` 在状态上的区别只有事件标签与前提，**不能**说它完整表达了 §9.3 的关闭义务——「中止执行的抽象表达」已完成，「RFC 关闭义务的完整生命周期对应」仍然开放（HS-F31，并入 HS-O12）。

## 4. HS64：读方观察对应的协议事件

读方观察（`zpi` 的 `h1_r` 分量）只由 `ZCommit` 产生，偏移是提交后的消费位置 `z_pos s + n`。`zpi_reads` 给出读方报文条数恒等于 `length (z_ends s)`，即提交次数。写方观察由写入完成给出（`xfull`，HS-III-B 的 `xfull_spec`）。

规范依据：一次提交对应「一条已收到的完整请求被接收方当作一条请求处理」。(A) 把「已收到的完整请求」钉在 RFC 9110 §6.1 上，(B) 把「消费到哪里」钉在 §9.3 与流水线顺序上。**仍未建立**的是提交点与真实接收方交付给应用层的那个点之间的对应（HS-O5c 余项）。

## 5. HS65：消费边界唯一性与生命周期语义的对应

`z_boundary`：在 (A)+(B) 之下，任意可达状态满足

- `z_ends s = firstn (length (z_ends s)) (xc ws)`：消费偏移恰好是报文累计长度序列的前缀；
- `z_pos s = xlen (length (z_ends s)) ws`：当前消费位置恰好是前 k 条报文的总长。

`z_consumed_exact` 把它写在字节流上：`firstn (z_pos s) (xs ws) = xs (firstn k ws)` 且 `skipn (z_pos s) (xs ws) = xs (skipn k ws)`。即**已消费的恰好是前 k 条完整请求、未消费的恰好是其余请求**。

唯一性的来源仍然是 HS-III-B 的 `frames_prefix_unique`（完整请求语言是前缀码）：接收方不可能切错位置却切出一条合法请求。本轮新增的是「归属 → 消费 → 生命周期位置」这条链路的对齐。

## 6. HS66：发送完成、交付完成与写方观察

`z_sent`、`z_deliv`、`z_pos` 三个量满足 `z_pos <= z_deliv <= z_sent <= length (xs ws)`（`z_ord`，归纳不变量）。写方观察按 `xfull ws (z_sent s)` 计数——即写入已完成的报文条数；读方观察按提交计数。`xfull_mono` 给出 `xfull` 对字节数单调，这是把两侧放在同一条偏移序列上比较的前提。

结论：**交付延迟不影响边界结论**。证明里 `ZDeliver` 分支对不变量完全透明，因为接收方只能在已交付的字节上提交。这正是 HS-III-B 中「写出即可读」假设（HS-O12）被消除的部分。

## 7. HS67/HS68：从两条义务推出提交义务，以及 (A) 单独不足

**正面**（`claims_commits_complete_on`）：把 H1-v7 的接收方读成 HS-III-B 的接收方（`y_of_zr`：剩余字节取 `skipn n u`），则 (A)+(B) 给出 `HSLife.CommitsComplete`。证明只有几行：(A) 给出 `u = c ++ y` 且 `P c`，(B) 给出 `n = length c`，于是 `skipn n u = y`。状态与执行的对应由 `y_of_zs`、`z_to_y` 给出（`ZDeliver`、`ZAbort` 映到 H1-v6 的恒等步或写入步）。

**量化范围**（HS-F32）：(A) 只约束 `Arrival P` 的输入，(B) 的全局形式 `ConsumesClaim` 约束所有内部状态与所有输入——包括不可达状态与非规范输入，所以它是一个**较强的全局充分条件**。本轮把全部边界结果改成从限定形式 `ConsumesClaimOn P`（只在 `Arrival P` 的输入上要求 `n = length c`）证出：`claims_commits_complete_on`、`z_boundary_on`、`zpi_boundary_on`、`hs_conn_reduction_on`、`hs_h1v7_on_no`；全局形式是它的特例（`consumes_claim_on`），于是 H1-v7 ⊆ H1-v7On（`z_compliant_on`），安全定理在更宽的域上成立。更弱的前提（最弱前提问题）不在本轮范围内。

**反面**（`claim_without_consume_violates`）：`zr_greedy` 在任何已到达前缀上归于请求的字节都是 `msg_get`（满足 (A)：`zr_greedy_claims`），但消费 `S (length msg_get)` 个字节（违反 (B)：`zr_greedy_not_consumes`）。在 `ws1 = [msg_get; msg_get]` 上，它可以到达一个状态 `s_greedy`，其观察的 `HopSI` 不成立。于是：

> 当前的归属义务不足以单独建立动态边界安全性。`ConsumesClaim` 是一项足以补足当前证明的条件，它的必要性与规范来源仍然开放。

这条结论的确切形式是 **(A) ⇏ 安全性**：存在满足 (A)、违反 (B)、并且观察不安全的接收方。它**没有**证明「安全性 ⇒ (B)」，也没有证明这个见证在其他方面都符合 RFC（它只是一个模型内的接收方，连接管理一侧的行为没有建模）。所以不能由它断言「标准必须包含消费义务」，也不能由它断言标准允许走私。它确定的是：**归属正确性与消费进度正确性是两个需要分别考虑的性质**，当前证明必须同时用到两者（HS-F29）。

## 8. HS69：H1-v7 上的 NO 与非空性

`hs_h1v7_no : HSNo H1v7 ze_n zobs`（经 `hs_conn_reduction` 与 `HSMain.hs_no_of_boundary`）。`hs_h1v7_not_yes` 是它的否定形式。

非空性（`hs_h1v7_nonvacuous`）：取发送方 `ws0 = [msg_cl; msg_ch]`（HS-III-A 的两条合规报文），接收方 `zr_of_backend (be_spec lenient_req)`——它把 `be_spec` 消费掉的字节同时作为归属与消费量。于是 (A) 由 HS-III-B 的 `reader_commits_complete` 得到（`zr_of_backend_claims`），(B) 由定义得到（`zr_of_backend_consumes`）。`zs_full_reach` 给出一条具体可达执行：写入全部字节、交付全部字节、提交两次。结论是 `H1v7 t_v7`、每跳读方报文恰好 2 条、且 `~ ChainSmuggling`。

## 9. 本轮没有做的事

- 没有重新抓取 RFC 原文（网络白名单限制）；条款内容按评审方独立核对的结果记录（第 1 节）。
- 没有把 `CommitsComplete` 或 (A)、(B) 写进 RFC 合规定义：合规定义仍然只有 `SpecSends`／`SpecFrames`。
- 没有预设 SD 提交与报文完整到达同时发生：`ZProcess`、`ZDeliver` 与 `ZCommit` 是不同事件，提交可以晚于完整到达任意多步。
- 没有形式化响应内容、Expect/100-continue、1xx、升级（101）、CONNECT。
- 没有建模关闭与写入的竞争，也没有建模依据先前事件决定后续写入的发送方。
- 没有研究一般性的最弱前提，也没有引入任何实现 Profile。

## 10. HS70：安全结论、额外条件与规范依据

**定理**：`HSConn.hs_h1v7_on_no`（及 `hs_h1v7_no`、`hs_h1v7_not_yes`、`z_boundary_on`、`zpi_boundary_on`、`z_consumed_exact`）。

**条件与来源**（三层）：

| 条件 | 数学内容 | 来源 |
| --- | --- | --- |
| 发送方合规 | 每条报文属于 `SpecSends` | RFC 写方义务，人工审计的条款清单（HS-O6、HS-O9、HS-O13 余项） |
| (A) `ClaimsComplete SpecSends` | 归于一条已收到请求的字节属于 `SpecSends`，且是已到达字节的前缀 | RFC 9110 §6.1，**人工对应，未证明** |
| (B) `ConsumesClaimOn SpecSends`（全局形式 `ConsumesClaim` 是其特例） | 在 `Arrival SpecSends` 的输入上 `n = length c` | 「不少于」与 RFC 9112 §9.3 有关，但 §9.3 约束的是连接生命周期而非单次提交（HS-O10b）；「不多于」**没有直接条文**，§9.3.2 只要求响应按接收顺序发送、并允许并行处理安全方法（HS-O10c）。两个方向都**未证明** |
| 报文非空 | `0 < length u` | 定理（`HSSend.spec_sends_nonempty`） |
| 状态可达 | `ZReach` | 模型定义 |

**没有**用到：流式接受稳定性（`PrefixStable`）、`BoundaryOn`、确定性、无状态性、每条执行跑完、交付即时。

| 编号 | 义务 | 状态 | 下一步 |
| --- | --- | --- | --- |
| HS-O3 | Expect 与提前响应、中途停止并复用、101 与 CONNECT、关闭与重开 | 部分闭合（写入切碎、读写交错、增量处理、交付、中止、关闭已建模；Expect、101、CONNECT、复用未建模） | HS-III-D |
| HS-O5a | 观察映射非平凡性 | CLOSED（`claim_without_consume_violates`、`ypi_can_violate`、`xpi_can_violate`） | — |
| HS-O5b | 写方生命周期观察的忠实性 | OPEN；观察时机由 `xfull_spec`、`xfull_mono` 精确刻画 | HS-III-D |
| HS-O5c | 读方提交与 SD 读方报文的对应 | 部分闭合：读方报文只由提交产生，提交点由 (A)+(B) 钉在完整请求边界上（`z_consumed_exact`）；模型提交点与真实接收方交付应用层的点之间的对应仍是人工对应 | HS-III-D |
| HS-O5d | 中间状态上安全判定的合理性 | 部分闭合（`y_partial_write_safe`、`claim_without_consume_violates` 两侧见证） | — |
| HS-O6 | `theories/Grammar.v` 与 RFC ABNF 一致 | 部分闭合（人工审计） | 第三方核对 |
| HS-O9 | RFC 接收方覆盖的完整性 | OPEN | 与 HS-O6 一起 |
| HS-O10a | (A) 与 RFC 9110 §6.1 的对应 | OPEN，但已与 (B) 分离，内容只剩「完整性定义 → 归属字节是完整请求」 | 人工审计／第三方核对 |
| HS-O10b | (B)「不少于」与 RFC 9112 §9.3 的对应 | OPEN。§9.3 的条文明确，但它是「复用连接 ⇒ 读完正文」这类生命周期义务，与提交事件上的瞬时约束之间没有建立推出关系 | HS-III-D（HS76、HS77） |
| HS-O10c | (B)「不多于」的规范依据 | **OPEN**。本轮撤回「可由流水线顺序读出」的说法：RFC 9112 §9.3.2 允许并行处理安全方法的流水线请求，只要求响应按接收顺序发送，响应顺序推不出顺序处理，也推不出消费上界（HS-F28）。可能的来源转向报文分帧语义而非连接管理 | HS-III-D 的首要目标（HS73、HS74、HS78） |
| HS-O11a–c | 任意内部状态类型、非确定提交关系、增量处理中的状态变化 | CLOSED | — |
| HS-O11d | 增量消费与最终提交之间的对应 | OPEN（`ZProcess` 仍不消费字节） | HS-III-D |
| HS-O12 | 发送与交付的区别、关闭与写入竞争、响应方向 | **部分闭合**：交付已是独立事件且结论不依赖交付时机（限可靠、有序、前缀交付模型）；关闭与写入竞争、响应方向仍 OPEN，`ZAbort` 只是中止的抽象表达、不含关闭义务的生命周期对应（HS-F31） | HS-III-D |
| HS-O13 | 其余 22 个容错开关对应的 RFC 许可 | OPEN | 人工审计 |
| HS-O14 | 物理读取位置、解析进度与逻辑消费位置 `z_pos` 的对应 | OPEN（本轮只定义了逻辑消费位置，不对预读与解析进度作任何陈述，HS-F30） | HS-III-D（HS72） |

**把 H1-v7 的定理读成标准层面的保证时，需要相信的东西**（替换 HS-III-B 第 11 节的第 9'、10'、11' 条）：

9''. 「归于一条已收到请求的字节是一条完整规范请求」对应 RFC 9110 §6.1（HS-O10a）。
10''. 「消费量恰好等于归属长度」能由标准推出（HS-O10b、HS-O10c；两个方向都未建立，「不多于」没有直接条文）。
11''. 模型的提交点与真实接收方把请求交给应用层的点一致，且模型的逻辑消费位置对应真实接收方的逻辑消费（而不是它的物理读指针）（HS-O5c 余项、HS-O14）。

HS-III-B 的 11'（「写出即可读」）不再需要。

**交付给 TD 的理论知识**：

| HS 成果 | TD 可以利用的知识 |
| --- | --- |
| `HSConn.ClaimsComplete`、`HSConn.ConsumesClaim` | 请求归属可以独立于消费进度表达，归属与逻辑消费的一致性也可以独立描述。Processing / Consumption / Commitment 是三个可以分别讨论和验证的概念 |
| `HSConn.claims_commits_complete_on` | 这两条局部性质足以推出完整的提交义务，而且只需在 `Arrival` 输入上成立。候选 Profile 不必建模处理步骤与内部状态 |
| `HSConn.claim_without_consume_violates` | 只证「解析正确」不足以得到边界安全性：一个归属完全正确、却多消费一个字节的实现仍然破坏结构完整性。Profile 需要显式包含消费量条件（这不等于说安全性必然要求它） |
| `HSConn.z_consumed_exact` | 在 (A)+(B) 之下，逻辑消费进度与完整报文序列有精确对应：已逻辑消费的字节 = 前 k 条请求的拼接。注意这说的是**逻辑消费位置**，不是实现的物理读指针——把实现指针与它对应起来需要独立证据（HS-O14） |
| `HSConn.z_ord`、`xfull_mono` | 发送、交付、消费三个游标的序关系是归纳不变量；交付延迟对边界结论透明。Profile 不必建模 socket 缓冲 |
| `ZAbort` 分支 | 不读完就停下的实现不产生读方观察，因而不参与走私判定。候选理论可以把「提前关闭」一类行为排除在边界义务之外 |
| HS-O10c | 「一条完整请求之后的字节属于下一条请求」在现行条文里没有直接依据，并且不能由流水线的响应顺序推出。这是 TD 侧最值得优先核对实现行为的点 |

## 11. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在写入任意切碎、交付任意延迟、接收方带任意内部状态且可非确定、执行可以中途中止的执行语义下，只要发送方合规、接收方归于每条已收到请求的字节是一条完整规范请求（A）、并且消费量恰好等于它（B），每个可达状态都保持 SD 1.0 的结构完整性与读方互斥性，且已消费字节恰好是前若干条完整请求的拼接（`z_boundary`、`z_consumed_exact`、`zpi_boundary`、`hs_h1v7_no`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 10 节的表。规范对应一侧最关键的是 HS-O10c：(B) 的「不多于」方向没有直接条文，而且不能由流水线的响应顺序推出（RFC 9112 §9.3.2 允许并行处理安全方法的流水线请求、只要求响应按接收顺序发送）；其次是 HS-O10b（§9.3 的生命周期义务与单次提交之间的关系）、HS-O10a 与 HS-O14（逻辑消费位置与实现的物理读取、解析进度的对应）。执行模型一侧剩响应方向与响应内容、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：HS-III-B 的 `CommitsComplete` 不是错的，但它把两条规范依据不同的义务捆在一起，使 HS-O10 无法被分别推进；拆开之后 HS-III-B 的结论成了本轮结论的推论（`claims_commits_complete` + `z_to_y`），旧文件不必改动。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 「归属」与「消费」是两个可以分别表达的量，当前证明要同时用到两者（`claims_commits_complete_on`、`claim_without_consume_violates`）。
   - 逻辑消费进度与完整请求边界逐条对齐（`z_consumed_exact`）；与实现的物理读指针之间的对应仍需独立证据（HS-O14）。
   - 交付延迟对边界结论透明（限可靠、有序、前缀交付模型），候选理论不必建模缓冲与 socket 行为（`z_ord`、`ZDeliver` 分支）。
   - 不提交就不产生读方观察：中止一类行为不参与走私判定（`ZAbort` 分支、`zpi_reads`）；但这不等于已经表达了 RFC 的关闭义务。
   - 写方观察只由写入完成产生、读方观察只由提交产生，且两侧偏移可由 `xfull` 的单调性比较（`xfull_mono`、`zpi_reads`）。

## 12. 复现

```sh
nix develop --command dune build theories/HSConn.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查三件事：八个 HS 文件不含 `Admitted` 与公理声明、导入白名单、以及每条结果 `Print Assumptions` 为空。

## 13. 交叉评审与整改（HS-F28–F32）

评审结论：有条件通过，完成 HS-F28–F32 后批准进入 HS-III-D。

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| HS-F28（P0） | 把 (B) 的「不多于」方向归因于流水线顺序，是对 RFC 9112 §9.3.2 的误读：条文允许并行处理安全方法的流水线请求，只要求响应按请求接收顺序发送 | 第 0、1、7、10 节与 README、源码注释统一改为：响应顺序推不出顺序处理，也推不出消费上界，当前**没有**从流水线顺序推出上界的证明；HS-O10c 的规范依据重新审查，方向转向报文分帧语义 |
| HS-F29（P0） | 反例的结论强度过高（「必须补上消费义务」） | 第 0、7 节改为「当前归属义务不足以单独建立动态边界安全性；`ConsumesClaim` 是一项足以补足当前证明的条件，其必要性与规范来源仍然开放」，并写明反例没有声称自身在其他方面 RFC 合规 |
| HS-F30（P0） | `z_pos` 的语义（物理读取还是逻辑消费）未定 | 第 2 节与源码注释定义 `z_pos` 为**逻辑消费位置**（提交事件从当前协议输入中逻辑移除的累计字节数），物理读取位置与解析进度另行登记为 HS-O14；TD 交付表中「可以直接检查实现读指针」改为「与实现指针的对应需要独立证据」 |
| HS-F31（P1） | `ZAbort` 与 RFC §9.3 关闭义务的关系被说过头 | 第 0、3 节改为：中止执行的抽象表达已完成，RFC 关闭义务的完整生命周期对应仍然开放（本文件没有响应发送事件，`ZAbort` 与 `ZClose` 只差事件标签与前提），并入 HS-O12 |
| HS-F32（P1） | `ConsumesClaim` 与 `ClaimsComplete` 的量化范围不同 | 新增限定形式 `ConsumesClaimOn P`（只在 `Arrival P` 的输入上要求），全部边界结果改从它证出（`claims_commits_complete_on`、`z_boundary_on`、`zpi_boundary_on`、`hs_conn_reduction_on`、`hs_h1v7_on_no`），全局形式是特例（`consumes_claim_on`），并给出 H1-v7 ⊆ H1-v7On（`z_compliant_on`）；最弱前提问题不在本轮范围内 |
