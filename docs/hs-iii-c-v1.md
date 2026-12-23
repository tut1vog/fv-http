# HTTP 标准安全性 HS-III-C（HS61–HS70）：从报文完整性与连接管理义务出发

HS-III-B 把动态边界保证归约到一条接收方义务 `HSLife.CommitsComplete`：每次提交所消费的字节恰好构成一条完整的规范请求，并且保留其后的剩余字节。HS-O10 问的是这条义务从哪里来。本轮把它拆成两条**各有独立规范依据**的义务，证明两条合起来推出它，并证明其中一条单独不够。

Rocq 文件是新增的 `theories/HSConn.v`（21 条结果）。HS 八个文件<!-- hs-count: HSConn HSDomain HSExec HSLife HSMain HSRecv HSSend HSSpec = 259 -->共有 259 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。`HSConn` 只导入 RFC 层、RFC 写方、冻结的 SD 载体、`INVCore` 与 HS 自己的文件，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 与 `theories/Spec.v`、`theories/Grammar.v` 都没有修改。

## 0. 结论

1. **提交义务可以拆成两条，各有自己的规范依据**（HS61、HS62）。接收方在提交时报告两件事：它**归于**这条已收到请求的字节 `c`，以及它**消费**的字节数 `n`。模型不强制两者一致。
   - (A) `ClaimsComplete`：归于一条已收到请求的字节是本域的一条完整规范请求，且是已到达字节的前缀。规范依据：RFC 9110 §6.1（报文在其分帧所指示的全部字节可用后即为完整），而「已收到的请求」就是一条报文。
   - (B) `ConsumesClaim`：一次提交消费的字节数恰好等于它所归字节的长度。规范依据：不少于——RFC 9112 §9.3（服务器必须读取完整请求正文，或在发送响应后关闭连接）；不多于——持久连接上一条完整请求之后的字节属于下一条请求（RFC 9112 §9.3 与流水线顺序）。
2. **(A) + (B) 推出 HS-III-B 的义务**（`claims_commits_complete`，HS68）。于是 H1-v7 的每条执行都是 H1-v6 的执行（`z_to_y`），边界不变量与 NO 一起传递过来（`z_boundary`、`zpi_boundary`、`hs_h1v7_no`、`hs_h1v7_not_yes`，HS67、HS69）。
3. **(A) 单独不够，并且差的那一半正是 (B)**（`claim_without_consume_violates`，HS68 的反面）。一个归于请求的字节完全正确、却多消费一个字节的接收方（`zr_greedy`）满足 (A)、违反 (B)，并且能到达一个观察不满足 `SDGeneric.StructIntegrity` 的状态。所以「完整性」一条条文推不出边界保证，必须加上连接管理一侧的消费义务。这把 HS-O10 收窄成了一个更具体的问题：**(B) 的「不多于」方向目前只能从分帧与流水线顺序读出，是三条里规范依据最弱的一条**。
4. **消费进度与完整请求边界逐条对齐**（`z_boundary`、`z_consumed_exact`，HS65）。任意可达状态下，已消费的字节恰好是前 k 条完整请求的拼接，未消费的恰好是其余请求的拼接：既不会留下半条请求，也不会跳过一条。
5. **发送、交付与消费是三件事**（HS62、HS66）。`ZDeliver` 是独立步骤，写出的字节不等于已到达的字节；写方观察按写入完成计数、读方观察按提交计数，两者由 `xfull_mono` 的单调性对齐。边界结论不依赖交付的快慢，于是 HS-III-B 的 HS-O12 中「发送与交付的区别」一项闭合。
6. **不是每条执行都要跑完**（HS63）。`ZAbort` 让接收方在不提交的情况下停止，对应 RFC 9112 §9.3 的另一条分支（发送响应后关闭连接）；`ZClose` 关闭连接。中止不产生读方观察，所以不影响边界结论。
7. **H1-v7 非空**（`hs_h1v7_nonvacuous`，HS69）。形式化接收方族落在域内（`zr_of_backend_claims`、`zr_of_backend_consumes`），并且存在一条每跳有两条读方报文的具体可达执行，安全定理在它上面不是空真。
8. 仍然**没有**建模：响应方向与响应内容、Expect 与提前响应、升级与 CONNECT、关闭与写入的竞争、依据先前事件决定后续写入的发送方。

## 1. HS61：独立核对的规范义务

本会话的网络白名单不含 RFC 原文站点，**没有**重新抓取条文。本节记录的条款内容来自评审方对 RFC 9110 §6.1、RFC 9110 增量处理规定与 RFC 9112 §9.3 的独立核对，以及 HS-I/HS-II 阶段的人工审计清单。核对结论：

| 条文 | 内容 | 本轮用在哪里 |
| --- | --- | --- |
| RFC 9110 §6.1 | 报文完整性的判断依据是分帧所指示的全部字节均已可用 | (A) `ClaimsComplete` 的「完整请求」 |
| RFC 9110（增量处理） | 允许流式解析、增量处理以及向下游转发 | `ZProcess` 为独立步骤，不消费字节 |
| RFC 9112 §6 | 消息正文长度与分帧（HS-I、HS-II 已形式化为 `SpecFrames`） | 完整请求语言与前缀唯一性 |
| RFC 9112 §9.3 | 服务器必须读取完整请求正文，或者在发送响应后关闭连接 | (B) 的「不少于」方向；`ZAbort` 分支 |
| RFC 9112 §9（持久连接、流水线） | 同一连接上请求首尾相接、按序处理 | (B) 的「不多于」方向（规范依据最弱的一条） |

**仍未建立的对应**（与 HS-III-B 相同，本轮没有消除）：「模型中的提交事件」对应哪个规范事件，以及 (B) 的「不多于」方向能否由条文直接推出。

## 2. HS62：五件事分别表示

| 概念 | 模型表示 | 说明 |
| --- | --- | --- |
| 报文完整性 | `HSSpec.SpecFrames` / `HSSend.SpecSends`（复用） | 与消费、提交无关的纯语言性质 |
| 处理进度 | `rz_process : St -> bytes -> St -> Prop` | 任意内部状态上的关系，不改变 `z_pos`、`z_ends`、`z_deliv`、`z_sent` |
| 消费进度 | `z_pos`，提交步骤里的 `n` | 「消费」的含义：`n <= length (z_in ws s)`，不是规范假设 |
| 提交 | `rz_commit : St -> bytes -> bytes -> nat -> St -> Prop`，事件 `ZCommit c` | 同时报告归于请求的字节 `c` 与消费量 `n` |
| 连接生命周期 | `z_sent`、`z_deliv`、`z_open`，事件 `ZWrite`、`ZDeliver`、`ZAbort`、`ZClose` | 写入、交付、中止、关闭 |

关键点是 `c` 与 `n` 在模型里是两个独立的量：`ZS_commit` 只要求 `n <= length (z_in ws s)`，没有任何一步强制 `n = length c`。这样「归属」与「消费」的不一致是模型里可以表达的事情，第 7 节的反面见证才有意义。

## 3. HS63：连接持久化与正常关闭

`ZStep` 的六个事件：

- `ZWrite n`：发送方把 `n` 个字节写到连接上（`z_sent` 单调增长，上界是全部报文的总长）。
- `ZDeliver n`：已写出的字节中有 `n` 个对接收方可见（`z_deliv <= z_sent`）。
- `ZProcess`：增量处理，不消费字节。
- `ZCommit c`：提交。
- `ZAbort`：接收方不再提交（`z_open := false`），对应 RFC 9112 §9.3「或者在发送响应后关闭连接」。
- `ZClose`：连接关闭。

`z_open = true` 是提交的前提，所以中止之后不再有读方观察。中止不改变 `z_ends`，于是**执行可以不跑完而结论仍然成立**（本轮研究约束之一）。这里形式化的是条文所允许行为的**后果**（不读完就只能停下），不是从条文推出该行为。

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

## 7. HS67/HS68：从两条义务推出提交义务，以及 (A) 单独不够

**正面**（`claims_commits_complete`）：把 H1-v7 的接收方读成 HS-III-B 的接收方（`y_of_zr`：剩余字节取 `skipn n u`），则 (A)+(B) 给出 `HSLife.CommitsComplete`。证明只有几行：(A) 给出 `u = c ++ y` 且 `P c`，(B) 给出 `n = length c`，于是 `skipn n u = y`。状态与执行的对应由 `y_of_zs`、`z_to_y` 给出（`ZDeliver`、`ZAbort` 映到 H1-v6 的恒等步或写入步）。

**反面**（`claim_without_consume_violates`）：`zr_greedy` 在任何已到达前缀上归于请求的字节都是 `msg_get`（满足 (A)：`zr_greedy_claims`），但消费 `S (length msg_get)` 个字节（违反 (B)：`zr_greedy_not_consumes`）。在 `ws1 = [msg_get; msg_get]` 上，它可以到达一个状态 `s_greedy`，其观察的 `HopSI` 不成立。于是：

> 只有 RFC 9110 §6.1 的完整性义务，推不出动态边界保证；必须补上连接管理一侧的消费义务。

这不是说标准允许走私：`zr_greedy` 违反的是 (B)，而 (B) 有规范依据（§9.3 与流水线顺序）。它说明的是**哪一条条文在起作用**，从而把 HS-O10 收窄为「(B) 的两个方向各自能否由条文推出」。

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

**定理**：`HSConn.hs_h1v7_no`（及 `hs_h1v7_not_yes`、`z_boundary`、`zpi_boundary`）。

**条件与来源**（三层）：

| 条件 | 数学内容 | 来源 |
| --- | --- | --- |
| 发送方合规 | 每条报文属于 `SpecSends` | RFC 写方义务，人工审计的条款清单（HS-O6、HS-O9、HS-O13 余项） |
| (A) `ClaimsComplete SpecSends` | 归于一条已收到请求的字节属于 `SpecSends`，且是已到达字节的前缀 | RFC 9110 §6.1，**人工对应，未证明** |
| (B) `ConsumesClaim` | `n = length c` | 不少于：RFC 9112 §9.3；不多于：§9 流水线顺序，**人工对应，未证明，且是三条里依据最弱的一条** |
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
| HS-O10b | (B)「不少于」与 RFC 9112 §9.3 的对应 | OPEN，条文明确（必须读完正文或关闭连接），对应仍是人工 | 人工审计 |
| HS-O10c | (B)「不多于」的规范依据 | **OPEN，本轮判定为最弱的一环**：只能从分帧与流水线顺序读出，没有直接条文 | HS-III-D 的首要目标 |
| HS-O11a–c | 任意内部状态类型、非确定提交关系、增量处理中的状态变化 | CLOSED | — |
| HS-O11d | 增量消费与最终提交之间的对应 | OPEN（`ZProcess` 仍不消费字节） | HS-III-D |
| HS-O12 | 发送与交付的区别、关闭与写入竞争、响应方向 | **部分闭合**：交付已是独立事件且结论不依赖交付时机；关闭与写入竞争、响应方向仍 OPEN | HS-III-D |
| HS-O13 | 其余 22 个容错开关对应的 RFC 许可 | OPEN | 人工审计 |

**把 H1-v7 的定理读成标准层面的保证时，需要相信的东西**（替换 HS-III-B 第 11 节的第 9'、10'、11' 条）：

9''. 「归于一条已收到请求的字节是一条完整规范请求」对应 RFC 9110 §6.1（HS-O10a）。
10''. 「消费量恰好等于归属长度」对应 RFC 9112 §9.3 与流水线顺序（HS-O10b、HS-O10c；后者最弱）。
11''. 模型的提交点与真实接收方把请求交给应用层的点一致（HS-O5c 余项）。

HS-III-B 的 11'（「写出即可读」）不再需要。

**交付给 TD 的理论知识**：

| HS 成果 | TD 可以利用的知识 |
| --- | --- |
| `HSConn.claims_commits_complete` | Processing / Consumption / Commitment 三件事要分开表示。候选 Profile 只需证明两条：提交时**归于**请求的字节是一条完整请求，以及消费量等于它。处理步骤与内部状态完全不必建模 |
| `HSConn.claim_without_consume_violates` | 只证「解析正确」不够。一个解析完全正确、却多消费一个字节的实现仍然破坏结构完整性。Profile 必须显式包含消费量条件 |
| `HSConn.z_consumed_exact` | 可以把实现的「读指针」直接与报文序列对齐：已消费 = 前 k 条请求的拼接。审计实现时只要检查读指针在每次交付后落在报文边界上 |
| `HSConn.z_ord`、`xfull_mono` | 发送、交付、消费三个游标的序关系是归纳不变量；交付延迟对边界结论透明。Profile 不必建模 socket 缓冲 |
| `ZAbort` 分支 | 不读完就停下的实现不产生读方观察，因而不参与走私判定。候选理论可以把「提前关闭」一类行为排除在边界义务之外 |
| HS-O10c | 「一条完整请求之后的字节属于下一条请求」在现行条文里没有直接依据。这是 TD 侧最值得优先核对实现行为的点 |

## 11. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 在写入任意切碎、交付任意延迟、接收方带任意内部状态且可非确定、执行可以中途中止的执行语义下，只要发送方合规、接收方归于每条已收到请求的字节是一条完整规范请求（A）、并且消费量恰好等于它（B），每个可达状态都保持 SD 1.0 的结构完整性与读方互斥性，且已消费字节恰好是前若干条完整请求的拼接（`z_boundary`、`z_consumed_exact`、`zpi_boundary`、`hs_h1v7_no`）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 10 节的表。规范对应一侧最关键的是 HS-O10c（(B) 的「不多于」方向没有直接条文）；执行模型一侧剩响应方向、Expect 与提前响应、升级与 CONNECT、关闭与写入竞争。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：HS-III-B 的 `CommitsComplete` 不是错的，但它把两条规范依据不同的义务捆在一起，使 HS-O10 无法被分别推进；拆开之后 HS-III-B 的结论成了本轮结论的推论（`claims_commits_complete` + `z_to_y`），旧文件不必改动。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 「归属」与「消费」是两个独立的量，只有两者一致才给出边界保证（`claims_commits_complete`、`claim_without_consume_violates`）。
   - 消费进度与完整请求边界逐条对齐，可直接用于审计实现的读指针（`z_consumed_exact`）。
   - 交付延迟对边界结论透明，候选理论不必建模缓冲与 socket 行为（`z_ord`、`ZDeliver` 分支）。
   - 不提交就不产生读方观察：中止、提前关闭一类行为不参与走私判定（`ZAbort` 分支、`zpi_reads`）。
   - 写方观察只由写入完成产生、读方观察只由提交产生，且两侧偏移可由 `xfull` 的单调性比较（`xfull_mono`、`zpi_reads`）。

## 12. 复现

```sh
nix develop --command dune build theories/HSConn.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查三件事：八个 HS 文件不含 `Admitted` 与公理声明、导入白名单、以及每条结果 `Print Assumptions` 为空。
