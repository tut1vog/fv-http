# HTTP 标准安全性 HS-III-A（HS41–HS50）：从报文流到动态执行

本轮把研究对象从「一条已经完整到达的报文流」换成「一条连接上的执行」：写入可以被任意切碎，读取只能看见已经到达的字节，连接可以关闭。目标是检验 HS-I 到 HS-II 得到的边界正确性在这种动态语义下是否还成立，以及它还需要哪些 RFC 之外的条件。

Rocq 文件是新增的 `theories/HSExec.v`（39 条结果）。HS 六个文件<!-- hs-count: HSDomain HSExec HSMain HSRecv HSSend HSSpec = 203 -->共有 203 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明：所有结果都在现有 Rocq 可信基础与形式化定义下成立（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。`HSExec` 只导入 RFC 层、RFC 写方、冻结的 SD 载体、`INVCore` 的泛型迁移系统，以及 `HSDomain`、`HSMain`、`HSSend`、`HSSpec`、`HSRecv`，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 与 `theories/Spec.v`、`theories/Grammar.v` 都没有修改。

## 0. 结论

1. **动态执行域 H1-v5 上成立 NO**（`HSExec.hs_h1v5_no`）：在任何一条连接上，只要发送方写出的每条报文都是规范请求（写入可以被任意切碎、与读取任意交错），接收方满足两条义务，则该跳在每个可达状态上都保持 SD 1.0 的结构完整性与读方互斥性，因此不存在链级走私。非空性见证是形式化自己的接收方 `be_spec lenient_req` 与两条带正文的请求（`hs_h1v5_nonvacuous`）。
2. **这条安全定理是有条件的**（第 8 节）。除 HS-II 的分帧义务外，证明还用到 `PrefixStable`（接受不因后续字节到达而改变）。已经证明的是：**只有分帧义务不够**——`xreader_needs_prefix_stable` 给出一个满足全部 HS-II 义务、却在三个字节之后就接受、并在可达状态上产生边界违例的接收方。**没有**证明的是：`PrefixStable` 是动态安全接收方的必要条件（没有逆命题），也**没有**确定它与 RFC 自身的报文完整性（RFC 9110 §6.1）、增量处理与连接管理（RFC 9112 §9.3）义务之间的逻辑关系（HS-O10）。本轮只把它登记为当前证明使用的充分条件。对形式化里的接收方族它是定理（`be_spec_prefix_stable`，来自 `Prefix.spec_prefix_accept`）。
3. **观察映射不是平凡的**（`xpi_can_violate`）：把半条报文当作一条请求接受的接收方，在 π 下看得见——它的读方报文锚点不是任何写方报文的锚点，`HopSI` 不成立。所以第 1 条的 NO 来自义务，不来自观察映射的构造。但「能表达违例」只闭合了非平凡性（HS-O5a），没有回答写方观察时机、读方接受与 SD 提交的对应、中间状态可比性这三件事（HS-O5b–d，第 5 节）。
4. **动态与静态报文模型的关系有两条，方向不同**（`x_boundary`、`x_reads_reachable`）：动态执行的已接受边界满足静态模型的前缀性质（任何可达状态消费掉的字节恰好是前 k 条报文），且满足指定接受条件的静态边界序列可以由动态执行实现（写完整条流再逐条读的状态可达）。这不是任意执行轨迹之间的双向等价，本轮也没有建立那种等价。
5. 本轮**没有**发现 HTTP 标准本身在动态语义下允许请求走私的新路径，但也**没有**把执行模型做完整：发送与交付没有区分、读取过程中的内部状态与未完成读取的状态没有建模、响应方向、Expect/提前响应、升级与 CONNECT、带状态接收方、依据先前事件决定后续写入、关闭与写入的竞争都还没有建模（第 10 节、第 11 节的 HS-O 登记）。本轮的 NO 只覆盖「请求方向、单发送方、无状态接收方、已写出字节立即可读」的执行。

## 1. HS41：可直接复用的执行语义盘点

| 来源 | 内容 | 本轮是否复用 | 理由 |
| --- | --- | --- | --- |
| `theories/INVCore.v`（INV-I） | 泛型标注迁移系统：`Reach`、`Invariant`、`IndInv`、`ind_invariant` | **复用** | 只依赖 Stdlib，不提 HTTP；`XReach` 就是它的 `Reach`，`x_boundary` 用 `x_inv_step` 加归纳，不新造归纳原理 |
| `theories/Prefix.v` | `spec_prefix_accept`：解析器接受后，追加字节不改变接受结果 | **复用** | 正是动态语义需要的前缀单调性，直接给出 `be_spec_prefix_stable` |
| `theories/ReqFwd.v` | `backend`、`be_spec`：接收方作为「字节到（方法、目标、正文、剩余）」的函数 | **复用** | HS-II 的接收方模型本身就是流式的：剩余字节是下一次读取的输入 |
| `theories/SDGenericH1.v`、`theories/SDConsolidate.v` | `h1_w`、`h1_r`、`h1_si_formula`、`h1_exclusive` | **复用（冻结）** | 观察映射落在同一个 SD 1.0 载体上，链级定义不动 |
| `theories/Comp*.v` | 泛型流式词汇（`CompStream` 等） | 未使用 | 本轮的流只是 `list bytes` 的拼接，`xs`、`xc`、`xlen` 十几行就够，引入泛型层反而增加对应负担 |
| `theories/ES*.v`（ES 执行模型） | 事件序列、异步转发、响应方向 | **不能整体复用** | `ESCore` 直接导入 `NgxPolicy`、`NgxH2Pair`，是实现模型；HS 原则 1（不引入具体实现）与 `scripts/hs-imports.py` 的白名单都排除它。它的事件结构值得参考，但必须在 HS 侧重新写出不含实现的版本，本轮的 `XEv`/`XStep` 就是这个重写 |
| `theories/PSDefs.v` | 泛型 Profile 骨架 | 未使用 | 本轮不定义实现 Profile |

结论：执行语义里可以无成本复用的是**不变量框架**与**解析器前缀单调性**；执行模型本身（谁在什么时候做什么）必须在 HS 侧重新写，因为现有的那套绑在具体实现上。

## 2. HS42：RFC 关于请求生命周期、连接管理与报文完成的义务

逐条阅读 RFC 9112（HTTP/1.1）与 RFC 9110（Semantics），与「一条连接上请求的开始、结束与连接关闭」有关的条款：

| 条款 | 义务 | 本轮如何体现 |
| --- | --- | --- |
| 9112 §2.1 | 报文 = 起始行 + 头字段 + CRLF + 可选正文；没有规定报文必须在一次写入里送达 | `XS_write` 允许写入任意字节数（包括 0 与跨报文边界），这正是「没有规定」的形式化 |
| 9112 §6.1–§6.3 | 正文长度由 Transfer-Encoding 与 Content-Length 判定；接收方据此确定报文结束位置 | HS-II 的 `BoundaryOn`/`RfcFramesOn`（本轮作为义务使用，不重证） |
| 9112 §9.3 | 持久连接上可以连续发送多个请求（流水线），服务端按顺序响应 | `ws : list bytes` 与 `x_ends` 的顺序：读取按写入顺序切分 |
| 9112 §9.5 | 「客户端必须等待足够的响应」之类的流水线建议是 SHOULD，不是边界义务 | 不建模，也不作为条件 |
| 9112 §9.6 | 连接关闭后不得在其上发送新请求；关闭方不得再读取 | `XS_close` 把 `x_open` 置 false，写与读步骤都要求 `x_open = true` |
| 9110 §7.8、9112 §7 | 尾部字段与分块结束 | 在 HS-II 的 `BodyBytes`/`CBody` 里，本轮不触碰 |

**本轮不下的一个结论**：报告的初稿曾写「RFC 没有相关义务，所以流式接受稳定性只能来自实现」。这个说法过头了，评审（HS-F18）要求收回，本轮收回。实际情况是这三条条款分别约束三件不同的事——报文何时算完整（RFC 9110 §6.1：分帧所指示的全部字节到达后报文才完整）、允许增量处理与流式转发（RFC 9110 §7.6 一带的转发语义）、服务端必须读完请求正文或在响应后关闭连接（RFC 9112 §9.3）——而把它们接到「接收方什么时候可以把已到达字节当作一个请求提交」上，至少要先把下面四个事件分开：

| 事件 | 含义 |
| --- | --- |
| Begin | 开始处理一个请求 |
| Process | 对已经收到的数据做增量处理 |
| Complete | 按协议分帧，报文完整 |
| Commit | 产生 SD 观察所关心的请求提交 |

当前的 `XS_read` 把 Process、Complete 与 Commit 合并成了一步：接收方函数一次返回「请求 + 剩余字节」，模型里没有「处理了但还没完成」「完成了但还没提交」这两种中间状态。所以本轮**不能**判定 `PrefixStable` 的规范依据，只能登记：

> **HS-O10**：`PrefixStable` 与 RFC 的报文完整性（9110 §6.1）、增量处理（9110 §7.6 一带）和连接管理（9112 §9.3）义务之间的逻辑关系尚未建立。

条款内容按评审给出的核对结果记录；本会话的网络不可达 RFC 原文站点，没有独立重新抓取条文，HS-III-A 这一节是条款语义层面的分工说明，不是逐字引用。把四个事件分开、并尝试从 RFC 的完整性义务推出所需的边界保证，是 HS-III-B（HS51、HS58）的任务。

## 3. HS43：独立于实现的执行域

```coq
Record xst := XS { x_sent : nat; x_pos : nat; x_ends : list nat; x_open : bool }.

Inductive XEv := XWrite (n : nat) | XRead (m t b : bytes) | XClose.

Definition x_in (ws : list bytes) (s : xst) : bytes := skipn (x_pos s) (firstn (x_sent s) (xs ws)).

Inductive XStep (ws : list bytes) (be : backend) : xst -> XEv -> xst -> Prop :=
| XS_write s n :
    x_open s = true -> x_sent s + n <= length (xs ws) ->
    XStep ws be s (XWrite n) (XS (x_sent s + n) (x_pos s) (x_ends s) true)
| XS_read s m t b rest :
    x_open s = true -> be (x_in ws s) = Some (m, t, b, rest) ->
    XStep ws be s (XRead m t b)
      (XS (x_sent s) (x_sent s - length rest) (x_ends s ++ [x_sent s - length rest]) true)
| XS_close s :
    XStep ws be s XClose (XS (x_sent s) (x_pos s) (x_ends s) false).
```

- 状态只有四个数：写出的字节数、已消费的字节数、每次接受的结束位置、连接是否打开。没有解析器内部状态，也没有缓冲区实现。
- `ws : list bytes` 是发送方打算写出的报文序列，`xs ws` 是它们拼起来的字节流。写入步骤可以一次写任意多字节，所以一条报文可以分成任意多片到达，也可以和下一条报文在同一次写入里到达。
- 读取步骤把接收方函数作用在**已经到达且未消费**的字节上，接受后把结束位置记进 `x_ends`。
- 可达性用 `INVCore.Reach`：`XReach ws be := Reach xst XEv XInit (XStep ws be)`。

这个域不含任何具体软件的结构，也没有对解析器做任何实现假设；接收方仍然是 HS-II 的那个函数。

## 4. HS44：执行状态到 SD 1.0 报文观察的映射

```coq
Definition xpi (ws : list bytes) (s : xst) : hop nat :=
  Hop (h1_w (firstn (xfull ws (x_sent s)) (xc ws))) (h1_r (x_ends s) (x_ends s)).
```

- `xc ws` 是报文的累积结束位置（`xc [a;b] = [|a|; |a|+|b|]`），`xfull ws n` 是写出 `n` 个字节时**已经完整写出**的报文条数。写方报文只取这前 `xfull` 条：半条报文不产生写方报文，因为那时发送方还没有写完一个请求。
- 读方报文取 `x_ends`：第 j 次接受的区间是 `[前一次结束, 本次结束)`，与 HS-I、HS-II 的 `gpi` 约定相同。
- `h1_w`、`h1_r` 都是 SD 1.0 的，未修改。

`xfull` 的两条性质（`xfull_le`、`xfull_ge`）是把「已消费字节数」翻译成「完整报文条数」的桥：`xfull_ge` 说只要消费到第 k 条报文的末尾，就至少写完了 k 条。

## 5. HS45：观察映射的非平凡性（忠实性只闭合了一部分）

本轮做的是忠实性的**必要条件**检验：映射必须能表达出违例。见证是「每五个字节接受一次」的接收方：

```coq
Definition be_half : backend :=
  fun x => if 5 <=? length x then Some ([], [], [], skipn 5 x) else None.

Theorem xpi_can_violate :
  Forall SpecSends ws1 /\ XReach ws1 be_half s_half /\ ~ HopSI (xpi ws1 s_half).
```

发送方写出的是两条规范请求（`ws1 = [msg_get; msg_get]`），接收方连续接受两次，状态 `s_half` 的读方锚点是 0 与 5，而写方锚点是 0 与 `|msg_get|`；5 不是任何写方锚点，`h1_si_formula` 给出 `~ HopSI`。证明里唯一用到计算的是 `|msg_get| ≠ 5`。

这说明三件事：

1. π 没有把「读方区间必然对齐写方区间」写进定义——否则这个见证不可能存在。
2. 第 0 节结论里的 NO 完全来自 `XReader` 的两条义务：把义务去掉，同一套观察映射立刻能表达走私形状的违例。
3. 这个接收方当然不在域内：`be_half_not_reader` 证明它违反 HS-II 的 `BoundaryOn`。

**但这还不是忠实性**（HS-F20）。能表达违例只说明定义里没有把安全结论写死，下面四个问题本轮都没有回答：

| 问题 | 现状 |
| --- | --- |
| 写方为什么以「完整写出」作为观察时机？ | `xpi` 取 `xfull`，理由是「半条报文还不是一个请求」，但这是建模选择，没有从 RFC 的报文完整性义务推出来 |
| 读方的一次接受是否等同于 SD 意义上的「提交」？ | `XS_read` 把处理、完成与提交合并成一步（第 2 节），所以两者在模型里恒等，这是定义而不是结论 |
| 写方与读方处于不同生命周期阶段时，两侧观察是否可比？ | 没有讨论。当前写方观察按字节进度推进、读方观察按接受事件推进，二者的对齐只在 `x_boundary` 的结论里出现，没有独立论证 |
| 「尚未完成的执行」与「已经发生的边界违反」如何区分？ | 当前判定是逐状态的：任何可达状态都要求 `HopSI`。半条报文写出但尚未被接受的状态不算违例（写方报文为空、读方报文也为空），但「写了一半且被接受」立刻算违例。这个判定是否合理没有独立论证 |

因此把原来的 HS-O5（π 的约定与带状态读方）拆成四项：

| 义务 | 状态 |
| --- | --- |
| HS-O5a：观察映射非平凡性（能表达违例） | **CLOSED**（`xpi_can_violate`、`HSDomain.pi_can_violate`） |
| HS-O5b：写方生命周期观察的忠实性（为什么是「完整写出」） | OPEN |
| HS-O5c：读方接受与 SD 提交的对应 | OPEN |
| HS-O5d：中间状态上安全判定的合理性 | OPEN |

## 6. HS46：动态执行与 HS-II 报文模型的关系

准确的表述（按 HS-F22 收紧）是两条方向不同的结论，**不是**任意执行轨迹之间的双向等价：

- **动态执行的已接受边界满足静态模型的前缀性质**（`x_boundary`，第 7 节）：任何可达状态消费掉的字节恰好是前 k 条报文，`x_ends` 恰好是 `xc ws` 的前 k 项。动态执行不会产生 HS-II 模型之外的边界。
- **满足指定接受条件的静态边界序列可以由动态执行实现**（`x_reads_reachable`）：若 `Forall P ws`、`XReader P be`，且接收方在每条报文的起点上确实接受，则状态 `XS |xs ws| (xlen k ws) (firstn k (xc ws)) true` 可达。构造的是「先把整条流写完、再逐条读」的那一条执行，不是全部执行。对最宽容的 RFC 解析器，这里的「确实接受」是定理而不是假设：`be_spec_lenient_accepts` 证明 `be_spec lenient_req` 对任何规范报文加任意后缀都接受并停在报文末尾，于是 `x_full_reach` 给出那个可达状态。

关键引理 `x_read_at`：在义务下，对已到达字节的任何一次接受，消费量恰好是当前这条报文的长度。它是两条结论共用的桥。没有证明的是：任意写入切分与读取交错的执行之间、以及它们与静态报文流之间，存在双向模拟或等价关系。

## 7. HS47：可直接从 RFC 义务得到的边界不变量

```coq
Definition XInv (ws : list bytes) (s : xst) : Prop :=
  x_ends s = firstn (length (x_ends s)) (xc ws) /\
  x_pos s = xlen (length (x_ends s)) ws /\
  length (x_ends s) <= length ws /\
  x_pos s <= x_sent s /\ x_sent s <= length (xs ws).

Theorem x_boundary ws be (P : bytes -> Prop) :
  Forall P ws -> XReader P be -> forall s, XReach ws be s -> XInv ws s.
```

证明是对可达性的归纳（`INVCore` 的 `ind_invariant` 模式），归纳步骤 `x_inv_step` 的读取分支分三种情况：

1. 已经读完全部报文：此时未消费字节为空，与 `be [] = None` 矛盾，所以不会再有接受。
2. 当前报文只到达了一部分：这里用 `PrefixStable`。假设接收方在不完整的前缀上接受了，那么补齐这条报文后它仍返回同一结果，剩余字节会比「停在报文末尾」多出一截，与 `BoundaryOn` 矛盾。这一步是动态语义真正新增的内容，HS-II 的静态模型里没有它。
3. 当前报文已经完整到达：`BoundaryOn` 直接给出剩余字节，于是新的消费位置恰好是 `xlen (S k) ws`，`x_ends` 变成 `firstn (S k) (xc ws)`。

由它得到载体层的结论：

```coq
Theorem xpi_boundary ws be (P : bytes -> Prop) :
  (forall x, P x -> 0 < length x) -> Forall P ws -> XReader P be ->
  forall s, XReach ws be s -> HopSI (xpi ws s) /\ Exclusive (hr (xpi ws s)).
```

其中「每条报文非空」是读方互斥性唯一需要的 HTTP 事实（规范请求满足它：`HSSpec.spec_sends_nonempty`），通用部分抽成 `hop_firstn_boundary`：在严格递增的累积边界上取前 k 项，结构完整性与互斥性都成立。

## 8. HS48：条件的分层登记与 `PrefixStable` 的独立性

按 HS-F21，条件分三层登记：通用安全定理直接写出的前提、形式化接收方实例满足这些前提时用到的条件、以及条款对应的人工审计结果。三者不能混为一谈。

**（一）通用定理 `hs_exec_reduction`、`hs_h1v5_no` 的直接前提**

| 前提 | 内容 | 本轮状态 |
| --- | --- | --- |
| `Forall SpecSends (xe_ws t k)` | 该跳发送方写出的每条报文都是规范请求 | RFC 写方义务，HS-II-B 第 1 节条款清单（人工审计） |
| `BoundaryOn SpecSends (xe_be t k)` | 空输入不取请求，且域内流上每次接受都停在报文末尾 | RFC 9112 §6 的长度判定；HS-II-C 证明它与 `RfcFramesOn` 等价 |
| `PrefixStable (xe_be t k)` | 接受不因后续字节到达而改变 | **当前证明使用的充分条件**，规范依据未定（HS-O10），未证必要性（下文） |
| 每条报文非空 | 读方互斥性唯一需要的 HTTP 事实 | `HSSpec.spec_sends_nonempty` |
| `XReach`（状态可达） | 状态由 `XStep` 从初始状态到达 | 执行模型的定义 |

注意 `ws_colon q = false` **不**在这张表里：通用定理不提 profile。

**（二）形式化接收方实例满足上述前提时用到的条件**

| 条件 | 用途 |
| --- | --- |
| `ws_colon q = false` | `HSRecv.be_spec_frames` 需要它，才能得到 `be_spec q` 的 `BoundaryOn`（经 `frames_on_iff`）；`HSExec.be_spec_xreader` 直接继承 |
| 其余 22 个容错开关任意取值 | `be_spec_frames` 与 `be_spec_prefix_stable` 都对整族成立，**不需要**进一步限制它们。这只说明这些开关不影响上述两条前提，**不**等于已经证明每个开关及其任意组合都符合 RFC |
| `Prefix.spec_prefix_accept` | `be_spec_prefix_stable` 的全部内容：解析器接受后追加字节不改变结果 |

**（三）条款对应的人工审计结果**

| 条款 | 审计结论 | 登记 |
| --- | --- | --- |
| RFC 9112 §5.1（字段名与冒号间不得有空白） | 对应形式化的 `ws_colon = false` | 人工对应，随 HS-O6 |
| RFC 9112 §6.1–§6.3（正文长度判定） | 对应 `BodyBytes` 与 `BoundaryOn` | HS-II-B、HS-II-C 的人工审计 |
| RFC 9110 §6.1、§7.6 一带、RFC 9112 §9.3 | 与 `PrefixStable` 的逻辑关系**未建立** | **HS-O10** |
| 其余 22 个容错开关对应的 RFC 许可 | **未逐条审计** | 新登记为 HS-O13，与 HS-O6 同类 |

**`PrefixStable` 的独立性（已证）与必要性（未证）**

```coq
Theorem xreader_needs_prefix_stable :
  BoundaryOn SpecSends be_eager /\ ~ PrefixStable be_eager /\
  XReach ws1 be_eager s_eager /\ ~ HopSI (xpi ws1 s_eager).
```

`be_eager` 在输入恰好三个字节时接受，其余情况与 `be_spec lenient_req` 相同。它满足 HS-II 的全部分帧义务（任何规范请求至少 5 个字节，`spec_sends_len`，所以域内输入走不到那个分支），却在只写出三个字节的状态上接受，而此时发送方还没写完任何一条报文，写方报文为空，`HopSI` 不成立。记 B 为 `BoundaryOn`、P 为 `PrefixStable`、S 为动态边界安全，本轮证明的是

- B ∧ P ⟹ S（`x_boundary`、`xpi_boundary`），以及
- ∃ be，B(be) ∧ ¬P(be) ∧ ¬S(be)（`xreader_needs_prefix_stable`）。

所以**单凭 B 无法维持一般安全定理**。本轮**没有**证明 S ⟹ P，因此不把 P 称为必要条件（HS-F19）。还有一点证据指向 P 比需要的更强：P 同时要求方法、目标与正文这三个返回分量稳定，而边界论证从不读它们——`x_inv_step` 的读取分支只用到剩余字节分量（对 `BoundaryOn` 的应用取 `y := []`）。把 P 削到边界级，并尝试从 RFC 的完整性义务推出削后的条件，是 HS-III-B（HS57、HS58）。

**本轮对这个缺口的定性**：静态分帧义务不足以得到动态安全性，这一点有机器证明；但「缺口超出了协议本身的保证」**不是**本轮的结论，因为 `PrefixStable` 与 RFC 完整性义务的关系还没建立（HS-O10）。现实中任何在数据不足时返回「需要更多数据」的流式解析器都落在定理覆盖范围内。

## 9. HS49：动态执行域上的 NO

```coq
Record xexec := XE { xe_n : nat; xe_ws : nat -> list bytes; xe_be : nat -> backend; xe_st : nat -> xst }.

Definition XCompliant (P : bytes -> Prop) (t : xexec) : Prop :=
  forall k, k <= xe_n t ->
    Forall P (xe_ws t k) /\ XReader P (xe_be t k) /\ XReach (xe_ws t k) (xe_be t k) (xe_st t k).

Definition H1v5 : xexec -> Prop := XCompliant SpecSends.

Theorem hs_h1v5_no : HSNo H1v5 xe_n xobs.
Corollary hs_h1v5_not_yes : ~ HSYes H1v5 xe_n xobs.
```

非空性见证 `t_v5`：两跳，每跳的发送方写出一条 `Content-Length` 请求与一条分块请求（HS-II-C 的 `msg_cl`、`msg_ch`），接收方是 `be_spec lenient_req`，状态是「写完并读完两条」。`hs_h1v5_nonvacuous` 同时给出域成员资格、每跳观察里确实有两条读方报文、以及这条执行不走私。

与 H1-v4 的关系：H1-v5 的发送方前提仍是 `SpecSends`（没有放宽到 `SpecFrames`），接收方前提比 H1-v4 多一条 `PrefixStable`，但量化的是**执行状态**而不是**完整报文流**。两者的执行域不可比：H1-v5 的每个可达状态对应 H1-v4 里一条「读了前 k 条」的流（`x_boundary`），而 H1-v4 没有半到达状态这个概念。

## 10. 本轮没有做的事

- 没有建模响应方向：没有响应报文、没有状态码、没有「服务端提前响应后客户端停止写入」。
- 没有建模 Expect/100-continue、1xx、升级（101）与 CONNECT 隧道。
- 没有建模关闭与写入的竞争：`XClose` 只封锁后续步骤，没有刻画「服务端关闭的同时客户端正在写入」导致的请求丢失与重发（RFC 9112 §9.6 的实践问题）。
- 没有建模带状态接收方（保留解析状态机、跨接受缓冲），也没有证明它能归约到当前的函数式接收方。
- 没有建模一条连接上的多个发送方，也没有建模依据先前事件决定后续写入的发送方。
- 没有区分「发送」与「交付」：`XS_write` 一步就让字节对接收方可见，没有网络缓冲、重排或延迟交付这一层。
- 没有建模读取过程中的内部状态变化，也没有「已经开始读、尚未完成」的状态：`XS_read` 要么整条接受，要么什么都不发生（第 2 节的四个事件被合并成一步）。
- 没有建立任意执行轨迹之间的双向等价或模拟，只有第 6 节那两条方向不同的结论。
- 没有扩建静态报文文法，没有研究更弱的抽象条件（用户给的停止条件）。
- 没有修改 `theories/Spec.v`、`theories/Grammar.v` 与 SD 1.0。

## 11. HS50：安全定理、成立条件、未解决义务

**定理**：`HSExec.hs_h1v5_no`。**成立条件**：第 8 节分三层登记的条件。**结论的读法**：在请求方向、单发送方、无状态接收方、已写出字节立即可读的 HTTP/1.1 执行语义下，只要发送方合规、接收方满足 RFC 的分帧义务与流式接受的稳定性，一条连接上的请求边界在每个可达状态上都一致，因而不存在 SD 1.0 意义下的走私。这是**条件性 NO**：其中一条条件的规范依据尚未确定。

| 编号 | 义务 | 状态 | 下一步 |
| --- | --- | --- | --- |
| HS-O3 | 执行模型：Expect 与提前响应、中途停止并复用、101 与 CONNECT、关闭与重开 | **部分闭合**：写入切碎、读写交错、连接关闭已建模（本轮）；Expect、提前响应、升级、CONNECT 仍 OPEN | HS-III-B 之后 |
| HS-O5a | 观察映射的非平凡性（能表达违例） | **CLOSED**（`xpi_can_violate`） | — |
| HS-O5b | 写方生命周期观察的忠实性：为什么以「完整写出」为观察时机 | OPEN | HS-III-B（HS53、HS55） |
| HS-O5c | 读方接受与 SD 提交的对应 | OPEN | HS-III-B（HS54、HS55） |
| HS-O5d | 中间状态上安全判定的合理性 | OPEN | HS-III-B（HS55） |
| HS-O6 | `theories/Grammar.v` 的规则与 RFC ABNF 一致 | 部分闭合（HS-II-B 人工审计） | 第三方独立核对 |
| HS-O7、HS-O8 | 形式化接收方族的分帧义务 | CLOSED（HS-II-C，范围限 `Spec.Profile` 描述的族、`ws_colon = false`） | — |
| HS-O9 | RFC 接收方覆盖的完整性 | OPEN，保留为规范对应假设 | 与 HS-O6 一起 |
| HS-O10（**新**） | `PrefixStable` 与 RFC 的报文完整性（9110 §6.1）、增量处理（9110 §7.6 一带）与连接管理（9112 §9.3）义务之间的逻辑关系尚未建立 | OPEN；已证明它不是分帧义务的推论（`xreader_needs_prefix_stable`），未证必要性 | HS-III-B（HS51、HS57、HS58） |
| HS-O11（**新**） | 无状态接收方：带跨接受状态的接收方可归约到 `backend` | OPEN | HS-III-B（HS56） |
| HS-O12（**新**） | 关闭与写入的竞争、发送与交付的区别、响应方向对请求边界的影响 | OPEN | HS-III-B 之后 |
| HS-O13（**新**） | 其余 22 个容错开关及其组合对应的 RFC 许可未逐条审计 | OPEN，与 HS-O6 同类 | 人工审计 |

**把 H1-v5 的定理读成标准层面的保证时，需要相信的东西**（在 HS-II-C 第 10 节那七条之外新增）：

8. 执行模型的四个状态分量（写出、消费、结束位置、开关）足以刻画与请求边界有关的执行，且「写出即可读」这一交付假设不影响边界结论（人工判断；响应方向、交付延迟与带状态接收方不在其中）。
9. 「接受只取决于未消费字节」这一无状态假设不改变边界结论（HS-O11，未证）。
10. `PrefixStable` 对应现实接收方的行为，且它与 RFC 完整性义务的关系不影响把定理读成标准层面的保证（HS-O10，未建立）。
11. 把处理、完成与提交合并成一步的读取模型，对请求边界而言不丢信息（第 2 节的四个事件，HS-O5c、HS-O5d，未证）。

**交付给 TD 的理论知识**：

| HS 成果 | TD 可以利用的知识 |
| --- | --- |
| `HSExec.x_boundary` + `XReader` | 实现模型只要给出 backend 并证明两条前提，就得到执行级边界正确性，不必各自重做可达性归纳 |
| `HSExec.xreader_needs_prefix_stable` | 完整输入上的分帧正确性不足以保证所有动态执行正确；「分帧正确」与「接受时机正确」要分别表达，只验证前者的实现模型会漏掉提前接受类缺陷 |
| `HSExec.PrefixStable`、`be_spec_prefix_stable` | 形式化解析器能提供额外的流式行为保证：数据不足时返回「需要更多数据」。这是一条可以直接在代码上核对的性质，但它比边界论证实际需要的更强（第 8 节） |
| `HSExec.xpi` | 写入进度、消费进度与提交边界是三份不同的观察信息，候选理论不应把它们合并 |
| `HSExec.hs_exec_reduction` | 局部的动态边界保证可以提升为链级安全结论，提升这一步与具体接收方无关 |
| `HSExec.x_read_at`、`x_reads_reachable` | 静态报文序列与字节到达顺序之间的两条桥（方向不同，不是等价）：流式解析器模型可以直接复用，不必重新定义累积边界 |
| `HSExec.xpi_can_violate`、`be_half`、`be_eager` | 错位接受与提前接受的形式化模板。两者都是模型内的见证，不是可运行的攻击 |

## 12. 每轮必答的四个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 动态执行语义下的请求边界一致性（条件性）：在写入可以被任意切碎、读写任意交错、连接可以关闭的执行模型里，合规发送方加满足两条前提的接收方，在每个可达状态上都保持 SD 1.0 的结构完整性与读方互斥性（`x_boundary`、`xpi_boundary`、`hs_h1v5_no`）。另外两条：观察映射是非平凡的（`xpi_can_violate`，只闭合 HS-O5a），以及动态执行的已接受边界满足静态模型的前缀性质、满足指定接受条件的静态边界序列可由动态执行实现（`x_boundary`、`x_reads_reachable`，不是双向等价）。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 11 节。字节层单连接的请求方向在**给定前提下**闭合，剩下的分两类：前提的来源（HS-O10 的 `PrefixStable` 与 RFC 完整性义务的关系、HS-O11 的无状态假设、HS-O13 的容错开关审计），以及执行模型的其余部分（HS-O5b–d 的观察忠实性、HS-O3 余项的 Expect 与升级、HS-O12 的交付、关闭竞争与响应方向）。加上一直在的 HS-O6、HS-O9。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：动态语义暴露出 HS-II 的接收方义务不足以排除「提前接受」，这不是 HS-II 的错误（它的量化对象是完整报文流），但说明从 HS-II 的定理推执行级安全性时必须补一条前提，不能直接搬用。报告初稿把这条前提直接判成「RFC 没有的额外实现假设」，评审（HS-F18）指出这个判定缺乏依据，已收回，改为登记 HS-O10。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？**
   - 形式化的 RFC 解析器族满足流式单调性：接受一旦做出，追加字节不改变它（`Prefix.spec_prefix_accept` → `be_spec_prefix_stable`）。这是关于该族的定理，不是从 RFC 推出的义务。
   - 消费量的唯一性：在分帧义务下，对已到达字节的任何一次接受都恰好消费当前这条报文（`x_read_at`），所以「读到哪里」不是实现自由度。
   - 读方互斥性只需要「每条报文非空」这一个 HTTP 事实（`hop_firstn_boundary` + `spec_sends_nonempty`），与报文内部结构无关。
   - 规范请求的长度下界（`spec_sends_len`：至少 5 字节，由请求行加两组 CRLF 得到）足以把「短输入上的特殊行为」从合规域里排除出去，这是区分实现快速路径与合规行为的一个现成判据。
   - 最宽容的 RFC 解析器对任何规范报文加任意后缀都接受（`be_spec_lenient_accepts`），所以边界分歧不能用「某一方拒绝了合规请求」来解释，只能来自接受位置的差异。

## 13. 复现

```sh
nix develop --command dune build theories/HSExec.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查三件事：六个 HS 文件不含 `Admitted` 与公理声明、导入白名单、以及每条结果 `Print Assumptions` 为空。

## 14. 交叉评审与整改（HS-F18–F22）

评审结论：有条件通过，完成 HS-F18–F22 后可以合并，批准进入 HS-III-B。

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| HS-F18（P0） | 报告称「RFC 没有规定完整到达前不得接受」，据此把流式接受稳定性判成实现假设，缺乏依据 | 第 2 节收回该判定，改为区分 Begin/Process/Complete/Commit 四个事件，指出 `XS_read` 把后三者合并，并把 HS-O10 改述为「`PrefixStable` 与 RFC 报文完整性、增量处理和连接管理义务之间的逻辑关系尚未建立」；源码注释同步改写 |
| HS-F19（P0） | 不得把 `PrefixStable` 称为必要条件 | 第 8 节明确只证了 B ∧ P ⟹ S 与 ∃be，B ∧ ¬P ∧ ¬S，没有证 S ⟹ P；改称「当前证明使用的充分条件」，并记录它比边界论证所需更强（读取分支只用剩余字节分量）；第 0 节与入口文档同步 |
| HS-F20（P0） | 非平凡性不等于忠实性 | 第 5 节改题为「非平凡性」，补四个未回答的问题，并把 HS-O5 拆成 HS-O5a（CLOSED）与 HS-O5b、HS-O5c、HS-O5d（OPEN） |
| HS-F21（P1） | 混淆形式化参数选择与 RFC 明确许可 | 第 8 节改为三层登记：通用定理的直接前提（不含 `ws_colon`）、接收方实例满足前提时用到的条件（含 `ws_colon = false`）、条款人工审计结果；其余 22 个开关的 RFC 许可未逐条审计，新登记为 HS-O13 |
| HS-F22（P1） | 动态执行覆盖声明过宽，「双向对应」不准确 | 第 6 节改为两条方向不同的结论；第 10 节补上未建模项：发送与交付的区别、读取中的内部状态、未完成读取的状态、依据先前事件决定后续写入、任意轨迹之间的等价 |
