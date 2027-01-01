# FS-V-D　SD 2.2 的共同依赖与独立性审查（FS95、FS96）

**状态：FS95 已完成，待用户评审。FS96 是草案，[FS-V-B](#after) 通过评审后定稿。** 对应 FS-SD-I5，登记为 [FS-V-D](research-goals.md#fs-v-d)。[SD 2.2](sd2-2.md) 的定义没有改动，没有发现需要修改它的反例。总裁决不变。

本文分两部分。第一至五节是 FS95：SD 2.2 依赖哪些底层定义，其中 HF 与 SD 共用的响应文法会不会让两边一起出错而不被发现。第六至十节是 FS96：整个 FS-V 的结论、模块边界、可信前提、交给 SK 与 DELTA 的接口、剩余风险和版本建议。

## 一、结论

**响应文法至多在一条响应上影响 SD 2.2 的判定。** 在 HTTP/1.1 连接上，HF 的服务器用 `HFOctets.RspOctets rstrict` 写响应，SD 2.2 用同一个关系判断响应在哪里结束。给定一条执行，只有下面三件事同时发生时，这个关系才参与判定：

1. 服务器已经关闭；
2. 客户端恰好在已写出内容的末尾结束了一条响应；
3. 服务器为这条响应生成的内容还有没写出的部分。

这样的响应每条连接至多一条（`FSGrammar.one_response`）。没有它时，`Viol`、`Pending`、`Safe` 都由实际发生的动作决定，不需要任何文法（`FSGrammar.off_close`）。

**即使在这一条响应上，需要的信息也很少。** 已写出的部分是否完整，只取决于请求方法、状态码，以及已写出的部分是否恰好到第一个空行为止。不需要解释长度字段、分块编码或任何其他字段（`FSGrammar.whole_is`）。

| 任务 | 结果 |
| --- | --- |
| FS95 | 共同依赖的影响范围已精确证明；四项重点依赖逐项回答五个问题；依赖清单由 Rocq 从定义中提取 |
| FS96 | 草案：维持 SD 2.2；建议 FS 在 FS-V-B 通过评审后转入按需维护，由用户裁决 |

证明在 `theories/FSGrammar.v`、`theories/FSGrammarNine.v`、`theories/FSGrammarEx.v`，不依赖公理，没有未完成的证明。

<a id="grammar"></a>
## 二、共同依赖 `RspOctets`（FS95）

### 问题

[独立性评审附件](fs-v-a.md#七与独立评审推导的对照)第 3 节 C 指出：HF 的服务器与 `FSEnd.by_request` 共用 `RspOctets rstrict`，所以这个关系若有错误，两边会一起错，五项核心与独立失步定义的等价照样成立。已有的 `FSEnd21.split21` 说明更换“是否完整”的判断只影响 `Edge`，但它固定了 `TRHop.Framed`（生成的内容是否有自己的终点），也没有覆盖 `Pending`。

### 定理

设 `Fr` 是对“有自己的终点”的**任意**规定，`J` 是对“已写出的部分是否完整”的**任意**判断。`FSGrammar.Bare` 只由实际发生的动作定义：请求与响应写到哪里，双方读到哪里，为谁生成，被谁使用。

| 结论 | 定理 | 前提 |
| --- | --- | --- |
| 用 `Fr` 与 `J` 判出失步 ⇔ `Bare`，或者在上述那条响应上被判为放弃（`FSGrammar.Given_up`） | `FSGrammar.by_split` | 任意 `Solid` 规则，`RRun` 的执行 |
| SD 2.2 失步 ⇔ `Bare`，或者 `Given_up` | `FSGrammar.bare_exact` | 标准读取规则 |
| 同上，另加 `FSPledge.Misbound` | `FSGrammar.bare_split` | 任意 `Solid` 规则 |
| 没有那条响应时，三种状态都只由动作决定 | `FSGrammar.off_close` | 标准读取规则 |
| 两种规定不同时，只要对那条响应的回答相同，判定就相同；没有那条响应时三种状态都相同 | `FSGrammar.verdict_any`、`FSGrammar.states_any` | 任意 `Solid` 规则 |
| 九种代理组合上的对应形式 | `FSGrammarNine.final_ends`、`FSGrammarNine.final_off` | `JRun` 与 `Goods`，标准读取规则 |

与 `split21` 相比，这里 `Framed` 也可以任意替换，并且覆盖三种状态与九种组合。

### 在那条响应上到底问了什么

`FSGrammar.whole_is`：设服务器生成的内容有自己的终点，已写出的是它的真前缀。对请求方法 m，已写出的部分完整，当且仅当：

- m 的响应没有内容：m 是 HEAD，或者 m 是 CONNECT 且状态码为 2xx；
- **并且**已写出的部分恰好在第一个空行处结束。

第二条由 `FSGrammar.head_len` 计算，它只认识 CR 与 LF 两个八位组。由此得到一个不使用 `RspOctets` 的判断 `FSGrammar.by_blank`，用它代替 `by_request`，三种状态都不变（`FSGrammar.blank_verdict`）。条文依据是 RFC 9112 §6.3 第 1、2 项。

所以，长度字段、分块编码或字段语法在 `RspOctets` 中的错误，不会改变 SD 2.2 对一条给定执行的判定，只要生成的内容仍被正确认作有自己的终点。

### 确实会改变判定的情形

| 见证 | 说明 | 定理 |
| --- | --- | --- |
| 方法取错 | HF 的一条执行：服务器把 HEAD 当作 GET 拒绝，只写出头部就关闭。按实际方法，响应完整，没有失步；按服务器假定的方法，判为失步 | `FSGrammarEx.judge_decides` |
| 判断过宽 | 五个八位组只写出三个，客户端当作完整。SD 2.2 判为失步；若把写出多少都算完整，或者认为没有内容有自己的终点，就会漏报 | `FSGrammarEx.loose_misses` |
| 简单判断仍能区分两者 | 只用方法、状态码与第一个空行 | `FSGrammarEx.blank_tells` |

第二条的客户端不是 HF 的客户端。HF 自己的客户端只在一种情形下会让这条响应被判为放弃：它把这条响应当作**另一个编号**的请求的响应（`FSGrammar.std_cut_other`）。换句话说，在 HF 的执行中，这一项总是伴随着一次请求对应错误。

### 这里没有说的

- **文法仍然决定哪些执行存在。** 服务器能生成什么、客户端读到哪里算结束，都由 HF 的文法规定。本节固定一条执行，只说明判定不再另外依赖文法。文法错误会改变执行域，这一点由 HF 对 RFC 的审查负责，不由 SD 负责。
- **`Framed` 在那条响应上仍然要问。** 生成的内容若没有自己的终点，关闭就是它的正常结束，不算放弃。
- HTTP/2 与 HTTP/3 由帧标记消息结束，SD 不使用响应文法。

<a id="list"></a>
## 三、依赖清单

清单由 `scripts/sd2-deps.py` 从 Rocq 提取：对 SD 2.2 的每个组成部分，列出它的定义实际引用的全部常量，包括间接引用。脚本同时核对下表，任何一项不符就报错。手工列举可能漏掉经由其他定义引用的依赖，这种方式不会。

| 组成部分 | 引用响应文法 | 引用请求承诺 | 其他要点 |
| --- | --- | --- | --- |
| 组合判定 `FSFinalNine.Final_viol` | 是 | 是 | 也引用 `Opened`、`Begun`、`Early`、`SentF` |
| HTTP/1.1 单连接 `FSCandState.Viol` | 是 | 是 | 不引用 HTTP/3 的定义 |
| 未定的边界 `FSCandState.Unsettled` | 是 | 否 | |
| 去掉承诺后的判定 `FSPledge.Desync0` | 是 | 否 | 与上面一致（`FSPledge.free_exact`） |
| **只由动作得到的 `FSGrammar.Bare`** | **否** | **否** | |
| 代替的判断 `FSGrammar.by_blank` | 否 | 否 | |
| HTTP/2 一侧 `TRSides.side2` | 否 | 否 | 帧标记消息结束 |
| HTTP/3 一侧 `FSH3Side.side3o` | 否 | 否 | 引用 `Opened` 与 `Begun` |

这个脚本不在 CI 中运行，也没有增加冻结登记。修改第四节列出的定义时运行它，几秒钟即可完成。

<a id="four"></a>
## 四、四项重点依赖

四项都不是“只改变执行准入”的参数：它们决定从执行中读出什么事实。RFC 解释与合规条件才只改变准入（[FS-V-A 第五节](fs-v-a.md)）。

| | 甲　`Pledged`、`Bound_in` | 乙　`Whole_for`、`Framed`、`by_request` | 丙　`Opened`、`Begun` | 丁　`Early`、`SentF` |
| --- | --- | --- | --- | --- |
| **含义** | 服务器是否已承诺请求的边界 | HTTP/1.1 响应的有效终点 | HTTP/3 的请求从何时起存在，消息从何时开始 | 代理转交响应时，是否已建立上游请求的绑定 |
| **修改后只影响准入吗** | 否 | 否。同一个文法另外也决定 HF 的执行域，那一部分只影响准入 | 否 | 否 |
| **改变提取的事实吗** | 是：服务器整体取走的区间 | 是：响应的终点，以及它是完整还是放弃 | 是：请求是否存在，响应是否有来源 | 是：上游请求替谁发送 |
| **可能改变最终判定吗** | 标准读取规则下不会。非标准规则下会，当且仅当 `Misbound ∧ ¬Desync0` | 只在第二节那一条响应上会 | 会 | 会，仅当上游是 HTTP/3 |
| **已证明不受影响的范围** | `FSPledge.free_states`、`FSPledgeNine.final_free_states` | `FSGrammar.off_close`、`FSGrammarNine.final_off`、`FSGrammar.blank_verdict` | 没有 HTTP/3 时（`FSFinalNine.final_rc`）；每条请求流都以消息帧开始时（`FSFinalNine.final_headed`） | 上游不是 HTTP/3 时（`FSTakeNine.timeless`、`FSTakeNine.early_h3`）；只增加取材时，安全结论可以迁移（`FSTakeNine.take_safe`） |
| **会改变的见证** | `FSPledge.free_not_all` | `FSGrammarEx.judge_decides`、`FSGrammarEx.loose_misses` | `FSFinalEx.gap_fixed`、`FSFinalEx.newly_seen` | `FSTakeEx.moment_matters`、`FSFinalEx.soon_seen` |

**甲的间接依赖值得注意。** `Pledged` 对所有后续执行量化，所以 HF 的任何执行规则改变，都可能改变承诺。标准读取规则下这不影响判定，但前提是 `FSPledge.pledge_asked` 仍能证明。

### 修改时重新运行什么

所有定理都在 `dune build` 中检查，编译失败会直接暴露被破坏的证明。下表列出需要**人工复核陈述是否仍然说同一件事**的部分。

| 修改 | 必须重新证明 | 必须重新核对的见证 |
| --- | --- | --- |
| 甲 | `FSPledge.pledge_asked`、`FSPledge.free_exact`、`FSPledge.free_split`、`FSPledgeNine.final_free_states`、`FSVerdictH1.config_kept` | `FSPledgeEx.held_stands`、`FSPledge.free_not_all`、`FSVerdictH1.reader_changes`、`FSCandEx.waits_both` |
| 乙 | `FSGrammar.bare_exact`、`FSGrammar.whole_is`、`FSGrammar.blank_verdict`、`FSGrammarNine.final_ends`、`FSEnd21.split21` | `FSGrammarEx.judge_decides`、`FSGrammarEx.loose_misses`、`FSFinalHist.final_changed`、`FSFinalHist.final_viol_kept`、`FSFinalHist.final_safe_kept` |
| 丙 | `FSFinalNine.final_split`、`FSFinalNine.final_headed`、`FSH3Side.arrived_opened` | `FSFinalEx.gap_fixed`、`FSFinalEx.crossed_seen`、`FSFinalEx.newly_seen`、`FSThree22.h3_three` |
| 丁 | `FSTake.early_by`、`FSTakeNine.take_viol`、`FSTakeNine.timeless` | `FSFinalEx.soon_seen`、`FSFinalEx.relayed_fixed`、`FSTakeEx.moment_matters`、`FSTakeEx.nine_takings` |
| 任意一项 | `FSFinalNine.final_exact`、`FSFinalNine.final_stays`、`scripts/sd2-deps.py` | `FSFinalHist.nine_final` |

修改时要写明属于哪一种：准入改变、事实改变、判定改变。文件内容标识相同，不能代替这项判断。

## 五、FS95 的四个基本问题

- **新的 HTTP 安全知识。** 一条 HTTP/1.1 连接是否失步，几乎总是由双方实际的读写、来源与使用决定，不取决于响应的消息语法。唯一的例外是服务器在响应中途关闭，而客户端恰好停在那里。此时关键是请求方法与头部是否恰好写完。
- **适用范围。** SD 2.2 的标准模型，包括九种代理组合。不针对具体软件。
- **证据性质。** 第二节全部是数学证明，没有公理。第三节的清单由 Rocq 输出，文字归类是人工所作。
- **可能直接改变结论的假设。** 实现的读取规则不标准时，要另加 `Misbound`。文法错误对执行域的影响不在结论之内。

