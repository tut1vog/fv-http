# PS-I：HTTP/1.1 协议歧义与共同接受唯一性（PS01–PS10）

PS（Protocol Security Foundations，协议安全基础理论）回答的问题是：**外部提出的 HTTP 安全主张，哪些能在数学上严格证明，哪些依赖额外假设，哪些属于工程经验或概率判断。** PS-I 只处理 HTTP/1.1 的协议歧义，参照对象是 James Kettle 的 *HTTP/1.1 Must Die: The Desync Endgame*（2025）。

与其他分支的分工：SD 回答「什么是请求走私」，DA 回答「定义是否充分」，IL 回答「安全的编解码要满足什么」，ES 回答「执行语义如何影响保证」，EV 回答「fv-http 自身的成果是否有效」，PS 回答「外部的协议安全主张在数学上是否成立」。PS-I 不修改 SD、DA、IL、EV 的任何定义或结论，只引用它们。

新增文件：

| 文件 | 内容 |
| --- | --- |
| `theories/PSDefs.v` | 与协议无关的读方之间的四种差异（PS03）；共同接受唯一性 `CoAcceptUnique` 及其判据（PS07）；性质之间的蕴含与反例（PS09） |
| `theories/PSH1.v` | HTTP/1.1 实例（PS07）、非空性（PS08）、HTTP/1.1 上的关系见证（PS09）、条件分帧定理（PS10） |
| `scripts/check-ps.sh` | CI：`theories/PS*.v` 无 `Admitted`、无公理，每条结果 `Print Assumptions` 闭合 |

两个文件共 52 条结果（PSDefs 23、PSH1 29），全部 `Closed under the global context`；没有新增 `Admitted`、公理或 `Parameter`。PS-F04 更正：原文写 46 条，是 PS-F01 补 6 条引理之前的数。

<!-- ps-count: PSDefs PSH1 = 52 -->

结论用四种状态标注：**已证（模型内）**、**一致**（模型结论与主张相容，但没有证明主张本身）、**`OUT_OF_SCOPE`**（不在 PS-I 的模型范围）、**`UNKNOWN`**（目前判断不了）。「模型内」一律指 RFC 9112 请求方向的已形式化片段（下文 PS06），不指 RFC 全文、真实软件或真实部署。

## PS01 公开安全主张整理

**来源与核对。** 主张取自 <https://portswigger.net/research/http1-must-die>（2025-08-06 发表，2025-10-17 更新；BlackHat USA 2025 / DEF CON 33 同题演讲）。下表每条引文都已在 2026-12-20 与该页 HTML 的正文逐字比对（36 段全部命中；比对时只统一了弯引号与短横线）。章节名是原文的小标题。引文只保留原文的量词，不加强：原文用 "can"、"likely"、"usually" 的，表中不改写成「总是」或「任何」。

| 编号 | 章节 | 引文（原文） | 语境 |
| --- | --- | --- | --- |
| K01 | The fatal flaw in HTTP/1.1 | "HTTP/1.1 has a fatal, highly-exploitable flaw - the boundaries between individual HTTP requests are very weak." | 全文的核心论点 |
| K02 | The fatal flaw in HTTP/1.1 | "Requests are simply concatenated on the underlying TCP/TLS socket with no delimiters"；"there are multiple ways to specify their length" | 解释 K01 的原因：无分隔符、多种长度机制 |
| K03 | The fatal flaw in HTTP/1.1 | "This means attackers can create extreme ambiguity about where one request ends and the next request starts." | 由 K02 推出 |
| K04 | The fatal flaw in HTTP/1.1 | "an attacker who finds the tiniest parser discrepancy in the server chain can cause a desync" | 原文随后说这通常导致 "complete site takeover"；前提是反向代理复用上游连接 |
| K05 | "HTTP/1 is simple" and other lies | "Lie 2: An HTTP/1.1 desync can only be caused by a parser discrepancy" | 作者把它列为**错误**说法；同节称每条 "lie" 都 "will be critical to a real-world exploit discussed later in this paper"。原文没有逐条反驳 Lie 2，后文 Expect 一节给出不依赖经典解析差异的 desync（K06） |
| K06 | 0.CL desync via vanilla Expect - T-Mobile | "Simply sending a valid Expect header causes a 0.CL desync on numerous different servers." | K05 的实例 |
| K07 | "HTTP/1 is simple" and other lies | "Lie 3: An HTTP/1.1 response contains everything a proxy needs to parse it"；"your proxy needs a reference to the request object just to read the correct number of response bytes" | 响应方向 |
| K08 | "HTTP/1 is simple" and other lies | Lie 1（"can't directly target an intermediary"）、Lie 4（"only contain one header block"）、Lie 5（"A complete HTTP/1.1 response requires a complete request"） | 中间件寻址、1xx、提前响应 |
| K09 | Why patching HTTP/1.1 is not enough | "HTTP/1.1 is only simple if you're not proxying." | 同节：长度规则、Expect、Connection、HEAD 等 RFC 特性相互作用 |
| K10 | Why patching HTTP/1.1 is not enough | "we're too afraid of breaking compatibility with legacy clients to do this." | "this" 指在前端做严格校验/规范化 |
| K11 | Abstract | "Upstream HTTP/1.1 is inherently insecure and regularly exposes millions of websites to hostile takeover." | 摘要 |
| K12 | Abstract；More desync attacks are coming | "addressing individual implementation issues will never eliminate this threat."；"more desync attacks are always coming." | 对未来的判断 |
| K13 | Abstract；How secure is HTTP/2 compared to HTTP/1? | "HTTP/2+ solves this threat."；"HTTP/2 is a binary protocol, much like TCP and TLS, with zero ambiguity about the length of each message." | 摘要用 "solves"；正文另有 "pretty much eliminates the entire attack class if it's used for the upstream connections"（Mitigations that hide but don't fix 之前一段）与 K14 的概率措辞，三者都保留 |
| K14 | How secure is HTTP/2 compared to HTTP/1? | "upstream HTTP/2+ makes desync vulnerabilities vastly less likely."；"the probability that a given bug is actually exploitable is significantly lower." | 同节承认会有实现 bug |
| K15 | How secure is HTTP/2 compared to HTTP/1?；Mitigations that hide but don't fix | 降级 "provides minimal security benefit and actually makes websites more exposed to desync attacks."；降级 "introduces a fourth way to specify the length of a message" | 前端 HTTP/2、上游降级为 HTTP/1.1；同段称降级 "even more dangerous than using HTTP/1.1 end to end" |
| K16 | Conclusion | "the only viable long-term solution is upstream HTTP/2" | 结论 |
| K17 | How to survive with HTTP/1.1 | "Enable all available normalization and validation options on the front-end server"；"Reject requests that have a body, if the method doesn't require one to be present (GET/HEAD/OPTIONS)"；另有：优先用 Apache/nginx、定期扫描、考虑关闭上游连接复用、"be wary of vendor claims that WAFs can thwart desync attacks" | 无法升级时的缓解建议 |
| K18 | Detecting high-risk parsing | RFC 9112 引文 "a recipient MAY recognize a single LF as a line terminator"，前后句 "This is harmless for direct access, but" / "Behind such a front-end, this would be exploitable." | RFC 允许的选择在代理链中的后果 |
| K19 | How secure is HTTP/2 compared to HTTP/1? | 防御 "roughly as mature as our defences against buffer overflows were in 2002." | 类比 |
| K20 | Abstract 等 | "tens of millions of websites"、"over 24,000,000 websites"、"over $200,000 in bug bounties in a two-week period"、"slightly over $350,000" | 统计；小标题写 "20 million"，正文写 "over 24,000,000"，原文没有统一 |

## PS02 主张分类

分类：**M** 数学命题（有确定的量词与对象，原则上可以在某个模型中证明或否定）；**E** 经验判断（关于现实部署或历史的陈述）；**P** 概率判断；**G** 工程建议。一条引文可以同时含几类成分，按成分分开判断。「与本仓库的关系」一列只说模型能说明什么，不代替原文作者回答。

| 编号 | 类别 | PS-I 状态 | 与本仓库的关系 |
| --- | --- | --- | --- |
| K01 | E + G（"fatal"、"weak" 没有数学定义） | 一致 | 见 PS10：模型说明的是 RFC 允许的选择**本身**不产生共同接受下的边界歧义；"weak" 若理解为「一旦某一方的读法越出 RFC 允许范围，边界就可能不同，且协议内没有可供检测的分隔符」，与模型相容（`cl0_reader_not_covered`）。PS-I 不判断 "fatal" |
| K02 | M（关于协议设计的事实） | 一致（模型结构） | 模型中的连接就是请求字节的拼接（`Stream.stream_fuel` 从上一条的剩余继续读），长度由 Content-Length、chunked 与连接关闭决定；这是模型的构造方式，不是定理 |
| K03 | M（隐含对象：现实中的接收方组合） | 一致；RFC 内读法上**已证不存在**这种歧义 | `PSH1.h1_no_boundary_amb`：任何两个 profile 都不存在 `BoundaryAmb`。原文说的是攻击者能在现实接收方之间制造歧义，没有声称两个 RFC 允许的读法之间会出现歧义，所以两者不矛盾。`ps1_ambiguity_needs_uncovered`：歧义必须来自至少一方越出所有 profile。（PS-F11：这只对两个读方处理**同一输入**成立；经过转发、重新编码的多组件情形为 `UNKNOWN`，见 [`ps-ii.md`](ps-ii.md) 与 PS-III） |
| K04 | M（存在性："can"） | 一致；细化 | 模型区分了「解析差异」的种类（PS03）：只有接受/拒绝之差（`AcceptDiff`）时，两个 RFC 读方的请求序列仍然可比（`Stream.stream_comparable`、`h1_comparable_not_eq`），这类差异单靠一个读方本身不移动边界；能移动边界的是 `BoundaryAmb`，它在模型里要求越出 profile。原文是存在性陈述，不被这一细化否定。经过转发的情形（前端改写后再发）不在 PS-I 范围 |
| K05 | M（否定一个全称命题：存在不由解析差异引起的 desync） | 一致（已有见证） | `ExpectTiming.expect_abort_reuse_desyncs`：读方全是 RFC profile、服务器动作取 RFC 允许的三种，客户端在看到最终响应后停发内容并复用连接时出现 0.CL 分歧（PS-II 更正：模型不记录客户端是否看到响应，应读作「客户端停发内容并复用连接」，见 [`ps-ii.md`](ps-ii.md) K05）。这条分歧不来自任何 `BoundaryAmb`，正好在 `req_unique` 的范围之外。客户端「停发后复用」这一动作是否为 RFC 允许，PS-I 没有重新判定：**`UNKNOWN`**，留给 PS-II |
| K06 | E | `OUT_OF_SCOPE`（实测） | 本项目不复现。模型侧的对应见 K05 |
| K07 | M（关于 RFC 的事实：响应长度依赖请求） | `OUT_OF_SCOPE`（响应方向） | 本仓库响应方向的读方按请求方法解析（`Response.v`、`ESBytesRFC`），与原文相容；PS-I 不证明 |
| K08 | M | `OUT_OF_SCOPE` | 1xx、提前响应、中间件寻址都不在请求方向单读方模型内；相关结果见 `docs/kettle-mapping.md` 第 3、7、8 类 |
| K09 | E + M（"simple" 无定义） | 一致 | PS09 给出可以严格陈述的部分：单读方的边界唯一性是两两性质，转发链的安全还需要配对定理（`Pair.v`、`TwoHop.v`），后者不由前者推出 |
| K10 | E | `OUT_OF_SCOPE` | — |
| K11 | E + P（"inherently" 无定义；"regularly exposes millions" 是经验） | `UNKNOWN` | 若把 "inherently insecure" 读成「任意两个符合 RFC 的 HTTP/1.1 解析器都可能切出不同边界」，模型在已形式化片段中**否定**这一读法（`h1_coaccept_unique`）。但原文没有这样表述，PS-I 不把这一读法归于作者。原文所说的更可能是部署层面：现实实现普遍不满足覆盖前提。这一点模型不能判断 |
| K12 | P（对未来的预测） | 不可形式化 | 模型给出的只是相关的结构事实：PS10 的安全结论以每个读方的覆盖前提为条件，前提要对每个实现、每个版本分别建立，协议本身不提供保证它的机制 |
| K13 | M（HTTP/2 的长度无歧义）+ G | `OUT_OF_SCOPE`（PS-IV） | 已有结果：`H2Msg.accept_cl_consistent`（H2.CL 在 RFC 内构造不出来）。"solves" 与 K14 的 "vastly less likely" 强弱不同，PS-IV 分开评价 |
| K14 | P | 不可形式化 | — |
| K15 | E + M（"fourth way"） | `OUT_OF_SCOPE`（PS-IV） | 已有相关见证：`H2Stream.ex_progressive_smuggles`（降级时全部取值在 RFC 内仍可走私） |
| K16 | G | `OUT_OF_SCOPE`（PS-V） | — |
| K17 | G | `OUT_OF_SCOPE`（PS-V） | 有相关定理但 PS-I 不评价：逐条校验（`TwoHop.validation_each_safe`）；不读内容的偏差在「没有内容可跳过」时不破坏配对定理（`BodyDev.faithful_xspec`），与「拒绝 GET/HEAD/OPTIONS 带体」相关 |
| K18 | M（条件陈述） | 一致；模型给出精确条件 | 单独 LF 是接受/拒绝型选择（`bare_lf_*`）。`h1_coaccept_unique`：接受单独 LF 的读方与任何 RFC 读方在共同接受时边界相同。所以 "such a front-end" 若要使它可被利用，前端自己的读法必须越出所有 profile（例如把 LF 当作字段值的一部分转发）。这与原文相容，并把 "such a front-end" 的条件写成了可检查的 `~ Covered`。（PS-F11：这里比较的是两个读方对同一字节串的读法；前端转发并可能重新编码时，后端读的是前端写出的字节，这条条件不是已证结论，为 `UNKNOWN`，见 [`ps-ii.md`](ps-ii.md) 与 PS-III） |
| K19 | E（类比） | 不可形式化 | — |
| K20 | E（统计） | 只登记 | 不评价 |

小结：20 条中，含 M 类成分的 10 条（K02–K05、K07–K09、K13、K15、K18）。在 PS-I 范围内的（K02–K05、K09、K18）与模型**全部相容**，没有一条被否定；K11 的一种强读法被模型否定，但该读法不是原文的表述。

## PS03 协议歧义的定义

`theories/PSDefs.v` 在任意的「读方」上定义，读方是 `CompStream.mreader`：从字节串开头读一条消息，返回剩余与是否关闭。消息按关系 `R` 比较（HTTP/1.1 用 `SpRun.req_sim`）。

| 定义 | 含义 | 两个读方在输入 `x` 上 |
| --- | --- | --- |
| `AcceptDiff` | 接受差异 | 一方接受，另一方拒绝或等待 |
| `BoundaryAmb` | 边界歧义 | 都接受，剩余不同 |
| `SemDiff` | 语义差异 | 都接受，剩余相同，消息不满足 `R` |
| `StreamDiff` / `StreamIncomparable` | 流解析差异 | 同一连接上两个消息序列不逐项满足 `R` / 连前缀可比都不成立 |

另有 `CoAccept`（都接受）与 `FullAgree`（每个输入上结局种类相同，接受时剩余相同且消息满足 `R`）。四种差异描述不同维度的行为，不是互相独立的：部分互斥，部分存在蕴含（PS-F01 修正）。同一输入上，`AcceptDiff` 与 `CoAccept` 互斥（`coaccept_vacuous_on_diff`），因而与 `BoundaryAmb`、`SemDiff` 都互斥（`accept_diff_not_boundary`、`accept_diff_not_sem`）；`BoundaryAmb` 与 `SemDiff` 互斥（`boundary_not_sem`），二者都蕴含 `CoAccept`（`boundary_coaccept`、`sem_coaccept`）；`StreamIncomparable` 蕴含 `StreamDiff`（`incomparable_diff`）。所以共同接受唯一性对接受差异什么也不说。

## PS04 `Ambiguity.req_unique` 审计

```
Theorem req_unique p q x r1 rest1 c1 r2 rest2 c2 :
  Req p x r1 rest1 c1 -> Req q x r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.
```

- **量词。** `p`、`q` 取遍**所有** `Profile` 记录，没有 `RfcProfile` 前提（`Catalogue.every_profile_rfc` 说明每个记录都是某个 RFC 选择组合）。其中包括 `ws_colon = true` 的记录：这一选择只对响应是 RFC 允许的，请求必须拒绝（RFC 9112 §5.1）。所以 `req_unique` 覆盖的读方集合**比 RFC 允许的请求读方更大**，结论只会更强。`x` 是任意字节串，不要求是某个写方写出的。
- **前提。** 两个关系判断 `Req p x ...`、`Req q x ...`。`Req` 是关系式规约（一种读法可以有多个合法结果，例如 obs-fold 换成几个 SP 由接收方选），不是可执行解析器；可执行层 `Exec.spec` 与它的对应由 `Main.spec_sound`、`Main.spec_complete` 给出。前提**只在两方都接受时**生效：拒绝、等待不在定理中。
- **结论。** `rest1 = rest2`：在同一输入的同一起点上，消耗的字节数相同（边界相同）。`req_sim r1 r2`：方法、target、版本相同；字段与尾部字段的名字逐字相同（含大小写，按收到的原样）、个数与顺序相同，值在把 SP 串压成一个 SP 后相同；内容按传输解码后相同。**不比较** close 标志 `c1`、`c2`；不比较原始的分帧字节（chunk 扩展、chunk 大小的写法），它们已由剩余相等间接确定在同一段字节里。
- **证明结构。** 两方都单调地落在 `lenient` 之下（`Mono.Req_mono`、`profile_le_lenient`），`lenient` 的可执行解析器是函数（`spec_complete`）。PS07 把这一结构抽成一般判据。
- **限制。** 只说「同一起点」；连接上后续位置由 PS05 处理。只说请求方向。只说已形式化片段（PS06）。不说任何实现。

## PS05 `Stream.stream_comparable` 审计

```
Theorem stream_comparable p q x : comparable (fst (stream p x)) (fst (stream q x)).
comparable l1 l2 := list_prefix l1 l2 \/ list_prefix l2 l1
```

- **可比，不是相等，也不是互为前缀。** 结论是「其中一个是另一个的前缀」（逐项按 `req_sim`）；EV-VI 已把「互为前缀」的措辞更正为「可比」（`docs/ev-v6.md`，CLM-71）。`PSH1.h1_comparable_not_eq` 给出两个 RFC profile 在同一连接上一方读出 1 条、另一方读出 2 条的实例。
- **只比较请求序列，不比较结局。** `snd (stream p x)`（关闭、以某状态码拒绝、等待）不在结论里；上面的实例中一方以 400 结束，另一方在等待。
- **不比较剩余。** 序列里没有剩余字节的信息。PS09 的 `stream_eq_not_coaccept` 说明这一点不是形式上的：两个读方可以在**每个**输入、**每个**燃料上序列完全相等，却在边界上不一致（一方吞掉了消息后面的字节）。所以 `stream_comparable` 不能替代 `req_unique`，它是 `req_unique` 的推论（经 `CompStream.mstream_comparable`），反过来不成立。
- **燃料。** `stream` 用 `S (length x)` 的燃料，`stream_wait_is_real` 说明 `SWait` 不是燃料不足造成的。不同燃料的序列一般不可比，所以定理按 `stream` 陈述。
- **一条连接、一个固定 profile。** 按位置变化的读法见 `ConnState.v`，不在本定理内。

## PS06 RFC 模型覆盖审计

形式模型覆盖的范围（详见 `docs/traceability.md`、`docs/rfc-coverage.md`）：

- **方向与拓扑**：请求方向；一条连接；接收方直接读字节。转发、重新序列化、响应方向各有单独的模型与定理（`H1Ser.v`、`RSer.v`、`Pair.v`、`TwoHop.v`），不在 `req_unique` 与 PS07–PS10 的定理里。
- **RFC 条款**：RFC 9112 的行结束（§2.2）、请求行（§3）、字段与 obs-fold（§5）、Transfer-Encoding 与 Content-Length（§6.1、§6.3）、chunked（§7）；RFC 9110 的 Content-Length 列表（§8.6）、字段值字符（§5.5）、userinfo（§4.2.4）。RFC 留给接收方的选择是 `Catalogue.Point` 的 17 类决策点（按位置展开后是 `Profile` 的 24 个布尔字段）。`docs/rfc-coverage.md` 统计 RFC 9112 范围内 100 条全部形式化，30 条有意排除（不移动报文边界、也不改变接受集）。
- **抽象假设**：
  - 实现自定的上限（请求行长度、头部大小）不建模，`Allowed` 对任意输入都允许 413/414/431（`docs/traceability.md` 近似第 8 条）。
  - 时间不建模：超时、Expect 的等待时机、停顿都不是字节的性质（Expect 时机另见 `ExpectTiming.v`，用排程代替时钟）。
  - obs-fold 换成的 SP 个数由接收方选，字段值只确定到 SP 串长度（因此结论用 `req_sim` 而不是 `=`）。
  - 拒绝与等待分支上 `Allowed` 比各 profile 之并更宽（`Ambiguity.allowed_reject_not_complete`）；PS-I 的定理只用接受分支，在接受分支上二者相等（`allowed_accept_iff`）。
  - 每个 profile 选择与 RFC 原文 MAY/SHOULD 的对应是人工读出的，由 `docs/validation.md` 的 ABNF 等价与 RFC 示例检查核对；这是规范充分性，不由 Rocq 证明（PF 第七阶段的「规范充分性与实现满足规范分开」）。
- **不覆盖**：HTTP/2、HTTP/3（PS-IV）；连接状态与位置相关的读法；任何实现是否被某个 profile 覆盖（这是 PS10 的显式前提）。

## PS07 共同接受唯一性

**独立可引用的性质**（`PSDefs.CoAcceptUnique R mr1 mr2`）：对任意输入，两个读方都接受时，剩余相同，消息满足 `R`。它在定义上就是 `CompStream.BoundaryAgree`，这里给它一个独立的名字和刻画：

- `coaccept_unique_iff`：在 `R` 与字节相等可判定时（HTTP/1.1 满足，`PSH1.req_sim_dec`），`CoAcceptUnique` ⇔ 每个输入上既无 `BoundaryAmb` 也无 `SemDiff`。
- **判据**（`below_common_coaccept`）：两个读方都在同一个读方 `L` 之下（`Below`：凡是它们接受的，`L` 以相同剩余、`R` 相关的消息接受），则共同接受唯一。证明只用到 `L` 是函数。
- **判据对两个读方也是必要的**（`coaccept_unique_join`）：共同接受唯一 ⇔ 存在共同的上界读方。构造是「`mr1` 接受时照 `mr1`，否则照 `mr2`」。

HTTP/1.1 实例（`theories/PSH1.v`，读方 `h1 p := Stream.spec_mr p`）：

- `h1_below_lenient`：每个 profile 的读方都在 `lenient` 的读方之下。
- `h1_coaccept_unique`：任意两个 profile 共同接受唯一（经判据证明）；`h1_coaccept_unique'` 直接由 `req_unique` 读出，两条证明结论相同。
- `h1_no_boundary_amb`、`h1_no_sem_diff`、`h1_coaccept_iff`。

这给出了 `req_unique` 为什么成立的结构性解释：**在已形式化的请求解析片段内，每个 profile 的读方都在同一个确定性读方 `lenient` 之下，所以任意两个 profile 共同接受同一输入时，剩余字节相同，且请求满足 `req_sim`。** 这一结论只覆盖 `Below` 比较的内容（剩余字节与 `req_sim`）。`Below` 与 `CoAcceptUnique` 都不比较 close 标志，`req_sim` 也不区分字段值中 SP 串的长度；这些以及拒绝状态码、等待与拒绝之别等其他行为差异，不在结论内，需要单独评价（PS-F02 修正）。（RFC 9112 §6.1 允许服务器拒绝同时包含 Transfer-Encoding 和 Content-Length 的请求，或仅按照 Transfer-Encoding 处理该请求。两种处理方式均要求服务器在响应后关闭连接。模型中的拒绝结果未显式携带 close 标志，因此不能据此推断两种处理方式具有不同的连接关闭义务。就分帧而言，这个选择只有一种接受读法，满足判据。PS-F03 更正：原文引用 §6.3，并写「两种处理的 close 标志不同」，混淆了模型结果的数据结构（`OReject` 没有 close 字段，`OAccept` 有）与 RFC 规定的连接关闭义务。）只要一个选择允许两种剩余不同或 `req_sim` 不同的接受读法，判据就失效。`coaccept_unique_join` 给出的上界是抽象读方，不保证它本身是某个 RFC profile，也不保证满足实现约束；HTTP/1.1 上取到的 `lenient` 恰好是 profile，这是实例的性质，不是判据的性质。这也是 EV CT-12.3 第 (1) 点的独立表述；PS-I 没有新的文献检索，CT-12.3 的 N3 判定与其检索限制原样保留。

## PS08 非空性

PS07 的前提「两方都接受」若从不成立，结论就是空真的。`theories/PSH1.v` 逐项排除：

| 定理 | 内容 |
| --- | --- |
| `h1_accepts_get`、`h1_coaccept_every_pair` | 每个 profile 都接受 `GET / HTTP/1.1` + `Host: a`，所以**任意两个** profile 至少在一个输入上共同接受 |
| `h1_accept_diff` | `strict` 与 `lenient` 接受的语言不同（单独 LF 行结束）：定理不是关于两个接受同一语言的读方 |
| `h1_coaccept_te_cl` | 共同接受的输入可以走到一个影响分帧的选择：`te_cl`（只打开 RFC 9112 §6.1 的 TE+CL 选择）与 `lenient` 都接受同时带 `Transfer-Encoding: chunked` 与 `Content-Length: 99` 的请求，都按 chunked 读出内容 `z`、剩余 `NEXT`、close 置位；`strict` 拒绝它 |
| `h1_stream_two` | 流定理在两个读方都读出两条请求的连接上成立（`Kettle.w_cl0`） |
| `cl0_boundary_amb`、`cl0_reader_not_covered` | PS10 的覆盖前提不是平凡成立的：带 CL.0 偏差（`BodyDev.cl0_all`）的读方与 `strict` 存在边界歧义，因而不被任何 profile 覆盖 |

## PS09 定理关系分析

三个层次：单请求唯一性（`CoAcceptUnique`，HTTP/1.1 即 `req_unique`）、流前缀可比性（`stream_comparable`）、完整解析一致（`FullAgree`）。

| 关系 | 结论 | 依据 |
| --- | --- | --- |
| 单请求唯一 ⇒ 流可比 | 成立（任意读方） | `PSDefs.coaccept_stream_comparable`（即 `CompStream.mstream_comparable`） |
| 流可比 ⇒ 单请求唯一 | **不成立**，即使流在每个输入、每个燃料上都**相等** | `PSDefs.stream_eq_not_coaccept`：吞掉消息后续字节的读方，在流层面不可见 |
| 流可比 ⇒ 流相等 | 不成立；在 HTTP/1.1 的 RFC profile 之间也不成立 | `PSH1.h1_comparable_not_eq` |
| 完整一致 ⇒ 单请求唯一，且无接受差异 | 成立 | `PSDefs.full_coaccept`、`full_no_accept_diff` |
| 单请求唯一 ⇒ 完整一致 | 不成立；在 HTTP/1.1 的 RFC profile 之间也不成立 | `PSDefs.coaccept_not_full`、`PSH1.h1_not_full` |
| 两两共同接受唯一 ⇔ 存在共同上界读方 | 成立（两个读方） | `PSDefs.coaccept_unique_join` |

所以三者是严格的强弱链：完整一致 ⇒ 单请求唯一 ⇒ 流可比，两处都不可逆。HTTP/1.1 的 RFC profile 之间成立的是中间一层，不是完整一致：两个 RFC 接收方可以对同一连接给出不同的结局（一方接受、一方 400），只是不会给出不同的边界。

## PS10 阶段结论：条件分帧定理

```
Definition Covered (mr : mreader request byte) : Prop := exists p, Below req_sim mr (h1 p).

Theorem ps1_conditional_framing mr1 mr2 :
  Covered mr1 -> Covered mr2 ->
  CoAcceptUnique req_sim mr1 mr2 /\
  forall fuel x, comparable req_sim (mstream mr1 fuel x) (mstream mr2 fuel x).

Corollary ps1_ambiguity_needs_uncovered mr1 mr2 x :
  BoundaryAmb mr1 mr2 x \/ SemDiff req_sim mr1 mr2 x -> ~ (Covered mr1 /\ Covered mr2).
```

**自然语言。** 在 RFC 9112 请求方向的已形式化片段中，设两个 HTTP/1.1 接收方的读法各自被某个 RFC profile 覆盖（凡是它接受的，该 profile 以相同的剩余和 `req_sim` 相同的请求接受）。那么对任意字节输入：两者都接受时，切出的请求边界相同，读出的请求在 `req_sim` 下相同；在同一条连接上，两者读出的请求序列可比（一个是另一个的前缀）。逆否地，两个接收方之间一旦出现边界歧义或语义差异，其中至少一个的读法越出了所有 RFC profile。

这回答了 PS-I 提出的问题：**HTTP/1.1 规范允许接收方行为不同，并不必然导致共同接受时的请求边界歧义**；准确地说：在已形式化的请求解析片段内，任意两个 profile 共同接受同一输入时，剩余字节相同，且请求满足 `req_sim`；close 标志、`req_sim` 之外的差异以及拒绝与等待的差异仍需独立评价（PS-F02）。

**这条定理不说明的事：**

1. 哪个实现满足 `Covered`。这是对每个实现、每个版本的外部义务（本仓库的 L2–L4 证据是另一回事，见 `docs/assurance.md`）。
2. 接受差异的后果。一方接受、一方拒绝或等待时定理不作陈述；流层面只得到可比。
3. 转发：前端改写、重新序列化后再交给后端（`Pair.v`、`TwoHop.v` 的配对定理）。
4. 时序与连接状态：Expect 的等待时机、提前响应、停顿、按位置变化的读法。K05 说明这类 desync 可以在没有任何边界歧义的情况下发生。
5. 响应方向，HTTP/2、HTTP/3。
6. Kettle 的经验、概率与工程判断（K01、K11、K12、K14、K16、K17、K19）。

**与 Kettle 主张的关系。** 两者同时成立：模型证明的是「RFC 允许的选择本身不产生共同接受下的边界歧义」，Kettle 说的是「现实中的解析差异、以及 Expect 之类不属于解析差异的机制会产生 desync，而且会持续出现」。模型反而给出了后者的一个结构性理由：PS10 的安全结论完全建立在覆盖前提上，HTTP/1.1 的字节流中没有协议内的分隔符可以让一方察觉另一方越界（`cl0_reader_not_covered` 的读方与 `strict` 读出同一个方法和目标，只在内容与边界上不同；单看读出的请求行与头部，察觉不到越界）。PS-I 不能据此证明 HTTP/1.1 整体安全，也不否定 Kettle 的工程判断。

## 待办与 PS-II 建议

- **K05 中「客户端停发后复用」是否为 RFC 允许**（`UNKNOWN`）：这决定 Expect 类 desync 是「协议内在」还是「实现相关」，正是 PS-II 的主题。
- **PS-II 候选问题**：把 PS03 的四类差异推广到「接受读法不唯一」的选择（判据失效的情形），在已有模型里找出哪些 RFC 选择属于这一类（候选：Expect 时机、close 后的处理、响应方向中依赖请求的长度）。
