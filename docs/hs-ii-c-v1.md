# HTTP 标准安全性 HS-II-C（HS31–HS40）：接收方义务的前提审计与覆盖

本轮回答 HS-II-B 交叉评审留下的两项接收方义务（HS-O7、HS-O8），并把边界正确性所依赖的前提审计成机器证明。

Rocq 文件是新增的 `theories/HSRecv.v`（31 条结果）。HS 五个文件<!-- hs-count: HSDomain HSMain HSRecv HSSend HSSpec = 164 -->共有 164 条定理、引理与推论。本轮证明没有引入额外公理，也没有未完成的证明：所有结果都在现有 Rocq 可信基础与形式化定义下成立（`scripts/check-hs.sh` 对每条逐一 `Print Assumptions`）。`HSRecv` 只导入 RFC 层、RFC 写方、冻结的 SD 载体和 `HSDomain`、`HSMain`、`HSSend`、`HSSpec`，没有 Profile v1–v3、TD、PC 或实现模型（`scripts/hs-imports.py`）。SD 1.0 与 `Spec.v`、`Grammar.v` 都没有修改。

## 0. 结论

| 项目 | 结论 |
| --- | --- |
| 前提审计（HS31） | **已证明**：边界正确性只用到 `HSRecv.SpecFrames` —— 头部各行非空且不含 LF、字段行可解码、正文按 §6.3 分帧。`HSRecv.frames_end` 在这个前提下重新证明了 HS27、HS28，所以「请求行文法、target 形式、Host、Content-Length 与 Transfer-Encoding 的条件、不含 CONNECT 都不是边界正确性的前提」是机器证明的事实，不是对证明脚本的人工阅读。`HSRecv.frames_not_sends`：这个前提严格弱于 `SpecSends` |
| 正文表示的分离（HS32） | **已证明**：`HSRecv.wire_body_not_content` —— chunked 报文的线上字节不是这组字段的 §6.3 正文内容，所以把线上原始正文交给调用方的接收方不可能满足 HS-II-B 原来的 `RfcReads`，却能满足放宽后的 `RfcFramesOn`。HS-F10 的放宽因此是必要的，不是形式上的 |
| 新义务（HS33） | **已证明**：在任何一类合规报文流上，分帧义务 `HSSpec.RfcFramesOn` 与「空输入不取请求 + 每次接受都停在报文末尾」（`HSRecv.BoundaryOn`）**等价**（`HSRecv.frames_on_iff`）。这条等价刻画的是**指定输入域上的局部接受边界正确性**，不是 SD 1.0 的链级安全性：后者还要经过发送方域、允许的后缀、观察映射与 SD 1.0 的定义（HS-F15，第 3 节） |
| 现有义务满足新义务（HS34） | **已证明**：`HSSpec.rfc_reads_frames`、`HSRecv.rfc_reads_boundary` |
| 弱义务下的边界正确性（HS35） | **已证明**：`HSRecv.frames_end`、`HSSpec.spec_end` |
| HS-O7（容错解析，限形式化接收方族） | **CLOSED**：不需要扩展接收方文法。`HSRecv.be_spec_frames` 证明 `Spec.Profile` 描述的接收方族里每个成员都在义务类内，`ws_colon` 之外的所有容错选择任意（裸 LF、裸 CR、obs-fold、CTL、chunked 参数、其他传输编码、userinfo）。`HSRecv.lenient_accepts_lf` 给出 `be_spec lenient_req` 接受裸 LF 报文而 `be_spec strict` 不接受的计算见证 |
| HS-O8（profile 接收方） | **CLOSED，限 `ws_colon = false`、发送方域为 `SpecSends`**：`HSRecv.be_spec_frames`、`HSRecv.be_spec_lenient_frames`、`HSRecv.be_spec_strict_frames`。「所有 RFC 合规接收方都能由这个参数族描述」没有证明，保留为规范对应假设（HS-F16，第 10 节） |
| 非空性（HS38） | **已证明**：`HSRecv.hs_h1v3_nonvacuous_spec` —— 两跳执行，接收方是 `be_spec lenient_req`（形式化里真正的 RFC 接收方，不是只认识一条报文的函数），两条报文分别按 Content-Length 和 chunked 分帧，每跳都取出两条请求且无走私 |
| H1-v4（HS39） | **已证明** `HSRecv.hs_h1v4_no`、`hs_h1v4_not_yes`：发送方只要满足 `SpecFrames`、接收方只要在这类流上满足义务，答案就是 NO。域非空（`hs_h1v4_nonvacuous`） |
| 剩余假设（HS40） | 第 10 节。字节层单连接一侧只剩 HS-O6（`theories/Grammar.v` 与 RFC ABNF 的人工对照）和条款清单的完整性；执行模型一侧是 HS-O3、HS-O5 |

## 1. HS31：边界正确性实际使用的前提

`HSSpec.SpecSends` 有 12 个条件。把 `HSSpec.spec_end_framed` 的证明拆开看，它只用到其中一部分。本轮把「用到的部分」单独定义成 `HSRecv.SpecFrames`，并在它之上重新证明边界正确性（`HSRecv.frames_end`），于是这份审计由编译器检查。

```coq
Definition SpecFrames (x : bytes) : Prop :=
  exists rl ls gs bb c tr,
    x = hdlines (rl :: ls) ++ CRLF_b ++ bb /\
    LineOk rl /\ Forall LineOk ls /\
    map decode_line ls = map Some gs /\
    BodyBytes gs bb c tr [].
```

| `SpecSends` 的条件 | 边界证明是否用到 | 说明 |
| --- | --- | --- |
| 报文分解为「行 + 空行 + 正文」 | **用到** | 头部唯一性的前提 |
| `matches method_r m`、`matches request_target t` | 不用到（只用其推论） | 只用来得到「请求行非空且不含 LF」，`SpecFrames` 直接假设 `LineOk rl` |
| `bytes_eqb m s_CONNECT = false` | 不用到 | CONNECT 的隧道数据在 HS-O3 范围 |
| `target_ok strict m t = true` | 不用到 | 本轮确认它只与发送方合规性有关 |
| `Forall (matches field_line) ls` | 不用到（只用其推论） | 只用来得到各字段行 `LineOk`，`SpecFrames` 直接假设 |
| `map decode_line ls = map Some gs` | **用到** | 两侧读出同一组字段 |
| `host_ok 1 gs = true` | 不用到 | Host 与分帧无关 |
| Content-Length 至多一个字段行、形式为 `1*DIGIT` | 不用到 | §6.3 的长度判定由 `BodyBytes` 自己携带 |
| 有 Transfer-Encoding 则无 Content-Length、`te_once` | 不用到 | 同上 |
| `BodyBytes gs bb c tr []` | **用到** | 报文结束位置 |

`HSRecv.spec_sends_frames`：每条 `SpecSends` 报文都满足 `SpecFrames`。`HSRecv.frames_not_sends`：反过来不成立，例如头部第一行是 `A` 的报文满足 `SpecFrames` 而不满足 `SpecSends`（`msg_a`）。所以这不是把同一个条件改写了一遍。

## 2. HS32：接收方交出的正文与分帧用的正文

HS-F10 把分帧得到的正文独立存在量化。本轮给出这条放宽为什么必要的机器证明：

```coq
Lemma wire_body_not_content : ~ exists tr rest, BodyBytes gs_te ch_bytes ch_bytes tr rest.
```

`ch_bytes` 是 `5\r\nhello\r\n0\r\n\r\n`，`gs_te` 是带 `Transfer-Encoding: chunked` 的字段表。`BodyBytes` 对这组字段只有 chunked 一个分支，而 `CBody` 的内容唯一（`HSSpec.cbody_unique`）且等于 `hello`，所以线上字节本身不是 §6.3 的正文内容。一个把线上原始字节交给调用方的接收方因此无法满足 HS-II-B 原来的 `RfcReads`；它能满足 `RfcFramesOn`，见证由 `HSRecv.frames_framed` 给出。RFC 9112 §6.1 允许接收方解码传输编码，§6.3 只规定报文到哪里为止，所以这类接收方必须留在类内。

## 3. HS33：只约束规范发送方输入的义务，等于边界正确性

```coq
Definition BoundaryOn (P : bytes -> Prop) (be : backend) : Prop :=
  be [] = None /\
  forall x y m t b rest, P x -> be (x ++ y) = Some (m, t, b, rest) -> rest = y.

Theorem frames_on_iff (P : bytes -> Prop) be :
  (forall x, P x -> SpecFrames x) -> (RfcFramesOn P be <-> BoundaryOn P be).
```

两个方向都不平凡地用到本轮的两条结果：

- `RfcFramesOn P be -> BoundaryOn P be` 是 `frames_end`：有分帧结构就必然停在报文末尾。
- `BoundaryOn P be -> RfcFramesOn P be` 是 `frames_framed`：停在报文末尾时，发送方自己的分帧就是一份合格的分帧见证。

这条等价说明剩下的问题不在「接收方的文法有多宽」，而只在「接收方在合规输入上会不会弄错边界」。

它的范围需要讲清楚（HS-F15）。已经证明的是

$$\mathrm{RfcFramesOn}(P, be)\iff\mathrm{BoundaryOn}(P, be),$$

**没有**证明

$$\mathrm{RfcFramesOn}(P, be)\iff\mathrm{HSNo}.$$

后者还要经过发送方域、允许的后缀、观察映射与 SD 1.0 的具体定义；特别是 `BoundaryOn` 对任意字节后缀全称量化，而 `HSNo` 只涉及模型允许的执行。所以本轮的准确结论是：**当前分帧义务精确刻画了指定输入域上的局部接受边界正确性，并为 SD 1.0 的链级安全性提供充分条件**（充分性由 `HSSpec.hs_reduction_reader` 给出）。逆命题本轮没有研究。

## 4. HS34、HS35：现有关系满足新义务，新义务足够

- `HSSpec.rfc_reads_frames`：`RfcReads be -> RfcFramesOn P be`（对任意 `P`）。
- `HSRecv.rfc_reads_boundary`：`RfcReads be -> BoundaryOn SpecSends be`。
- `HSRecv.frames_end`、`HSSpec.spec_end`、`HSSpec.spec_end_reads`：弱义务下边界正确性成立，于是 HS-O2 在弱义务上闭合。

## 5. HS36：HS-O7 不需要扩建容错解析器

RFC 9112 §2.2 允许接收方把单个 LF 当作行终止符并忽略其前的 CR；RFC 9110 §5.5 允许保留部分 CTL；§5.1 的 obs-fold、§7 的 chunked 参数、§6.1 的其他传输编码都是接收方可以选择接受的。HS-II-B 把这些登记为 HS-O7，担心当前接收方类把它们排除在外。

结论是不需要扩展接收方文法，原因有两层：

1. HS-F11 之后义务只在合规报文流上要求，而合规报文里没有裸 LF、没有 obs-fold、没有请求行内多余空白，所以容错开关在域内根本不触发。
2. 更强的是，本轮直接证明了 `Spec.Profile` 描述的接收方族里**每个**成员都在类内（第 6 节），其中包括把所有容错开关都打开的 `lenient_req`。这是对当前形式化接收方族的全称结论，不是对「所有 RFC 合规接收方」的全称结论（HS-F16）。

`HSRecv.lenient_accepts_lf` 用计算给出这个接收方确实宽松的见证：

```coq
Lemma lenient_accepts_lf : accepts strict msg_lf = false /\ accepts lenient_req msg_lf = true.
```

其中 `msg_lf` 是 `GET / HTTP/1.1\nHost:a\n\n`，三行都只以裸 LF 结束。

按用户给的停止条件，这里不再继续扩建通用容错解析关系。

## 6. HS37：形式化里的 RFC 接收方满足新义务（HS-O8）

```coq
Theorem be_spec_frames q : ws_colon q = false -> RfcFramesOn SpecSends (be_spec q).
```

证明把三条已有结果接起来：

1. `Main.spec_sound`：`spec q` 的每个接受都落在 `Spec.Allowed` 内（前提是 `ws_colon q = false`，即 RFC 9112 §5.1 要求服务器拒绝字段名与冒号之间的空白，请求解析器不取这个选项）。
2. `HSSpec.spec_sends_covered`：每条 `SpecSends` 报文都是某个 `HSSend.RfcSends` 写入的字节。
3. `HSSend.rfc_sends_accept_unique`：`Allowed` 对这样一条写入的任何接受都停在写入末尾。

于是 `be_spec q` 满足 `BoundaryOn SpecSends`，再由 `frames_on_iff` 得到它满足义务。profile 是任意的：`strict`、`lenient_req` 以及两者之间的任何一个。这同时闭合了 HS-O8，并且把 HS-II-B 的「`Allowed` 一套描述」与「字节层义务一套描述」接到了一起 —— 两套互相独立写出的接收方描述，在合规域上一致。

这条定理的范围有三项限制（HS-F16），报告其余各处都按这个范围表述：

1. 量化对象是当前 `Spec.Profile` 描述的接收方族，不是抽象意义上的「所有 RFC 合规接收方」。
2. 发送方域是 `SpecSends`；`SpecFrames` 这类流上的 profile 接收方没有讨论。
3. 没有证明每个 RFC 合规接收方都能由这个参数族描述。这一条与 HS-O6 同类，属于形式化与规范文本之间的对应假设，登记为 HS-O9。

它区分开了两个容易混淆的性质：**接受语言的差异**（不同接收方接受的输入集合不同）本身推不出**请求边界的差异**（同一条输入上切出不同的报文边界）。本轮证明的是在合规输入上后者不发生，前者则可以随意。

## 7. HS38：两种分帧方式的非空性见证

```coq
Definition t_v3s : gexec bytes := GX 1 (fun _ => [msg_cl; msg_ch]) (fun _ => be_spec lenient_req) (fun _ => 3).

Theorem hs_h1v3_nonvacuous_spec :
  H1v3 t_v3s /\ (forall k, k <= 1 -> length (hr (gobs (fun x : bytes => x) t_v3s k)) = 2) /\
  ~ ChainSmuggling (gobs (fun x : bytes => x) t_v3s) 1.
```

- `msg_cl`：`GET / HTTP/1.1`、`Host:a`、`content-length:5`、正文 `hello`，按 §6.3 第 5 项分帧（`HSRecv.msg_cl_sends`）。
- `msg_ch`：同样的请求行与 Host、`transfer-encoding:chunked`，正文是一个 `5` 号块加 last-chunk，按第 3 项分帧（`HSRecv.msg_ch_sends`，其中 `cbody_ch` 是 `CBody` 的派生）。
- 接收方是 `be_spec lenient_req`，两跳每跳都取出两条请求（计算判定），整条链没有走私。

HS-II-B 的非空性见证用的是只认识一条报文的函数，这一轮换成了形式化里真正的 RFC 接收方，并且覆盖了 §6.3 的两种正常分帧。

## 8. HS39：H1-v4 上的 NO

```coq
Definition H1v4 : gexec bytes -> Prop := GCompliantR bytes SpecFrames (RfcFramesOn SpecFrames).

Theorem hs_h1v4_no : HSNo H1v4 gx_n (gobs (fun x : bytes => x)).
```

| | H1-v3 | H1-v4 |
| --- | --- | --- |
| 发送方 | `SpecSends`（12 个条件） | `SpecFrames`（只有分帧相关的 3 条） |
| 接收方 | `RfcFramesOn SpecSends` | `RfcFramesOn SpecFrames`（在更大的一类流上要求义务） |
| 结论 | NO（`HSSpec.hs_h1v3_no`） | NO（`HSRecv.hs_h1v4_no`） |

两条结论都是同一条归约 `HSSpec.hs_reduction_reader` 的实例：写入非空、接收方空输入不取请求、接收方停在写入末尾。

两个域的集合关系（HS-F14）。记 $P_3=\mathrm{SpecSends}$、$P_4=\mathrm{SpecFrames}$，$R(P)=\{be\mid\mathrm{RfcFramesOn}(P,be)\}$。义务的主体对「发送方产生的输入」全称量化，所以发送方类越大，对接收方的要求越多：

| 比较维度 | 集合关系 | 依据 |
| --- | --- | --- |
| 发送方 | $P_3\subsetneq P_4$ | `HSRecv.spec_sends_frames`、`HSRecv.frames_not_sends` |
| 接收方 | $R(P_4)\subseteq R(P_3)$ | `HSRecv.frames_on_antitone`、`HSRecv.frames_on_frames_sends` |
| 联合执行域 | 两个方向都没有证明 | — |

所以不能说「H1-v4 的执行域严格更宽」：它在发送方坐标上更宽，在接收方坐标上更窄，联合域之间本轮没有建立任何包含关系，也不打算去建立。

域非空：`HSRecv.hs_h1v4_nonvacuous`。它用的接收方是 HS-II-B 的 `be_one`（只认识一条固定报文），**不是**第 7 节那个 `be_spec lenient_req`（HS-F17）。换句话说，「形式化接收方族满足义务」这项覆盖结果目前只在发送方域为 `SpecSends` 时证明过（`be_spec_frames`），不能自动搬到 H1-v4 的接收方类上：那需要在 `SpecFrames` 这类「分帧正常但未必合规」的流上重新讨论 profile 接收方，本轮没有做（第 9 节）。

## 9. 本轮没有做的事

- 没有扩建容错解析关系（第 5 节给出了理由，这是用户给的停止条件）。
- 没有把 `Spec.Req` 的推导反演成字节分解。HS37 走的是 `Allowed` 的唯一性，不需要这个反演；如果以后要在 `SpecFrames` 这类「不合规但分帧正常」的流上谈 profile 接收方，才需要它。
- 没有在 `SpecFrames` 这类流上讨论 profile 接收方，所以 H1-v4 的非空性见证仍是 `be_one`（第 8 节，HS-F17）。
- 没有证明 `SpecFrames` 的三条前提在数学上是最小的，只证明了它严格弱于 `SpecSends`。
- 没有碰执行模型（Expect、提前响应、中途停止后复用、CONNECT、升级），那是 HS-O3。
- 没有修改 `Spec.v`、`Grammar.v` 与 SD 1.0。

## 10. HS40：剩余 RFC 覆盖假设与可复用定理

| 编号 | 义务 | 状态 | 下一步 |
| --- | --- | --- | --- |
| HS-O1a | `RfcSends` 满足 `SelfDelim` | CLOSED（HS-II-A） | — |
| HS-O1b | HTTP/1.0 发送方 | OUT_OF_SCOPE | 单独登记 |
| HS-O1c | RFC 合规发送方被 `RfcSends` 覆盖 | CLOSED（HS-II-B，范围是 `SpecSends` 这套描述） | 随 HS-O6 |
| HS-O2 | RFC 合规接收方在合规报文流上边界正确 | CLOSED（HS-II-B、本轮 `frames_end`） | — |
| HS-O3 | 执行模型：Expect 与提前响应、中途停止并复用、101 与 CONNECT、关闭与重开 | OPEN | HS-III |
| HS-O4 | 中间节点的转发输出落在合规写出类内 | 不变：全体合规时中间节点也是合规发送方 | 随 HS-O1c |
| HS-O5 | π 的约定与带状态读方 | OPEN | 与 HS-O3 一起 |
| HS-O6 | `theories/Grammar.v` 的规则与 RFC ABNF 一致 | 部分闭合（HS-II-B 第 2 节逐条人工审计，字符集性质由计算判定） | 第三方按那张表独立核对 |
| HS-O7 | 现有形式化容错行为对合规报文流上分帧的影响 | **CLOSED**（本轮第 5、6 节，范围是 `Spec.Profile` 描述的接收方族） | — |
| HS-O8 | 现有 `be_spec` 接收方族满足分帧义务 | **CLOSED，限 `ws_colon = false`**（本轮 `be_spec_frames`） | — |
| HS-O9（**新**） | RFC 接收方覆盖的完整性：所有 RFC 合规接收方都能由 `Spec.Profile` 参数族描述 | OPEN，保留为规范对应假设（与 HS-O6 同类） | 与 HS-O6 一起由第三方核对 |

**把 H1-v4 的定理读成标准层面的保证时，需要相信的东西**：

1. `theories/Grammar.v` 的规则就是 RFC 9110、9112、3986 的 ABNF（HS-O6，人工审计）。
2. HS-II-B 第 1 节的条款清单没有漏掉与请求边界有关的发送方 MUST（人工阅读）。
3. `RfcFramesOn` 的两条义务是 RFC 接收方在合规报文流上必须满足的（人工阅读；本轮之后它等价于「边界不弄错」，所以这条假设实际上就是「RFC 要求接收方在合规输入上不弄错请求边界」）。
4. 形式化的接收方族 `Spec.be_spec` 覆盖了 RFC 合规接收方（HS-O9，人工对应；本轮证明的是这个族内的全称命题）。
5. π 的约定（`HSMain.gpi`：写方报文是写入，读方报文是实际消费区间）忠实（HS-O5）。
6. SD 1.0 的走私定义（冻结，未修改）。
7. 机器证明本身的可信基础：Rocq 内核及其逻辑系统的一致性，以及形式化定义与它们想表达的数学意义之间的对应。

已识别的「模型比标准窄」的地方（人工审计的结果，未证明该清单穷尽）：发送方不含 CONNECT 与 HTTP/1.0、版本固定为 HTTP/1.1、target 判定取 `Spec.strict`；接收方是函数式的，带状态接收方不在类内；执行模型是一跳一条连接、读方整条取出或停下。

**交付给 TD 的理论知识**：

| HS 成果 | TD 可以利用的知识 |
| --- | --- |
| `HSRecv.frames_on_iff` | 在合规域上，「按标准分帧」这一结构性义务与「边界不弄错」这一行为性质等价。候选 Profile 只需在合规输入上边界正确，不必精确表达实现的全部解析结构 |
| `HSRecv.be_spec_frames` | 两套互相独立写出的接收方描述（`Allowed` 与字节层义务）可以机器证明在合规域上一致：描述换一套不必从头再证一遍 |
| `HSRecv.wire_body_not_content` | 分帧用的正文与实现交出的正文必须分开；把两者绑在一起会把合法实现排除在模型之外 |
| `HSRecv.frames_end` | 安全性所依赖的发送方前提可以精确到条，并由编译器检查，而不是靠阅读证明脚本 |

## 11. 每轮必答的三个问题

1. **本轮实际证明了哪一项 HTTP 标准安全性质？** 三条。第一，边界正确性只依赖 `SpecFrames` 那三条分帧前提（`frames_end`），并且这个前提严格弱于规范发送方（`frames_not_sends`）。第二，在合规域上「按 RFC 分帧的义务」与「指定输入域上的局部接受边界正确性」等价（`frames_on_iff`）；这条等价不是对 SD 1.0 链级安全性的刻画，链级安全性由 `hs_reduction_reader` 从它充分地推出。第三，`Spec.Profile` 描述的接收方族里每个成员（包括把全部容错开关打开的 `lenient_req`）都在这个类内（`be_spec_frames`），于是 H1-v3 的 NO 适用于形式化里现有的 RFC 接收方模型，而不只是适用于一个人造函数；发送方前提放宽到 `SpecFrames` 的 H1-v4 域上 NO 同样成立（`hs_h1v4_no`），但该域的接收方覆盖结果没有迁移过去。
2. **距离最终 YES/NO 还剩哪些具体义务？** 第 10 节。字节层单连接一侧只剩 HS-O6（文法与 ABNF 的人工对照）与条款清单的完整性，HS-O7、HS-O8 本轮闭合。完整执行一侧是 HS-O3（Expect、提前响应、中途停止后复用、CONNECT、升级）与 HS-O5（带状态读方与 π 的忠实性）。HTTP/1.0（HS-O1b）在范围之外。
3. **本轮是否发现 HTTP 形式化语义或 SD 1.0 需要修订？** 都不需要修订，一个字节都没有改。一点记录：HS-II-B 的 `RfcReads` 曾把接收方交出的正文与分帧正文绑在一起，这是形式化**附加**条件而不是 RFC 的要求，HS-F10 已经放宽，本轮用 `wire_body_not_content` 证明了这条放宽确实改变了接收方类。
4. **本轮证明识别出了哪些能够被候选理论直接使用的协议语义事实？** 见第 10 节末尾的交付表：请求边界理论可以省略大量与边界无关的请求语义（`SpecFrames`）；分帧义务可以用行为性质刻画（`frames_on_iff`）；接受语言的差异与请求边界的差异必须区分（`be_spec_frames`）；字节消费、分帧结果与上层正文表示是三件事（`wire_body_not_content`）；局部边界性质足以支撑链级安全证明（`hs_reduction_reader`）。

## 12. 复现

```sh
nix develop --command dune build theories/HSRecv.vo
nix develop --command bash scripts/check-hs.sh
```

`scripts/check-hs.sh` 检查三件事：五个 HS 文件不含 `Admitted` 与公理声明、导入白名单、以及每条结果 `Print Assumptions` 为空。

## 13. 交叉评审与整改（HS-F14–F17）

评审结论：有条件通过，完成 HS-F14–F17 后 HS-II 阶段闭合，启动 HS-III-A。

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| HS-F14 | 第 8 节称两个域「在接收方坐标上互不包含」「H1-v4 发送方严格更宽」，前者有数学错误：义务在输入域上全称量化，所以 $R(P_4)\subseteq R(P_3)$ | 新增 `HSRecv.frames_on_antitone`（义务对发送方类反单调）与 `HSRecv.frames_on_frames_sends`；第 8 节改成三行集合关系表，删除「整体执行域严格更宽」的说法，并写明联合执行域两个方向都没有证明 |
| HS-F15 | 报告多处称义务「不多不少」，但已证的等价是与 `BoundaryOn`，不是与 `HSNo` | 第 3 节补出两条命题的区别（`BoundaryOn` 对任意字节后缀量化，`HSNo` 只涉及模型允许的执行），结论改为「精确刻画指定输入域上的局部接受边界正确性，并为 SD 1.0 链级安全性提供充分条件」；第 0 节与第 11 节同步 |
| HS-F16 | HS-O7、HS-O8 的闭合范围需要限定 | 第 6 节列出三项限制，HS-O8 标为「限 `ws_colon = false`、发送方域为 `SpecSends`」，新增 HS-O9 把「RFC 接收方覆盖的完整性」登记为规范对应假设；README 与入口文档的「每个 RFC 接收方」改为「形式化里的接收方族」 |
| HS-F17 | 两个非空性定理用的接收方不同，不能把 H1-v3 的覆盖结果迁移到 H1-v4 | 第 8 节写明 `hs_h1v4_nonvacuous` 用的是 `be_one`，覆盖结果只在 `SpecSends` 域上证明过；第 9 节把「`SpecFrames` 流上的 profile 接收方」列为本轮没有做的事 |
