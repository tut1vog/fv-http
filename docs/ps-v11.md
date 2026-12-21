# PS-IV-A：跨协议的共同观察与比较基础（PS101–PS110）

PS-IV 比较 HTTP/1.1、HTTP/2、HTTP/3 的协议安全保证。PS-IV-A 不证明新的协议性质，只做比较的准备：把三种协议已有的定理按精确前提盘点出来，定义一个共同的消息观察与若干协议专有观察，把已有定理重新陈述在同一套词汇上，审计共同观察能表达什么、不能表达什么，再给出第一张跨协议保证矩阵。

设计约束（PS-IV 启动时确定）：

- 不把 HTTP/1.1 的字节流前缀语义直接套到 HTTP/2、HTTP/3 上。HTTP/2、HTTP/3 的消息层输入已经按帧分开，「剩余字节」在那里没有对应物。
- 不预设 HTTP/3 > HTTP/2 > HTTP/1.1 的顺序。每个性质单独记录 `Guarantee(p, φ, A)`：协议、性质、前提、结论、证据层。
- 证据层分为 S1–S6，分开登记；不拿 HTTP/1.1 的实现函数模型与理想化的 HTTP/2 消息模型比较。
- 允许 `INCOMPARABLE` 与 `UNREPRESENTABLE`（沿用 PS-II-C 的 `UnrepW`），两者语义见 PS-F27。
- 优先复用 SD/DA 的共同语义（`DAMux`、`DAMuxH23`、`DAH3Obs`）。

| 文件 | 内容 |
| --- | --- |
| `theories/PSCross.v`（新） | PS102–PS110：性质分类、证据层与判定；读方族上的共同接受一致、跨读方一致、全称性质、非空与子集关系；共同观察与协议专有观察；HTTP/1.1、HTTP/2、HTTP/3 的连接；HTTP/2 到 HTTP/1.1 翻译后的观察；观察适切性审计；非空实例；无协议顺序的见证 |

计数（`scripts/check-ps.sh` 的规则）：`PSCross` <!-- ps-count: PSCross = 28 --> 28 条，本阶段新增 28 条；PS 累计 <!-- ps-count: PSDefs PSH1 PSConform PSH1Conform PSAdequacy PSH1Adequacy PSRealize PSH1Realize PSCompose PSH1Compose PSH1Chain PSH1Field PSH1Defense PSWlp PSStream PSCross = 467 --> 467 条。全部在全局上下文下闭合，没有 `Admitted`、公理或参数，不用函数外延性，不要求消息类型可判定相等。PS-II、PS-III 的冻结定义与陈述没有改动（`ps-freeze.py` 与 `--set iii` 均通过），此前各阶段的 PS 文件都没有改动。

## PS-F25、PS-F26、PS-F27 修正（PS-IV-B 时补）

- **PS-F25：** `RealS` 只是消息可接受性约束，`h2_stream_unrep` 的载体是流 id 与可接受消息自由组合的扩展载体（与 PS-II-C 的 `xbeh × xctx` 同类问题）。数学证明保留，连接级可实现性登记为 PS-IV-C 的外部义务。
- **PS-F26：** 接受集合严格包含不等于安全排序；送达分为消息接受、实际交付、执行活性三层。
- **PS-F27：** `UNREPRESENTABLE` 指指定观察无法精确表达目标性质；`INCOMPARABLE` 指当前选定的两个形式命题没有对齐的比较关系；`UNKNOWN` 指尚未建立或否定相应关系。边界与身份的不可比限定为当前观察与位置表示下的不可比。

## PS-F23、PS-F24 修正

- **PS-F23：** [`ps-iii.md`](ps-iii.md) Q3 原写「原样转发时，任意 `P` 都被继承」，强于 `exact_inherits`。`exact_inherits` 需要域内同时有满足与不满足策略的输入（`D x0`、`P x0`、`D x1`、`¬P x1`）。改为：原样转发时任意相同策略均得到保持；当输入域内同时存在满足和不满足该策略的输入时，可以进一步证明该保证属于策略继承。
- **PS-F24：** `http_chain_integrity` 的前提不止 `RwOk`、`RwPres`。`HopCertified r` 包含该跳读方忠实 `faithful (r_be r)`，末端读方还需要 `faithful be`。`ps-iii.md` 的以下位置已补上读方忠实前提：
  - 第 2 节 PS-III-B 行；
  - 第 3 节矩阵的「HTTP 视图链」行；
  - Q2 的精确前提；
  - 第 5 节 K03；
  - 第 8 节第 2 条。

  入口片段中的同一句也已改。Q2 的结论同时写明 Host 结论的两种末端：
  - `host_policy_hfwd` 的末端是 RFC 参考读方 `fbe_spec`，链由 Host 原样转发中继组成，策略只以 `Q ∘ map sq` 的形式出现；
  - `host_ngx_preserve`、`host_ngx_establish` 的末端是 nginx 函数模型读方 `fbe_ngx`，策略直接作用于读到的 Host 值。

  两组结论不互相推出。这些修改只涉及 `ps-iii.md` 的说明文字，冻结清单（`ps-iii-freeze.txt`）不变。

## PS101 已有定理盘点

只列与比较相关的定理，按原文写出前提。「层」指下面 PS102 的证据层。

### HTTP/1.1

| 定理 | 陈述（精确前提） | 层 |
| --- | --- | --- |
| `Main.spec_accept` | `spec p x = OAccept r rest close → Req p x r rest close` | S1–S2 |
| `Main.spec_complete` | `Req p x r rest close → ∃ r' close', spec p x = OAccept r' rest close' ∧ req_sim r r'` | S1–S2 |
| `Ambiguity.req_unique` | 对任意两个 profile `p q`：`Req p x r1 rest1 c1 → Req q x r2 rest2 c2 → req_sim r1 r2 ∧ rest1 = rest2`。close 标志不在结论内 | S2 |
| `PSH1.ps1_conditional_framing`、`PSH1Conform.h1_intrinsic_framing` | 读法各自被某个 RFC profile 覆盖（或符合 `Allowed`）的两个读方，共同接受时边界相同 | S2 |
| `DAMux.evsafe_msafe` | `DTags E → DRecv E → (EvSafe E ↔ MSafe (emb E))`：在标签可区分、接收形状正确时，位置身份是多路复用身份的保守特例；`mux_safe_not_positional`、`positional_safe_not_mux` 表明去掉前提后两者互不蕴含 | S3 |
| `PSH1Chain.http_chain_integrity` | `Forall HopCertified chain → Forall InterfaceOK chain → faithful be → Integ qw_ok ViewEq (run_http chain be fuel)` | S4；实例为 S5 |

### HTTP/2

| 定理 | 陈述（精确前提） | 层 |
| --- | --- | --- |
| `H2Msg.accept_profile_free` | `accept p1 fs data tr = Some q1 → accept p2 fs data tr = Some q2 → q1 = q2`，对任意两个 profile | S2 |
| `H2Msg.accept_monotone` | `mp_le p q = true → accept q fs data tr = Some r → accept p fs data tr = Some r` | S2 |
| `H2Msg.accept_cl_consistent` | `accept p fs data tr = Some r → cl_consistent (q_fields r) data = true` | S2 |
| `H2Msg.accepted_http_path_nonempty` | 接受且 scheme 为 http(s) 时 `:path` 非空 | S2 |
| `DAMuxH23.h2_msafe_nodup` | `Routed step view →`（每个流的初态为 `sin0`）`→ Committed init step view fr cms → (MSafe (h2hist fr cms) ↔ NoDup (map fst cms))` | S3 |
| `DAMuxH23.h2_chain_msafe` | `HReach … S →` 存在提交序列 `cms`，`map fst cms = h_cm S` 且 `MSafe` | S5（nginx 函数模型） |
| `SDGenericH2.h2_si` | `Committed fr cms → StructIntegrity (h2_w fr) (h2_r fr cms)`（节内前提：路由的读方） | S3 |
| `DowngradeAgree.from_data_reads_one` | `tp_body t = BfClFromData → h1_ok t q = true → ∃ r, spec b (serialize t q ++ y) = OAccept r y (…) ∧ req_sim (h1_req t q) r` | S4（翻译模型） |

### HTTP/3

| 定理 | 陈述（精确前提） | 层 |
| --- | --- | --- |
| `H3Msg.h3_accept_refines_h2` | `h3_accept p fs data tr = Some q → accept p fs data tr = Some q` | S2 |
| `H3Msg.h3_accept_profile_free` | 两个 profile 都接受时请求相同 | S2 |
| `H3Msg.h3_mp_ok_forces_host_check`、`h3_strictly_stronger_at_host` | 符合 RFC 9114 的 profile 必须检查 Host；存在符合 RFC 9113 最严级别但不符合 RFC 9114 的 profile | S1–S2 |
| `H3Msg.h3_second_request_never_accepted` | `h3_frames reject x = HOk fs →` 第二个 HEADERS 载荷解码后含伪首部字段时 `→ h3_read reject dec p ended x = None` | S3 |
| `DAMuxH23.h3_msafe_nodup`、`h3_chain_msafe` | `StructIntegrity (h3_w evs) (h3_r cms) → (MSafe ↔ NoDup (map fst cms))`；`J3T … → MSafe (h3hist …)` | S3；S5 |
| `DAH3Obs.produced_seen`、`seen_not_produced` | 「产生字节的流」包含于「看到的流」，反之不成立 | S3 |

盘点结论：

- HTTP/2 与 HTTP/3 共用同一个消息层（`H2Msg.accept`），HTTP/3 只多一道拒绝。所以两者在 S2 上直接可比。
- HTTP/1.1 的读方输入是连接上的字节，HTTP/2、HTTP/3 的消息层输入是已分好的字段段与 DATA 载荷。两者没有相同的输入，S2 上的「同一输入两读方一致」只能各自陈述。跨协议的联系要经过翻译（`from_data_reads_one`），那是 S4 的翻译模型，不是协议本身的性质。
- 身份（谁的请求）在三种协议上都有 S3 结果，统一到 DA 的 `MSafe`。HTTP/1.1 的位置身份与多路复用身份只在 `DTags ∧ DRecv` 下相通。

## PS102 性质分类

`PSCross.pclass` 定义五类性质：

| 类 | 含义 | 本阶段的形式 |
| --- | --- | --- |
| `CLength` 长度一致 | 声明的长度与实际内容一致 | `AllAcc rd (fun i q => cl_consistent …)` |
| `CBoundary` 边界完整 | 消息在哪里结束，各读方一致 | HTTP/1.1：`CoAgree h1_read pos_h1` |
| `CIdentity` 身份唯一 | 每条消息归属唯一，不被重复提交 | DA 的 `MSafe`（本阶段只引用） |
| `CSemantic` 语义完整 | 接受的消息内容，各读方一致 | `CoAgree rd o`，`CrossAgree rd1 rd2 o1 o2` |
| `CDelivery` 送达 | 分三层（PS-F26）：消息接受（存在被接受的输入，或给定输入被接受）、实际交付（连接执行中交给应用）、执行活性 | 本阶段只有消息接受：`NonEmpty rd`；单个输入上的接受 |

证据层 `layer` 为 S1–S6：

- S1：规范消息结构；
- S2：单协议消息模型；
- S3：连接与执行语义；
- S4：多组件组合；
- S5：实现函数模型；
- S6：源码精化与部署。

判定 `verdict` 为 `VProved l`、`VUnknown`、`VOutOfScope`、`VIncomparable`、`VUnrepresentable`。`guarantee` 记录协议、性质类、前提、结论与证据层；`Holds g := g_premise g → g_concl g` 只是充分条件，不表示必要性。

读方族 `rd : P → I → option M`（profile、输入、接受的消息）上的通用关系：

- `CoAgree rd o`：任意两个 profile 接受同一输入时，观察 `o` 相同。
- `CrossAgree rd1 rd2 o1 o2`：两个读方族之间的同一陈述。
- `AllAcc rd S`：每个被接受的消息都满足 `S`。这是全称性质。
- `NonEmpty rd`：存在被接受的输入。这是存在性质。
- `Sub rd' rd`：`rd'` 接受的都被 `rd` 以相同结果接受。

通用定理：

- `coagree_map`：一致的观察经任何函数后仍一致。
- `sub_coagree`、`sub_allacc`：子集读方继承全称性质。
- `sub_nonempty`：非空性沿相反方向传递。
- `sub_cross`：子集读方与原读方之间跨读方一致。

所以「接受集合更小」不是一个统一的安全序。接受集合缩小时，已证的全称性质可以沿包含关系迁移，但这不说明每项全称性质都严格改善；给定输入的接受反向迁移，其逆命题一般不成立（PS110，PS-F26）。

## PS103 共同观察

共同观察取 `PSH1Chain.view`（方法、目标、内容），不新定义类型：

- `cobs_h1 (r, rest, c) := (req_method r, req_target r, req_body r)`；
- `cobs_h2 q := (q_method q, q_path q, q_body q)`，HTTP/3 用同一个函数。

PS-III 的视图链定理就是在这个观察上陈述的，所以 PS-III 的 HTTP/1.1 结论可以直接放进矩阵的 HTTP/1.1 一侧。

可比性限制：HTTP/2、HTTP/3 的目标是 `:path`（origin 形式）。翻译到 HTTP/1.1 时目标是 `H2Trans.target t q`，绝对形式下前面带 scheme 与 authority，原始字节不同。`downgrade_cobs` 写明：只在 `target t q = q_path q` 时两侧观察相等。

## PS104 协议专有观察

| 观察 | 协议 | 定义 |
| --- | --- | --- |
| 连接位置 | HTTP/1.1 | `pos_h1`：读出请求后连接上剩余的字节 |
| 关闭标志 | HTTP/1.1 | `close_h1` |
| 流标识 | HTTP/2、HTTP/3 | `sobs := nat × h2req`（流 id 与消息） |
| `:authority`、`:scheme` 与字段 | HTTP/2、HTTP/3 | `q_authority`、`q_scheme`、`q_fields` |
| 协议状态 | 三者 | 沿用 ES/DA 的状态（`H2State`、`DAH3Obs` 的 seen/produced/committed），本阶段不重新定义 |

身份的跨协议语义沿用 DA：HTTP/1.1 的位置历史经 `DAMux.emb` 嵌入多路复用历史，HTTP/2、HTTP/3 的执行由 `DAMuxH23` 读作多路复用历史。

## PS105 连接 HTTP/1.1

`h1_read p x` 把 `Exec.spec p x` 的 `OAccept r rest c` 读作 `Some (r, rest, c)`。

- `h1_read_req`：`h1_read` 接受时满足关系规范 `Req`（经 `Main.spec_accept`）。
- `h1_cobs_coagree : CoAgree h1_read cobs_h1`：任意两个 profile 接受同一字节串时，方法、目标、内容相同（`req_unique` 的 `req_sim`）。
- `h1_pos_coagree : CoAgree h1_read pos_h1`：剩余字节相同，即边界相同（`req_unique` 的第二个合取项）。

close 标志与字段只在 `fs_sim` 意义下一致，均不在这两个结论内。

## PS106 连接 HTTP/2

`h2_read p (fs, data, tr) := accept p fs data tr`。

- `h2_id_coagree : CoAgree h2_read (fun q => q)`：接受的请求本身相同，严格强于共同观察一致（`accept_profile_free`）。
- `h2_cobs_coagree`：共同观察一致（`coagree_map` 的推论）。
- `h2_length`：每个被接受的请求，其 content-length 与 DATA 载荷总长一致（`accept_cl_consistent`）。
- `h2_monotone`：更严格的 profile 只拒绝更多（`accept_monotone`）。

## PS107 连接 HTTP/3

`h3_read p (fs, data, tr) := h3_accept p fs data tr`。

- `h3_sub_h2 : Sub h3_read h2_read`（`h3_accept_refines_h2`）。
- `h3_id_coagree`、`h3_length`：都由 `sub_coagree`、`sub_allacc` 从 HTTP/2 得到，不重新证明。
- `h3_monotone`：`h3_authority_ok` 不读 profile，所以 HTTP/2 的 profile 序原样传到 HTTP/3。
- `h3_h2_cross : CrossAgree h3_read h2_read id id`：HTTP/3 读方与 HTTP/2 读方，在任意两个 profile 下接受同一消息输入时，得到相同请求。

`downgrade_cobs`：在 `tp_body t = BfClFromData`、`h1_ok t q = true` 下，HTTP/1.1 读方（任意 profile `b`）读 `serialize t q ++ y` 恰好读出一个请求，剩余字节为 `y`，共同观察为 `(q_method q, target t q, q_body q)`；若 `target t q = q_path q`，则与 `cobs_h2 q` 相等。这是翻译模型（S4）上的结论，不是 HTTP/2 与 HTTP/1.1 协议本身的比较。翻译正确性留给 PS-IV-D。

## PS108 观察适切性审计

可表达的部分：`factor_expressible` 表明，任何可写成「共同观察的函数」的性质，在任意可实现行为集合上都能在共同观察上精确表达（PS-II-C 的 `Expressible`，经 `PSRealize.expressible_iff`）。语义完整与 HTTP/1.1 视图链的结论都属于这一类。

不可表达的部分。可实现行为取「某个 profile 的读方接受的消息」（`RealH1`、`RealH2`、`RealS`）。`RealS u := RealH2 (snd u)` 只约束消息部分可被 HTTP/2 消息模型接受，没有约束流 id 与消息在具体连接执行中的关系（PS-F25）：它是消息可接受性约束，不是连接级可实现性。下列见证都是 `UnrepW`，于是由 `PSRealize.unrepw_not_expressible` 在共同观察上不可表达：

| 性质 | 定理 | 见证 |
| --- | --- | --- |
| HTTP/1.1 连接位置（剩余字节为空） | `h1_boundary_unrep` | 同一请求后面没有字节与多一个字节，共同观察相同 |
| HTTP/2 流标识 | `h2_stream_unrep` | 同一请求在流 1 与流 3 上。载体是流 id 与可接受消息自由组合的扩展载体（PS-F25）；这两个组合在真实 HTTP/2 连接中是否可达，是 PS-IV-C 的外部义务 |
| HTTP/2 `:authority` | `h2_authority_unrep` | `:authority` 为 `a` 与 `b`，方法、路径、内容相同 |

结论：边界与身份需要比共同观察更细的观察。在共同三元组上这两类判为 `UNREPRESENTABLE`。这不等于它们不能跨协议比较（PS-F27）：边界完整、身份唯一可以在 SD、DA 已有的共同载体上重新表达（例如 DA 的 `MSafe`）。本阶段只说：在当前选定的观察与位置表示（HTTP/1.1 的剩余字节、HTTP/2 的流 id）下，两组形式命题没有对齐的比较关系，判为 `INCOMPARABLE`；在 SD/DA 载体上的比较为 `UNKNOWN`。Host/authority 性质同 PS-III-C1 的结论一样需要字段级观察。

## PS109 非空正面实例

| 定理 | 实例 |
| --- | --- |
| `h1_get_ok` | `Spec.strict` 读 `GET / HTTP/1.1`、`Host: a`、空行，共同观察 `(GET, /, ε)`，无剩余字节 |
| `h2_get_ok` | `p_strict` 接受 `H2Msg.fl_get`，共同观察 `(GET, /, ε)` |
| `h3_mp_ok_strict`、`h3_get_ok` | `p_strict` 符合 RFC 9114 的 profile 条件；`h3_accept p_strict fl_get` 接受，共同观察相同 |
| `common_instance` | 三个读方族均非空，在这三个输入上共同观察一致 |

`common_instance` 只是一个实例。三个输入是分别选的，不是互相翻译得到的，所以它不构成翻译定理。

## PS110 第一张跨协议保证矩阵

单元格格式：判定（证据层）＋定理。全部是充分条件；「—」表示本阶段未研究，归入后续阶段。

| 性质 | HTTP/1.1 | HTTP/2 | HTTP/3 | 跨协议比较 |
| --- | --- | --- | --- | --- |
| 长度一致 | `INCOMPARABLE`：HTTP/1.1 的长度字段决定分帧，没有独立于分帧的「声明长度与内容一致」检查；分帧一致见边界行 | 已证（S2）：`h2_length` | 已证（S2）：`h3_length`（由 HTTP/2 继承） | HTTP/2 与 HTTP/3 可比，结论相同；与 HTTP/1.1 不可比 |
| 边界完整 | 已证（S2）：`h1_pos_coagree`，任意两个 profile；`PSH1`、`PSH1Conform` 的覆盖版本；PS-III 视图链（S4，前提含各跳与末端读方忠实，PS-F24） | 消息层输入已分帧，S2 上没有这个性质；帧层边界 `UNKNOWN`，归入 PS-IV-B | S3：`h3_second_request_never_accepted`（一个请求流只接受一个请求）；其余 `UNKNOWN`，归入 PS-IV-B | 共同观察上 `UNREPRESENTABLE`（`h1_boundary_unrep`）；在当前观察与位置表示（剩余字节对帧序列）下 `INCOMPARABLE`；在 SD/DA 共同载体上 `UNKNOWN`（PS-F27） |
| 身份唯一 | S3：`DAMux.evsafe_msafe`（前提 `DTags`、`DRecv`） | S3：`h2_msafe_nodup`；S5：`h2_chain_msafe`（nginx 函数模型） | S3：`h3_msafe_nodup`；S5：`h3_chain_msafe` | 共同观察上 `UNREPRESENTABLE`（`h2_stream_unrep`，扩展载体，PS-F25）；在 DA 的 `MSafe` 上可比，HTTP/1.1 只在 `DTags ∧ DRecv` 下可比；归入 PS-IV-C |
| 语义完整 | 已证（S2）：`h1_cobs_coagree`（共同观察一致；字段只到 `fs_sim`） | 已证（S2）：`h2_id_coagree`（整个请求相同） | 已证（S2）：`h3_id_coagree`；`h3_h2_cross` | 在共同观察上可比，三者都一致。HTTP/2、HTTP/3 的结论更细（整个请求），这是观察更细，不是协议更安全。HTTP/1.1 与 HTTP/2 之间只经翻译（`downgrade_cobs`，S4，需要 `target t q = q_path q`），归入 PS-IV-D |
| 送达：消息接受 | 非空（S2）：`h1_get_ok` | 非空（S2）：`h2_get_ok` | 非空（S2）：`h3_get_ok` | `h3_not_above_h2_delivery`：同一个符合 RFC 9114 的 profile（`p_strict`）、同一输入（`:authority a:80`、`host a`），HTTP/2 接受、HTTP/3 拒绝。这只是给定输入上的接受差异（PS-F26） |
| 送达：实际交付 | `UNKNOWN` | `UNKNOWN` | `UNKNOWN` | 连接执行中消息是否交付给应用，本阶段未研究 |
| 送达：执行活性 | `UNKNOWN` | `UNKNOWN` | `UNKNOWN` | PS-Open-16 |

无协议顺序（PS-F26）。在当前共同消息载体（`h2_in`）与当前 profile 模型上，HTTP/3 的接受集合严格包含于 HTTP/2 的接受集合（`h3_sub_h2` 与 `h3_not_above_h2_delivery`）。相应的全称性质可以由 HTTP/2 向 HTTP/3 迁移（`sub_allacc`、`sub_coagree`）；给定输入的接受保证可以反向迁移（`sub_nonempty`），其逆命题一般不成立。由此不能推导协议整体安全性或活性的排序，也不说明每项全称性质都严格改善。

证据层的分离：

- 矩阵中 S2 的结论都是 RFC 级消息模型上的性质。
- S5 的结论（`h2_chain_msafe`、`h3_chain_msafe`、PS-III 的 nginx/HAProxy 实例）只针对具体实现的函数模型。
- 两类结论不在同一单元格中比较。
- S6（源码精化与部署）在本阶段不出现。

后续阶段：

- PS-IV-B：长度与边界唯一性在帧层的陈述。
- PS-IV-C：多路复用、身份与完整性。
- PS-IV-D：经验证的协议翻译，把 `downgrade_cobs` 推广到其他目标形式与其他分帧方式。
- PS-IV-E：K13–K15。

本阶段的结论都是模型内的定理与见证。它们不是攻击，不针对任何真实部署。
