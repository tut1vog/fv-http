# 实现 profile 设计（M3 前的设计稿）

设计文档：<https://claude.ai/artifact/BLgUZwAwQkJxDWzUnrnhD5>

本文定义 profile 怎么写：Profile 不再是一个固定的布尔记录，而是对一份**开放的、带类型的决策点目录**的取值。每个决策点由（协议版本、报文位置、决策种类）索引，取值类型由 RFC 给出；实现的偏差写成在某个决策点上把取值类型扩展出 RFC 之外。

## 总体结构

| 部分 | 是什么 | Rocq 中的形态 |
| --- | --- | --- |
| RFC 语义 | 按 RFC 写的非确定关系，自由点是合法的「未定义行为」 | `Allowed_v : wire_v -> outcome -> Prop`，每个版本一个，共享抽象报文 |
| 决策点目录 | RFC 留下的每个自由点，按位置拆开 | `Point : Type`（归纳类型），`RfcChoice : Point -> Type` |
| Profile | 对每个决策点选定一种行为，RFC 内或 RFC 外 | `Profile := forall k, Choice k`，`Choice k := RfcChoice k + Dev k` |
| 查询 | 两个 profile 组合是否在同一段输入上切出不同的报文 | `Agree`、`TransAgree`，以及 RFC 层的 `Ambiguous` |

关键性质：`Allowed` 是所有 RFC 内 profile 的并，`Allowed = ⋃ p ∈ RfcProfile, Sem p`。这条等式（现在的 `spec_sound` 加上反方向的完备性）把「对 profile 提问」和「对 RFC 提问」连起来：只用 RFC 内取值的 profile 上找到的分帧分歧，就是 RFC 本身的歧义。

## 跨版本分层

三个版本共用一个抽象报文，只在「线上格式如何切成报文」这一层各写一份；代理的 H2/H3 到 H1 转换单独作为一层。这样决策点目录可以随版本增长，而查询和定理的形状不变。

| 层 | 内容 | H1（RFC 9112） | H2（RFC 9113） | H3（RFC 9114） |
| --- | --- | --- | --- | --- |
| W 线上分帧 | 字节或帧序列切成「报文单元」 | 字节流按行和长度切分 | 帧头 9 字节，按流号分组 | QUIC 流，帧为变长整数前缀 |
| F 字段编码 | 字段节的编码与解码 | 文本 field-line | HPACK（RFC 7541） | QPACK（RFC 9204） |
| M 抽象报文 | 控制数据、字段、内容、trailer、完整性 | 共用（RFC 9110） | 共用 | 共用 |
| T 翻译 | 代理把收到的报文再序列化给后端 | 恒等或重新序列化 | 按 RFC 9113 §8.2–8.3 转为 H1 | 按 RFC 9114 §4 转为 H1 |

- **抽象报文 `msg`** 是 RFC 9110 的语义对象：方法、目标（scheme、authority、path）、字段列表、内容、trailer，以及一个「分帧来源」标记（由 CL、chunked、帧长度还是连接关闭决定长度）。分帧来源进入报文，是因为 RFC 9110 §8.6 和 RFC 9113 §8.1.1 都要求 CL 与实际长度一致，偏差常在这里出现。
- **H1 的分帧和语法纠缠在一起**（行结束、obs-fold、chunk 行都决定边界），所以 H1 的决策点大多影响边界。H2/H3 的帧长度由二进制前缀决定，版本内几乎没有边界歧义；它们的决策点主要落在 F 层（字段里能否出现 CR、LF、NUL、大写字母、连接专用字段）和 T 层。
- **走私在 H2/H3 里的形态是翻译不一致**：前端按 H2 规则接受了一个报文，再序列化为 H1，后端切出的报文序列不是原来那一个。所以 H2/H3 的查询是 W+F+T 组合之后再接 H1 的 W 层，不需要另一套查询。
- **响应方向**（M5）同样落在这个结构里：响应的 W 层依赖请求方法和状态码，作为 W 层的额外输入。

## Profile schema：决策点目录

决策点目录是一个随 RFC 覆盖面增长的归纳类型，每个构造子是「某版本、某位置、某种决策」，并带上 RFC 条款；每个决策点的 RFC 取值类型各自定义，不再强求是布尔。

```coq
Inductive Pos := StartLine | FieldSec | TrailerSec | ChunkLine | ...
Inductive Point :=
| LineEnd (pos : Pos)            (* RFC 9112 §2.2：裸 LF *)
| ObsFold (pos : Pos)            (* RFC 9112 §5.2 *)
| FieldCtl (pos : Pos)           (* RFC 9110 §5.5：保留 VT 等 CTL *)
| TeWithCl | ClList | TeInH10 | UnknownCoding
| H2FieldChars                   (* RFC 9113 §8.2.1 *)
| H2ToH1 (k : TransPoint)        (* RFC 9113 §8.3 *)
| ...

Definition RfcChoice (k : Point) : Type :=
  match k with
  | LineEnd StartLine | LineEnd FieldSec | LineEnd TrailerSec => bool  (* MAY *)
  | LineEnd ChunkLine => unit         (* RFC 不给自由度 *)
  | ObsFold _ => ObsFoldChoice        (* Reject400 | ReplaceSP (n : nat) *)
  | ...
  end.
```

- **按位置拆分**：`LineEnd StartLine`、`LineEnd FieldSec`、`LineEnd TrailerSec` 是三个独立的决策点。nginx 在这三处的选择不同，这在新 schema 里直接就是三个不同的取值。
- **RFC 不给自由度的位置也进入目录**，取值类型是 `unit`。这样偏差可以挂在任何位置上，而不只是挂在 RFC 自由点上。
- **决策点带上「影响面」标注**：影响边界（framing）、只影响报文内容（semantic）、两者都不影响。查询只需要关心前两类，这是 H2/H3 加进来后查询规模仍可控的原因之一。
- **向后兼容**：现在的 9 个开关都能映射成新目录中的决策点，`strict` 和 `lenient` 分别是每个点取最严和取最宽的 profile。现有定理改写为对新 profile 的陈述，证明结构不变。
- **对 Lean 副本**：`RfcChoice` 是一个对有限构造子的 match，Lean 中写法相同，不引入复杂的依赖类型。

## 偏差：对 Allowed 的局部改写

每个决策点的取值类型是「RFC 取值 + 偏差」，偏差从该点自己的偏差词汇里选，词汇不够用时退回到一个不透明的关系；语义 `Sem p` 在每个点上解释所选取值，所以 RFC 内的 profile 和带偏差的 profile 用同一个语义、同一套查询。

```coq
Inductive Choice (k : Point) :=
| Rfc (c : RfcChoice k)            (* RFC 允许的选择 *)
| Dev (d : DevVocab k)             (* 结构化偏差：可搜索，可证明 *)
| Opaque (R : OpaqueRel k).        (* 不透明偏差：只能证明 *)

Definition Profile := forall k : Point, Choice k.
Definition RfcProfile (p : Profile) := forall k, exists c, p k = Rfc c.
```

**偏差词汇是按点设计的有限语法，而不是一个全局的有限枚举。** 例如 `LineEnd pos` 的偏差词汇是「接受的行结束字节模式集合」（如 CR CR LF），`ChunkLine` 的偏差词汇是「chunk-size 之后跳过哪一类字节直到 CR」，`Target` 的偏差词汇是「额外接受的字节类」。每个词汇都是字节类、字节模式或小的有限选项，在任意长度的输入上仍然有意义，不需要随着输入变大而变大。

现在已知的 nginx 行为在新 schema 中的位置：

| 行为 | 决策点 | 取值 | 说明 |
| --- | --- | --- | --- |
| 请求行、头部接受裸 LF，trailer 结尾不接受 | `LineEnd StartLine` / `FieldSec` / `TrailerSec` | `Rfc true` / `Rfc true` / `Rfc false` | 按位置拆开后全是 RFC 内选择 |
| 字段值接受 NUL、CR、LF 以外的任何字节（含 VT 等 CTL） | `FieldSec` | `Dev value_ctl` | RFC 外，已由精化证明确认（见「nginx 头部行的精化」） |
| 名字含 `-`、数字、字母以外的字节时丢弃整行 | `FieldSec` | `Dev ignore_bad_names` | 名字是 token 时属于 RFC 的「忽略不认识的字段」，不是 token 时 RFC 外 |
| 字段行以 CR CR … LF 结尾 | `FieldSec` | `Dev cr_run` | RFC 外；空行仍只接受 CRLF 或 LF |
| 值两端只去掉 SP，HTAB 留在值里 | `FieldSec` | `Dev trim_sp_only` | RFC 外，只影响内容 |
| chunk-size 后的扩展部分跳到 CR 为止 | `ChunkLine` | `Dev (SkipUntilCR cls)` | RFC 外，影响边界 |
| request-target 接受 0x80–0xFF | `Target` | `Dev (ExtraBytes 0x80–0xFF)` | RFC 外，只影响内容 |

**每条偏差带三类证据**：实现中的源码位置；精化证明中失败、并由这条偏差关闭的那个局部证明目标（下一节）；一个由偏差语义计算出的最小见证输入，用于复现。前两类是形式化证据，第三类只用于在真实实现上复现确认。

## 从实现中形式化地找出偏差

偏差由精化证明的失败目标给出：把实现的函数模型按决策点分解，逐点对照规范证明局部模拟，证不过的地方就是偏差，记入 profile 后再证；最后的全局定理 `impl = Sem p_impl` 同时说明 profile 是完整的。差分测试只在最后用来在真实程序上复现。

1. **函数模型来自代码本身。** C 实现（nginx、picohttpparser）用 VST 证明代码满足一个 Rocq 函数模型；Rust 实现（httparse）用 Aeneas 翻译出 Lean 函数模型。偏差是在函数模型与规范之间找的，函数模型与代码之间由 VST 或 Aeneas 的证明保证一致。
2. **按决策点分解。** 规范 `Sem p` 本身就是按位置组合的：请求行、字段节、chunk 行、trailer 各有一个解释函数。实现的函数模型也按同样的阶段切开（nginx 中对应 `ngx_http_parse_request_line`、`ngx_http_parse_header_line`、`ngx_http_parse_chunked` 等状态机）。每个阶段对应一条局部模拟引理，引理中出现的正是该阶段所涉及的决策点。
3. **状态机层面的对照是有限的。** 这些解析器都是「状态 × 字节类」上的有限状态机。规范在每个阶段也编译成同样形状的转移关系。于是局部模拟引理可以化为对所有（状态，字节类）对的有限检查，Rocq 可以用 `vm_compute` 算出全部不一致的转移。这不是采样，而是穷尽的：它给出该阶段**全部**不符合规范的转移。
4. **残差归类为偏差。** 每组不一致的转移归入对应决策点的偏差词汇（例如 nginx chunk 状态机里「扩展部分遇到任意字节都留在原状态直到 CR」就是 `ChunkLine` 上的 `SkipUntilCR`）。词汇表达不了的，先记为 `Opaque`，并标记该点只能证明、不能搜索。
5. **计数部分单独证明。** Content-Length、chunk-size 的十进制或十六进制累加、溢出检查不是有限状态的，这部分用普通的归纳证明，不做枚举。实现中的上限（比如 nginx 拒绝超过 `NGX_MAX_OFF_T_VALUE` 的长度）记为实现上限参数，不是偏差（对应 `traceability.md` 已知近似第 6 条）。
6. **全局定理即完整性。** 所有局部引理在 `p_impl` 下成立后，组合得到 `forall x, impl x = Sem p_impl x`。它说明 profile 记录了实现的全部行为：没有未登记的偏差。

这一流程中唯一的人工步骤是第 2 步的阶段对应（规范的哪一段对应实现的哪一个函数），它是证明结构的一部分，不影响结论的可信度。

## 查询：分帧一致、翻译一致与 RFC 层歧义

所有查询都是关于连接级报文序列的 Rocq 命题，对 RFC 内 profile 和带偏差的 profile 写法完全相同；区别只在于反例落在 RFC 内（RFC 的漏洞）还是要用到偏差（实现的漏洞）。

```coq
(* 连接上依次切出的报文，以拒绝、关闭或等待结束 *)
stream : Profile -> bytes -> list msg * stop

(* 两边切出的报文相同；或一边是另一边的前缀并在此处停止（安全的提前停止） *)
Definition Agree (p q : Profile) := forall x, compatible (stream p x) (stream q x).

(* 前端 f 接受的报文经翻译 t 后，后端 b 切出的恰好是同一序列 *)
Definition TransAgree (f : Profile) (t : Trans) (b : Profile) :=
  forall w ms, front f w = ms -> compatible (ms, _) (stream b (serialize t ms)).

(* RFC 层：两个 RFC 内 profile 对同一输入切出不同边界 *)
Definition Ambiguous (x : bytes) := exists p q,
  RfcProfile p /\ RfcProfile q /\ ~ compatible (stream p x) (stream q x).
```

- **H1 直连代理**是 `Agree`：前端原样转发它切出的字节时，前端和后端看的是同一个字节流。
- **重新序列化的代理和 H2/H3 降级**是 `TransAgree`：翻译 `t` 本身也是 profile 的一部分（T 层的决策点，例如 RFC 9113 §8.2.2 要求删除连接专用字段、§8.1.1 要求 CL 与 DATA 总长一致），翻译的偏差同样写进去。
- **RFC 层的结论**写成一条分解定理：只要两个 RFC 内 profile 在所有标为「影响边界」的决策点上取值相同，就有 `Agree p q`；对每一个影响边界的 RFC 决策点，再给出一个 `Ambiguous` 的见证。两者合起来，就是对「RFC 在哪里留下了分帧歧义」的完整刻画。
- **无走私定理的一般形式**：对 `Allowed` 而言，`Agree` 不对所有 profile 成立；定理陈述的是使它成立的 profile 组合的充要条件。具体部署（如 nginx 前端加某后端）就是这个条件的一个实例检查。
- **其他查询**照同样方式写成 profile 上的命题，例如「哪些决策点上的哪种取值组合会使 `Agree` 失败」，或「给定前端 profile，后端在哪些点上必须更严格」。

## 能搜索的与只能证明的

「有限且可枚举的 schema」扩展到完整 HTTP/1.1 和 H2/H3 后确实不成立，所以搜索不再是「枚举所有 profile」，而是「在固定了其余点之后枚举几个点」；这两件事要分开说清楚。

搜索站得住的关键是一条**局部性引理**：一次分帧分歧只用得上少数几个决策点。它让搜索只针对一个小的点集 K：固定 K 之外的所有点取相同值，枚举 K 上的取值组合，在这个切片里找反例或证无反例。搜索返回的「没找到」只是该切片内的结论，不是全局定理。

| 问题 | 怎么做 | 得到什么 |
| --- | --- | --- |
| 固定两个 profile，有无分帧分歧 | 对有界长度的输入穷尽或 SMT | 找到反例，或「该长度内没有」 |
| 固定其余点，枚举一个小点集 K | 对 K 上的有限取值组合逐个跑上行 | 该切片内的全部危险组合 |
| 任意长度、任意 profile | 只能在 Rocq 里证 | 无走私定理（带充要条件） |
| 带 `Opaque` 偏差的 profile | 只能证明 | 该实现的专用定理 |
| H2/H3 的字段编码（HPACK/QPACK） | 解码器单独证明，不进入搜索 | 解码正确性，供上层引用 |

诚实的两条限制：

- **局部性引理本身要证。** 它是这整套设计里最重的一个证明，也是最可能不成立的一个：如果某些决策点会联动（比如行结束的选择影响 obs-fold 的解释），点集 K 就会变大。它的用处要等偏差进入 schema 之后才体现出来，因为 `req_unique` 已经说明当前片段里没有 RFC 层反例可搜。
- **H2/H3 的 W 层没有字节级歧义，但 T 层的搜索空间不小。** 从 H2 的字段列表到 H1 字节流的翻译涉及字段名、字段值、伪头、CL 一致性等多个决策点，这里的搜索要靠对抽象报文（而不是字节流）做穷尽，可行性要到 H2 那一步才知道。

## 已经证明的部分（M3 第 1、2 步）

决策点按位置拆分已经落地，完备性按上面的第 2 步证了，结论比预期的强也比预期的窄，两边都要说清楚。

| 结果 | Rocq | 含义 |
| --- | --- | --- |
| 目录与记录互转 | `Catalogue.view_build`、`build_view`、`view_inj` | `Profile` 记录与带类型的决策点目录是同一份数据；证明和抽取继续用记录，查询和后续版本扩展目录 |
| 逐点序 | `Catalogue.profile_le_pointwise` | `profile_le` 等价于目录上的逐点序，`Mono.v` 的单调性就是沿这个序 |
| 接受分支完备 | `Ambiguity.allowed_accept_iff` | `Allowed x (OAccept …) ↔ ∃ p, RfcProfile p ∧ Req p x …`，即 `spec_sound` 的反方向 |
| 边界唯一 | `Ambiguity.req_unique`、`no_rfc_framing_ambiguity` | 同一段输入上，任何两个 profile 接受时剩余字节相同，请求在 SP 串等价（`SpRun.req_sim`）下相同 |
| 拒绝分支不完备 | `Ambiguity.allowed_reject_not_complete` | `Allowed [LF] (OReject 431)` 成立（上限类状态码与输入无关），但没有 profile 产生 431；403 已不被允许（`reject_403_not_allowed`） |
| 流级别一致 | `Stream.stream_comparable`、`agree_all` | 一条连接上，任何两个 profile 切出的请求序列可比（其中一个是另一个的前缀）；`Agree` 对所有 profile 对成立 |
| 等待是真的 | `Stream.stream_wait_is_real` | `stream` 报告等待时，确实存在一个输入让 `spec` 等待，不是模型步数用完 |

两条要点：

- **完备性只在接受分支成立。** 拒绝与等待分支上 `Allowed` 严格更宽，原因不是 RFC 覆盖面不够，而是已知近似第 7 条（`ONeedMore` 的活性要求：头部收齐后头部必须有效，见 `Wait.v`；行内死字节与 chunk 内容见 `Dead.v`；头部收齐前的语义检查仍未约束）和第 8 条（与输入无关的上限状态码 413/414/431）。拒绝分支的反例已证；等待分支的反例要运行 `spec`，Rocq 里直接 `vm_compute` 会耗尽内存，所以记在 `docs/differential.md` 作为抽取层证据：对 `GET / HTTP/1.1\nHost: a\n\n`，4096 个 profile 里 1024 个接受、3072 个回 400，没有一个等待。
- **在已形式化的片段里，RFC 没有留下分帧歧义。** `req_unique` 的证明很短：单调性把任意 profile 的接受提升到 `lenient`，`spec_complete` 再把它变成 `spec lenient x` 的值（S1b 之后是「SP 串等价的值」，因为 obs-fold 换成几个 SP 由接收方选），而 `spec` 是函数，所以边界唯一。于是本来计划的「对每个影响边界的决策点给出 `Ambiguous` 见证」在这个片段里**一个也不存在**：12 个决策点上的分歧全部是「一方接受、一方拒绝」，外加 `te_with_cl`、`te_in_http10` 带来的强制关闭。换句话说，这个片段内的走私必须用到 RFC 之外的偏差，不能只用 RFC 允许的选择拼出来。
- 这条结论的边界也要讲明：它只覆盖当前片段，而且是单个请求的层面。代理与响应方向都还没形式化（request-target 与 Host 值已按 RFC 3986 收紧），H2/H3 的翻译层更没有；`Ambiguous` 很可能在扩大范围之后才出现，尤其是在 T 层。流级别的结论已经证了（`Stream.stream_comparable`），但同样只在当前片段内。

## nginx chunk 状态机的精化（M3 第 5 步，第一部分）

按「从实现中形式化地找出偏差」的流程，先做了 nginx 1.31.10 的 `ngx_http_parse_chunked`（请求体路径，`keep_trailers = 0`）。函数模型先手写，VST 证明「C 代码计算这个模型」放到后面。

- **偏差层进入 schema。** `theories/Deviation.v` 给 chunk 行和 trailer 节各一个偏差词汇（`ChunkDev`：`ext_skip`、`trailer_skip`，外加实现上限 `size_limit`），`XChunked dv p` 是带偏差的 `Chunked p`。不选任何偏差时它就是 RFC：`xchunked_rfc_iff`。
- **函数模型。** `theories/NgxChunked.v` 的 `ngx_step` / `ngx_run` 把 C 代码的 13 个状态逐个字节转写过来，chunk-data 状态代表 `ngx_http_request_body.c` 里调用方按 `ctx->size` 拷贝数据。
- **精化。** `ngx_refines`：对任意输入，模型接受（并给出 body 与剩余字节）当且仅当 `XChunked (nginx_dev lim)` 成立，`nginx_dev lim` 选中 `ext_skip`、`trailer_skip`，上限 `lim`。这就是第 6 步说的全局定理：chunk 这一段没有未登记的偏差。
- **偏差确实被用到。** 先尝试对纯规范证精化，失败的局部目标恰好是这两个点，各给出一个最小见证：`ext_skip_needed` 用 `0 \r\n\r\n`（chunk-size 后只有一个空格），`trailer_skip_needed` 用 `0\r\n\x01\r\n\r\n`（trailer 行不是字段行）。nginx 接受它们，而任何 RFC profile 都不接受。
- **与 RFC 接收方的分帧一致。** `nginx_rfc_agree`：只要 RFC 接收方的 trailer 行要求 CRLF（`bare_lf_trailer = false`），nginx 与它都接受时，body 和边界完全相同。nginx 的两条偏差只让它多接受，不会挪动边界。所以 chunk 这一段的走私不能只靠 nginx 自己，还需要另一端也有偏差，并且和 nginx 的偏差不一致（例如另一端在扩展里遇到裸 LF 就结束这一行，而 nginx 在扩展里遇到 LF 直接拒绝）。这类配对就是偏差层上的查询要找的东西。

## nginx 头部行的精化（M3 第 5 步，第二部分）

- **偏差词汇。** `Deviation.v` 给字段节一个偏差记录 `HeaderDev`（`ignore_bad_names`、`cr_run`、`trim_sp_only`，后来加的 `keep_bad_names`、`strip_lone_cr`、`fold_keeps_ws`；原来的 `value_ctl` 在 S1a 移进 RFC 选择 `ctl_fields`），`XFields dv p pos` 逐行读字段节。不选偏差、且 profile 不展开 obs-fold、不吞空白开头的行时，它就是 `Fields`：`xfields_rfc_iff`。
- **函数模型。** `theories/NgxHeaders.v` 把 `ngx_http_parse_header_line` 的 8 个状态和 `ngx_http_process_request_headers` 的循环逐字节转写，按默认配置（`underscores_in_headers off`、`ignore_invalid_headers on`，请求方向没有 IIS 分支）。指针换成它们界定的字节：名字和值倒序累积，值末尾的空格先计数，等确定是值中间的空格再并入。
- **精化。** `ngx_headers_refines`：对允许字段节裸 LF 和 CTL、且不把 NUL 换成 SP 的任意 profile，nginx 读出的字段列表和剩余字节，恰好是 `XFields nginx_hdev` 给出的。
- **两条偏差都被用到。** 最小见证：`a@b: 1`（名字不是 token，nginx 丢掉这一行，RFC profile 全部拒绝），`a:` HTAB `b`（nginx 的值是 HTAB `b`，任何 RFC profile 给出的值都是 `b`）。
- **两条原以为是偏差的行为其实在 RFC 内（S1a）。** `a: \x01`：RFC 9110 §5.5 允许接收方保留 CTL，`ctl_fields = true` 的 profile 读出同样的字段（`ngx_value_ctl_rfc`）。`a: b` 后接 CR CR LF：RFC 9112 §2.2 允许把裸 CR 换成 SP，`bare_cr_fields = true` 的 profile 读出同样的字段（`ngx_cr_run_rfc`）。`cr_run` 仍留在 `HeaderDev` 里，用来精确描述 nginx 的行读法（它拒绝值中间的裸 CR），但不再算偏差。
- **与 RFC 接收方的一致。** `nginx_fields_agree`：只要 RFC 接收方不展开 obs-fold、不吞空白开头的行、不把裸 CR 或 NUL 换成 SP，两边都读完字段节时停在同一个字节；把 HTAB 也去掉后，nginx 的字段就是 RFC 的字段减去 nginx 忽略的名字。被忽略的名字只由 `-`、数字、字母以外的字节区分，`Content-Length`、`Transfer-Encoding` 不在其中，所以分帧用到的字段两边看到的一样。

## nginx 请求行的精化（M3 第 5 步，第三部分）

- **偏差文法。** 请求行这个决策点上，nginx 用自己的文法代替 RFC 9112 §3，所以偏差直接写成文法 `NgxRL`（`theories/NgxReqLine.v`）：方法前任意 CR/LF 字节，方法、一个或多个 SP、target、一个或多个 SP、`HTTP/1.` 加 1 到 3 位次版本号、任意 SP，再接 CRLF 或 LF；或者 `GET`、SP、target、行尾（HTTP/0.9）。target 按 C 代码的状态族分成 origin-form（`/` 加非 CTL 非 SP 字节）、absolute-form（scheme、`://`、主机、可选端口、可选路径或查询），CONNECT 时是 `主机:端口`。
- **函数模型。** `rstep` / `rrun` 把 `ngx_http_parse_request_line` 的状态逐字节转写，包括主机和端口状态之间的贯穿分支。只用于后续 URI 处理的标志位（`complex_uri` 等）不影响接受与否，没有建模。
- **精化。** `ngx_reqline_refines`：模型接受某行（给出方法、target、版本和剩余字节）当且仅当 `NgxRL` 成立。
- **四条偏差都被用到。** 最小见证：`GET /a#b HTTP/1.1`（target 里有 `#`），`GET / HTTP/1.10`（两位次版本号，nginx 读成 1.10），`GET /`（HTTP/0.9），以及 `\r\r\nGET / HTTP/1.1`（方法前的 CR 不构成空行）。nginx 接受它们，任何 profile 的 `ReqLine`（最后一条是 `Head`）都不接受。证明经由最宽松的 profile 和可执行的请求行检查：`ReqLine_mono` 加 `reqline_exec_complete`。
- **对分帧的意义。** 前两条只改变请求行的内容。HTTP/0.9 会改变分帧：nginx 认为这一行之后没有头部，请求到此结束；RFC 接收方拒绝这一行，而另一种偏差实现可能把后面的字节读成头部。方法前的裸 CR 也会让「请求从哪个字节开始」出现分歧。这两条要进偏差查询。

## nginx 整条请求（M3 第 5 步，第四部分）

- **函数模型。** `theories/NgxReq.v` 的 `ngx_req` 把请求行、头部行和 chunk 三段接起来，再按默认配置转写 `ngx_http_process_request_headers` 的头部处理表和 `ngx_http_process_request_header` 的检查：Host 用 `ngx_http_validate_host` 的状态机校验（absolute-form 的主机优先），HTTP/1.1 必须有 Host；Host、Content-Length、Transfer-Encoding、If-Match 等「唯一」头部出现两次时拒绝；Content-Length 用 `ngx_atoof` 解析（溢出或非数字拒绝）；HTTP/1.0 带 TE、TE 不是 `chunked`、TE 与 CL 并存都拒绝；CONNECT 和 TRACE 拒绝；HTTP/0.9 读完请求行即结束并关闭连接。连接是否保持按 nginx 的做法：最后一个 Connection 头部里含子串 `close` 就关，含子串 `keep-alive` 就保持，否则看版本。URI 规范化和缓冲区大小限制没有建模，所以模型接受的是 nginx 所接受集合的超集，分帧结论不受影响。
- **分帧一致。** `ngx_req_agree`：在 `ngx_agree_profile` 所列的 profile 上（不展开 obs-fold、不吞空白开头的行、字段与 chunk 中不把裸 CR 当 SP、不把 NUL 换成 SP、冒号前不容空白、trailer 不收裸 LF），nginx 与 profile 都接受同一输入时，方法、target、body 和剩余字节都相同。`ngx_rl_agree` 是它在请求行上的一步：nginx 的请求行与 RFC 的 `Head` 都成立时，两者给出同样的方法、target、主版本号 1，以及同一段字段。
- **三条新偏差。** 最小见证都已证明：`Connection: close` 后再来一行 `Connection: keep-alive`，nginx 保持连接，而任何 profile 都必须关闭（`ngx_dev_close_keep`，RFC 9112 §9.6）；HTTP/1.0 带 `Connection: x-keep-alive`，nginx 按子串匹配保持连接，任何 profile 都关闭（`ngx_dev_keep_substring`）；`Host: a%zz`，nginx 接受，任何 profile 都拒绝（`ngx_dev_host_pct`，Host 不是合法的 uri-host）。前两条影响连接复用，是请求走私类查询要关注的。
- **还没做的。** `ngx_agree_profile` 排除的那些 profile 选项，要逐个给出见证或证明它们不影响一致；然后把这些结论汇总成一个 nginx 的 H1 profile。

## nginx 读上游响应（反向代理，M3 第 5 步，第五部分）

- **函数模型。** `theories/NgxResp.v` 的 `ngx_resp` 按 proxy 模块的默认配置转写：`ngx_http_parse_status_line` 的状态机（`srun`）；`ngx_http_proxy_process_status_line` 在状态行解析失败时的 HTTP/0.9 回退（把整个响应当作状态 200 的内容，读到上游关闭为止）；`ngx_http_parse_header_line` 在 `allow_underscores` 打开时的上游路径（`urun`：名字不是 token 的行保留，不丢弃；以 `HTTP/` 开头的行跳过，这是给 IIS 重复状态行留的分支）；`ngx_http_upstream_headers_in` 里 Content-Length、Transfer-Encoding、Connection 的处理函数；以及 `ngx_http_proxy_input_filter_init` 的分帧（204、304、HEAD 没有内容；chunked；Content-Length；否则读到关闭）。103 被跳过并重新读状态行，101 切换协议，其余 1xx 按最终响应读。
- **五条偏差。** 都有最小见证并已证明：上游回的根本不是 HTTP（`hello`），nginx 当成 200 转发，任何 RFC 客户端都拒绝（`ngx_resp_dev_09`）；状态码中间的空格被跳过（`HTTP/1.1 2 00`，`ngx_resp_dev_sp_code`）；名字含 `@` 的字段被保留（`ngx_resp_dev_bad_name`）；首部里重复的 `HTTP/1.1 200 OK` 行被跳过（`ngx_resp_dev_iis`）；带 Content-Length 的 100 被当成有内容的最终响应，而 RFC 客户端认为 1xx 没有内容，把后面的字节当作下一个响应的开头（`ngx_resp_dev_1xx`）。最后一条会让 nginx 与后端对响应边界的理解不同，是响应走私类查询要关注的；第一条让 nginx 把非 HTTP 的后端输出当作正常响应转发。
- **头部一致。** `urun_hrun`：上游路径的头部机与请求路径的头部机（`NgxHeaders.hrun`）读同一段输入时停在同一个字节，`hrun` 给出的字段正好是 `urun` 字段里名字为字母数字与 `-` 的那些。
- **还没做的。** 两边都接受时分帧一致的证明（对应请求方向的 `ngx_req_agree`）。

## HAProxy 3.5.0 的 H1 profile 与精化

第二个实现选了 HAProxy（GitHub tag v3.5.0，commit cf7df90c）。它是最常见的反向代理之一，正好处在走私链条的前端位置；它的 H1 解析器是单个函数 `h1_headers_to_hdr_list`（src/h1.c）加上 src/h1_htx.c 的请求体解析和 src/mux_h1.c 的几项检查，适合按阶段转写。建模的配置是 untrusted 加固集合（`HTTP_HRD_UNTRUSTED_DEFAULT`：拒绝小写方法、obs-fold、字段里的 CTL、CL 与 TE 并存、CL 前导零、重复 CL；丢弃名字带 `_` 的字段和 trailer）。默认的 `auto` 只对公网来源用这一套：来源是回环、RFC 1918 私网、0/8、链路本地、IPv6 ULA/站点本地，或 Unix socket 时（`is_ip_untrusted`，src/tools.c），`h1_init` 选的是不做任何拒绝的 trusted 集合，见下面的 `hap_profile_trusted`。所以部署在私网负载均衡后面的 HAProxy（最常见的情形）实际跑的是 trusted。没有打开 `accept-unsafe-violations-in-http-request`。

方法和 nginx 一样：先按 C 代码手写函数模型，再对规范证精化，失败的局部目标就是偏差。四个文件：

- **请求行**（`HapReqLine.v`）。`hap_reqline_refines`：模型恰好接受文法 `HapRL`（前导的 CRLF/LF 空行；方法是不含小写字母的 token；SP/HTAB 串；target 为 0x21–0x7E 中除 `#` 以外的字节；版本 token；CRLF 或 LF）。`hap_rl_agree`：HAProxy 读出的请求行与任何 profile 的 `Head` 给出的相同。HAProxy 的 RFC profile `hap_profile`：三处都接受裸 LF、跳过前导空行、请求行宽松空白、不展开 obs-fold、不吞空白开头的行、不接受裸 CR、NUL 和 CTL，不允许 CL 与 TE 并存、不允许重复 CL、不允许 chunked 以外的 coding，允许 HTTP/1.0 带 TE（强制关闭），接受 userinfo。
- **字段节**（`HapHeaders.v`）。`hap_headers_refines`：字段机读出的字段，恰好是 `Fields hap_profile` 的字段再经过 `index_all`。`index_all` 转写了逐字段的处理：Transfer-Encoding 的分词与 chunked 位置检查、Content-Length 的单值检查、Connection 与 Upgrade 的改写、Host 的禁用字节检查与重复检查、带 `_` 的名字丢弃。字段语法本身没有偏差。
- **chunked**（`HapChunked.v`）。`h1_parse_chunk_ext` 按 RFC 9112 §7.1.1 严格检查扩展；把它的控制流写成 7 个状态的自动机，`ext_refines` 证明自动机恰好接受 `chunk_ext`。`hap_chunked_refines`：解析器恰好接受 `HapChunked`，即 `Chunked hap_profile` 加两条限制（chunk-size 小于 2^52；trailer 不能是 Host、Content-Length、Connection、Proxy-Connection、Keep-Alive、Upgrade、TE、Transfer-Encoding）。`hap_chunked_agree`：与任何 profile 都接受时 body 和边界相同。这一段没有偏差。
- **trusted 集合**（`HapReqLine.v` 的 `hap_profile_trusted`）。与 `hap_profile` 相比：obs-fold 被替换成空格而不是拒绝，字段与 trailer 里的 CTL 保留，CL 与 TE 并存时 TE 优先并在响应后关闭连接，重复的 CL 合并；untrusted 额外的三条限制（小写方法、CL 前导零、名字带 `_` 的字段丢弃）也取消。这一条是读源码得出、在编译出的 haproxy 上用 `diff/hap_hardening.py` 核对的（18 个请求分别发到 auto/untrusted/trusted 三个 bind，0 处不符）。字段节在 `theories/HapTrusted.v` 有函数模型 `hap_headers_t`（`h1_headers_to_hdr_list` 在所有 `http_harden` 为假时走的分支）和保守性定理 `hap_trusted_conservative`：untrusted 模型接受的字段节，trusted 模型以同样的标志、同样的停止位置接受，字段只多出名字带 `_` 的那些。转写时发现 trusted 的折行并不等于 RFC 的读法：C 代码只把 CR LF 改写成两个空格，续行开头的 SP/HTAB 原样留在值里，所以 HTAB 开头的折行在值里留下 HTAB（`trusted_fold_htab`），而 RFC 9112 §5.2 要求整段 obs-fold 换成 SP；SP 开头时值是三个空格，落在 `unfold_obs_fold` 的读法之内。因此 trusted 机对一个关系的完整精化没有做，请求层的 trusted 模型（CL 与 TE 并存、小写方法）也没有。`hap_profile_le_trusted`：它比 `hap_profile` 宽，所以由 `Mono`，`hap_profile` 接受的请求在 trusted 下以同样的分帧被接受。
- **C 代码证明**（`implementations/haproxy/`）。用 VST 证明 HAProxy 的 C 代码实现了上面的 chunked 模型：字符表与 `hap_tok`/`hap_spht`/`hap_ctl` 一致，`h1_parse_chunk_ext` 精化 `escan`，size 行解析精化 `chunk_line`，再经 `chunk_line_fwd`/`chunk_line_back` 接到规范关系 `CLine`。goto 改写和环形缓冲区外层循环靠差分测试，不在证明里；可信基见 `implementations/haproxy/README.md`。
- **整条请求**（`HapReq.v`）。`hap_req` 把三段接起来，再加上头部读完后的检查：URI 格式与 authority（absolute-form 与 Host 不一致时拒绝、默认端口规则、没有 Host 时从 authority 补一个）、CL 与 TE 并存拒绝、TE 最后不是 chunked 拒绝、版本只认 HTTP/1.0 和 HTTP/1.1、CONNECT 没有内容，以及 `h1_handle_headers` 的三项（chunked 以外的 coding 回 422、HTTP/1.0 的 GET/HEAD/DELETE 带内容回 413、websocket 升级缺 24 字节的 Sec-WebSocket-Key 回 400）。`hap_req_agree`：HAProxy 与任何 profile 都接受同一输入时，方法、target、body 和剩余字节都相同。

**偏差（HAProxy 接受，任何 profile 都不接受）**，每条都有见证定理，证明经由 `Req_mono` 归到最宽松的 profile，再由可执行层判定：

| 见证 | 内容 | 定理 |
| --- | --- | --- |
| `GET /a"b HTTP/1.1` | target 字节只排除 CTL、SP、`#`，不检查 RFC 3986 | `hap_target_bytes_needed`（行级）、`hap_dev_target` |
| `FOO * HTTP/1.1` | asterisk-form 只对 HAProxy 认识的非 OPTIONS 方法拒绝（为了 `PRI * HTTP/2.0`） | `hap_dev_asterisk` |
| `Host: a:b:c` | Host 只检查禁用字节，不检查 `uri-host [ ":" port ]` | `hap_dev_host_value` |
| HTTP/1.1 没有 Host | 不要求 Host（RFC 9112 §3.2 要求 400） | `hap_dev_host_missing` |
| 两行相同的 Host | 第二行被丢弃（`reject-duplicate-host-header` 不在 untrusted 集合里） | `hap_dev_host_dup` |

五条都只改变接受与否，不挪动边界（`hap_req_agree` 覆盖它们）。

**在真实二进制上复现。** 从 tag 编译 haproxy 3.5.0（`TARGET=linux-glibc`，不带 SSL/PCRE/Lua），前端 `bind ... http-hardening untrusted`，后端是记录原始字节的服务器。五条见证都得到后端的 200，后端收到的请求行与字段和模型一致。同一轮还跑了对照：absolute-form 与 Host 不一致、CL 加 TE、HTTP/1.2、chunk-size 后带空格，都是 400，和模型一致。复现推翻了初版模型里的一条偏差：`Transfer-Encoding: a@b, chunked` 在字段机里被接受（只找 `chunked`，其他元素记为其他 coding），但 `h1_handle_headers` 随后回 422。初版模型漏了 mux 层的这一项和另外两项，补上后（`mux_ok`）这条见证改为限制（`hap_te_elem_rejected`），413 和 websocket 两项也各加了测试并在二进制上核对过。

**CONNECT。** HAProxy 不为 CONNECT 读内容，Content-Length 之后的字节留在流里。规范原来按 CL/TE 给 CONNECT 定帧，这里一度证出了分帧分歧；转给补全语义的线程后，规范按 RFC 9110 §9.3.6 改为 CONNECT 没有内容（`Spec.ReqBody`，PR #36），现在 `connect_body_agrees` 证明两边一致。真实二进制上这个请求被前端接受，但后端连接拒绝发送带 Content-Length 的 CONNECT，客户端收到 502，后端收不到任何字节。

**限制（HAProxy 拒绝更多，不是偏差）**：小写方法、HTTP/0.9 及 1.0/1.1 以外的版本、请求行里 SP/HTAB 以外的空白、chunked 以外的 coding、TE 的空元素和重复 chunked、CL 前导零和重复 CL、absolute-form 与 Host 不一致、CONNECT 的 authority 不是 `host:port`、HTTP/1.0 的 GET/HEAD/DELETE 带内容、websocket 缺 key、chunk-size 上限、禁用的 trailer 名、头部数量和缓冲区大小。

**已补上**：`close` 标志原先只按 Connection 的 close/keep-alive 与版本粗略计算、没有定理，已由 `theories/HapConn.v` 取代：`hap_keep_rfc` 证明 HAProxy 的保持判定恰好是 RFC 9112 §9.3 的 `persistent`，`hap_req_close` 证明 HAProxy 接受 RFC 也读得出的请求时，关闭恰好发生在 §9.3 不持久或 §6.1 必须关闭的时候（`hap_conn_two_lines` 是两行 Connection 的见证）。**未建模**：输出字段上的改写（CONNECT 时去掉 Host 的默认端口、没有 `Connection: upgrade` 时删掉 Upgrade）；HTX 转换里的大小检查；流层（src/http_ana.c）的规则。函数模型与 C 代码的一致性同 nginx，留给 VST。

## HAProxy 读后端响应（反向代理）

- **函数模型。** `theories/HapResp.v` 的 `hap_resp eof q11 m x` 按后端连接的默认处理转写，服务器一侧同样取 untrusted 加固集合，不打开 `accept-unsafe-violations-in-http-response`（`err_pos` 保持 -2，所有 `HTTP_VIO_*` 都按严格处理）。状态行是 `h1_headers_to_hdr_list` 的响应状态（`prun`）：状态行之前的空行跳过；版本是 `HTTP_IS_VER_TOKEN` 字节串；版本与状态码之间可以是任意长的 SP/HTAB；状态码后面跟 SP/HTAB 时必须正好三位；原因短语是 CR 或 LF 之前的任何字节。`h1_process_res_vsn` 只检查 `HTTP/` 数字 `.` 数字的形状。字段节直接复用 `HapHeaders.hap_headers`，在 `ix` 里加了 `ix_resp` 标志（对应 `H1_MF_RESP`），响应方向不做 Host 检查；其余（TE、CL、Connection 改写、带 `_` 的名字丢弃）与请求相同。头部之后的检查：状态码不在 100..599 拒绝（REJ_OOR_STATUS）；1xx 与 204 带 TE 或非零 CL 拒绝（REJ_FORB_PAYLOAD）；CL 与 TE 并存拒绝；chunked 以外的 coding 拒绝（502）；101 带 websocket 升级时要有 Sec-WebSocket-Accept；请求或响应不是 HTTP/1.1 时 1xx 拒绝（`http_wait_for_response`）。101 和 CONNECT 的 2xx 转成隧道；100 与 102..199 转发后继续读下一个响应；204、304、HEAD 没有内容；然后是 chunked、CL、读到关闭。
- **三条偏差**，都有最小见证并已证明：状态行前的空行被跳过（RFC 9112 §2.2 只允许请求行前这样做，`hap_resp_dev_lead_crlf`）；原因短语里的控制字节被接受（`hap_resp_dev_reason_ctl`）；`HTTP/2.0` 的状态行被当成 HTTP/1.1 读（`hap_resp_dev_v2`）。三条都只改变接受与否。
- **两条限制**（RFC 客户端接受、HAProxy 拒绝）：状态码 600（`hap_resp_lim_oor`）；204 带 `Content-Length: 1`（`hap_resp_lim_204_cl`）。
- **分帧一致。** `hap_resp_agree`：HAProxy 接受一个响应、任何 profile 的客户端也从同一段字节读出状态码不小于 200 的响应时，两边的状态码、内容相同，停在同一个字节。证明分三段：`before_back` 把 `prun` 接受的输入反推成「空行、版本、SP/HTAB、数字、尾部、行尾」，`sl_exec` 说明 RFC 的状态行读法在这样的行上给出同一个版本和状态码（空行开头时 RFC 一侧读出空状态行，不可能）；字段节沿用请求方向的 `hap_det`；分帧部分唯一的新难点是 RFC 一侧的「TE 最后不是 chunked，读到连接关闭」（RFC 9112 §6.3 第 3 项后半），`no_te_close` 证明 HAProxy 当作 chunked 接受的 Transfer-Encoding，按 RFC 9110 §5.6.1 拆出的每个元素都是 chunked，所以客户端不会走这条路。这里用到 `fve_split`：HAProxy 的分词函数与规范的 `split_list` 在引号和逗号上的处理完全一致。
- **nginx 一侧的分帧一致**（`theories/NgxRespAgree.v`）。`ngx_resp_agree`：nginx 解析出了状态行（没有走 HTTP/0.9 回退）、请求不是 CONNECT（nginx 不转发 CONNECT），而客户端的 profile 按 `ngx_agree_profile` 读字段节时，只要它从同一段字节读出状态码不小于 200 的响应，两边的状态码、内容和停止位置都相同。证明的几段：`srun_line` 说明 nginx 接受的状态行不含 CR/LF，所以任何 profile 的 `pline` 读出同一行；`ngx_sl_agree` 在 RFC 的状态行形状上正向执行 `srun`，得到同一个版本和状态码；`rfc_hrun` 加上 `urun_hrun` 说明上游头部机停在 RFC 字段节结束的地方，字母数字名字的字段与 RFC 的一致；`uhandle_cl`、`uhandle_te` 刻画 nginx 处理函数对 CL/TE 值的约束；`chunked_elems` 说明任意大小写的 `chunked` 在 RFC 的列表读法里只有一个元素，所以客户端不会走「TE 最后不是 chunked、读到关闭」那条路。
- **两个前提都是必要的。** `ngx_resp_dev_09_tab`：版本和状态码之间是 HTAB 时，RFC 允许的按空白切分读法读出一个没有内容的 200；nginx 要求 SP，于是回退到 HTTP/0.9，在上游关闭后把整个响应（连状态行）当作 200 的内容转发。1xx 的分歧见 `ngx_resp_dev_1xx`。

## 代理把响应写给客户端（响应转发）

前两节讲服务器怎样读上游响应；这一节讲它们读完之后写给客户端的字节，并与 RFC 对代理的要求对照。

- **通用写出器与 chunked 重新编码**（`theories/FwdSer.v`）。`hex` 是十六进制的 chunk 大小（`hex_ok`）；`chunk_enc hx cs tr` 写出各 chunk（空 chunk 跳过，否则大小 0 会提前结束内容）、最后的 `0`、trailer 字段和结尾空行，大小写法 `hx` 作为参数，任何写出正确数值的写法都行（前导零、大写都允许，`hx_ok`）。`chunk_roundtrip`：严格客户端正好解出各 chunk 的拼接和这些 trailer，并停在编码结束处。`oser hx v code rs fs fr body` 是一般的响应写出器：版本 `v`（HTTP/1.1 或 HTTP/1.0）、字段 `fs` 原样、内容按 `fr` 分帧（无内容、Content-Length、chunked、读到关闭）。`oser_roundtrip` / `oser_all_profiles`：只要 `fs` 里的分帧字段与 `fr` 一致（`ofr_ok`），每个 RFC 客户端 profile 都读回同一个状态码、原因短语和内容，并停在写出器停下的地方。各服务器的文件只需证明自己的分帧选择满足 `ofr_ok`。模型把字段写成 `name:value`（不带冒号后的空格），这对接收方是同一个字段。
- **nginx**（`theories/NgxFwd.v`）。状态行总是 `HTTP/1.1 `，后面原样复制上游状态行从状态码到行尾的文字。字段：去掉默认隐藏的 Date、Server、X-Pad、X-Accel-*，去掉上游模块自己处理的 Content-Length、Transfer-Encoding、Connection、Keep-Alive、Upgrade；其余照抄；nginx 自己写 Server、Date、分帧字段和 Connection。分帧：HEAD、204、304 不写内容，但只要上游有 Content-Length 且不是 chunked 就照写（头部过滤器只对自己生成的 204 清掉长度，代理的 204 带着上游状态行，不走那个分支）；其余已知长度写 Content-Length，未知长度（上游 chunked、读到关闭、HTTP/0.9 回退）对 HTTP/1.1 客户端重新编码成 chunked，对 HTTP/1.0 客户端读到关闭。`ngx_fwd_no_split`：nginx 接受、状态码不小于 200 的每个上游响应，转发出的字节被每个 RFC 客户端 profile 读成一个响应，状态码与内容相同，停在 nginx 停下的地方（前提：复制的原因短语和保留的字段在严格语法里，否则严格客户端拒绝，这不是分帧分歧；读到关闭的响应是该连接上最后的数据）。`ngx_fwd_never_chunks_http10`：不对 HTTP/1.0 客户端用 chunked。
- **nginx 的三条偏差**：`ngx_fwd_dev_conn_opt`，上游 `Connection: X-Secret` 指名的 `X-Secret` 被转发，而 Connection 本身被丢掉，下游无从知道它是逐跳字段（RFC 9110 §7.6.1 要求代理删除）；`ngx_fwd_dev_204_cl`，204 带着上游的 `Content-Length: 5` 转发（RFC 9110 §8.6 禁止）；`ngx_fwd_dev_1xx_split`，上游发出带 `Content-Length` 的 100（`ngx_resp_dev_1xx`，nginx 当作最终响应读），nginx 连同内容一起转发，而每个 RFC 客户端都把 100 读成没有内容的中间响应，再把那段内容读成另一个独立的响应（`w_100_read` 给出 nginx 读到的东西）。这是响应拆分，触发条件是上游本身不合规。
- **HAProxy**（`theories/HapFwd.v`）。`hap_fwd_go` 逐步跟随 `hap_resp_go`，在接受处给出写出的字节。状态行：上游版本 1.1 及以上写 `HTTP/1.1`，否则原样写上游版本；原因短语用上游的（空时用标准短语）。字段（`h1_make_headers`）：`HapResp` 保留的字段里，第一个 Transfer-Encoding 改写成 `chunked`、其余丢掉，且只在输出为 chunked 时保留；第一个 Content-Length 保留、其余丢掉，且只在输出带长度时保留；其余照抄，包括去掉 close/keep-alive 之后仍列着别的选项的 Connection 和它指名的字段，以及 Keep-Alive。头部末尾（`h1_make_eoh`）按连接模式补 `Connection: close` 或 `keep-alive`，输出为 chunked 而没有写出 TE 时补 `Transfer-Encoding: chunked`。分帧：204、304、HEAD 无内容；上游 chunked 对 HTTP/1.1 客户端重新分块（带 trailer），对 HTTP/1.0 客户端读到关闭；有 Content-Length 照用；否则读到关闭。`hap_fwd_no_split`：同样的结论，前提是写出的字段在严格语法里，且输出不是「HTTP/1.0 状态行加 chunked 内容」。
- **HAProxy 的三条偏差**：`hap_fwd_dev_version`，HTTP/1.0 上游的版本原样转发（RFC 9110 §6.2 要求中间人写自己的版本）；上游是带 chunked 的 HTTP/1.0 时，输出是 `HTTP/1.0` 加 `Transfer-Encoding: chunked`，严格客户端按 RFC 9112 §6.1 拒绝（这正是 `hap_fwd_no_split` 需要排除的情形）；`hap_fwd_dev_conn_opt`，Connection 指名的字段连同 Connection 一起转发（§7.6.1）；`hap_fwd_dev_keep_alive`，`keep-alive` 选项被删掉后 Keep-Alive 字段仍被转发，成了无人认领的逐跳字段。
- **两边的差别。** nginx 总写自己的版本、丢掉 Connection，但留下它指名的字段；HAProxy 留下 Connection 和它指名的字段，下游仍能识别这些逐跳字段，但会转发旧版本。两者对 1xx 的处理差别最大：HAProxy 拒绝带内容的 1xx，nginx 会转发，导致拆分。
## 连接管理：何时保持客户端连接

RFC 9112 §9.3：HTTP/1.1 请求除非带 `close` 连接选项否则持久；HTTP/1.0 请求只有带 `keep-alive` 才持久（`Spec.persistent`，连接选项是所有 Connection 行合成的一个列表，RFC 9110 §5.3）。§6.1：HTTP/1.0 请求带 Transfer-Encoding 时，服务器回复后必须关闭（`Spec.Body` 的 `forced`）。§9.6：收到 `close` 后必须关闭，不能再处理后续请求。提前关闭总是允许的，所以配置项（超时、请求数上限等）只会让服务器关得更早，不算偏差。

- **nginx**（`theories/NgxConn.v`）。`ngx_http_process_connection` 对每一行 Connection 单独判断：值里任意位置出现 `close`（不分大小写，子串匹配）就记为 close，否则出现 `keep-alive` 就记为 keep-alive，后出现的行覆盖前面的结果。之后 HTTP/1.1 默认保持，close 关闭，keep-alive 保持；配置只能关闭（`ngx_keep`，`cfg` 参数）。`ngx_keep_no_conn`：没有 Connection 时与 RFC 完全一致；`ngx_keep_close_one`：只有一行 Connection 且含 `close` 选项时关闭，符合 §9.6；`ngx_keep_closes_only_by_cfg`：配置只会关闭。
- **nginx 的偏差**：`ngx_conn_dev_two_lines`，`Connection: close` 后面再来一行 `Connection: keep-alive`（RFC 读作一个列表 `close, keep-alive`），nginx 保持连接并继续处理下一个请求，违反 §9.6 的 MUST；`ngx_conn_dev_10_substring`，HTTP/1.0 请求带 `Connection: x-keep-alive`（并没有 keep-alive 选项）被保持。反方向的子串误判（`Connection: x-close` 导致关闭，`ngx_conn_lim_substring_close`）是允许的。
- **HAProxy**（`theories/HapConn.v`）。`h1_parse_connection_header` 把每行 Connection 拆成词，在所有行上把 `CONN_CLO`、`CONN_KAL` 标志取或；`h1_set_cli_conn_mode` 在请求不是 HTTP/1.1 且没有 keep-alive、或带 close 时关闭。`index_all_ck`：HAProxy 接受的任意字段区，这两个标志恰好是 RFC 的连接选项里有没有 `close`、`keep-alive`（HAProxy 的分词与 RFC 9110 §5.6.1 的列表元素一致）。`hap_keep_rfc`：保持与否恰好等于 `persistent`。`hap_req_close`：HAProxy 接受、RFC 也读出的每个请求（任意请求 profile），HAProxy 的 close 标志恰好是「不持久，或 HTTP/1.0 带 Transfer-Encoding」，而且 `Req` 在 HAProxy 的选择下成立。`hap_conn_two_lines`：上面让 nginx 出错的两行输入，HAProxy 关闭连接。响应方向 HAProxy 只会增加关闭的理由（长度未知、响应带 close、前端在停止），不影响这个结论。
- **两边的差别。** HAProxy 在请求方向与 RFC 完全一致；nginx 在多行 Connection 和子串匹配上偏离，其中多行的情形让 nginx 在客户端要求关闭后继续读请求。

## 缓存：nginx proxy_cache 与 HAProxy cache 的 `cache_cfg` 实例

`theories/Cache.v` 把 RFC 9111 写成以 `cache_cfg` 为参数的函数（`may_store`、`fresh`、`reuse` 等）。这一节给两个服务器各写一个实例，再把它们自己的存储逻辑转写成函数，与 RFC 对照。

- **nginx**（`theories/NgxCache.v`）。`ngx_cfg h`：共享缓存，有时钟，默认不提供过期内容（`proxy_cache_use_stale` 关闭），不用 no-cache/private 的带字段形式，日期按大小写精确匹配，不实现 must-understand，不存 206；`h` 是 `proxy_cache_valid` 给的启发式时间。存储模型 `ngx_store` 来自 `ngx_http_upstream_process_cache_control` 等函数，有以下几点。
  - 每一行 Cache-Control 单独处理：值里任意位置出现 `no-cache`、`no-store`、`private`（子串匹配，不分大小写）就不缓存；否则取第一个 `s-maxage=`，没有就取第一个 `max-age=`，有效期从现在算起；后一行覆盖前一行。
  - Expires 只看第一行，而且只在还没有有效期时才看。
  - X-Accel-Expires 优先于以上所有。
  - Set-Cookie 和 `Vary: *` 不缓存。
  - 没有显式有效期时，用 `proxy_cache_valid` 按状态码配置的时间。

  `ngx_store_sound`：nginx 存下的响应，RFC 9111 §3 也允许共享缓存存储。前提是状态码属于可启发式缓存的那些、请求不带 Authorization 也不带 no-store、响应没有 X-Accel-Expires。
- **nginx 的偏差**，每条对应上面的一个前提，说明前提不能去掉：
  - `ngx_cache_dev_auth`：带 Authorization 的请求，其响应在没有 public、s-maxage、must-revalidate 时照样被存（§3.5 禁止）。
  - `ngx_cache_dev_req_no_store`：请求带 no-store，响应仍被存（§5.2.1.5 的 MUST NOT）。
  - `ngx_cache_dev_302`：nginx 文档里的示例配置 `proxy_cache_valid 200 302 10m` 会存下没有显式有效期的 302，而 302 不属于可启发式缓存的状态码（§3）。
  - `ngx_cache_dev_ext_maxage`：扩展指令 `x-max-age=60` 被当成 max-age 读，违反 §5.2「必须忽略不认识的指令」，于是 302 也被存。
  - `ngx_cache_dev_xaccel`：X-Accel-Expires 盖过了 `no-store`。

  有效期方面也有两条：
  - `ngx_cache_dev_age`：nginx 不看 Age。`max-age=60` 加 `Age: 120` 的响应到达时就已过期，nginx 仍当作新鲜内容提供 60 秒（§4.2.3、§4.2.4）。
  - `ngx_cache_dev_last_line`：两行 `max-age=10` 和 `max-age=1000`，nginx 用后一行。§4.2.1 要求用第一个，或者把响应当作已过期（SHOULD 级别）。
- **HAProxy**（`theories/HapCache.v`）。`hap_cfg h`：共享缓存，`h` 是 cache 段的 max-age（默认 60 秒），源码注释明说它是启发式时间。Cache-Control 按元素读，分词器就是 `HapHeaders.list_words`；`hap_elems_eq` 证明它切出的元素正是 RFC 9110 §5.6.1 的列表元素。模型 `hap_store` 来自 `http_check_request_for_cacheability`、`http_check_response_for_cacheability` 和 `http_action_store_cache`，有以下几点。
  - 请求带 Authorization，或有以 `no-store` 开头的元素，就不存。
  - 响应有等于 private、no-cache、no-store、`s-maxage=0` 的元素，或以 `private=`、`no-cache=`、`no-store=` 开头的元素，就不存；没有 s-maxage 时 `max-age=0` 也不存；`Pragma: no-cache` 也不存。
  - 响应还要有有效期信息或校验器。
  - 只存 HTTP/1.1 的 GET、状态码 200、不带 Vary 的响应，并检查 Age。

  `hap_store_sound`：HAProxy 存下的响应，RFC 9111 §3 都允许存。前提只有一个：指令的 `=` 前面没有空白，语法本来就不允许这种空白。`hap_cache_lim_ws` 说明这个前提的来由：RFC 模型会把 `no-store =1` 修剪成 no-store，HAProxy 不会。这是语法之外的输入，不算偏差。
- **HAProxy 的偏差**（都在有效期方面）：
  - `hap_cache_dev_delay`：HAProxy 只用 Age 字段算年龄，不计响应延迟，也不计由 Date 得出的表观年龄（§4.2.3）。请求在 100 发出、响应在 200 收到、`max-age=60`，按 RFC 到达时已过期，HAProxy 仍提供 60 秒。
  - `hap_cache_dev_last_maxage`：`max-age=10, max-age=1000` 取最后一个（§4.2.1，SHOULD 级别）。
- **两边的差别。** 存储方面，HAProxy 在语法内与 RFC 完全一致。nginx 对 Authorization、请求的 no-store 和扩展指令处理不当，在多租户或带认证的场景下会把私有响应提供给别人。有效期方面，两者都低估了年龄：nginx 完全不看 Age，HAProxy 只看 Age。

### 复用、Vary 与缓存键（`NgxCacheUse.v`、`HapCacheUse.v`、`CacheKey.v`）

存储判定之外，两个实现何时把存下的响应拿出来用，也转写成了函数，并与 `Cache.reuse` 对照。哈希（nginx 的 MD5、HAProxy 的 SHA-1 与 XXH3）按其输入建模，即假定没有碰撞；`variant_bytes_inj` 证明 nginx 变体哈希的输入串能唯一还原出各个名字和值。

- **nginx 的复用**（`ngx_use`）。只对 GET/HEAD；键串逐字节相等；Vary 各行以 `, ` 连接、转小写、按空格和逗号切出名字，每个名字取请求里同名各行用 `,` 连接的值（Accept-Charset/Encoding/Language 先按空格和逗号切词），变体相等才用；`valid_sec` 不早于现在就直接提供，不看请求的 Cache-Control。过期且开了 `proxy_cache_revalidate` 时，用存下的 Last-Modified（经 `ngx_http_time` 重新写出）和 ETag 发验证请求，二者只对 200/206 保留，ETag 超过 128 字节不保留。
  - `ngx_use_sound`：nginx 提供的，`Cache.reuse` 也提供。前提：请求不带 Cache-Control，存下的响应没有 no-cache 且按 §4.2 仍新鲜，Host 与存储时相同，Vary 的切分与 RFC 的列表切分一致、不含 `*`，被提名的字段每个请求至多一行、非空，三个规范化的字段按 `, ` 分隔书写。
  - 偏差：`ngx_vary_dev_tab`（`Vary: Accept-Encoding,<TAB>Cookie` 让 nginx 读到名字 `\tcookie`，没有请求字段叫这个，于是按 Cookie 变化的响应被提供给任何 Cookie，是缓存泄露/投毒的形状）；`ngx_vary_dev_star`（只有整行恰为 `*` 才不缓存，`Vary: Accept-Encoding, *` 照存照用，§4.1 要求 `*` 永不匹配）；`ngx_vary_dev_empty`（空字段与缺字段相配）；`ngx_use_dev_no_cache`（请求的 no-cache 不读；§5.2.1.4 写成客户端的偏好，模型选择验证）；`ngx_use_dev_only_if_cached`（未命中时转发而不是 504，§5.2.1.7 的 SHOULD）；`ngx_reval_dev_long_etag`（130 字节的 ETag 加 Last-Modified，验证请求只带 If-Modified-Since，违反 §4.3.1「MUST send the relevant entity tags」）。
  - `ngx_reval_sound`：ETag 不超过 128 字节时，If-None-Match 恰是 `CacheMore.validation_fields` 发的那个，If-Modified-Since 读回来就是存下的 Last-Modified。
- **HAProxy 的复用**（`hap_use`）。只对 HTTP/1.1 的 GET/HEAD；带 Authorization、有以 max-age/no-cache/max-stale/min-fresh 开头的 Cache-Control 元素、或没有 Cache-Control 时 `Pragma: no-cache`，都不查缓存。键相等、未过期；有 Vary 签名时先算出完整的二级键（任何一个规范化出错就当未命中），Referer、Origin 要相等，Accept-Encoding 要求请求接受响应的每一种编码。HAProxy 从不向源站发验证请求，过期就是未命中。
  - `hap_use_sound`：HAProxy 提供的，`Cache.reuse` 也提供。前提：请求的 Cache-Control 在指令语法内（`tight`），存下的响应没有 no-cache 且仍新鲜，两个请求都是 origin-form、来自同一种 scheme 的连接，响应按 Accept-Encoding 变化时两个请求的 Accept-Encoding 相同。
  - `hap_vary_dev_ae`：最后这个前提不能去：为 `br, gzip` 存下的 gzip 响应提供给只发 `gzip` 的请求。§4.1 只允许空白、合并和语义等价的规范化；客户端确实能解这个编码，所以改变的是哪些请求共用一份响应，不是客户端能不能读。`hap_vary_ae_refused`：`gzip;q=0` 的请求拿不到它。
  - `hap_store_pv_sound`：打开 `process-vary` 后存下的，`may_store` 同样允许（Vary 不参与 §3 的存储判定）。`hap_use_dev_only_if_cached` 与 nginx 相同。
- **缓存键与源站的读法**（`CacheKey.v`）。`KeySound key view ok`：两个可接受的请求键相同，转发给源站的目标与 Host 就相同；于是任何源站（含任何规范化，`key_sound_map`）对二者的回答相同（`key_sound_origin`）。反方向（一个资源两个键）只多一次未命中。
  - nginx 默认键 `$scheme$proxy_host$request_uri` 配 `proxy_pass` 不带 URI、默认 `Host: $proxy_host`：`ngx_default_key_sound`。键里没有客户端的 Host，因为 Host 也被改写才成立：`ngx_key_dev_target_uri`（两个虚拟主机共用一份缓存，违反 §4「目标 URI 相同」，但源站读到的一样），`ngx_key_host_poison`（常见的 `proxy_set_header Host $host` 配默认键，源站读到两个 Host），`ngx_uri_key_poison`（用解码后的 `$uri` 做键而转发原始目标，`/a%2Fb` 与 `/a/b` 同键）。
  - HAProxy 的键：origin-form 为 `https://` + 第一个 Host + URI，带 authority 时就是 URI；URI 与 Host 原样转发。`hap_key_sound`：origin-form 且 Host 不含 `/` 时成立。`hap_key_abs_collide`：absolute-form 与 origin-form 同键而源站读到两个目标；`hap_key_dev_scheme`：http 与 https 连接上的请求同键（源站把 http 重定向到 https 时，这个 301 会被提供给 https 客户端）；`hap_key_host_slash` 说明 Host 不含 `/` 这个前提的来由（没有核对 HAProxy 是否拒绝这种 Host）。

## Apache Tomcat 11.0.30 的 profile（没有证明）

第三个实现 Tomcat 的 profile 换了一种做法：没有函数模型和精化证明，决策点的取值读源码得出，再用 `diff/tomcat.py` 在真实 Tomcat 上与 `spec tomcat_profile` 做差分实测。2313 个报文上所有差异都归到四条偏差（请求行前的裸 CR、HTTP/0.9、HTTP/1.0 absolute-form 忽略非法 Host、`OPTIONS *` 先回答后读体）和一组限制里，没有两边都接受却切法不同的报文。它不说明 profile 完整。过程中记下了 8 处 schema 表达不了的地方，其中「限制」层（拒绝 RFC 允许的输入）和请求行偏差词汇对 nginx、HAProxy 同样缺。详见 [tomcat-profile.md](tomcat-profile.md)。

## schema 的第二轮扩展（`Downgrade.v` 与 `theories/Schema.v`）

H2/H3 语义补全之后，schema 补了五件事。`Downgrade.v` 改目录本身；`Schema.v` 在所有语义层之上，把目录值接到语义上（`Downgrade` 被语义层导入，不能反过来导入它们）。

**按文档区分的合规谓词。** 同一个决策在不同 RFC 里严格度不同时，用一个共享的值类型，再给每份文档一个谓词：`conformsH2`、`conformsH3`，合起来是 `XConforms`。`RfcProfileX` 现在要求每个点取 `Rfc c` 且 `XConforms k c = true`；值仍记为 `Rfc`，因为它就是共用校验器真实的取值，合不合规由谓词说。四处跨文档不对称都写成这个形状，各有一条「严格强于」定理：

| # | 决策 | 宽的一方 | 严的一方 | 定理 |
| --- | --- | --- | --- | --- |
| A1 | 字段名/值校验 | RFC 9113 §8.2.1：两档 | RFC 9114 §4.2：只有 `VFull` | `h3_level_rfc_strictly_stronger` |
| A2 | 伪头值校验 | RFC 9113：三档都行 | RFC 9114 §4.1.2：只有 `PlSyntax` | `h3_pseudo_rfc_strictly_stronger` |
| A3 | Host 与 `:authority` 一致 | RFC 9113 §8.3.1：SHOULD | RFC 9114 §4.3.1：MUST | `h3_host_rfc_strictly_stronger`（`H3AuthorityHostAgree` 的类型由 `unit` 改为与 H2 共用的 `bool`） |
| A4 | 0-RTT 下记住的 QPACK 容量 | RFC 9114 §7.2.4.2：不减少即可 | RFC 9204 §3.2.3：非零时必须原值 | `qpack_zr_rfc_strictly_stronger`，语义见 `Schema.zr_no_reduce_is_h3_settings`、`zr_exact_is_qpack` |

**新的决策点（目录由 57 个变为 63 个）。** H2 加 `H2IdleData`（`Idle51 | Idle61Literal`，只有前者合规，见 `H2Errata.v`：§6.1 单独读与 §5.1 冲突，按 RFC 9113 §5.4 合读后唯一答案是 §5.1 的）。H3 加 `H3DupSetting`、`H3PromiseCompare`、`H3LargerRic`、`H3UnknownUniStream`、`H3ZeroRttCapacity`。前四个的值类型与语义层的 profile 字段一一对应（`to_dup_bij` 等）。

**可观测性标注。** `Schema.observ` 给已分类的点标 `ObsAccept`（两个合规取值在同一输入上接受集或判决不同，是查询要变的坐标）或 `ObsNone`（所有取值给出同样的运行，不用查）。每个标注都有定理：`observ_dup`、`observ_cmp`、`observ_ric`、`observ_zero_rtt`、`observ_idle` 是 `ObsAccept`，`observ_unk` 是 `ObsNone`。没有定理的点不标。

**限制层（Tomcat 缺口 G3）。** 限制是「拒绝 RFC 允许的输入」，既不是 RFC 选择也不是偏差，所以按作用位置（`LimSite`）而不是按目录点索引，`Spec.Profile` 记录不变。通用定理：`limit_only_rejects`（限制只会拒绝，不会移动边界）、`limit_keeps_agreement`（两边原本一致，各加限制后仍一致）、`lstream_prefix`（连接上限制只会让请求序列提前结束）。词汇 `Limit` 覆盖三个实现记录过的全部限制，其中 `LChunkSizeDigits`、`LPathChecks`、`LFoldLeadingSp` 就是 Tomcat 缺口 G2、G4、G7。`ngx_limits`、`hap_limits`、`tomcat_limits` 是三个实现的取值；有 Rocq 见证的两条（HAProxy 响应侧）由 `hap_limits_witnessed` 核对。

**请求行偏差词汇（Tomcat 缺口 G6）。** `DevVocab` 给 `PtSkipLeadingEmpty` 词汇 `LeadDev`（`SkipBareCr`），给 `PtLenientRequestLine` 词汇 `ReqLineDev`（`Http09`、`TargetExtraBytes`、`MinorDigits`、`AsteriskAnyMethod`）。覆盖检查：nginx 和 HAProxy 用到的每一项都由已有的见证定理支撑（`ngx_reqline_dev_witnessed`、`hap_reqline_dev_witnessed`）；Tomcat 没有 Rocq 模型，取值来自差分实测。

Tomcat 的其余缺口：G1（`lenient_request_line` 是布尔，Tomcat 在两值之间）现在可以写成「选 `true` 加 `LReqLineWs` 限制」；G5（应用不读体时接受与否取决于应用）和 G8（Host 处理随版本变化）不在 schema 层，留在 `tomcat-profile.md`。

## nginx 的 HTTP/2 接收方（`theories/NgxH2.v`）

源码：nginx master，commit 8da8aff9，`src/http/v2/ngx_http_v2.c`。nginx 作为服务器，已不支持服务器推送，所以流不会进入 reserved 状态。做法与 HAProxy 的 H1 profile 相同：把 C 代码按函数转写，见证用 `vm_compute` 算出；RFC 一侧是 `H2Msg.accept` 在全部 24 个报文层 profile 上的取值（`all_mp_complete` 说明这就是全部 RFC 9113 接收方）。

**DATA 帧。** nginx 只看得到「没有这个流」「请求方向已结束」「还在接收」三种情况。没有流时直接丢弃，所以 idle 流上的 DATA 被静默忽略：不是 §5.1 的 PROTOCOL_ERROR 连接错误，也不是 §6.1 单独读的 STREAM_CLOSED（`ngx_violates_5_1`、`ngx_violates_6_1_alone`）。流打开之后它符合合读规则（`ngx_obeys_6_1_joint`）。schema 为此给 `H2IdleData` 加了偏差词汇 `IgnoreOnIdle`。

**头部节。** 逐字段：`ngx_http_v2_validate_header`（名字为空是连接错误；名字里 `[a-z0-9-]` 以外、又不是控制字符/大写/冒号的字节，只标记无效，随后丢弃；值只查 NUL、CR、LF），伪头的顺序、重复与取值检查；保留下来的普通字段再过一遍 HTTP/1 的头部处理函数（`ngx_http_headers_in`），其中三个会回 400：Host 不过 `ngx_http_validate_host` 或出现两次、11 个唯一头出现两次、任何 Proxy-Connection（`ngx_http_process_proxy_connection`，HTTP/2 起）。然后是整节检查（Connection、Keep-Alive、Transfer-Encoding、Upgrade 拒绝，TE 只能是 trailers，必须有 `:authority` 或 Host，两者都有时逐字节相同，Content-Length 要过 `ngx_atoof`），CONNECT 与 TRACE 回 405。`:path` 的 URI 规范化（`ngx_http_process_request_uri`，如 `/%zz`、根之上的 `..`）不在模型里，它只让 nginx 多拒绝。

| 点 | nginx 的取值 | 定理 |
| --- | --- | --- |
| `H2FieldNameValidation` | 偏差 `DropInvalid`：名字含 0x80 的字段被丢掉，请求照常处理；RFC 一律判畸形。名字 `a@b` 在 MUST 下限的 RFC 接收方那里保留，nginx 丢掉 | `ngx_dev_drop_high_name`、`ngx_dev_drop_at_name` |
| `H2FieldValueValidation` | 偏差 `AcceptEdgeWs`：值的首尾空白不查 | `ngx_dev_edge_ws` |
| `H2ConnSpecificFields` | 符合 RFC：§8.2.2 列出的字段全部拒绝。最初只读了 HTTP/2 的代码，记成偏差 `AcceptProxyConnection`；实测发现 Proxy-Connection 由 HTTP/1 的处理函数拒绝，已改正 | `ngx_refuses_proxy_connection` |
| `H2PseudoValueValidation` | `PlByteClass`：`:path` 只查首字节 `/` 和字节类，与 nghttp2 同档 | `ngx_path_is_byte_class` |
| `H2HostAuthorityCheck` | `true` | `ngx_checks_host` |
| `H2IdleData` | 偏差 `IgnoreOnIdle` | `ngx_violates_5_1` |

**限制**（nginx 拒绝、有 RFC 接收方接受）：方法必须是 16 个已知方法之一或 `[A-Z_-]+`，所以合法 token `get` 被拒（`ngx_lim_method`）；TRACE 回 405（`ngx_lim_trace`）；`OPTIONS` 的 `:path *` 被拒（`ngx_lim_asterisk`）；没有 `:authority` 也没有 Host 被拒（`ngx_lim_no_authority`）；Host 与 `:authority` 逐字节比较，`A:443` 与 `a` 在 https 下是同一实体也被拒（`ngx_lim_host_spelling`）；If-Match 等唯一头出现两次被拒（`ngx_lim_dup_unique`）。

**实测。** 上面的偏差、限制和 DATA 帧的读法都在真实的 nginx 1.31.10（`--with-http_v2_module --with-http_v3_module`）上复现过，见 [`validation/nginx-h2h3/`](../validation/nginx-h2h3/README.md)：每条见证一条新连接，另加 4000 个随机头部节（HTTP/2、HTTP/3 各半），模型（抽取出来的 `ngx_h2_section`、`ngx3_section`）与 nginx 的结果（拒绝，或接受并转发给上游的字段）逐条比较。第一轮比较发现转写漏了四处，都已改正：Proxy-Connection 被拒（原来记成偏差）、唯一头重复被拒、空字段名是连接错误、HTTP/2 的 CONNECT 与 TRACE 也回 405（原来只在 HTTP/3 的模型里）。改正后全部一致。

## nginx 的 HTTP/3 接收方（`theories/NgxH3.v`）

源码同上，`src/http/v3/ngx_http_v3_request.c`。检查与 HTTP/2 逐字节相同（包括 HTTP/1 的头部处理函数和 CONNECT、TRACE 的 405），差两处：「无效字段」的判断在伪头分支之前，所以名字里有 `_` 的伪头（如 `:x_y`）被当作普通字段丢掉，而 HTTP/2 的代码会拒绝它；RFC 一侧更严，RFC 9114 下报文层只有一个合规 profile（`h3_conforming_is_p_h3`）。

| 点 | nginx 的取值 | 定理 |
| --- | --- | --- |
| `H3FieldValidation` | 偏差 `DropInvalid` | `ngx3_dev_drop_name` |
| `H3PseudoValueValidation` | 偏差 `DropInvalidPseudo`（新词汇）；字节类仍是 `PlByteClass`，在 HTTP/3 下不合规 | `ngx3_dev_drop_pseudo`、`ngx3_path_is_not_h3_conforming` |
| `H3AuthorityHostAgree` | `true`，逐字节比较，正好是 RFC 9114 的「same value」 | `ngx3_host_same_value` |

另有偏差 `AcceptEdgeWs`（`ngx3_dev_edge_ws`），限制 TRACE 与小写方法（`ngx3_lim_trace`、`ngx3_lim_method`）；Proxy-Connection 与 HTTP/2 一样被拒（`ngx3_refuses_proxy_connection`）。这些也在真实 nginx 上实测过（同上）。

`ngx3_path_is_not_h3_conforming` 是跨文档不对称 A2 在真实实现上的例子：同一个 `:path` 校验器，在 HTTP/2 下合规（`NgxH2.ngx_path_is_byte_class`），在 HTTP/3 下不合规。Host 一侧正相反：nginx 两个版本都逐字节比较，这在 HTTP/3 下正好合规，在 HTTP/2 下是限制。

SETTINGS：nginx 收到对端的 SETTINGS 只记日志（`ngx_http_v3_set_param`），三个参数都不使用，重复的标识符也不报错，所以 `H3DupSetting` 上两种容忍读法对 nginx 没有区别，不记取值。QPACK：Required Insert Count 大于当前插入数时阻塞等待（`ngx_http_v3_check_insert_count`），即 `H3LargerRic = false`，阻塞流数到上限时报错。

## curl 8.24.0 的客户端 profile（没有证明）

第一个客户端 profile。方向与前四个相反：它是响应 profile（`RProfile`），记录 curl 怎样读状态行、字段节、CL/chunked/关闭定界、trailer 和 1xx，规范侧对照 `rstream`。做法同 Tomcat：读源码定取值，再用 `diff/curl.py` 在真实 curl 上实测（1617 段响应，每段分「服务器关闭」和「保持连接再发第二个请求」两种模式）。336 处差异全部归到十二条偏差、四条限制和一条说明里。边界级的偏差有六条（chunk 行跳到 LF、数据后的 CR 串、冒号前空白、Content-Length 溢出、coding 名字的尾部字节、chunked 两次）；另有三条交换层的读法 `RProfile` 表达不了（未要求的 101 当最终响应、无法解析的 `HTTP/` 行当 200、字段节中途关闭当完整），记为 G7。对照服务器侧：nginx 转发带内容的 100 时，curl 和任何 RFC 客户端一样把那段内容读成最终响应。详见 [curl-profile.md](curl-profile.md)。

## 落地顺序

第 1 到 4 步已经完成，第 5 步完成了 chunk 状态机、头部行和请求行。接下来是整条请求的组合，最后才是 H2/H3。

1. ~~**重构 Profile 为决策点目录**~~，已完成：`LineEnd` 与 `ObsFold` 按位置拆开，12 个决策点，四条主定理照旧封闭。S1a 又加了 `PtBareCr`（三个位置）、`PtBareCrChunk`、`PtNulSp`、`PtCtl`（各三个位置，起始行上为 `unit`），H1 共 23 个点。S1c 加了 `PtUserinfo`（absolute-form 里的 userinfo，RFC 9110 §4.2.4），共 24 个点，Profile 有 21 个布尔字段。S2b 起响应方向用单独的 `Response.RProfile`：`rp_base` 是一个 Profile，提供与请求同位置的行、字段节、分帧决策点；`lenient_status_line` 是响应独有的点。同一个实现解析请求和响应时可以做不同选择，所以两者分开。
2. ~~**证 `Allowed = ⋃ p ∈ RfcProfile, Sem p`**~~，已完成（接受分支），见上一节。
3. ~~**把 `stream`、`Agree` 写出来，并把边界唯一性提升到流级别**~~，已完成：`theories/Stream.v`。局部性引理留到偏差进入 schema 之后再证——`req_unique` 已经说明当前片段里没有 RFC 层反例可搜。
4. ~~**扩到完整 HTTP/1.1**~~：request-target 四种形式、Host 值语法、transfer-parameter 的 quoted-string 均已完成，即 `traceability.md` 已知近似表里的第 1、2、5 条。剩下的近似（拒绝状态码、活性、实现上限、代理、响应方向、字段值 CTL）要么不影响分帧，要么属于后续里程碑。
5. **nginx 的精化证明**：chunk 状态机、头部行与请求行已完成（函数模型层，见前三节）。接下来是把三段组合成整条请求、接上 Content-Length/Transfer-Encoding 的处理（`ngx_http_process_request_header`）；C 代码计算这些函数模型：请求行、chunked、头部行、`validate_host` 已经接到 `implementations/nginx/proofs` 的 VST 证明上（`docs/nginx-bridge.md`），`ngx_http_process_request_header` 等组合部分还没有。
6. **H2/H3** 按跨版本分层那一节加入，先 T 层（代理翻译），再 F 层（HPACK/QPACK）。

## 待确认的选择

- **`Opaque` 要不要进 schema。** 它让 schema 能表达任意实现，代价是带 `Opaque` 的 profile 退出搜索。建议保留，并在 CI 里统计还有多少个 `Opaque`，把它当作欠债指标。
- **差分测试的定位。** 不再用于发现偏差。现有的 `diff/` 和 Garden 接入建议保留为回归套件（保证规范改动不倒退）和复现工具（把证明中得到的最小见证跑在真实服务器上），不再做 fuzz。
