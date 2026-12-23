# LR-II-B：与已有 HTTP 形式化工作的逻辑关系（LR21–LR30）

2026-12-23。起点：[`lr-v2.md`](lr-v2.md) 与它的交叉评审。已按 LR-F11–F15 修订。本轮回答：**在显式给出语义域、配置、接受条件与结论之间的对应后，fv-http 的 RFC 请求一致性定理与已有 HTTP 形式化工作之间，究竟具有怎样的逻辑关系？**

范围只限公开证明、数学命题与学术先例。TD、JD、EVAL 的定义与数据都没有改动，没有测试真实软件。新定理在独立模块 `theories/LRBaseline.v`，不含公理。标记：**[证明]**、**[文献]**、**[判断]**、**[未决]**。登记在 [`evidence/lr/round-3/`](../evidence/lr/round-3/)，`make check-lr` 核对。

## 0. 结论

1. **Verilith 与 `req_unique` 互不能由代入得到。** 行尾都是 LF 的请求，两组请求方向合规的 Profile 都接受，Verilith 的严格文法拒绝，它的定理对此没有内容。请求目标为 `a` 的请求，Verilith 接受，没有 Profile 接受，`req_unique` 对此没有内容。[证明，依赖一份手工转写的文法]
2. **「任意两方」的量词本身不是创新。** 只要一族读方里有一个最大元，「任意两方一致」就等价于「最大元的读数在所选观察下唯一」。24 个开关全开的 `lenient` 正是这样的最大元，所以 `req_unique` 归约为一个文法的语义唯一性，加上各开关的单调性。这不是解析树意义下的「文法无歧义」，`lenient` 也不是合规的请求读方，只是证明用的上界；合规子域有自己的最大元 `lenient_req`，结论相同（第 5.1 节）。[证明]
3. **两种陈述互推的充分条件已经查清。** 由任意两方得到固定基准，只要基准的读数在族内出现，且「一致」传递。反过来，只要基准接受两方共同接受的全部输入，并且与同一读数一致的两个读数彼此一致。去掉任何一条，统一的推理规则就会失效；这不等于每个实例都需要这些条件。[证明]
4. **Verilith 只能用固定基准来陈述，这有数学原因。** 它的接收方族含有互相冲突的偏离，例如取首个或取末个 Content-Length。有一处冲突，就不存在读数唯一的共同上界，任意两方一致也就不成立。[证明，用简化模型]
5. **结论的强弱也不可比。** `req_unique` 的结论含整个请求的内容，本轮又证明它给出报文头终点与一个分帧投影的一致。Verilith 则列尽了接收方拒绝的原因，并覆盖有偏差的接收方，这两点 `req_unique` 都没有。[证明][判断]
6. **LC-31 保留登记为领域 N3 候选，不授予；数学一栏定为 N0。** 它是论文的基础贡献，不作为主要的原创性支柱，也不再为它投入。允许的表述见第 8 节。LC-24（报文语言是前缀码）的领域等级维持 N2，机械化由未评定为 N1，因为 ironhttp 自述已对严格文法证明同类结论。[判断]

**核心问题的回答。** 它们是同一问题的两种不同陈述：Verilith 问「严格者接受的，别人会不会读错」，本仓库问「合规者都接受的，会不会读得不同」。两者在严格文法与 RFC 文法都接受的输入上重叠，各自另有对方不覆盖的部分。

## 1. 外部基线（LR21）

| 工作 | 编号 | 公开日期 | 固定到 |
| --- | --- | --- | --- |
| verilith-http 0.1.0 | LB-41 | 2026-11-27 | 上游提交 d5cc6cdf；包 sha256 aa57f705…47a8；crates.io 上唯一版本 |
| lean-http1 | LB-31 | 2026-09-28（首次提交 58a8184） | EV 线固定到 2026-11-20 的 aaf0960 |
| ironhttp | LB-30 | 未核对；README 不写日期 | 2026-12-23 读到的 main，没有固定提交 |
| EverParse | LB-19 | 2019-08 | USENIX Security 2019 |
| verilith-server 0.1.0 | LB-44 | 2026-11-27 | 上游提交 d5cc6cdf；包 sha256 1f06b7ca…db88 |
| Leapfrog | LB-45 | 2022-05 | arXiv v1 |
| Vest | LB-46 | 2025-08 | 会议版 |

本仓库的 `Ambiguity.req_unique` 由提交 `54ac22e2`（2026-12-12）引入。日期只说明目前核实到的公开顺序，不能单独确定成果的先后。[`ev-v4.md`](ev-v4.md) 第 9 节写仓库历史从 2026-12-19 开始，与 git 记录不符；该文档属于 EV 线，这里只指出。

## 2. 外部定理的陈述（LR22）

| 编号 | 工作 | 定理与位置 | 陈述 | 量词 | 前提 | 结论 | 形式 | 读到的程度 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| LT-01 | verilith-http 0.1.0（LB-41） | theorem_request_unique；src/unique.rs:1031 | 严格文法 parse_request(b, max) 在 end 处结束且 request_body 判定分帧为 F，则接收方 c 读出 Accept{head: end, framing: F}；否则 c 拒绝，并且原因只能是：b 以 CR 开头（c 跳过的空行较少），或 c 不接受重复的 Content-Length | ∀ b max c | 严格文法与分帧规则都接受 b | 报文头终点与分帧方式相同；拒绝的情形被列尽，不会停在「还不够」 | FIXED_BASELINE | SOURCE |
| LT-02 | verilith-http 0.1.0（LB-41） | theorem_response_unique；src/unique.rs:1101 | 响应方向的同类陈述，另以请求是否为 HEAD、CONNECT 为参数 | ∀ b max head connect c | 严格文法与分帧规则都接受 b | 同上；拒绝只剩重复 Content-Length 一种 | FIXED_BASELINE | SOURCE |
| LT-03 | verilith-http 0.1.0（LB-41） | theorem_chunked_unique；src/unique_chunked.rs:553 | 严格的分块解码器接受 b，在 k 处结束并解出 out，则每个分块读方 c 都读出 Done{end: k, body: out} | ∀ b c | 严格解码器接受 b | 终点与解出的字节相同；没有拒绝的例外 | FIXED_BASELINE | SOURCE |
| LT-04 | verilith-http 0.1.0（LB-41） | theorem_request_ext、theorem_request_agree；src/lemmas.rs:186、574 | 严格文法一旦对某个前缀作出判定（完整或无效），追加字节不改变结果 | ∀ b c max | 前缀已有判定 | 结果相同 | ONE_PARSER | SOURCE |
| LT-05 | verilith-server 0.1.0（LB-44） | Core 的不变式 prefix_ok；src/conn.rs：first、prefix_ok | 服务器任何时候交给处理程序的请求，恰好是已收字节流按规约切出的前若干条，首尾相接 | ∀ 字节流、切分方式 | — | 与自己的规约一致 | CONFORMANCE | SOURCE |
| LT-06 | lean-http1（LB-31） | no_desync；Http1/Framing.lean:180 | frame m ≠ reject → readerCL m = readerTE m | ∀ m（已解析的抽象报文） | 检查器 frame 不拒绝 | 信任 Content-Length 与信任 Transfer-Encoding 的两种读法给出同样的分帧 | GATE | SOURCE |
| LT-07 | lean-http1（LB-31） | message_boundary_length、message_boundary_chunked、full_message_boundary_length；Http1/Message.lean | 规范写出的报文后接任意字节，读回的恰好是原来的请求行、字段、内容与后续字节 | ∀ 规范报文、后续字节 | 字段规范、不含 CR；分块非空 | 往返 | ROUND_TRIP | SOURCE |
| LT-08 | ironhttp（LB-30） | thm_request_boundary（M2）；README，M2 | 一条请求的字节若是另一条的前缀，则两者是同一条请求 | ∀ 两条符合其文法的请求 | 都在严格文法中 | 语言是前缀码 | ONE_PARSER | README |
| LT-09 | ironhttp（LB-30） | thm_end_to_end（M3）；README，M3；core/src/spec/recipient.rs | 代理转发的请求序列，被每个严格接收方和一个建模的宽松接收方按代理所用的同样边界读出 | ∀ 代理转发的序列；严格接收方，与一个宽松接收方 | 输入是代理自己写出的字节 | 整条流的边界相同 | FIXED_BASELINE | README |
| LT-10 | Leapfrog（LB-45） | Theorem 4.6（算法正确）；§4 | 对两个 P4 自动机与一个初始关系，算法返回真，当且仅当相关的初始配置接受同样的语言 | ∀ 相关的初始配置、数据包 | 两个自动机给定；依赖外部 SMT 求解 | 接受的语言相同 | ANY_TWO | SUMMARY |
| LT-11 | Vest（LB-46） | Theorem 1、Theorem 2；§4.1，图 12 | 写出再读回得到原值；读入再写出得到所读的字节 | ∀ 格式、值、字节 | 一种格式的读方与写方 | 往返；写方单射，读方不可延展 | ROUND_TRIP | SUMMARY |
| LT-12 | EverParse（LB-19） | 定义 2 强前缀性质及其保持；§3 | 读方在某输入上成功并消费 n 个字节，则任何前 n 个字节相同的输入得到同样的结果 | ∀ 两个输入 | 读方具有该性质 | 结果相同 | ONE_PARSER | SOURCE |

形式：FIXED_BASELINE 以一个固定的读方或写方为前提；GATE 固定检查器只作门；ANY_TWO 直接比较两个读方；ONE_PARSER 只谈一个读方或一种语言；ROUND_TRIP 写出再读回；CONFORMANCE 实现与自己的规约一致。读到的程度：SOURCE 是定理陈述的源文本，README 是项目自述，SUMMARY 是经摘录工具阅读的论文。

三点容易忽略：

- `theorem_request_unique` 比「一致或拒绝」更强。它把拒绝的原因列尽，只剩两种，并排除「还不够」。
- 它的基准不是接收方族的一员，而是另写的一份严格文法。
- Verilith 的报文头与分块正文是两条定理，没有找到把它们衔接成「整条请求」或「整条流」的多接收方陈述。verilith-server 有整条流的不变式，但只说服务器与自己的规约一致。

## 3. 本仓库的定理（LR23）

| 编号 | 定理 | 陈述 | 量词 | 前提 | 结论 |
| --- | --- | --- | --- | --- | --- |
| LO3-01 | `Ambiguity.req_unique` | ∀ p q x r₁ k₁ c₁ r₂ k₂ c₂，Req p x r₁ k₁ c₁ → Req q x r₂ k₂ c₂ → req_sim r₁ r₂ ∧ k₁ = k₂ | 24 个开关的全部两组取值（含请求方向不合规的 ws_colon）；全部字节串 | 两组都能推导。前提不含解析器，也不要求 p、q 之一是严格的 | 请求在字段值中连续空格的个数之外相同（req_sim）；剩余字节相同。是否关闭是被投影掉的观察，不比较 |
| LO3-02 | `LRBaseline.req_framing` | 两组 Profile 都接受 x，则报文头终点、分帧方式、正文与剩余字节都相同 | 同上 | 同上 | framing_of 是本仓库定义的观察投影；它对非 CONNECT 请求给出实际读取方式（framing_faithful），与外部分帧类型的对应是 CONDITIONAL |
| LO3-03 | `TDAlpha.rfc_code` | x、y 是 RFC 报文且 x ++ ts = y ++ us，则 x = y | 全部 RFC 报文与后缀 | 字段名与冒号间无空白的 Profile 之并 | 语言是前缀码 |
| LO3-04 | `TDAlpha.rfc_reads` | 按文法读取的读方，无论取哪组选择，都满足 Reads RfcMsg | 全部 Profile；全部由 RFC 报文组成的流 | 流由 RFC 报文写成 | 要么拒绝，要么首条终点正确 |
| LO3-05 | `LRBaseline.req_top` | req_unique 当且仅当 lenient 在 same1 下读数唯一 | 全部 Profile | 每个开关只增加可推导的输入（Mono.Req_mono） | lenient 是证明用的最大元，不是合规的请求读方 |
| LO3-06 | `LRBaseline.req_top_rfc` | ws_colon 关闭的 Profile 中，任意两组一致当且仅当 lenient_req 在 same1 下读数唯一 | 请求方向的合规子域 | 子域有自己的最大元 lenient_req | 两边都成立；论文表述用这一条 |

## 4. 共同词汇与对应（LR24）

| 名称 | 定义 |
| --- | --- |
| 输入域 X | 全部有限字节串 |
| 读方 R c x v | 配置 c 接受 x 并读成 v；不接受就没有 v |
| 基准 S x v | 固定读方接受 x 并读成 v |
| 一致 E u v | 两个读数在所比较的项目上相同 |
| 固定基准一致性 Base | ∀x p u v，S x u ∧ R p x v ⇒ E u v |
| 任意两方一致性 Pair | ∀x p q u v，R p x u ∧ R q x v ⇒ E u v |
| 门内一致性 Gate | ∀x s p q u v，S x s ∧ R p x u ∧ R q x v ⇒ E u v |

| 编号 | 方面 | 本仓库 | Verilith | 关系 | 说明 |
| --- | --- | --- | --- | --- | --- |
| LM-01 | 输入域 | 字节列表 | 字节序列 Seq<u8> | SAME | 都是有限字节串 |
| LM-02 | 读方 | 关系 Req p x r k c，可以有多个推导 | 函数 read_request(b, c) | WIDER | 折行的空格个数由读方自选，所以本仓库用关系 |
| LM-03 | 接受 | 存在推导 | Reading::Accept | SAME | 两边都把整条请求接受与只接受报文头分开：对方在这里只读报文头与分帧 |
| LM-04 | 未完成 | 不在 Req 中 | Reading::Incomplete | ONE_SIDED | 对方的定理排除了「还不够」，req_unique 不谈 |
| LM-05 | 报文头终点 | 全长减去报文头之后的长度 | head | SAME | LRBaseline.ReadsF 的第一项 |
| LM-06 | 分帧方式 | 观察投影 framing_of，由字段与正文长度导出 | framing | CONDITIONAL | 非 CONNECT 请求上，投影与本仓库的正文语义相符（framing_faithful）；与对方分帧类型的对应是手工核对。CONNECT 例外：本仓库认为它没有正文，对方按 Content-Length 判定 |
| LM-07 | 分块正文 | 同一个 Req 推导中 | 另一条定理 theorem_chunked_unique | SPLIT | 对方的两条定理须手工衔接，没有单条陈述 |
| LM-08 | 请求内容 | 方法、目标、版本、字段、正文、尾部字段 | 接收方的读法中没有 | ONE_SIDED | 只有严格文法自己给出方法与字段的位置 |
| LM-09 | 剩余字节 | 结论的一部分 | 可由终点与分帧推出 | CONDITIONAL | 对长度分帧直接推出；分块须借助另一条定理 |
| LM-10 | 基准 | 没有 | 严格文法 parse_request 与 request_body | ONE_SIDED | 对方的基准单独定义，不是接收方族的一员 |
| LM-11 | 配置：行尾 LF | bare_lf_start、bare_lf_fields、bare_lf_trailer | bare_lf | FINER | 本仓库按位置分开；分块行必须 CRLF，对方也允许并列为偏离 |
| LM-12 | 配置：开头空行 | skip_leading_empty | empty_lines | NARROWER | 对方按条数计，本仓库不限条数 |
| LM-13 | 配置：请求行空白 | lenient_request_line | ws_start_line | SAME | 按文字对应 |
| LM-14 | 配置：首个字段前的空白行 | consume_ws_lines | ignore_ws_lines | SAME | 按文字对应 |
| LM-15 | 配置：折行 | unfold_obs_fold_fields、unfold_obs_fold_trailer | unfold | FINER | 对方固定补一个空格；尾部字段对方不解析 |
| LM-16 | 配置：TE 与 CL 并存 | te_with_cl | te_overrides_cl | SAME | 对方另有偏离 cl_wins |
| LM-17 | 配置：重复的 CL | cl_duplicates | cl_list | SAME | 对方另有偏离 cl_pick、cl_prefix、cl_whole_value |
| LM-18 | 配置：HTTP/1.0 中的 TE | te_in_http10 | http10_te | NARROWER | 对方允许任意读法，本仓库只按分块读 |
| LM-19 | 配置：编码参数 | chunked_params、comp_params | te_params | NARROWER | 同上 |
| LM-20 | 配置：其他编码 | other_codings | 无开关，总是接受 | NARROWER | 对方只看最后一个编码 |
| LM-21 | 配置：单独的 CR | bare_cr_start、bare_cr_fields、bare_cr_trailer、bare_cr_chunk | bare_cr_to_sp | FINER | 对方另有偏离 cr_ends_line |
| LM-22 | 配置：NUL | nul_sp_fields、nul_sp_trailer | nul_to_sp | FINER | 对方另有偏离 nul_ends_value |
| LM-23 | 配置：其他控制字符、userinfo | ctl_fields、ctl_trailer、userinfo_ok | 不检查，总是接受 | NARROWER | 对方的模型不查字节类别与目标 |
| LM-24 | 配置：冒号前空白 | ws_colon | ws_before_colon | SAME | 对请求方向，两边都认为违反 RFC 9112 第 5.1 节；它在 Profile 全空间内，不在请求方向的合规子域内 |
| LM-25 | 只有对方有的偏离 | — | cr_ends_line、fold_as_line、nul_ends_value、underscore_dash、cl_whole_value、cl_prefix、cl_pick、cl_wins、te_lines、te_ignored_unless_chunked，及 ChunkReader 的 4 个开关 | ONE_SIDED | Profile 不能表达偏离；本仓库另有 Deviation.v、BodyDev.v 的偏差词汇，不在 req_unique 的范围内 |
| LM-26 | 只有本仓库有的检查 | 目标文法、Host、主版本、Connection 中的控制字符 | 接收方不检查；严格文法查 Host 与主版本 | ONE_SIDED | 拒绝更多不会造成不一致，但会缩小前提 |

关系：SAME 含义相同；FINER 本仓库分得更细；NARROWER 本仓库允许的读法更少；WIDER 本仓库更一般；SPLIT 分在两条定理中；CONDITIONAL 加条件才对应；ONE_SIDED 只有一边有。

这张表由手工核对两边源文本得到，没有机械化，**不构成翻译**。因此，凡是需要整个翻译才能判断的蕴涵，都保留为未决。

唯一转写成 Rocq 的是 Verilith 的报文头文法（`LRBaseline.vh_head`，对应 `spec.rs` 的 `parse_request`）。它只保留报文头在哪里结束。分帧规则没有转写。`LRBaseline.vh_common` 用一条普通请求核对了两边都接受、且终点相同。

## 5. 两种量词结构（LR25）

R 是读方族，S 是基准，E 是「一致」。

| 名称 | 陈述 |
| --- | --- |
| 固定基准 `LRBaseline.Base` | S 接受 x 并读成 u，p 接受 x 并读成 v，则 E u v |
| 任意两方 `LRBaseline.Pair` | p、q 都接受 x，读成 u、v，则 E u v |
| 门内一致 `LRBaseline.Gate` | S 接受 x，且 p、q 都接受 x，则两者的读数一致 |

**由任意两方到固定基准**（`LRBaseline.two_base`）。需要：S 的每个读数，族内有某个读方也读得出，至多相差 E；并且 E 传递。基准在族内时没有别的要求（`LRBaseline.two_base_in`）。基准不在族内时可以不成立（`LRBaseline.two_not_base`）。

**由固定基准到任意两方**（`LRBaseline.base_pair`）。下列三条合起来是**充分条件**。逐条去掉后，统一的推理规则失效：

| 条件 | 去掉后规则失效的例子 |
| --- | --- |
| S 接受两方共同接受的每个输入 | `LRBaseline.base_not_pair`：基准就在族内、E 就是相等，仍不成立 |
| E 传递 | `LRBaseline.base_not_trans`：「相差不超过 1」 |
| E 对称 | `LRBaseline.base_not_sym`：「不大于」 |

「规则不能少这一条」与「结论成立就必有这一条」是两回事，后者不成立：

- **较弱的条件就够。** 对称加传递可以换成一条：E s u 且 E s v 推出 E u v（`LRBaseline.base_pair_euclid`、`LRBaseline.euclid_weaker`）。对 E 而言，这恰好是规则对所有读方族、所有覆盖它的基准都成立的充要条件（`LRBaseline.euclid_exact`）。
- **具体实例可以不需要。** 基准从不接受、读方只有一种读数时，覆盖不成立，两种一致却都成立（`LRBaseline.cover_not_needed`）。
- **p、q 可以是同一个读方。** 所以覆盖条件等于「基准接受任何一个读方接受的输入」（`LRBaseline.cover_one`），任意两方一致也包含每个读方自身的读数一致（`LRBaseline.two_distinct`）。

**差额是什么。** 基准在族内时，任意两方一致恰好等于固定基准一致，加上「基准不接受的输入上两两一致」（`LRBaseline.two_split`）。固定基准对后一部分没有任何约束：无论基准是什么，都能加进两个只在基准之外不一致的读方（`LRBaseline.silent`）。

**有最大元时，三种说法合一**（`LRBaseline.two_top`）。若某个读方 t 能读出其他读方的全部读数，则下面三条等价，对 E 不作任何要求：任意两方一致；以 t 为基准一致；t 自身的读数在 E 下唯一。本仓库的 24 个开关都只增加可推导的输入，`lenient` 就是 t，于是 `LRBaseline.req_top` 把 `req_unique` 化为 `lenient` 的读数唯一。

**有冲突时，读数唯一的上界不存在**（`LRBaseline.conflict_no_top`）。只要两个读方在一个输入上读数不一致，任何包含它们的读方都有两种不一致的读数。Verilith 的接收方族正是这样（`LRBaseline.cl_conflict`，简化模型）。ironhttp 的宽松接收方在字段有误时可以任选分帧，也属于这种情形。

所以两种陈述不是同一思路的强弱两版，而是适用于两类不同的读方族：**只会多接受的族，适合任意两方；会改变读法的族，只能用固定基准。**

### 5.1 「读数唯一」指什么，`lenient` 是什么

**所用的观察是 `LRBaseline.same1`。** 它比较：方法、目标、版本、正文相等；字段与尾部字段逐个同名，值在把连续空格缩成一个之后相等（`SpRun.req_sim`）；剩余字节相等。它**不比较**关闭标志，后者在 `LRBaseline.Reads1` 中被存在量词略去。因此本报告说的是「相对于指定观察的语义唯一性」。以下更强的说法都不能用：

| 更强的说法 | 状态 |
| --- | --- |
| 解析树唯一（形式语言理论中的「文法无歧义」） | 没有证明；就 `Req` 的推导而言不成立，因为下一行的两个请求各有推导 |
| 请求对象严格相等 | 不成立：同一 Profile 可把一处折行读成一个或两个空格（`LRBaseline.same1_not_eq`） |
| 关闭决定相同 | 不成立：关闭总是允许的（`LRBaseline.close_free`） |

**Profile 全空间不等于请求方向的合规空间。** RFC 9112 第 5.1 节要求服务器拒绝字段名与冒号之间有空白的请求，所以开关 `ws_colon` 只对响应合规。

| 对象 | 用途 |
| --- | --- |
| `lenient` | 全空间的最大元，是证明用的辅助文法；它比合规子域宽，不是合规的请求读方 |
| `lenient_req` | `ws_colon` 关闭、其余 23 个开关打开；请求方向合规子域的最大元 |

子域上的结论单独证明：任意两组一致，当且仅当 `lenient_req` 的读数唯一，而且两边都成立（`LRBaseline.req_top_rfc`）。对外表述用这一条。「其余 23 个开关对请求合规」来自 `Spec.v` 对 RFC 条文的整理，是规约假设，不是定理。

## 6. 结论的强度（LR26）

| 项目 | `req_unique` 与 `req_framing` | `theorem_request_unique` 与 `theorem_chunked_unique` |
| --- | --- | --- |
| 报文头终点 | 有 | 有 |
| 分帧方式 | 有，指投影 `framing_of` | 有 |
| 正文终点与内容 | 有 | 分块由第二条定理给出 |
| 剩余字节 | 有 | 可由前几项推出，没有单独陈述 |
| 方法、目标、字段、尾部字段 | 有，折行空格个数除外 | 没有 |
| 拒绝的原因 | 没有 | 列尽，至多两种 |
| 排除「还不够」 | 没有 | 有 |
| 响应方向 | 不在本定理内 | 有 |

「有」是对各自前提内的输入而言，所以这张表只比较结论的项目，不比较定理。对某些项目一致，不推出对其他项目一致（`LRBaseline.part_not_whole`）。

**「分帧方式」是一个投影。** `LRBaseline.framing_of` 由本仓库定义：有 Transfer-Encoding 字段时为「分块」，否则为正文长度。要分开三件事：

| 陈述 | 状态 |
| --- | --- |
| 两组 Profile 都接受时，投影相同 | 已证明（`LRBaseline.req_framing`） |
| 投影说明正文实际怎样读取 | 对 CONNECT 以外的方法已证明（`LRBaseline.framing_faithful`）；CONNECT 一律没有正文，投影不反映这一点 |
| 投影与 Verilith 的分帧类型含义相同 | 没有证明；LM-06 登记为 CONDITIONAL。CONNECT 上两边确实不同，对方按 Content-Length 判定 |

**按实例比较。** 两条都已证明的命题，在实质蕴涵的意义下互相蕴涵，这没有信息。有意义的问题是：把一条定理代入具体对象，能否得到另一条的每个实例。答案在两个方向都是否：

| 输入 | 本仓库 | Verilith 的严格文法 | 定理 |
| --- | --- | --- | --- |
| 行尾都是 LF 的普通请求 | 两组不同的、请求方向合规的 Profile 接受，`strict` 拒绝 | 拒绝 | `LRBaseline.lf_not_vh` |
| 请求目标为 `a` 的普通请求 | 没有 Profile 接受 | 接受 | `LRBaseline.vh_not_rfc` |

第二行中，该请求只有一个 Host 字段，所以也通过 Verilith 的分帧规则；这一步是手工核对。

## 7. 可信基（LR27）

| 编号 | 工作 | 规约（文法假设） | 模型假设 | 工具 | 公理 | 不在证明内 | 本轮核对 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| LU-01 | fv-http | RFC 文法与 24 个开关的写法（Grammar.v、Spec.v）；其中 ws_colon 只对响应合规，请求方向取它关闭的子域 | req_unique 不用接收方模型：Profile 就是文法的参数；请求方向的合规子域内不含偏离 | Rocq 内核 | 无（Print Assumptions） | 真实读方是否符合某个 Profile | 本轮重新编译并核对 |
| LU-02 | verilith-http 0.1.0 | src/spec.rs、src/chunked.rs 的状态机 | src/rfc.rs 的接收方模型，自述为受信任 | Verus、Z3、Rust 编译器；若干 SIMD 指令规约 | 未核对 | 适配层代码；真实接收方是否落在模型中；只认整个值为 chunked、区分大小写的读方不在模型内 | 只读陈述与模型，没有运行 Verus |
| LU-03 | verilith-server 0.1.0 | 同 LB-41，另加连接层规约 | 无：只对自己的规约 | 同上，加操作系统接口与密码库 | 未核对 | 事件循环、HTTP/2 与 HTTP/3 的胶合代码 | 只读陈述 |
| LU-04 | lean-http1 | Msg、frame、readerCL、readerTE 的定义 | 两个读法就是模型 | Lean 4 内核 | 自述：Lean 的三条标准公理 | 折行、分块扩展、尾部字段；真实解析器 | 没有运行 |
| LU-05 | ironhttp | 由 RFC 导出的规约，自述须人工评审 | core/src/spec/recipient.rs 的宽松接收方 | Verus、Z3 | 自述：核心中没有 assume 与 external_body | 事件循环外壳、部署假设 S-1 至 S-17、两种模型之外的后端 | 没有运行；定理只读到自述 |
| LU-06 | Leapfrog | P4 自动机的定义 | 无 | Rocq 内核、公理 K、SMT 求解器与打印插件 | Streicher 公理 K | 完备性与终止性；联合接受时的存储一致没有机械化 | 没有运行 |
| LU-07 | Vest | 格式定义与组合子性质的陈述 | 无 | Verus、Z3、rustc | 未核对 | 格式定义是否符合标准 | 没有运行 |
| LU-08 | EverParse | 格式描述与组合子性质的陈述 | 无 | F*、Z3、KreMLin 与 C 编译器 | 未核对 | 格式描述是否符合标准 | 没有运行 |

三类假设要分开：文法假设是规约是否写对；模型假设是真实接收方是否像模型；工具假设是证明助手是否可靠。证明助手只减小第三类。Verilith 与 ironhttp 能谈有偏差的接收方，代价正是多一份受信任的模型。

## 8. 其他先例与 LC-31 的重评（LR28，LR29）

**与各项先例的关系。**

- **lean-http1**：`no_desync` 是门内一致，读方只有两个，输入是已解析的报文。边界定理是规范写法的往返。两者都不涉及任意字节上的两个宽松读方。
- **ironhttp**：`thm_request_boundary` 说严格文法的请求互不为真前缀，即前缀码，与 `rfc_code` 同类。`thm_end_to_end` 以代理写出的字节为基准，结论到整条流，这一点比 `req_unique` 走得更远；本仓库的对应结论在 `Stream.v` 与各组合定理中，本轮没有逐项比较。只读到自述。
- **Leapfrog**：少数真正直接比较两个解析器的工作。它判定两个给定的 P4 自动机是否接受同样的语言，不是对一族读方的全称结论；「都接受时读数对应」的变体没有机械化；没有处理 HTTP。
- **Vest、EverParse**：一种格式的往返、单射与强前缀性质。它们不比较两个读方。
- **没有读到的**：Proven-Commons/http、stdhttp-verify、zttp PR 289，抓取服务限流。它们可能含有相关结论，所以下面的判断仍是候选。

**对 LC-31 的裁决：保留为领域 N3 候选，再次收窄。**

| 一栏 | 等级 | 理由 |
| --- | --- | --- |
| 数学 | N0 | 归约为最大文法在指定观察下的语义唯一性，是经典结构 |
| 机械化 | N2 | 任意字节输入、完整请求内容、24 个开关有工作量，但同类机械化已有先例 |
| 领域 | N3，候选 | 读到的先例都以严格的读方或写方为前提；没有一条覆盖「严格解析器拒绝，而两个请求方向的合规读方都接受」的输入。只登记，不授予 |

Verilith 的接收方模型关闭偏离之后，可能也两两一致（LI-65，未决）。这个答案单独不改变等级。肯定的答案还需要论域覆盖、观察对应与定理推导，才能说本陈述是它的推论；否定的答案也不证明本仓库原创。候选的分量在宽松文法的完整范围与请求内容，不在陈述的形式。

**允许的表述。**

> 在本仓库形式化的请求文法范围内（RFC 9110、9112），取请求方向的合规子域（字段名与冒号之间不允许空白，其余 23 个开关任取），对任意字节输入，任意两组选择只要都接受，就读出相同的方法、目标、版本、字段、正文、尾部字段（字段值中连续空格的个数除外）与剩余字节，报文头终点也相同；是否关闭连接不在比较之内。等价地说：子域内最宽松的文法在这一观察下读数唯一，而每个开关只增加接受的输入，不改变读法。这是相对于指定观察的语义唯一性，不是解析树意义下的文法无歧义。前提不要求任何严格解析器接受该输入。证明在 Rocq 中，不依赖公理。

**不得使用的表述。**

- 首次证明 HTTP/1.1 分帧无歧义，或首次机械化证明接收方之间的一致性。
- 「任意两方」比「固定基准」更强，或本仓库的定理强于 Verilith 的定理。
- 该定理覆盖有偏差的接收方，或排除了请求走私。
- 数学上的创新，或由量词结构带来的创新。
- 以提交日期早晚主张优先权。
- 文法无歧义而不注明所用的观察，或称 lenient 为合规的请求读方。
- 作为论文的主要原创性支柱。

使用时必须引用 Verilith（LB-41）、lean-http1（LB-31）与 ironhttp（LB-30）。

**新颖性登记。**

| 对象 | 数学 | 机械化 | 领域 | 评审状态 | 理由 | 条件 |
| --- | --- | --- | --- | --- | --- | --- |
| LI-44、LI-45、LI-46、LI-47、LI-48、LI-49、LI-50、LI-51、LI-53、LI-54、LI-55、LI-56、LI-57、LI-58、LI-59 | N0 | N0 | N1 | SELF_ASSESSED | 由定义直接得到；用处是说清两种陈述各自少说了什么 | 无 |
| LI-68、LI-69、LI-70、LI-71、LI-73 | N0 | N0 | N1 | SELF_ASSESSED | 对前述条件与观察的限定，由定义或小例子得到 | 无 |
| LI-72、LI-74 | N0 | N1 | N1 | SELF_ASSESSED | 把 LI-60、LI-61 限定到合规子域与非 CONNECT 请求 | 无 |
| LI-52、LI-60 | N0 | N1 | N1 | SELF_ASSESSED | 「一族读方有最大元时，两两一致就是最大元的读数唯一」。它说明 LC-31 的量词结构本身不是数学上的新内容 | 无 |
| LI-61、LI-62、LI-63、LI-64 | N0 | N1 | N2 | SELF_ASSESSED | 与已有工作的逐例比较 | 无 |
| LC-31 | N0 | N2 | N3 | CANDIDATE | 数学上等价于最大文法在指定观察下的语义唯一性，加上各开关的单调性，是经典结构；机械化上，任意字节输入、完整请求内容、24 个开关的规模有工作量，但同类机械化已有先例；领域上，已读到的先例都以一个严格的读方或写方为前提，没有一条覆盖「严格解析器拒绝、而两个请求方向的合规读方都接受」的输入 | 候选；须独立评审。降为 N2 需要同时查明：先例的输入域与配置覆盖这里的合规子域，其观察对应到 same1，并且由先例的定理能推出本陈述。LI-65 单独得到肯定答案不足以降级，得到否定答案也不证明原创。不为确认这一项继续投入 |
| LC-24 | N0 | N1 | N2 | SELF_ASSESSED | 前缀码是经典概念；ironhttp 自述已对其严格文法证明同类结论（LT-08）。剩下的差别是语言取全部宽松选择之并 | 无 |

## 9. 综合定位（LR30）

| 贡献 | 现状 |
| --- | --- |
| 合规子域内最宽松请求文法的语义唯一性与各开关的单调性 | 可以陈述，须用第 8 节的表述并引用先例 |
| 说明「固定基准」与「任意两方」各自覆盖哪些输入 | 可以陈述为比较方法，不主张新数学 |
| 同时评价组件抽象、组合、独立标准与解释能力 | 本轮没有涉及，不下结论 |

对第二轮报告的更正：

- lr-v2 第 8 节说 Verilith 没有整条流的陈述。这对 verilith-http 成立；同一项目的 verilith-server 有一条，但只谈自己与规约一致（LT-05）。
- lr-v2 第 8 节说 ironhttp 没有新增信息。本轮读到它的自述与宽松接收方模型。
- LI-42、LI-43 由本轮取代。

**仍然开放的问题。**

| 编号 | 顺序 | 问题 | 什么会否定它 |
| --- | --- | --- | --- |
| LN-2 | 1 | 操作完备壳与稳定划分（评审要求立即启动，见 LR-III-A） | 见 lr-v2 第 9 节 |
| LN-8 | 2 | Verilith 的接收方族关闭偏离后，任意两方是否一致？（LI-65）评审决定暂缓 | 其接收方模型在某两组 RFC 选择下读数不同 |
| LN-9 | 3 | 不纳入 LR 下一阶段。本仓库能否加入偏差读方，得到「严格 Profile 接受则偏差读方一致或拒绝」？本仓库的偏差目前分散在 Deviation、BodyDev 等模块，没有查到对它们统一量化的陈述 | Deviation、BodyDev、Pair 等已有模块已给出同样强的结论（本轮没有逐一核对） |

评审决定：立即启动 LN-2，暂缓 LN-8，LN-9 不纳入下一阶段。与 Verilith 的比较到此结束。

## 10. 任务答案

| 编号 | 任务 | 问题 | 回答 | 依据 |
| --- | --- | --- | --- | --- |
| LG-21 | LR21 | 外部基线固定在哪里？ | Verilith 两个软件包固定到上游提交 d5cc6cdf 与包校验和；其余写明所读版本。日期只作公开顺序 | LB-41、LB-44、LB-31、LB-30 |
| LG-22 | LR22 | 外部定理究竟说了什么？ | Verilith 是固定基准形；lean-http1 的 no_desync 是门内一致；ironhttp 以代理的输出为基准，另有一条前缀性定理 | LT-01、LT-03、LT-06、LT-08、LT-09 |
| LG-23 | LR23 | 本仓库的对应定理怎样标准化？ | req_unique 是任意两方形；另证明它给出报文头终点与分帧投影的一致；论文表述用合规子域上的形式 | LO3-01、LO3-02、LO3-06、LI-61、LI-72、LI-74 |
| LG-24 | LR24 | 两边能否用同一套词汇陈述？ | 能：输入、读方、基准、一致四项。配置只有逐字段的对应，没有机械化的翻译 | LM-01、LM-10、LM-25 |
| LG-25 | LR25 | 两种量词结构是什么关系？ | 互不直接推出。各自的充分条件已证明；逐条去掉后，统一的推理规则失效，但个别实例仍可能成立。有最大元时，任意两方一致就是它的读数唯一 | LI-44、LI-46、LI-51、LI-52、LI-68、LI-70 |
| LG-26 | LR26 | 结论谁强谁弱？ | LC-31 的结论项目更多，含请求内容；Verilith 另外列尽了拒绝的原因，并排除「还不够」。两边都有对方没有的部分 | LI-61、LI-58、LM-04、LM-08 |
| LG-27 | LR27 | 各自信任什么？ | 文法假设两边都有；Verilith 与 ironhttp 另有受信任的接收方模型，所以能谈偏差；req_unique 没有用到，所以不谈 | LU-01、LU-02、LU-05 |
| LG-28 | LR28 | 还有哪些公开先例？ | lean-http1、ironhttp、Leapfrog、Vest、EverParse 已对照，没有一条直接陈述 LC-31；三个仓库的内容没有读到 | LT-06、LT-07、LT-08、LT-09、LT-10、LT-11、LT-12 |
| LG-29 | LR29 | LC-31 怎么处理？ | 保留登记为领域 N3 候选，不授予；数学定为 N0；不作为论文的主要原创性支柱，不再为它投入 | LC-31、LI-60、LI-62、LI-63 |
| LG-30 | LR30 | 可以对外怎样陈述？ | 只用第 8 节的允许表述，并引用三项先例；LC-24 的领域等级维持 N2，机械化定为 N1 | LC-31、LC-24 |

## 11. 蕴涵关系登记

| 编号 | 左 | 关系 | 右 | 仓库内结论 | 外部语义对应 | 端到端翻译 | 前提或缺少的条件 | 定理 | 见证 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| LI-44 | 任意两方一致 | ⟹ | 固定基准一致 | PROVED | NONE | NOT_APPLICABLE | 基准的每个读数，族内某个读方也读得出（相差 E）；E 传递 | `LRBaseline.two_base` | — |
| LI-45 | 任意两方一致 | ⟹ | 固定基准一致 | PROVED | NONE | NOT_APPLICABLE | 基准本身在族内；对 E 没有要求 | `LRBaseline.two_base_in` | — |
| LI-46 | 固定基准一致 | ⟹ | 任意两方一致 | PROVED | NONE | NOT_APPLICABLE | 两方共同接受的输入，基准都接受；E 对称且传递 | `LRBaseline.base_pair` | — |
| LI-47 | 固定基准一致，基准在族内，E 为相等 | ⟹ | 任意两方一致 | REFUTED | NONE | NOT_APPLICABLE | 缺覆盖条件 | `LRBaseline.base_not_pair` | 基准从不接受；另两方读数不同 |
| LI-48 | 固定基准一致，且覆盖 | ⟹ | 任意两方一致 | REFUTED | NONE | NOT_APPLICABLE | E 对称而不传递 | `LRBaseline.base_not_trans` | E 为「相差不超过 1」，读数 0、1、2 |
| LI-49 | 固定基准一致，且覆盖 | ⟹ | 任意两方一致 | REFUTED | NONE | NOT_APPLICABLE | E 传递而不对称 | `LRBaseline.base_not_sym` | E 为 ≤，基准读数 0 |
| LI-50 | 任意两方一致 | ⟹ | 固定基准一致 | REFUTED | NONE | NOT_APPLICABLE | 基准不在族内 | `LRBaseline.two_not_base` | 族内都读成真，基准读成假 |
| LI-51 | 任意两方一致 | ⟺ | 固定基准一致 ∧ 基准不接受处的两两一致 | PROVED | NONE | NOT_APPLICABLE | 基准在族内且是否接受可判定；E 对称且传递 | `LRBaseline.two_split` | — |
| LI-52 | 任意两方一致 | ⟺ | 最大者的读数在 E 下唯一；也等价于以它为基准的一致 | PROVED | NONE | NOT_APPLICABLE | 族内有一个读方能读出其他读方的全部读数；对 E 没有要求 | `LRBaseline.two_top` | — |
| LI-53 | 有两方在同一输入上读数不一致 | ⟹ | 不存在读数唯一的共同上界 | PROVED | NONE | NOT_APPLICABLE | 无 | `LRBaseline.conflict_no_top` | — |
| LI-54 | 固定基准一致 | ⟹ | 门内任意两方一致 | PROVED | NONE | NOT_APPLICABLE | E 对称且传递 | `LRBaseline.base_gate` | — |
| LI-55 | 门内任意两方一致 | ⟹ | 固定基准一致 | PROVED | NONE | NOT_APPLICABLE | 作门的读方在族内 | `LRBaseline.gate_base` | — |
| LI-56 | 「读数与基准相同，或者拒绝」 | ⟹ | 固定基准一致 | PROVED | NONE | NOT_APPLICABLE | 每个读方至多一个读数 | `LRBaseline.verdict_base` | — |
| LI-57 | 固定基准一致 | ⟹ | 基准不接受处的任何一致 | REFUTED | NONE | NOT_APPLICABLE | 基准的读数唯一，且在 x₀ 不接受；E 不是全关系 | `LRBaseline.silent` | 任取这样的基准，都能加进两个只在 x₀ 上不一致的读方 |
| LI-58 | 对某些项目一致 | ⟹ | 对其他项目一致 | REFUTED | NONE | NOT_APPLICABLE | — | `LRBaseline.part_not_whole` | 第一项总相同，第二项随配置变 |
| LI-59 | 更强的一致 | ⟹ | 更弱的一致 | PROVED | NONE | NOT_APPLICABLE | E 蕴涵 E′ | `LRBaseline.two_weaken` | — |
| LI-60 | LC-31（req_unique） | ⟺ | lenient 在指定观察 same1 下读数唯一 | PROVED | NONE | NOT_APPLICABLE | 每个 Profile 的推导在 lenient 下也成立（Mono.Req_mono） | `LRBaseline.req_top` | — |
| LI-61 | 两组 Profile 都接受 | ⟹ | 报文头终点、分帧方式、正文、剩余字节都相同 | PROVED | NONE | NOT_APPLICABLE | 无 | `LRBaseline.req_framing` | — |
| LI-62 | LC-31 的每个实例 | ⟹ | 也是 theorem_request_unique 的实例 | REFUTED | MANUAL | OPEN | 对方文法的手工转写 vh_head 正确 | `LRBaseline.lf_not_vh` | 行尾都是 LF 的请求：两组 Profile 接受，严格文法拒绝 |
| LI-63 | theorem_request_unique 的每个实例 | ⟹ | 也是 LC-31 的实例 | REFUTED | PARTIAL | OPEN | 同上；该输入通过对方的分帧规则是手工核对 | `LRBaseline.vh_not_rfc` | 请求目标为 a：对方接受报文头，没有 Profile 接受 |
| LI-64 | 对方的接收方族 | ⟹ | 任意两方一致 | REFUTED | PARTIAL | OPEN | 只取 Content-Length 的「首个算」与「末个算」两种读法，作简化模型；与 rfc.rs 的对应是手工核对 | `LRBaseline.cl_conflict` | 两行 Content-Length：3 与 5 |
| LI-65 | 对方的接收方族，关闭全部偏离并固定两个自由读法 | ⟹ | 任意两方一致 | OPEN | OPEN | OPEN | 对方没有陈述；本仓库没有机械化其接收方模型 | — | — |
| LI-66 | LC-31 | ⟹ | lean-http1 的 no_desync | OPEN | OPEN | OPEN | no_desync 的输入是已解析的报文，没有字节层的对应 | — | — |
| LI-67 | rfc_code | ⟹ | ironhttp 的 thm_request_boundary | OPEN | OPEN | OPEN | 需要对方严格文法包含于 RfcMsg；只读到自述 | — | — |
| LI-68 | 固定基准一致 | ⟹ | 任意两方一致 | PROVED | NONE | NOT_APPLICABLE | 两方共同接受的输入，基准都接受；与同一读数一致的两个读数彼此一致（弱于对称加传递） | `LRBaseline.base_pair_euclid`、`LRBaseline.sym_trans_euclid`、`LRBaseline.euclid_weaker` | — |
| LI-69 | 「与同一读数一致的两个读数彼此一致」 | ⟺ | 对任何读方族与覆盖它的基准，固定基准一致都推出任意两方一致 | PROVED | NONE | NOT_APPLICABLE | 无 | `LRBaseline.euclid_exact` | — |
| LI-70 | 固定基准一致与任意两方一致同时成立 | ⟹ | 基准接受两方共同接受的输入 | REFUTED | NONE | NOT_APPLICABLE | — | `LRBaseline.cover_not_needed` | 基准从不接受，读方只有一种读数 |
| LI-71 | 任意两方一致 | ⟺ | 不同的两方一致 ∧ 每一方自身的读数一致 | PROVED | NONE | NOT_APPLICABLE | 读方是否相同可判定 | `LRBaseline.two_distinct` | — |
| LI-72 | LC-31 限于请求方向的合规子域（ws_colon 关闭） | ⟺ | lenient_req 在 same1 下读数唯一 | PROVED | NONE | NOT_APPLICABLE | 子域内每个 Profile 的推导在 lenient_req 下也成立 | `LRBaseline.req_top_rfc` | — |
| LI-73 | 两个读数在 same1 下相同 | ⟹ | 请求相等，且关闭标志相同 | REFUTED | NONE | NOT_APPLICABLE | — | `LRBaseline.same1_not_eq`、`LRBaseline.close_free` | 同一 Profile 把一处折行读成一个或两个空格；同一输入可以关闭也可以不关闭 |
| LI-74 | 请求被接受，且方法不是 CONNECT | ⟹ | framing_of 给出正文实际的读取方式 | PROVED | NONE | NOT_APPLICABLE | 无；CONNECT 一律没有正文，该投影不反映这一点 | `LRBaseline.framing_faithful` | — |

三栏分开读。仓库内结论：PROVED 有定理，REFUTED 有反例，OPEN 未决。外部语义对应：NONE 不涉及外部对象，MANUAL 手工转写，PARTIAL 只转写了一部分或用简化模型，OPEN 没有建立。端到端翻译：凡涉及外部对象的都是 OPEN，所以 LI-62、LI-63、LI-64 的 REFUTED 只说明仓库内的转写。第二轮的 LI-42、LI-43 由本轮取代：按实例比较，两个方向都不成立（LI-62、LI-63）。

## 12. 新增文献

| 编号 | 文献 | 方向 | 阅读程度 |
| --- | --- | --- | --- |
| LB-44 | verilith（crates.io 软件包）, [verilith-server 0.1.0](https://docs.rs/verilith-server/0.1.0/verilith_server/), crates.io，2026-11-27 发布 | HTTP 形式化 | 全文 |
| LB-45 | R. Doenges 等, [Leapfrog: Certified Equivalence for Protocol Parsers](https://arxiv.org/abs/2205.08762), PLDI 2022 | 已验证解析 | 摘录 |
| LB-46 | Y. Cai 等, [Vest: Verified, Secure, High-Performance Parsing and Serialization for Rust](https://www.usenix.org/conference/usenixsecurity25/presentation/cai-yi), USENIX Security 2025 | 已验证解析 | 摘录 |

## 13. 局限

- 检索仍是定向的，不支持「没有先例」。三个公开仓库没有读到，ironhttp 只读到自述。
- Verilith 的报文头文法是手工转写，没有与 Verus 核对；它的分帧规则与接收方模型没有转写。没有运行 Verus、Lean 或任何外部证明。
- `cl_conflict` 只用两种 Content-Length 读法的简化模型。
- 第 5 节的结果都很初等，用途是澄清比较，不主张是新数学。
- 等级是单人判断，没有独立评审。

## 14. 复现

`make check-lr` 核对三轮的登记与报告；`theories/LRBaseline.v` 随 `dune build theories` 编译。其中 34 个定理与引理经 `Print Assumptions` 确认不依赖公理。
