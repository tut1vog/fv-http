# FS-II　HTTP/2 的多解释、合规与来源执行（FS31–FS42）

**状态：已闭合（2027-01-01）。** 评审为 A−，裁决是三项整改后闭合，FS-F08 至 FS-F10 已整改。HTTP/3 部分由 FS-III 承接。 登记为 [FS-S4、FS-S5 与 FS-S7 的 HTTP/2 部分](research-goals.md#fs-work)，依据是 [FS-I-A 的十项裁决](fs-i-a.md#rulings)。冻结的 SD 与 HF 都没有改动，总裁决不变。

**本阶段得到什么**

1. HS-F387 完成，限定条件见[第一节](#hsf387)。对任意两端的执行，“两端都按 HF 的规则行事”等价于“去掉拒绝事件后，它是一次 `HFXH2Wire.WRun`”（`FSH2Dom.exact_own`、`FSH2Dom.exact_any`）。登记来源之后仍然成立（`FSH2Src.source_exact`），失步的判定可以在两个域之间搬动（`FSH2Src.move_plus`）。
2. 负窗口的三种读法进入联合执行。每一端各选一种读法和一个规范等级，互不影响（`FSH2Conf.conf_mix`）。各种选择之间的包含关系完全确定（`FSH2Conf.conf_exact`）。
3. 合规域比原来窄，也更接近条文：加入了流量控制、SETTINGS 的内容与次序、帧长上限和并发流上限。HSD-H2-05 只剩优先级没有检查。
4. 合规不蕴含事务归属。任何读法、任何等级下，都有同一条合规连接上的三次执行，一次没有失步，两次有（`FSH2Use.conf21_open`）。
5. 两项端点前提的归属已分清。协议规定了客户端把哪条流认作哪个请求的响应，没有规定客户端内部怎样使用字节，也没有规定响应内容由谁产生（`FSH2Resp.filing_split`、`FSH2Resp.well_but_astray`）。
6. 同一条合规连接上，来源登记不同，SD 2.1 的裁决可以不同（`FSH2Resp.reuse_for`、`FSH2Resp.reuse_from`，都是存在性结论）。对每一次合规执行都成立的是：已使用的字节，其响应登记的来源不是使用它的请求，就有失步（`FSH2Reuse.other_source`）。
7. SK 可以直接引用的加强入口是 `FSH2Entry.MessageConf21`，它在连接合规之外还要求消息格式正确。

<a id="hsf387"></a>
## 一、合规域与来源执行域（FS31–FS33）

`HFXH2Wire.WRun` 让两端按同一台机器行事，`HFXH2Free.IRun` 让每一端自行陈述读写的含义，`TRMade2.RRun` 再登记响应的来源与使用。

| 条件 | 是否必要 |
| --- | --- |
| 从 `WRun` 到 `IRun` | 不需要任何条件（`FSH2Dom.wire_lines`） |
| 两端都按规则行事 | 必要。有的执行无论取什么策略和上限都不是 `WRun`（`FSH2Dom.conform_needed`） |
| 动态表大小能用 32 位表示（`sized`） | 必要，但不排除真实连接：反例用了 SETTINGS 帧写不出的大小（`FSH2Dom.size_needed`） |
| 去掉拒绝事件 | 必要，`WRun` 没有这种事件（`FSH2Dom.refusal_needed`）。去掉之后仍是执行（`FSH2Dom.refusals_off`） |

拒绝事件不影响来源、使用与失步（`FSH2Src.drop_same`）。`FSH2Src.move_domain` 给出一般形式：与拒绝事件无关的性质，在合规的 `RRun` 上成立当且仅当在 `WRun` 之上的 `RRun` 上成立。每个 `WRun` 都可以带任何来源登记（`FSH2Src.every_source`），所以这项对应没有说来源是对的。

**引用 HS-F387 时必须同时写明三项限定：**

1. 原始执行满足 `IRun` 或 `RRun` 的运行规则，并且两端都合规。
2. 对应的是去掉拒绝事件之后的执行。
3. 动态表大小满足 `sized`。

它解决的是两个执行模型之间的语义对应，使用的合规是 HF 原有的 `Behaves`。第二节加入流量控制等义务后的 `Conf` 是其中进一步收紧的执行域，包含关系是 `FSH2Conf.conf_conforming` 与 `FSH2Conf.conf_wired`。反向没有主张，也没有单独证明。

## 二、每一端的合规（FS34、FS35、FS37）

`FSH2Conf.EndConf` 只看一端自己的事件。它由四部分组成：

| 部分 | 内容 | 条文 |
| --- | --- | --- |
| `Behaves` | HF 原有的规则：分帧、HPACK、流状态、GOAWAY | 见[审计表](hs-domain-audit-v1.md) |
| `flow_of r` | 所发 DATA 的流量控制，按读法 `r` 处理负窗口 | [9113 §5.2、§6.9](https://www.rfc-editor.org/rfc/rfc9113.html#section-6.9) |
| `ctl_of` | 首帧是 SETTINGS；帧长不超过对端允许的值；打开的流不超过对端允许的数量；SETTINGS 的取值合法；不确认没有收到的 SETTINGS | §3.4、§4.2、§5.1.2、§6.5 |
| `level_of` | SHOULD 级要求关闭前发送 GOAWAY | §6.8 |

**等级的范围。** SHOULD 级目前只比 MUST 级多检查一项，即关闭前发送 GOAWAY（§6.8）。它不代表 HTTP/2 的全部 SHOULD 条文。

读法有四个取值。`Lit`、`Def`、`Len` 是 D7 保留的三种。`Cau` 是未决项 `caused`，单独保存，不属于 `Formal`。加上两个等级，两端合计有 64 种参数组合，其中 36 种只用正式读法。工程默认值仍是 `Def`，它与已有的流量控制语义相同（`FSH2Local.run_def`）。

**HTTP/2 审计中过宽项的处理**

| 条目 | 处理 |
| --- | --- |
| HSD-H2-05：流量控制、SETTINGS 内容、并发流数 | 已进入 `EndConf` |
| HSD-H2-05：优先级 | 没有检查。它不影响消息边界与关联 |
| HSD-H2-06：消息格式 | 写成单独的发送方义务 `FSH2Msg.Asks`、`FSH2Msg.Answers`，见第五节。伪头部取值检查到哪一级仍是 Unresolved，所以保留为参数 |

没有写进来的还有：对端最终是否会确认 SETTINGS（有限的执行无法说明它永远缺失）、接收方自己限额的执行、服务器推送、CONNECT 之后的隧道。

## 三、联合执行（FS36）

`FSH2Conf.Conf` 只由两部分组成：两端各自的合规，以及 `IRun`。后者说明读到的字节是对端写出字节的开头。定义里没有出现事务、来源、使用或失步。

- **保守。** 每次合规执行都属于原有的 `HSH2Origin.H2Normal`（`FSH2Conf.conf_normal`），已有定理可以直接使用。
- **非空。** 每种等级与读法的组合都有完整的请求、响应、GOAWAY 与关闭（`FSH2Conf.there_is`）。
- **可以混合。** 两端可以采用不同的读法与等级（`FSH2Conf.conf_mix`）。
- **严格嵌套。** 每一端上都是 `Cau` ⊂ `Lit` ⊂ `Def` ⊂ `Len`，SHOULD ⊂ MUST。分离的执行能够继续到响应阶段，并且另一端取最窄的读法（`FSH2Conf.readings_joint`）。
- **两种集合次序相同。** 固定策略与上限时的执行集合，和不看配置的行为集合，包含关系一致（`FSH2Conf.conf_exact`、`FSH2Conf.conf_exact_sets`）。

## 四、接到 SD 2.1（FS38）

`FSH2Use.Conf21` 是连接合规的 `RRun`。

1. 任何合规连接都可以带任何来源登记（`FSH2Use.conf21_onto`）。
2. 在 `Conf21` 上，SD 2.1 的失步就是 `Astray`（`FSH2Use.conf21_verdict`）。流量控制的读法不改变这一点。
3. `FSH2Use.conf21_open` 说明合规定义没有偷偷包含待证的结论。同一条连接上，来源与使用都正确时没有失步；只让来源属于另一个请求，或者只让客户端不按流使用，都有失步。

SK 可以用三种形式陈述命题：

| 形式 | 定义 |
| --- | --- |
| 对所有正式读法 | `FSH2Use.all_formal21`：等价于只证明两端都取 `Len` |
| 只对一种读法 | `FSH2Use.Within21` |
| 在来源明确的附加条件下 | `FSH2Use.Given21`；现有实例是 `FSH2Use.given21`，条件为 `TRMade2` 的三项端点前提 |

DELTA 只需分别证明每一端合规，再用 `FSH2Use.ends_fit` 合成联合执行。

## 五、请求与响应的关联（FS39–FS41）

**服务器一侧。** HTTP/1.1 有“作答时方法未知”的争议（H₀ 与 H₁）。HTTP/2 上没有这个问题：按规则行事的服务器在某条流上说话之前，已经读完该流请求的整个头部段（`FSH2Msg.knows_request`）。请求的头部段合法时，服务器读到的方法就是客户端发出的方法（`FSH2Msg.method_known`）。

**R-语义。** 只写规范实际规定的部分。`Asks` 要求已结束的请求格式正确，`Answers` 要求已结束的响应对它所答的方法格式正确，包括 HEAD、204 与 304 没有内容，以及 `content-length` 与实际长度一致。由此推出：每个已结束的响应都合乎客户端在同一条流上所发请求的方法（`FSH2Msg.answers_right`），对 HEAD 的响应没有内容（`FSH2Msg.head_no_content`）。CONNECT 不在内。资源本身的内容是否正确，HTTP 没有规定，这里也不判断。

**客户端一侧。** `TRMade2.By_filing` 拆成三部分：

| 部分 | 依据 | 状态 |
| --- | --- | --- |
| 每个被使用的字节恰好在一条流上，客户端在该流上发过请求 | 分帧与流状态 | **已证明**（`FSH2Resp.used_on`） |
| 客户端把该流的响应认作该流请求的响应（`Per_stream`） | U-关联，Required（D10） | 协议义务 |
| 客户端按这个关联使用字节（`Uses_by`） | 没有条文，是额外的端点一致性 | **仍是端点前提** |

存在某个关联满足后两部分，等价于 `By_filing`（`FSH2Resp.filing_split`）。对一个事先给定的关联 `A`，后两部分推出 `By_filing`（`FSH2Resp.filing_from`）。

**这是逻辑分解，不是更弱的充分前提（FS-F09）。** `A` 可能来自三处：

| 来源 | 结果 |
| --- | --- |
| 协议的流映射（`FSH2Resp.stream_map`）：流上的响应属于在该流上开始的请求 | 可以由连接直接得到，并且自动满足 `Per_stream`（`FSH2Resp.map_per_stream`）。但按它使用字节与 `By_filing` 等价（`FSH2Resp.filing_by_map`），所以没有减弱前提 |
| 模型状态 | 没有。HF-X 与 SD 2.1 的执行都不记录客户端把哪条流认作哪个请求的响应，无法从执行中独立恢复 |
| 外部登记 | 可以。由实现提供关联记录，并另外证明它满足 `Per_stream` 与 `Uses_by`，再用 `filing_from` |

因此 `By_filing` 目前仍按完整的端点前提引用。

**加强入口（FS-F10）。** `FSH2Conf.EndConf` 只含 `Behaves`、`flow_of`、`ctl_of`、`level_of`，不含消息格式，所以 `Conf21` 里有格式错误的消息。SK 需要两者时用 `FSH2Entry.MessageConf21`，它是 `Conf21`、`Asks`、`Answers` 的合取：

| 结果 | 定理 |
| --- | --- |
| 严格窄于 `Conf21` | `FSH2Entry.msg_proper` |
| 非空：每种读法与等级下都有两次请求、两次响应，来源与使用正确，没有失步 | `FSH2Entry.msg_there` |
| 失步就是 `Astray` | `FSH2Entry.msg_verdict` |
| 仍有只因来源出错的失步，也有只因使用出错的失步 | `FSH2Entry.msg_source`、`FSH2Entry.msg_use` |
| 对所有正式读法成立 ⇔ 两端都取 `Len` 时成立 | `FSH2Entry.msg_all_formal` |
| 每一端分别证明后可以合成 | `FSH2Entry.msg_ends` |

两个等级对消息格式的要求相同。

**§2.4 的例外**用参数 `ex` 表示，它列出客户端认定对端实现有误的流。不按流的使用必定落在这些流上（`FSH2Resp.exempt_marked`），因此这类执行是标明的。这样的执行确实存在，并且有失步（`FSH2Resp.exempt_seen`）。

两端的责任可以分开判定：客户端按流使用时，有没有失步只取决于来源（`FSH2Resp.astray_server`）；来源正确时，只取决于客户端的使用（`FSH2Resp.astray_client`）。

## 六、语义、来源与复用（FS42）

响应的语义与来源互不蕴含：

- 全部消息都正确、客户端按流使用，仍可以因为来源属于另一个请求而失步（`FSH2Resp.well_but_astray`）。
- 来源与使用都正确，响应仍可以违反 HTTP，例如带内容的 204（`FSH2Resp.fine_but_ill`）。

D9 要求分开三件事：内容最初由谁产生，本次响应由谁生成，本次事务归谁。SD 2.1 的 `RMake` 只有一个来源字段，取哪一项由登记方决定。下面把“存在”与“任意”分开（FS-F08）。

**存在性结论。** 取一条合规连接，流 `i` 上有一个字节用于请求 `i`，并且响应开始时该请求已发出。

| 登记的来源 | 结论 | 定理 |
| --- | --- | --- |
| `i`，本次响应为谁而作 | **存在**一次没有失步的执行 | `FSH2Resp.reuse_for` |
| `j ≠ i`，内容最初为谁产生 | **存在**一次有失步的执行 | `FSH2Resp.reuse_from` |
| 合法时 `i`，不合法时 `j` | **存在**一次执行，失步当且仅当复用不合法 | `FSH2Resp.reuse_judged` |

这些执行给全部响应登记同一个来源，并且只使用一个字节。它们说明不同登记可以导致不同判定，不说明某种约定必然误判。

**对任意合规执行成立的结论。**

| 结论 | 定理 |
| --- | --- |
| 响应 `k` 的字节正确地用于请求 `n`，当且仅当 `k` 的来源是 `n`，并且生成 `k` 时 `n` 已经开始 | `FSH2Reuse.use_exact` |
| `k` 的字节用于 `n`，而 `k` 的来源不是 `n`，就有失步，与其他事实无关 | `FSH2Reuse.other_source` |
| 只把 `k` 的来源改成 `src`：连接、全部使用、字节与响应的对应、其他响应的来源与对错都不变 | `FSH2Reuse.retag_same` |
| 原来没有失步时，这样改动后有失步，当且仅当 `k` 有字节用于 `src` 以外的请求 | `FSH2Reuse.retag_exact` |

**约定什么时候必然导致失步。**

| 约定 | 结论 | 定理 |
| --- | --- | --- |
| 来源是内容最初所属的请求（`By_content`） | 只要有字节用于另一个请求，每一次执行都有失步 | `FSH2Reuse.content_strays` |
| 同上，但复用的响应没有被使用 | 可以没有失步。所以单凭约定不足以推出失步 | `FSH2Reuse.content_unused` |
| 来源是响应所在流的请求（`Own_source`） | 生成时已读到该请求，并且客户端按流使用，则每一次执行都没有失步 | `FSH2Reuse.recipient_fine` |

所以“误判合法复用”需要同时成立三件事：实现采用 `By_content` 约定；复用的内容确实被另一个请求使用；这次复用确实合法。前两项已有上面的定理。**第三项没有证明**：模型里没有缓存，内容的最初来源是给定的函数，RFC 9111 §4 的条件没有接入。各实现现在采用哪一种约定，也没有核对。

R-实例（`TRMade2.Own_source`）仍是 Unresolved，没有写进任何合规定义。

## 七、四个问题

**获得了什么新的 HTTP 安全知识。** 在 HTTP/2 上，遵守流、流量控制与消息格式的全部已建模规则，不足以保证响应归属正确。补上端点内部的事实就足够（`FSH2Use.given21`）：客户端按自己的流关联使用字节，响应的来源是同一条流上已经读到的请求。来源与使用两项各缺一项时都有反例。流量控制怎样解释负窗口，不影响这个结论。加上消息格式正确也不够（`FSH2Entry.msg_source`、`FSH2Entry.msg_use`）。

**适用于哪些现实软件。** 结论说的是 HTTP/2 直连的两端，不涉及任何具体软件、版本或配置。要用到某个实现上，需要证明它的一端满足 `EndConf`。

**哪些经过证明，哪些依赖其他依据。** 写明定理名的结论都由 Rocq 证明，没有公理。条文与定义的对应依靠人工审查，Required 与 Unresolved 的分类来自用户裁决。没有做实验，也没有审查实现源码。

**未证明的假设会不会改变结论。** 有三处需要注意：

1. 各实现的来源登记采用哪一种约定，会直接改变涉及复用的裁决。
2. R-实例若改判为 Required，来源一项就进入合规定义，`conf21_open` 中来源错误的执行会被排除，SK-Q6 需要重新判断。
3. 推送、CONNECT 与错误码没有进入执行模型，本文对使用它们的连接没有结论。

## 八、对现有登记的影响

- HS-F387 完成，限定条件见[第一节](#hsf387)。
- FS-S4 完成，FS-S5 完成，范围不含上面列出的推送、隧道与优先级。
- FS-S7 的 HTTP/2 部分完成，HTTP/3 部分由 [FS-III-B](fs-iii-b.md) 交付。
- 合法复用的条件本身（例如 RFC 9111 的缓存规则）没有接到 HTTP/2 的执行上，`FSH2Resp.reuse_judged` 把它当作给定命题。
- SK-Q6-O1 的 HTTP/2 部分现在有了判断所需的定义与见证。SK-Q6 在 `BL-H2/1` 上的裁决由 SK 作出，本文不改动。

**整改与接口。** 已有的定义和定理名都没有改动。新增 `theories/FSH2Reuse.v`、`theories/FSH2Entry.v`，以及 `theories/FSH2Resp.v` 中的 `filing_from`、`stream_map`、`map_per_stream`、`filing_by_map`。

复核命令：`dune build theories/FSH2Reuse.vo theories/FSH2Entry.vo`。
