# SD-II-T-III-B：跨协议转发与端到端共同通信历史（两跳 HCC-X1）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 PR #808 定向终审第三节的 T61–T80 进行，叠加在已合入的 SD-II-T-III-A 之上。HCC v1 继续冻结；HCC-X1（`theories/XOne.v`）与它的 H1 实例（`theories/XOneH1B.v`）都不改。交付物：

- `theories/XTwo.v`：两跳观测、代理的转发关联与逐实例响应来源、跨版本转换关系、三类冲突与四类裁决（T61–T65）；
- `theories/XTwoHF.v`：HF 的降级转换（`H2Trans.serialize`，HTTP/2 由 `H2Msg.accept`、HTTP/3 由 `H3Msg.h3_accept` 接受）与 HTTP/1.1 接收器（`Stream.stream`）上的两跳裁决：PH-19、PH-24 的内容起点情形、PH-23/F-026 的完整链（T70、T76–T78）；
- `theories/XTwoEx.v`：六类组合的构造观测、逐跳 Safe 而端到端 Viol 的对照、流生命周期、IV740 的混合响应来源与 `Expect` 有条件转换（T66–T75、T79）。

评审意见 F229–F234 已整改（见“定向整改：F229–F234”一节），本文其余部分已按整改后的定义改写。所有新定理闭合于全局上下文（`Print Assumptions` 检查 64 条，均为 Closed under the global context）。

## 六个问题

1. **本轮是否实际改进了安全定义候选？** 是。HCC-X1 此前只判断一跳。本轮给出两跳观测 `XTwo.two`：两跳各自由本协议的 HCC-X1 实例判断（HTTP/2、HTTP/3 用 HCC-X1 本身 `XTwo.x1p`，HTTP/1.1 用字节区间实例 `XTwo.h1p`），再加上代理自己的记录：请求转发关联 `fq`、代理自发请求 `fo`、A 跳每个响应实例的来源 `fr`（`Relayed i` 或 `Local`）、代理接管 100-continue 期望的依据 `fx`、已取得但未回传的上游响应的处置 `fd`（`Replaced`、`Abandoned`）。端到端冲突 `XTwo.TConflict` 由三类条款组成，互相分开（`XTwo.tconflict_kinds`）：一跳本身失步 `XTwo.KDesync`；协议转换改变消息语义 `XTwo.KConv`；两跳各自一致但代理的事务关联错误 `XTwo.KAssoc`（含同一上游实例重复回传 `XTwo.DupRelay`）。记录缺失不当作“不存在”（`XTwo.assoc_needs_record`）；未接管的期望删除与处置未知的上游最终响应只使观测不完成，不构成冲突（`XTwo.expect_open_gap`、`XTwo.undisposed_gap`）。
2. **新增了哪些能够被候选实际解释的 HTTP 通信行为？** 六类组合都有 Safe 实例（构造观测，第三节）；逐跳都 Safe 而端到端 Viol 的对照在同版本（H1→H1）与跨版本（H2→H1、H2→H3）上都成立，两条响应内容完全相同（`XTwoEx.t72_h11_assoc`、`XTwoEx.t73_h21_assoc`、`XTwoEx.t71_h23_assoc`）；在 HF 降级转换的请求计算与指定的代理关联下，两跳都没有冲突而端到端发生语义失步（`XTwoHF.t76_ph19_h2`）；代理自产与上游回传响应并存、上游最终响应的处置（第四节）。
3. **哪些历史现象的解释能力得到提高、保持或退化？** 冻结的严格范围不变，14 项严格对应保持，不增加严格对应的数量。新增范围都是条件性的：PH-19 得到 HF 跨版本请求链实例；PH-23 得到构造的跨流响应后果；PH-24 得到限定转换的内容起点实例（第五节）。退化：未发现。
4. **端到端不 Safe 由哪些具体通信事实决定？** 回答终审提出的问题 Safe_A ∧ Safe_B ⇏ Safe_端到端：决定差异的是代理的事实，任何一跳的观测都不含它们：（a）A 跳读到的请求与 B 跳写出的请求（按 B 协议文法编码后的消息）之间是否满足转换关系 `XTwo.fwd1`；（b）A 跳每个响应实例来自 B 跳的哪个实例，该来源实例在 B 跳上被归给的交换是否正是 A 交换转发成的那个，以及一个上游实例是否只回传一次；（c）B 跳上是否有交换既没有 A 交换要求、也不是代理自发。`XTwo.tsafe_hops` 证明端到端 Safe 蕴含两跳 Safe；反向不成立，反例覆盖（b）（`XTwoEx.t73_h21_assoc`，客户端一侧的含义见 `XTwoEx.t73_delivered`），HF 计算的请求上（a）出现而两跳都无冲突（`XTwoHF.t76_ph19_h2`），（c）另需代理记录（`XTwoHF.ph19_orphan_needs`）。
5. **新发现了哪些误判、漏判或表达缺口？** 见“限制”。主要三项：代理记录 `fq`、`fr`、`fx`、`fd` 是需要独立证据的外部记录；HF 降级转换没有响应，响应一侧是构造记录；B 跳写方记录取“按严格文法编码的消息”是本轮的建模选择。
6. **距离下一个可实际使用的候选还缺少什么？** 一条连接级 HF 执行同时含 HTTP/2 前端、转换与 HTTP/1.1 后端及响应回传；代理记录的独立证据（HF 的代理执行语义、IV 与 REF 的实现对应）；T-III-A 遗留的 HF 实际读取边界对应。

## 定向整改：F229–F234

| 编号 | 整改 | 依据 |
| --- | --- | --- |
| F229 | PH-19 的两项冲突分开：转换冲突只需要“原流被转发为代理字节编码出的某一个交换”，对任意转发、来源、自发请求记录（完整与否）都成立，来自转换操作本身；孤儿请求还需要完整的转发记录和“另一个交换不是代理自发”的记录，这两项是额外指定的。两者可以分离：同一转换，代理声明第二个交换是自发请求时，只有转换冲突。整链解释登记为条件性；HTTP/3 实例登记为相同机制的跨协议形式化实例 | `XTwoHF.ph19_convq_any`、`XTwoHF.ph19_orphan_needs`、`XTwoHF.ph19_conv_without_orphan` |
| F230 | 只有代理自产的 100 才算接管期望，103 不算；只删除 `Expect: 100-continue`，其他期望必须保留；删除还需要代理的接管依据 `fx`（例如 HF 的 §10.1.1 许可 `HFProxyExpect.local_continue`）；未接管的删除不判 Viol，观测不完成（Gap），因为尚无独立的安全依据；T79 用带五字节内容的 POST 重建，增加自产 103 的反面对照 | `XTwo.Handled`、`XTwo.drop_expect`、`XTwo.ExpectOpen`、`XTwo.expect_open_gap`、`XTwoEx.t79_local_103`、`XTwoEx.t79_dropped_unhandled` |
| F231 | 上游最终响应的处置：回传、有依据地替换、因 A 跳交换中止而放弃，三者之一，否则处置未知，观测不完成；同一上游实例回传两次判 Viol；`t79_relayed_local` 改判 Gap，补一项有替换依据的 Safe 对照 | `XTwo.Disposed`、`XTwo.undisposed_gap`、`XTwo.DupRelay`、`XTwoEx.t79_relayed_local`、`XTwoEx.t79_replaced`、`XTwoEx.t79_abandoned`、`XTwoEx.t79_twice` |
| F232 | PH-23 的定理结论保留客户端实际取得的实例、对应流以及到 B 跳响应的来源链（客户端取得 → 代理写出 → 代理取得 → 源站写出） | `XTwoHF.t78_f026` |
| F233 | 冻结历史基线按 SD-II-S-FINAL 已批准的表述恢复；`unchecked_boundary` 的适用范围收紧（第五节） | 本文第五节 |
| F234 | 删去只是重排合取项的原结论；新增有通信意义的结论：在 A 跳响应无错归属、写出的响应都被客户端取得、B 跳响应无错归属且取得都可追溯到源站写出时，关联冲突意味着客户端为交换 kA 取得了代理从源站为另一交换 kB 写出的实例回传来的响应；在 H2→H1 对照上实例化。`t71_h23_safe` 改为两跳顺序确实不同 | `XTwo.assoc_delivered`、`XTwoEx.t73_delivered`、`XTwoEx.t71_h23_safe` |

## 一、定义（T61–T65）

| 任务 | 内容 | 依据 |
| --- | --- | --- |
| T61 | 两跳请求实例与响应实例 | `XTwo.two`：两跳各自的观测 `ta`、`tb`，实例身份沿用各跳的 HCC-X1 实例；`XTwo.proto`、`XTwo.x1p`、`XTwo.h1p`、`XTwo.x1p_safe`、`XTwo.h1p_safe` |
| T62 | 代理转发关联 | `fq`（交换到交换）、`fqc`（是否完整）、`fo`（代理自发的 B 交换）；`XTwo.Dangling`、`XTwo.Orphan` |
| T63 | 逐实例响应来源与上游响应处置 | `fr`：A 跳每个响应实例各自是 `Relayed i` 或 `Local`；同一交换的中间与最终响应来源可以不同；`XTwo.TWF` 要求来源是实例的函数；`fd` 与 `XTwo.Disposed`：取得而未回传的上游最终响应的处置 |
| T64 | 跨版本转换关系 | `XTwo.fwd1`（经 `view1` 投影比较，`XTwo.lift`）；端到端字段由 `RField5.fkept` 判断，代理重写与逐跳字段不计；`XTwo.fkept_remade`、`XTwo.fwd1_content` |
| T65 | 三类冲突与四类裁决 | `XTwo.TConflict`、`XTwo.tconflict_kinds`、`XTwo.TSafe`、`XTwo.TViol`、`XTwo.TGap`、`XTwo.TIll`、`XTwo.tverdicts_disjoint`、`XTwo.tsafe_of`、`XTwo.assoc_delivered` |

`Expect` 的有条件转换：只去掉 `Expect: 100-continue` 的转换 `XTwo.fwd1x`，只有在代理记录了接管依据、并为该交换写出了自产的 100（`XTwo.Handled`）时才被接受；否则是未完成的义务（`XTwo.ExpectOpen`），观测不完成，不判冲突。

完整性 `XTwo.TComplete`：两跳都完整、两份代理记录都完整、A 跳每个响应实例都有来源、A 跳读到的每个请求要么被转发、要么由代理自产的最终响应回答、没有未完成的期望删除、每个取得的上游最终响应都有处置。

## 二、HF 上的跨协议裁决（T70、T76–T78）

B 跳的写方记录是代理字节按严格 HTTP/1.1 文法编码的消息（`stream strict`），读方记录是后端 profile 读出的消息，坐标沿用 `XOneH1Ex.h1b_of` 的规范序列化长度。理由：代理的“本意”就是它在 A 跳读到的请求，拿本意和后端读取比较，会把转换混进后端一跳；用编码后的消息，B 跳就是一条普通的 HTTP/1.1 连接，转换则是 A 请求与 B 编码消息之间的关系。

| 定理 | 情形 | 裁决 | 类别 |
| --- | --- | --- | --- |
| `XTwoHF.t76_ph19_h2` | PH-19 形态：`BfClVerbatim`、消息无 content-length，HTTP/2 流 1；代理记录为指定的 `[(1, 0)]`、完整、无自发请求 | Viol；两跳都无冲突 | 转换（`ConvQ`：转发的请求丢了内容，只依赖转换，`XTwoHF.ph19_convq_any`）＋关联（`Orphan`：依赖指定的代理记录，`XTwoHF.ph19_orphan_needs`） |
| `XTwoHF.t76_ph19_h3` | 同上，HTTP/3 流 0（`H3Msg.h3_accept` 给出同一请求）；相同机制的跨协议形式化实例，不计为原始 H2 历史事实的证明 | 同上 | 同上 |
| `XTwoHF.t76_base_h2`、`XTwoHF.t76_base_h3` | 同一消息，`BfClFromData` | 无冲突（无响应，Gap） | — |
| `XTwoHF.t77_ph24_ws` | `DowngradeUnchecked.ex_method_ws_smuggles`：严格文法拒绝代理的字节，按空白解析请求行的后端读出两个请求 | Viol；A 跳无冲突，B 跳冲突 | 后端失步（`HopConf`）＋关联（`Dangling`） |
| `XTwoHF.t78_ph23_chain` | PH-23：流 1 的请求被拆成两个后端请求（HF），流 3 的请求随后；后端依次应答，代理把第二个应答当作交换 2 的、发给流 3 | Viol | 三类同时成立：转换、后端失步（B 跳响应错归属）、关联 |
| `XTwoHF.t78_f026` | F-026 单独陈述 | 流 3 的客户端取得的实例，是代理从它取得的、源站为一个没有任何 A 交换转发成的交换写出的实例回传的 | — |

两跳的请求与定界都由 HF 函数计算（`XTwoHF.ph19_dg`、`XTwoHF.base_dg`、`XTwoHF.ws_dg`、`XTwoHF.ph19_readers`、`XTwoHF.ws_readers`）；A 跳的写方与读方视图相同（客户端写出的就是代理读到的），这是表示选择；记录标为 `External`，因为它们由 HF 的消息层与接收器结果构造，不是连接级执行。代理的转发记录是指定的，不是 HF 代理执行的结果。PH-23 的 B 跳请求是 HF 的 `ph19_wr` 加一个构造的后续请求，B 跳响应与代理记录都是构造的。

## 三、六类组合与对照（T66–T75）

| 任务 | 组合 | 定理 | 裁决 |
| --- | --- | --- | --- |
| T66 | H1→H1 | `XTwoEx.t66_h11_safe` | Safe |
| T67 | H2→H2 | `XTwoEx.t67_h22_safe` | Safe |
| T68 | H3→H3（B 跳响应逆序取得） | `XTwoEx.t68_h33_safe` | Safe |
| T69 | H2→H1 | `XTwoEx.t69_h21_safe` | Safe |
| T70 | H3→H1 | `XTwoEx.t70_h31_safe`；HF 上 `XTwoHF.t76_ph19_h3`、`XTwoHF.t76_base_h3` | Safe；HF 上见第二节 |
| T71 | H2→H3（流号不同；代理按源站顺序取得响应，客户端按相反顺序取得） | `XTwoEx.t71_h23_safe` | Safe |
| T72 | H1→H1，两跳都 Safe、视图相同、回传对调 | `XTwoEx.t72_h11_assoc` | Viol，只有关联类 |
| T73 | H2→H1，同上 | `XTwoEx.t73_h21_assoc` | Viol，只有关联类 |
| T74 | 同 T72 但代理转发记录缺失 | `XTwoEx.t74_unrecorded` | Gap |
| T75 | H2→H3，客户端重置流 3、代理取消转发出的流 4 | `XTwoEx.t75_h23_lifecycle` | Safe |

`XTwoEx.t71_h23_assoc` 是 H2→H3 上的同类对照（两跳 Safe，Viol）。

## 四、混合响应来源、上游响应处置与 Expect（T79，回应 IV740）

同一 HTTP/2 流，客户端请求是带五字节内容的 POST，带 `Expect: 100-continue`（RFC 9110 §10.1.1 禁止在没有内容的请求上生成该期望，F230）。

| 组合 | 定理 | 裁决 |
| --- | --- | --- |
| 自产 100（有接管依据）、回传最终；代理去掉期望 | `XTwoEx.t79_local_relayed` | Safe |
| 回传 100、回传最终；期望保留 | `XTwoEx.t79_relayed_relayed` | Safe |
| 回传 100、回传最终；代理去掉期望，未接管 | `XTwoEx.t79_dropped_unhandled` | Gap（两跳都 Safe） |
| 自产 103、回传最终；代理去掉期望 | `XTwoEx.t79_local_103` | Gap（103 不算接管） |
| 自产 100、自产最终；不转发 | `XTwoEx.t79_local_local` | Safe |
| 回传 100、自产最终；上游最终被取得，处置未知 | `XTwoEx.t79_relayed_local` | Gap |
| 同上，记录了替换 | `XTwoEx.t79_replaced` | Safe |
| 代理重置客户端的流，取得的上游最终随之放弃 | `XTwoEx.t79_abandoned` | Safe |
| 同一上游最终回传两次 | `XTwoEx.t79_twice` | Viol（关联类） |

来源组合都能记录，裁决不预设为 Safe；“错误回传给其他事务”判 Viol 见第三节的关联对照。

## 五、历史回归

本轮不改一跳定义。冻结的严格范围（SD-II-S-FINAL）原样保持，14 项严格对应保持，不增加严格对应的数量。

| 单元 | 已冻结的严格范围 | 本轮新增范围 | 等级 | 新前提 |
| --- | --- | --- | --- | --- |
| PH-19 | 降级后 H1 单跳 | HF 跨版本请求链实例（`XTwoHF.t76_ph19_h2`；HTTP/3 为相同机制的形式化实例 `XTwoHF.t76_ph19_h3`） | 条件 | 转换冲突只依赖 HF 转换计算；孤儿请求依赖指定的代理记录；B 跳写方记录取编码消息 |
| PH-23 | 请求拆分 | 构造的跨流响应后果（`XTwoHF.t78_ph23_chain`、`XTwoHF.t78_f026`） | 条件 | B 跳后续请求、响应与代理记录为构造的 `External` 记录 |
| PH-24 | 降级后 H1 内容起点分歧（`SHist1.ph24`） | 限定转换实例（`XTwoHF.t77_ph24_ws`）；F-036 方向仍有前提 | 条件 | 后端按空白解析请求行（RFC 9112 §3 MAY） |

关于 PH-24 的 F-036 方向（前端插入的字段落入内容）：`DowngradeUnchecked.unchecked_boundary` 在 `BfClFromData` 帧定、前端接受请求、后端接受转换后的消息且读出的方法不是 CONNECT 这四个条件下，证明后端恰好读出转换后的内容并停在转换结果的末尾。它给出一个限定的排除结论：在这些条件下内容与剩余字节都被保持。它不覆盖其他帧定策略（例如 `BfClVerbatim`、`BfChunked`）、CONNECT 方法或后端拒绝的情形，不能扩大为整个 HF 消息层、所有转换策略都不可能出现 F-036。

## 六、G1–G10

| 标准 | 评价 |
| --- | --- |
| G1 | H1、H2、H3 都有两跳实例；六类组合都有裁决 |
| G2 | 共同核心是 HCC-X1，两跳定义只在其上加代理记录与转换关系，实际使用 |
| G3 | 合法复用与生命周期不误判：流号不同、响应顺序不同、逆序取得、流重置与取消都判 Safe（T68、T71、T75）；代理自产响应与 Expect 处理不误判（T79） |
| G4 | 转发与转换可以表达：`fq`、`fr`、`fwd1`、`fwd1x` |
| G5 | 严格历史解释保持；PH-19、PH-23、PH-24 新增条件性的跨协议范围，不改严格等级 |
| G6 | 关联冲突有独立的通信含义：客户端为一个交换取得了源站为另一交换写出的响应（`XTwo.assoc_delivered`、`XTwoEx.t73_delivered`、`XTwoHF.t78_f026`）；转换冲突与孤儿请求的事实依赖分开（`XTwoHF.ph19_convq_any`、`XTwoHF.ph19_orphan_needs`）；其余冲突的一般可靠性未证明 |
| G7 | HF 对应：降级转换与接收器上的两跳裁决（第二节） |
| G8 | HS、IV 结果不受影响：一跳定义未改；IV740 的两项接口需求有对应定义与实例 |
| G9 | 残留见“限制” |
| G10 | 相对 HCC v1 的可验证增益：HCC v1 不能表达两跳与代理记录；本轮给出“逐跳 Safe 而端到端 Viol”的机检对照，以及 PH-19、PH-23、PH-24 的条件性跨协议实例 |

## 限制

- **T3B-1** HF 降级转换没有响应；HF 上的两跳观测不完成，响应一侧（PH-23）是构造记录。
- **T3B-2** 上游最终响应的处置记录 `fd` 是外部证据；替换或放弃本身是否正当交给辅助安全规约，本轮只判断响应生命周期与事务归属是否一致。
- **T3B-3** 代理记录 `fq`、`fo`、`fr`、`fx`、`fd` 都是 `External` 证据。已证明的是：给定代理记录，可以判定两跳观测是否一致；HF 的协议转换产生了某些请求消息。尚未证明 HF 的代理执行确实产生所声明的全部转发记录；这需要 HF 的转发执行语义与 IV、REF 的实现对应。
- **T3B-4** B 跳写方记录取编码消息。取代理本意会把 PH-19 归到后端失步；两种选择的裁决都是 Viol，但类别不同。
- **T3B-5** PH-24 的 F-036 方向仍是条件性解释；`unchecked_boundary` 只给出第五节所述的限定排除。
- **T3B-6** HF 降级上的区间是规范序列化坐标（同 T-III-A 的限制）。
- **T3B-7** 两跳观测只覆盖一个代理；不研究任意长度代理链的组合。
- **T3B-8** PH-23 中两个用户的流放在同一条 A 连接上表示；分属两条前端连接时需要多条 A 跳。
- **T3B-9** 删除期望的依据只表示为记录 `fx`；删除未接管的期望不判 Desync，是否构成安全问题需要独立依据。
