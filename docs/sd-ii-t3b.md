# SD-II-T-III-B：跨协议转发与端到端共同通信历史（两跳 HCC-X1）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 PR #808 定向终审第三节的 T61–T80 进行，叠加在已合入的 SD-II-T-III-A 之上。HCC v1 继续冻结；HCC-X1（`theories/XOne.v`）与它的 H1 实例（`theories/XOneH1B.v`）都不改。交付物：

- `theories/XTwo.v`：两跳观测、代理的转发关联与逐实例响应来源、跨版本转换关系、三类冲突与四类裁决（T61–T65）；
- `theories/XTwoHF.v`：HF 的降级转换（`H2Trans.serialize`，HTTP/2 由 `H2Msg.accept`、HTTP/3 由 `H3Msg.h3_accept` 接受）与 HTTP/1.1 接收器（`Stream.stream`）上的两跳裁决：PH-19、PH-24 的内容起点情形、PH-23/F-026 的完整链（T70、T76–T78）；
- `theories/XTwoEx.v`：六类组合的构造观测、逐跳 Safe 而端到端 Viol 的对照、流生命周期、IV740 的混合响应来源与 `Expect` 有条件转换（T66–T75、T79）。

所有新定理闭合于全局上下文（`Print Assumptions` 检查 50 条，均为 Closed under the global context）。

## 六个问题

1. **本轮是否实际改进了安全定义候选？** 是。HCC-X1 此前只判断一跳。本轮给出两跳观测 `XTwo.two`：两跳各自由本协议的 HCC-X1 实例判断（HTTP/2、HTTP/3 用 HCC-X1 本身 `XTwo.x1p`，HTTP/1.1 用字节区间实例 `XTwo.h1p`），再加上代理自己的三份记录：请求转发关联 `fq`（A 跳的交换 kA 被转发为 B 跳的交换 kB）、代理自发请求 `fo`、A 跳每个响应实例的来源 `fr`（`Relayed i`：B 跳实例 i；`Local`：代理自产）。端到端冲突 `XTwo.TConflict` 由三类条款组成，互相分开（`XTwo.tconflict_kinds`）：一跳本身失步 `XTwo.KDesync`；协议转换改变消息语义 `XTwo.KConv`（`XTwo.ConvQ`、`XTwo.ConvR`）；两跳各自一致但代理的事务关联错误 `XTwo.KAssoc`（`XTwo.Assoc`、`XTwo.Unrelayed`、`XTwo.Dangling`、`XTwo.Orphan`）。记录缺失不当作“不存在”：`XTwo.assoc_needs_record`。
2. **新增了哪些能够被候选实际解释的 HTTP 通信行为？** 六类组合都有 Safe 实例（第三节）；逐跳都 Safe 而端到端 Viol 的对照在同版本（H1→H1）与跨版本（H2→H1、H2→H3）上都成立（`XTwoEx.t72_h11_assoc`、`XTwoEx.t73_h21_assoc`、`XTwoEx.t71_h23_assoc`）；HF 降级转换上，两跳都没有冲突而端到端发生语义失步（`XTwoHF.t76_ph19_h2`、`XTwoHF.t76_ph19_h3`）；PH-23 从 HTTP/2 请求一直推到另一个用户收到错误的响应（`XTwoHF.t78_ph23_chain`、`XTwoHF.t78_f026`）；代理自产与上游回传响应在同一交换上并存（`XTwoEx.t79_local_relayed` 等五例）。
3. **哪些历史现象的解释能力得到提高、保持或退化？** 提高：PH-19、PH-23（含 F-026）由“只解释降级后的 H1 一跳”提升为整条跨协议通信链的解释；PH-24 得到 HF 降级转换上内容起点不同的一个完整链实例，但它登记的 F-036 方向（前端插入的字段落入内容）在 HF 消息层下不可能，仍需前提（第五节）。保持：T-III-A 的 14 项严格对应与工作集合（严格 12、条件 8）不变，本轮没有改一跳的定义。退化：未发现。
4. **端到端不 Safe 由哪些具体通信事实决定？** 回答终审提出的问题 Safe_A ∧ Safe_B ⇏ Safe_端到端：决定差异的只有三类事实，都是代理的事实，任何一跳的观测都不含它们：（a）A 跳读到的请求与 B 跳写出的请求（按 B 协议自己的文法编码后的消息）之间是否满足转换关系 `XTwo.fwd1`（角色、方法或状态、目标身份、内容、端到端字段保持，尾部字段可以整体丢弃不能改）；（b）A 跳每个响应实例来自 B 跳的哪个实例、或是否代理自产，以及该来源实例在 B 跳上被归给的交换是否正是 A 交换转发成的那个；（c）B 跳上是否有交换没有任何 A 交换要求、也不是代理自发。`XTwo.tsafe_hops` 证明端到端 Safe 蕴含两跳 Safe；反向不成立，反例覆盖（a）（`XTwoEx.t79_dropped_unhandled`）与（b）（`XTwoEx.t73_h21_assoc`），HF 上（a）与（c）同时出现而两跳都无冲突（`XTwoHF.t76_ph19_h2`）。
5. **新发现了哪些误判、漏判或表达缺口？** 见“限制”。主要三项：代理取得了上游的最终响应却改发自产的最终响应，本轮判 Safe（`XTwoEx.t79_relayed_local`），是否应为冲突需要“上游已执行”的语义；HF 降级转换没有响应，HF 上的两跳观测不完成，响应一侧是构造记录；B 跳写方记录取“按严格文法编码的消息”，这是本轮的选择，换成“代理本想写的消息”会把转换冲突归到后端失步（第四节）。
6. **距离下一个可实际使用的候选还缺少什么？** 一条连接级 HF 执行同时含 HTTP/2 前端、转换与 HTTP/1.1 后端及响应回传；代理记录 `fq`、`fr` 的独立证据（目前是构造的 `External` 记录）；“取得后替换上游响应”的语义；T-III-A 遗留的 HF 实际读取边界对应。

## 一、定义（T61–T65）

| 任务 | 内容 | 依据 |
| --- | --- | --- |
| T61 | 两跳请求实例与响应实例 | `XTwo.two`：两跳各自的观测 `ta`、`tb`，实例身份沿用各跳的 HCC-X1 实例；`XTwo.proto`、`XTwo.x1p`、`XTwo.h1p`、`XTwo.x1p_safe`、`XTwo.h1p_safe` |
| T62 | 代理转发关联 | `fq`（交换到交换）、`fqc`（是否完整）、`fo`（代理自发的 B 交换）；`XTwo.Dangling`、`XTwo.Orphan` |
| T63 | 逐实例响应来源 | `fr`：A 跳每个响应实例各自是 `Relayed i` 或 `Local`；同一交换的中间与最终响应来源可以不同；`XTwo.TWF` 要求来源是实例的函数 |
| T64 | 跨版本转换关系 | `XTwo.fwd1`（经 `view1` 投影比较，`XTwo.lift`）；端到端字段由 `RField5.fkept` 判断，代理重写与逐跳字段不计；`XTwo.fkept_remade`、`XTwo.fwd1_content` |
| T65 | 三类冲突与四类裁决 | `XTwo.TConflict`、`XTwo.tconflict_kinds`、`XTwo.TSafe`、`XTwo.TViol`、`XTwo.TGap`、`XTwo.TIll`、`XTwo.tverdicts_disjoint`、`XTwo.tsafe_of`、`XTwo.assoc_means` |

`Expect` 的有条件转换：去掉请求中 `Expect` 字段的转换 `XTwo.fwd1x` 只有在代理自己为该交换写出了自产的中间响应（`XTwo.Handled`）时才被接受；否则是转换冲突（`XTwo.expect_unhandled`）。

完整性 `XTwo.TComplete`：两跳都完整、两份代理记录都完整、A 跳每个响应实例都有来源、A 跳读到的每个请求要么被转发、要么由代理自产的最终响应回答。

## 二、HF 上的跨协议裁决（T70、T76–T78）

B 跳的写方记录是代理字节按严格 HTTP/1.1 文法编码的消息（`stream strict`），读方记录是后端 profile 读出的消息，坐标沿用 `XOneH1Ex.h1b_of` 的规范序列化长度。理由：代理的“本意”就是它在 A 跳读到的请求，拿本意和后端读取比较，会把转换混进后端一跳；用编码后的消息，B 跳就是一条普通的 HTTP/1.1 连接，转换则是 A 请求与 B 编码消息之间的关系。

| 定理 | 情形 | 裁决 | 类别 |
| --- | --- | --- | --- |
| `XTwoHF.t76_ph19_h2` | PH-19 形态：`BfClVerbatim`、消息无 content-length，HTTP/2 流 1 | Viol；两跳都无冲突 | 转换（`ConvQ`：转发的请求丢了内容）＋关联（`Orphan`：后端多出一个没有任何流要求的请求） |
| `XTwoHF.t76_ph19_h3` | 同上，HTTP/3 流 0（`H3Msg.h3_accept` 给出同一请求） | 同上 | 同上 |
| `XTwoHF.t76_base_h2`、`XTwoHF.t76_base_h3` | 同一消息，`BfClFromData` | 无冲突（无响应，Gap） | — |
| `XTwoHF.t77_ph24_ws` | `DowngradeUnchecked.ex_method_ws_smuggles`：严格文法拒绝代理的字节，按空白解析请求行的后端读出两个请求 | Viol；A 跳无冲突，B 跳冲突 | 后端失步（`HopConf`）＋关联（`Dangling`） |
| `XTwoHF.t78_ph23_chain` | PH-23：流 1 的请求被拆成两个后端请求（HF），流 3 的请求随后；后端依次应答，代理把第二个应答当作交换 2 的、发给流 3 | Viol | 三类同时成立：转换、后端失步（B 跳响应错归属）、关联 |
| `XTwoHF.t78_f026` | F-026 单独陈述 | 流 3 收到的响应是源站为一个没有任何 A 交换转发成的交换写出的 | — |

两跳的请求与定界都由 HF 函数计算（`XTwoHF.ph19_dg`、`XTwoHF.base_dg`、`XTwoHF.ws_dg`、`XTwoHF.ph19_readers`、`XTwoHF.ws_readers`）；记录标为 `External`，因为它们由 HF 的消息层与接收器结果构造，不是连接级执行。PH-23 的 B 跳响应与代理记录是构造的。

## 三、六类组合与对照（T66–T75）

| 任务 | 组合 | 定理 | 裁决 |
| --- | --- | --- | --- |
| T66 | H1→H1 | `XTwoEx.t66_h11_safe` | Safe |
| T67 | H2→H2 | `XTwoEx.t67_h22_safe` | Safe |
| T68 | H3→H3（B 跳响应逆序取得） | `XTwoEx.t68_h33_safe` | Safe |
| T69 | H2→H1 | `XTwoEx.t69_h21_safe` | Safe |
| T70 | H3→H1 | `XTwoEx.t70_h31_safe`；HF 上 `XTwoHF.t76_ph19_h3`、`XTwoHF.t76_base_h3` | Safe；HF 上见第二节 |
| T71 | H2→H3（流号不同、两跳响应顺序不同） | `XTwoEx.t71_h23_safe` | Safe |
| T72 | H1→H1，两跳都 Safe、视图相同、回传对调 | `XTwoEx.t72_h11_assoc` | Viol，只有关联类 |
| T73 | H2→H1，同上 | `XTwoEx.t73_h21_assoc` | Viol，只有关联类 |
| T74 | 同 T72 但代理转发记录缺失 | `XTwoEx.t74_unrecorded` | Gap |
| T75 | H2→H3，客户端重置流 3、代理取消转发出的流 4 | `XTwoEx.t75_h23_lifecycle` | Safe |

`XTwoEx.t71_h23_assoc` 是 H2→H3 上的同类对照（两跳 Safe，Viol）。

## 四、混合响应来源与 Expect（T79，回应 IV740）

同一 HTTP/2 流，客户端请求带 `Expect: 100-continue`。

| 组合 | 定理 | 裁决 |
| --- | --- | --- |
| 自产 100、回传最终；代理去掉 Expect | `XTwoEx.t79_local_relayed` | Safe |
| 回传 100、回传最终；Expect 保留 | `XTwoEx.t79_relayed_relayed` | Safe |
| 回传 100、回传最终；代理去掉 Expect | `XTwoEx.t79_dropped_unhandled` | Viol（转换类，两跳都 Safe） |
| 自产 100、自产最终；不转发 | `XTwoEx.t79_local_local` | Safe |
| 回传 100、自产最终（上游最终被取得未回传） | `XTwoEx.t79_relayed_local` | Safe（遗留问题，见限制 T3B-2） |

四种来源组合都能记录，裁决不预设为 Safe。

## 五、历史回归

本轮不改一跳定义，T-III-A 的 14 项严格对应、PH-54 的改判与工作集合原样保持。变化的三项：

| 单元 | HCC v1 | HCC-X（本轮） | 范围 | 等级 | 新前提 | 变化原因 |
| --- | --- | --- | --- | --- | --- | --- |
| PH-19 | 降级后 H1 一跳的 R1（`H1Exact.r1exact_sd10`） | 两跳 Viol，转换类＋关联类，两跳无冲突（`XTwoHF.t76_ph19_h2`、`XTwoHF.t76_ph19_h3`） | 整条请求链（HTTP/2 或 HTTP/3 → HF 转换 → HTTP/1.1 后端） | 严格（HF 计算） | B 跳写方记录取编码消息 | 两跳观测与转换关系 |
| PH-23 | 降级后 H1 写出之内两次读取；F-026 未决 | 两跳 Viol，三类同时成立；F-026 有形式陈述（`XTwoHF.t78_ph23_chain`、`XTwoHF.t78_f026`） | 整条链，含响应回传 | 请求部分严格（HF 计算）；响应部分条件（构造记录） | B 跳响应与代理记录为 `External` | 逐实例响应来源与关联 |
| PH-24 | 定义层 R3sem（F-036） | HF 上内容起点不同的完整链实例判 Viol（后端失步类，`XTwoHF.t77_ph24_ws`）；F-036 方向不变 | 整条链（内容起点情形） | 条件 | 后端按空白解析请求行（RFC 9112 §3 MAY）；F-036 方向需要前端放过 CR/LF | HF 的 `DowngradeUnchecked.unchecked_boundary` 证明非 CONNECT 消息的头部只在代理自己的 CRLF 处断行，F-036 方向在 HF 消息层下不发生 |

PH-19 是本轮回答终审要求的案例：此前只能解释降级后的 H1 一跳，现在在 HF 的转换执行上严格解释整条跨协议请求链，而且这是一个“每一跳都没有冲突、整条链失步”的历史现象。

## 六、G1–G10

| 标准 | 评价 |
| --- | --- |
| G1 | H1、H2、H3 都有两跳实例；六类组合都有裁决 |
| G2 | 共同核心是 HCC-X1，两跳定义只在其上加代理记录与转换关系，实际使用 |
| G3 | 合法复用与生命周期不误判：流号不同、响应顺序不同、逆序取得、流重置与取消都判 Safe（T68、T71、T75）；代理自产响应与 Expect 处理不误判（T79） |
| G4 | 转发与转换可以表达：`fq`、`fr`、`fwd1`、`fwd1x` |
| G5 | 严格历史解释保持；PH-19、PH-23 改判为更强的整链解释 |
| G6 | 每类冲突各有独立的安全事实：`XTwo.assoc_means`、`XTwoHF.t78_f026` |
| G7 | HF 对应：降级转换与接收器上的两跳裁决（第二节） |
| G8 | HS、IV 结果不受影响：一跳定义未改；IV740 的两项接口需求有对应定义与实例 |
| G9 | 残留见“限制” |
| G10 | 相对 HCC v1 的可验证增益：HCC v1 不能表达两跳与代理记录；本轮给出“逐跳 Safe 而端到端 Viol”的机检对照与 PH-19、PH-23 的整链解释 |

## 限制

- **T3B-1** HF 降级转换没有响应；HF 上的两跳观测不完成，响应一侧（PH-23）是构造记录。
- **T3B-2** 代理取得上游最终响应后改发自产最终响应判 Safe；是否冲突需要“上游已执行”的语义，未定义。
- **T3B-3** 代理记录 `fq`、`fr` 是 `External` 证据，本轮没有从 HF 的代理执行中抽取。
- **T3B-4** B 跳写方记录取编码消息。取代理本意会把 PH-19 归到后端失步；两种选择的裁决都是 Viol，但类别不同。
- **T3B-5** PH-24 的 F-036 方向（前端插入的字段落入内容）需要前端违反 RFC 9113 §8.2.1，HF 消息层下不发生；本轮只给出内容起点情形的完整链。
- **T3B-6** HF 降级上的区间是规范序列化坐标（同 T-III-A 的 T3A 限制）。
- **T3B-7** 两跳观测只覆盖一个代理；不研究任意长度代理链的组合。
- **T3B-8** PH-23 中两个用户的流放在同一条 A 连接上表示；分属两条前端连接时需要多条 A 跳。
