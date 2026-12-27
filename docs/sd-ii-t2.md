# SD-II-T-II：HCC-X1，带消息实例、生命周期与观察来源的跨版本候选

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 SD-II-T-I 定向复审第三节进行（T21–T40），叠加在 T-I（`claude/sd-ii-t1`）之上。HCC v1 继续冻结，HCC-X0 保留为回归对象。交付物是 HCC-X1：`theories/XOne.v`（定义与一般定理）、`theories/XOneView.v`（消息视图）、`theories/XOneDec.v`（判定过程）、`theories/XOneEx.v`（T24 矩阵）、`theories/XOneH2.v`、`theories/XOneH13.v`（HF 执行上的裁决）、`theories/XOneSem.v`（语义回归）。所有新定理闭合于全局上下文。首轮评审后按 F213–F219 做了一次定向整改（见“定向整改”一节），本文其余部分已按整改后的定义改写。

## 六个问题

1. **本轮是否实际改进了安全定义候选？** 是。HCC-X1 回答了 HCC-X0 缺的第一个和第三个问题：双方处理的是不是同一条消息实例，这条消息是否用于正确的通信事务。每条消息分开记录四件事：写方生成的实例及其所属事务（`XOne.w`），读方实际取得的实例（交付证据 `src`），读方把它归给哪个事务（读方记录的键），双方各自的内容视图。HCC-X0 无法区分的两个历史，在 HCC-X1 上一个判 Safe、一个判 Viol（`XOneEx.x0_collapse`）。另外两项改进：生命周期进入观察（进行中、结束、中止），镜像的一侧不能得到 Safe（`XOne.mirror_not_safe`）。
2. **新增了哪些能够被候选实际解释的 HTTP 通信行为？**
   - 内容相同的响应被交换归属：有交付证据时判 Viol（`XOneEx.m_same_bad`），在以 HF 正常执行为基础、替换客户端归属后构造的 H2 与 H1 观察上同样判 Viol（`XOneH2.h2_same_proxy`、`XOneH13.h1_swapped`；这些不是在 HF 可达执行上发现的反例）；没有交付证据、且存在相容实例时判 Gap（`XOneEx.m_same_nosrc`）。
   - 内容被改与错误归属分开判定（`XOneEx.m_changed`、`XOne.misattr_changed_apart`）。
   - 提前响应后重置判 Safe；同一提前响应、请求仍在发送时，判截至当前一致（`XOne.PrefixOK`）但不是完成的事务（Gap）（`XOneH2.h2_early`、`XOneH2.h2_early_open`、`XOneH2.lifecycle_apart`）。
   - 中间响应与最终响应各是一个实例（`XOneH2.h2_interim`）；只有中间响应的流不完整（`XOneSem.s_only_interim`）。
   - 服务器记录与客户端不一致时判 Viol（`XOneH2.h2_server_changed`）；同一份记录只改来源标签，裁决就在 Safe 与 Gap 之间变化（`XOneH2.label_decides`），所以标签不是独立性的证明（F214）。
   - 记录缺失与确认不存在分开（F215）；重复记录、重复交付、多余的最终响应、没有请求的响应、连接级响应分开（F216）。
3. **哪些历史现象的解释能力得到提高、保持或退化？** 本轮不做历史回归（T-III）。HCC v1 的基线 14/47、9/24、12/20 不变。与历史相关：F026（代理把上游响应队列错位）与 PH-42（流水线响应次序）的本质是响应实例与事务的对应，HCC-X1 第一次在跨版本候选里直接表示了这一点（`XOne.Misattr`）。字节区间类机制（请求边界、内容起点、部分读取）HCC-X1 仍不表示，是相对 HCC v1 的退化（第三节）。
4. **哪些 H1 特有假设被识别、消除或证明必须保留？** 消除：归属不再取自全局顺序，而是取自交付证据与写方记录的比较。在 H1 上交付证据就是位置，所以 H1 的顺序作为证据保留，但不再是定义的一部分（`XOneH13.h1_delivered` 是计算得出的，不是假设）。保留：H1 的位置同时是事务键与实例序号，这是协议性质（报告第二节）。
5. **新发现了哪些误判、漏判或表达缺口？** 见“限制”。主要有三项：HTTP/2 的服务器一侧仍是外部输入；HTTP/3 的内容与写出一侧仍来自事务行；消息边界的字节区间不在 HCC-X1 中。
6. **距离下一个可实际使用的候选还缺少什么？** 消息边界与部分读取的跨版本表示（T29 只完成了流内实例划分），转发关系（T-III），以及把 HCC v1 的历史机制翻译到 HCC-X1 的观察上做回归。

## T21–T40 对照

| 任务 | 内容 | 依据 |
| --- | --- | --- |
| T21 | H1、H2、H3 各自的响应实例身份 | 结构化身份 `XOne.iid`（承载者, 序号）。H1：`(0, 服务器输出中的位置)`（`XOneH13.h1_sw`）；H2：`(流, 流内序号)`（`XOneH2.rw`，`XOneH2.rw_id`、`XOneH2.rw_nodup`）；H3：同 H2（`XOneH13.h3_sw`、`XOneH13.h3_cr`） |
| T22 | 分离实例来源、内容、归属、交付 | `XOne.wrec`（`wi`、`wk`、`wv`），`XOne.rrec`（`rp`、`rk`、`rs`、`rv`），`XOne.dir` 带两侧记录完整性 `wc`、`rc`；`XOne.Misattr`、`XOne.Changed`、`XOne.Dup`、`XOne.Unwritten`、`XOne.Unmatched` |
| T23 | 实例身份接入统一候选，修复 `x0_instance_gap` | `XOne.Conflict`、`XOne.Complete`；`XOneEx.x0_collapse`；`XOne.unsourced_not_safe` |
| T24 | 回归矩阵 | `XOneEx.m_diff_ok`、`m_diff_bad`、`m_same_ok`、`m_same_bad`、`m_same_nosrc`、`m_changed`、`m_inorder`（见下表） |
| T25 | 各观察分量来自哪一端、哪项 HF 事实 | 第一节 |
| T26 | 减少 H2 镜像，建立可独立变化的端点观察 | 服务器记录是可独立变化的输入 `XOneH2.srv`；补全假设下的理想记录 `XOneH2.ideal`（标签 `Ideal`）；`XOneH2.h2_server_changed`、`XOneH2.label_decides`、`XOneH2.ideal_not_safehf` |
| T27 | 区分 H3 接收日志、事务行、正文、发送方证据 | 读方的字段节与取得次序来自日志（`XOneH13.jsecs`、`XOneH13.jstreams`），内容与写出一侧来自事务行，读方的结束来自单列的完成证据（第一节）；`XOneH13.h3_fields_only`、`XOneH13.h3_row_mismatch` |
| T28 | 缺失、镜像、独立记录上的裁决 | 缺失：`XOneH13.h3_missing`、`XOneH2.h2_cancel_unrecorded`、`XOneEx.f_untraced`、`XOneEx.f_unmatched_open`（Gap）；镜像：`XOneH2.label_decides`（Gap）；独立：`XOneH13.h1_pipeline`（`SafeHF`） |
| T29 | 消息区间与流内消息边界 | 流内实例划分：`XOneView.rinst`；字节区间未表示（T2-3） |
| T30 | 中间与最终响应各自的实例身份 | `XOneView.rinst`、`XOneH2.h2_interim`、`XOne.OneFinal` |
| T31 | 进行中、完成、提前响应、中止、取消、单向终止 | `XOne.st`；每侧每方向一份记录（`cq`、`cr`、`sq`、`sr`）；`XOne.EndConflict`；`XOne.Taken`；`XOne.PrefixOK` |
| T32 | 正常关闭、提前响应、重置、部分读取、连接级事件的回归 | `XOneH2.h2_early`、`h2_early_open`、`h2_cancel`、`h2_cancel_unrecorded`、`h2_cancel_unread`、`h2_writer_ahead`；连接级响应 `XOneEx.f_conn`；部分读取与连接级事件（GOAWAY）未做（T2-4） |
| T33 | 请求与响应角色、方法与状态码 | `XOneView.role1`；`XOneSem.s_role`、`s_status`、`s_method` |
| T34 | 目标身份 | `XOneView.target_of`（带 `:scheme`）；`XOneSem.s_target`、`s_unknown`、`s_class` |
| T35 | 字段、尾部字段、内容 | `XOneView.vok1` 用 `RField5.fsame`；`XOneSem.s_field`、`s_content` |
| T36 | 最小回归 | `XOneSem` 全部；`XOneSem.s_normal` |
| T37 | HCC-X1 与四类裁决 | `XOne.Safe`、`Viol`、`Gap`、`Ill`，无条件安全 `XOne.SafeHF`；`XOne.verdicts_disjoint`、`XOne.verdicts_cover` |
| T38 | 主要违反有独立的来源、语义或归属冲突事实 | 第二节 |
| T39 | 三个版本上的正常、违反、证据缺失 | 第四节 |
| T40 | X0 与 X1 的能力变化，是否进入跨协议研究 | 第三节 |

**T24 最低验收矩阵。**

| 行为 | 预期 | HCC-X1 |
| --- | --- | --- |
| 不同内容，正确归属 | Safe | Safe（`XOneEx.m_diff_ok`） |
| 不同内容，错误归属 | Viol | Viol（`XOneEx.m_diff_bad`） |
| 相同内容，正确归属 | Safe | Safe（`XOneEx.m_same_ok`） |
| 相同内容，错误归属且来源证据充分 | Viol | Viol（`XOneEx.m_same_bad`；以 HF 执行构造的观察 `XOneH2.h2_same_proxy`、`XOneH13.h1_swapped`） |
| 相同内容，来源证据不足以判断归属 | Gap | Gap（`XOneEx.m_same_nosrc`：存在相容实例；写方记录完整且所有候选都冲突时是 Viol，`XOneEx.f_unmatched`） |
| 相同实例，内容被不允许地改变 | Viol，与归属冲突区分 | Viol，`Changed` 成立而 `Misattr` 不成立（`XOneEx.m_changed`） |
| H2/H3 合法逆序完成 | Safe | Safe（`XOneEx.m_diff_ok`；`XOneH2.h2_reverse` 以补全假设为前提，`XOneH13.h3_joint` 以事务行为前提） |

## 定向整改：F213–F219

首轮评审（PR #800，提交 5402299）提出 F213–F219。整改都在本 PR 内完成，所有定理重新编译，主要定理闭合于全局上下文。

| 编号 | 问题 | 整改 | 依据 |
| --- | --- | --- | --- |
| F213 | 实例身份 `16 s + 1 + n` 有碰撞 | 身份改为结构化的 `XOne.iid`（承载者, 序号），H1 为 `(0, 位置)`。实例 `(s, n)` 只取决于流 `s` 的第 `n` 个响应实例，所以中间响应不影响其他流；在流身份无重复时所有身份互不相同，对每条流的实例数没有上限 | `XOne.iid_inj`、`XOneH2.rw_id`、`XOneH2.rw_nodup`、`XOneH2.h2_interim`（`(1, 0)` 中间、`(1, 1)` 最终）；T24 与 H2、H3 对照全部重证 |
| F214 | 镜像观察靠重新标记可得 Safe | 来源增加 `Ideal`；原来的 `faithful` 改名 `XOneH2.ideal`，定位为补全假设下的理想记录；H2 正常实例的 Safe 以该假设为前提，不是 `XOne.SafeHF`；证明只改标签就改变裁决；列出外部证据须提供的事实 E1–E5 | `XOne.SafeHF`、`XOne.nonhf_not_safehf`、`XOneH2.ideal_not_safehf`、`XOneH2.label_decides`；`XOneH2` 文件头 |
| F215 | 写方记录缺失被当作确认不存在 | 每个方向带两侧记录完整性 `wc`、`rc`。`Unwritten`、`Unmatched` 只在写方记录完整时成立；未在写方记录中找到、但记录不确定完整的实例判 Gap；Safe 要求两侧记录完整 | `XOne.untraced_gap`；`XOneEx.f_unwritten`（Viol）、`f_untraced`（Gap）、`f_unmatched`（Viol）、`m_same_nosrc`、`f_unmatched_open`（Gap） |
| F216 A | `OneFinal` 允许重复，规约与判定过程不一致 | 两条最终响应的取得改为通信违反 `XOne.ExtraFinal`，判定过程 `XOneDec.finalsb` 读的就是它 | `XOneDec.finalsb_ok`、`XOneEx.f_extra_final` |
| F216 B | 同一实例可被重复取得 | 读方记录带位置 `rp`。同一次取得记录两次是记录不良构（`Ill`）；同一实例在两个位置被取得是重复交付 `XOne.Dup`（Viol） | `XOneEx.f_dup_record`、`XOneEx.f_dup_take` |
| F216 C | 响应可以没有对应请求 | 写给未读事务或归给未发起事务的响应是 `XOne.Orphan`（Viol）；写方标为无事务（`wk = None`）并被读方当作无事务取得的连接级响应合法；连接级响应被归给某个事务是 `Misattr` | `XOneEx.f_orphan`（评审给出的观察）、`XOneEx.f_conn`（Safe）、`XOneEx.f_conn_misattr`（Viol） |
| F217 | `Finished` 的中止例外不可达 | 例外改为：服务器从未读到该请求，且客户端中止了它；有了 `Evidence` 要求的完整服务器读记录，“从未读到”才是事实。另加 `XOne.Taken`：每个写出的实例都被取得，或其事务被一方中止。四个对照：1. 请求未完整取得即取消：服务器读记录完整时 Safe，不完整时 Gap；2. 提前回答后重置：Safe；3. 事务仍在进行：Gap；4. 写方已结束、读方尚未观察到：截至当前一致但 Gap | `XOneH2.h2_cancel_unread`、`XOneH2.h2_early`、`XOneH2.h2_early_open`、`XOneH2.h2_writer_ahead` |
| F218 | H3 抽取未独立使用端点记录 | 读方的字段节（状态码、字段、尾部字段）与取得次序来自日志，内容来自事务行，读方的消息结束来自单列的完成证据；`h3_joint` 引用 `HFH3Audit.completed_set` 作为该证据。增加仅有字段节而消息未完成、事务行与日志字段不一致两个对照 | `XOneH13.h3_journal_headers`、`XOneH13.h3_joint`、`XOneH13.h3_fields_only`（截至当前一致，Gap）、`XOneH13.h3_row_mismatch`（Viol，`Changed`） |
| F219 | T38 只有充分条件方向；反例表述过强 | 在记录真实（`XOne.Truthful`：写方记录是完整的生成事件，读方记录是带真实实例的取得事件）时证明：归属冲突当且仅当某次取得的实例是为另一事务生成的；写方记录完整时，来源不存在当且仅当某次取得无法追溯到本次通信中的任何生成事件；无冲突的方向满足单方向的来源与归属一致：每次取得的实例都为它被归给的事务生成、视图相容，同一实例的其他取得记录位置相同（适用条件见 F222）。`h1_swapped`、`h2_order_proxy`、`h2_same_proxy`、`h3_swapped` 改称以 HF 正常执行为基础构造的违反观察 | `XOne.misattr_means`、`XOne.unwritten_means`、`XOne.consistent_history` |

评审第五节的问题（没有请求的通信过程不应被认为存在合理的事务历史）由 F216 C 回答：`XOneEx.f_orphan` 判 Viol。`XOne.consistent_history` 只是单方向的来源与归属一致性定理（F222）；两个方向与生命周期合起来的一般命题仍不证明，按评审意见只用具体行为检验。

## 合入前整改：F220–F222

定向复审（提交 90be79ba）通过 F213–F219 的主体，要求合入前完成三项修正。

| 编号 | 问题 | 整改 | 依据 |
| --- | --- | --- | --- |
| F220 | `Orphan` 没有使用记录完整性 | 两个方向分别要求对应记录完整：服务器为未读取的事务写出响应，要求请求读取记录完整（`rc`）；客户端取得未发起事务的响应，要求请求写出记录完整（`wc`）。`XOneDec.orphanb` 同步修改。`XOneDec.endsb` 也改为与 `XOne.EndConflict` 一致：写方没有该事务的记录时不算结束冲突 | `XOneEx.f_orphan_srv`（Viol）、`f_orphan_srv_open`（Gap）、`f_orphan_cli`（Viol）、`f_orphan_cli_open`（Gap）、`f_orphan` |
| F221 | 抽取时静默丢弃无法对应的记录，仍登记完整 | H3：某方向的记录只有在接收端日志的每条流都有事务行时才登记完整（`XOneH13.covq`、`XOneH13.cova`，可计算）。H2：客户端记录的完整性取决于流集合 `ks` 覆盖审计中每条有帧的流（`XOneH2.covers`，可计算）；`XH2.keys_of_runs` 给出三条运行上的覆盖。一般覆盖证明留给 HF 或 IV，但接口上依赖已经显式 | `XOneH13.h3_row_dropped`（缺一条事务行，Gap）、`XOneH13.h3_no_rows`（空事务行，Gap）、`XOneH2.h2_partial_keys`（Gap） |
| F222 | 共同历史与证据来源的声明过宽 | 见下 | — |

F222 的精确表述如下。

- `XOne.consistent_history` 是单方向的来源与归属一致性定理。前提：写方实例身份无重复（`NoDup (map wi gen)`）；记录真实（`XOne.Truthful`：写方记录就是生成事件且完整，读方记录就是带真实实例的取得事件）；视图比较可判定（`okdec`）；该方向无冲突。结论：每次取得都有一个生成事件，二者实例身份相同、事务归属相同、视图相容，并且同一实例的其他取得记录与它位置相同。它没有建立两个方向共同满足一个事务历史，没有建立请求与响应生命周期形成一致历史，也没有建立取得事件的唯一性（这要另外用 `XOne.DirWF` 中取得位置无重复的良构条件），也不提供任意视图比较的可判定性。
- `XOne.SafeHF` 只按来源标签约束观察：两侧标为 `FromHF`。它不说明观察对应真实的 HF 运行；这种对应要靠具体执行证明，例如 `XOneH13.h1_pipeline` 给出 `HFMulti.Steady` 与计算得到的两侧一致（`XOneH13.h1_delivered`）。

## 一、定义与观察来源（T22、T25–T28）

**避免循环论证。** 实例身份由写方给出，是结构化的（承载者, 序号）：H2、H3 是写出它的流与流内序号，H1 是 `(0, 它在服务器输出中的位置)`。读方的 `src` 是交付证据：H2、H3 是它到达的流与流内位置，H1 是它在连接上被读到的位置。读方的键是读方自己的归属决定。判定比较的是“读方归给的键”与“写方为交付到的那个实例记录的键”，所以正确归属不是由身份推出的：按完成顺序归属的客户端，`src` 与写方记录照实，键不同，于是判 Viol（`XOneH2.h2_order_proxy`）。交付证据缺失时不能判 Safe（`XOne.unsourced_not_safe`），也不会从内容相等推出归属正确。它不一定是 Gap：写方记录完整、该事务的所有候选实例都与读方视图冲突时判 Viol（`XOne.Unmatched`，`XOneEx.f_unmatched`）；存在相容实例，或者写方记录不确定完整时判 Gap（`XOneEx.m_same_nosrc`、`XOneEx.f_unmatched_open`）。

**观察分量的来源（T25）。**

| 版本 | 分量 | 来源 | 证据类别 |
| --- | --- | --- | --- |
| H1 | 客户端写出的请求、读到的响应及其归属、位置 | HF 客户端连接 `c_sent`、`c_got` | HF 执行 |
| H1 | 服务器读到的请求、写出的响应 | HF 服务器连接 `s_log`、`s_said` | HF 执行，独立于客户端 |
| H1 | 生命周期 | 客户端：`c_sent` 与 `c_got` 中的最终响应；服务器：`s_log` 与 `s_said` | HF 执行 |
| H2 | 客户端写出的请求、读到的响应实例、到达的流 | `HFH2AuditSession` 客户端审计的 `half Local`、`half Remote` | HF 执行 |
| H2 | 客户端的生命周期 | END_STREAM 标志与客户端自己的重置 | HF 执行 |
| H2 | 服务器读到的、写出的、服务器的生命周期、记录完整性 | `XOneH2.srv`，可独立变化的输入 | `Ideal`：`XOneH2.ideal` 是补全假设下构造的理想记录；`External`：须由 HS、IV 或其他对应证明提供 E1–E5（`XOneH2` 文件头） |
| H3 | 服务器取得的请求字段节、所在流及取得次序 | 服务器端点的 QPACK 日志 `XH3J.sjournal` | HF 执行 |
| H3 | 客户端取得的响应字段节（状态码、字段、尾部字段）、所在流及取得次序 | 客户端端点的 QPACK 日志 `XH3J.cjournal` | HF 执行 |
| H3 | 内容（DATA）、写出一侧 | 事务行 `XH3J.rows` | 外部（`HFH3Audit.data_frame` 不从日志确定内容） |
| H3 | 读方的消息结束 | 单列的完成证据（`XOneH13.h3obs` 的参数）；`XH3J.rows` 的完成证据是 `HFH3Audit.completed_set` | 外部；日志中出现字段节不等于消息结束（`XOneH13.h3_fields_only`） |

**禁止复制取得一致（T26、F214）。** H2 的服务器记录是参数。`XOneH2.ideal` 是在同一连接按序交付这一补全假设下构造的理想记录，标签 `Ideal`；取它得到的 Safe（`XOneH2.h2_inorder` 等）是以该假设为前提的安全，不是 `XOne.SafeHF`（`XOneH2.ideal_not_safehf`）。同一份记录只改标签就改变裁决：`Ideal` 或 `External` 判 Safe，`Mirrored` 判 Gap（`XOneH2.label_decides`）。所以 `External` 这个枚举值本身不是独立性的证明，它代表一项须由 HS、IV 或其他对应证明提供的证据义务（E1–E5）。换成说自己在流 1 写了 `yo` 的记录，同一客户端执行判 Viol（`XOneH2.h2_server_changed`）。H1 的两侧都来自各自的 HF 记录，两侧一致是计算出来的（`XOneH13.h1_delivered`），裁决是 `SafeHF`（`XOneH13.h1_pipeline`）。

## 二、违反的独立事实（T38）

HCC-X1 的每种冲突都要求两侧各自的记录：

- `XOne.Misattr`：读方取得实例 `i` 并归给 `k`，写方为另一事务 `k'` 写出 `i`。归属冲突，与内容无关。
- `XOne.Changed`：读方取得实例 `i` 并归给写方写出它时所属的事务，视图不相容。语义冲突。
- `XOne.Dup`：同一实例在读方两个位置被取得。重复交付。
- `XOne.Unwritten`：写方记录完整，且其中没有读方取得的实例。来源冲突。
- `XOne.Unmatched`：没有交付证据，写方记录完整，且为该事务写出的实例没有一个视图相容。
- `XOne.Orphan`：响应写给服务器从未读到的事务，或被归给客户端从未发起的事务。
- `XOne.ExtraFinal`：一个事务取得了两条最终响应。
- `XOne.EndConflict`：读方看到写方没有做出的结束。

`XOne.misattr_changed_apart`：同一条读方记录不会同时是归属冲突与内容改变，所以两类违反可以分开引用。

这些定理只说明冲突蕴含 Viol。F219 要求的另一个方向，即 Viol 对应真实的通信违反，在记录真实时对两种冲突成立（见“定向整改”中的 F219）：`XOne.misattr_means`、`XOne.unwritten_means`，以及单方向的来源与归属一致性定理 `XOne.consistent_history`（适用条件与范围见 F222）。`Dup`、`Unmatched`、`Orphan`、`EndConflict` 的独立意义仍依赖观察完整性与生命周期解释（T2-9）。HCC-X0 的 `XStream.Misattributed` 只说明同一键下视图不相容（`XInst.misattributed_ambiguous`）。

## 三、X1 相对 X0 与 HCC v1 的能力变化（T40）

| 能力 | HCC v1 | HCC-X0 | HCC-X1 |
| --- | --- | --- | --- |
| 多路复用的合法逆序完成 | 依赖 H1 全局顺序 | Safe | Safe |
| 相同内容响应的实例互换 | 响应实例区间（H1） | 无法区分（`XInst.x0_instance_gap`） | 有交付证据时 Viol，无证据时 Gap |
| 内容改变与错误归属的区分 | 分别由区间与视图给出（H1） | 不区分 | 区分（`XOne.misattr_changed_apart`） |
| 生命周期 | `rend`、`rclose`（H1） | 不表示（`XRun.x0_lifecycle_gap`） | 每侧每方向的进行中、结束、中止；前缀一致与完成分开 |
| 中间响应 | 视图分量 `rrole` | 每键一条记录 | 每个中间响应一个实例 |
| 观察来源 | 不区分 | 镜像可得 Safe（`XH2.hf_safe`） | 镜像不能得 Safe；非 HF 来源只得条件安全（`XOne.SafeHF`） |
| 记录缺失与确认不存在 | 转发记录完整性 | 不区分 | 区分（`XOne.dir` 的 `wc`、`rc`） |
| 重复交付、多余最终响应、孤立响应 | 部分（H1） | 不区分 | 分别判 Viol，重复记录判 Ill，连接级响应合法 |
| 目标身份 | 整个视图比较（S3-5） | 只比较已确定身份，带 scheme | 同 X0 |
| 字段与尾部字段 | `RField5.fsame` | 不比较 | `RField5.fsame` |
| 请求边界、内容起点、部分读取（字节区间） | 有（PH-01、PH-23、PH-24 等） | 无 | 无（退化） |
| 408 例外与连接级响应 | 有 | 无 | 无 |
| 转发关系（两跳） | 有 | 无 | 无 |

结论：HCC-X1 在多路复用表达、实例归属、生命周期、观察来源、记录完整性上优于 HCC-X0；在字节区间类机制、408 例外、两跳转发上仍弱于 HCC v1。首轮评审暂缓 T-III；本轮整改后请定向复审再决定。T-III 的回归第一步仍建议先把 HCC v1 的字节区间事实翻译到 HCC-X1 的 H1 观察上。

## 四、三个版本上的实际裁决（T39）

| 版本 | 正常 | 违反 | 证据缺失 |
| --- | --- | --- | --- |
| H1 | `XOneH13.h1_pipeline`（`SafeHF`，两侧都来自 HF） | `XOneH13.h1_swapped`（同内容交换归属，Viol；HF 正常执行替换客户端记录后构造的观察，不声称可达） | — |
| H2 | `XOneH2.h2_inorder`、`h2_reverse`、`h2_same`、`h2_interim`、`h2_early`、`h2_cancel`、`h2_cancel_unread`（Safe，以补全假设为前提） | `XOneH2.h2_order_proxy`、`h2_same_proxy`（假设的客户端归属下构造的观察）、`h2_server_changed`（Viol） | `XOneH2.label_decides`（镜像）、`h2_cancel_unrecorded`、`h2_early_open`、`h2_writer_ahead`、`h2_cancel_unread`（服务器记录不确定完整）（Gap） |
| H3 | `XOneH13.h3_joint`（Safe，以事务行与完成证据为前提） | `XOneH13.h3_swapped`（构造的观察）、`XOneH13.h3_row_mismatch`（Viol） | `XOneH13.h3_missing`、`XOneH13.h3_fields_only`（Gap） |

## 限制

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| T2-1 | H2 的服务器一侧是输入；`XOneH2.ideal` 是补全假设下的理想记录，`External` 记录须由他线提供 E1–E5，本线不证明 | 记录 |
| T2-2 | H3 的内容、写出一侧与读方的完成证据来自事务行；`HFH3Audit.data_frame` 不从日志确定内容；HF 的审计没有发送方日志；一般的发送端对应是后续义务 | 记录 |
| T2-3 | 消息边界只到流内实例划分，H1 的字节区间、内容起点不在 HCC-X1 中 | OPEN（T-III 回归前） |
| T2-4 | 部分读取与连接级事件（GOAWAY、连接错误、H1 的 408）的生命周期没有回归 | OPEN |
| T2-5 | H1 的目标身份用未加密连接的上下文（`SNTarget.cxh`） | 记录 |
| T2-6 | `XOne.EndConflict` 只检查读方看到结束而写方没有结束；写方中止而读方仍在进行属正常 | 记录 |
| T2-7 | 判定过程 `XOneDec` 判定良构、完整性、孤立响应、多余最终响应、重复交付与结束冲突；视图比较不判定，无冲突逐条给出 `XOne.Fine`，违反给出见证 | 记录 |
| T2-8 | 只有一跳；转发事务一致属 T-III | OPEN |
| T2-9 | `Dup`、`Unmatched`、`Orphan`、`EndConflict` 的独立安全意义没有像 `Misattr`、`Unwritten` 那样在真实记录下证明 | 记录 |
| T2-10 | 记录完整性 `wc`、`rc` 是观察接口给出的标志：H1 由 HF 记录给出；H2 客户端取决于流集合覆盖（`XOneH2.covers`）；H3 取决于日志流都有事务行（`XOneH13.covq`、`XOneH13.cova`）；H2 服务器与 H3 写出一侧的完整性本身是输入 | 记录 |
| T2-11 | `XOne.Orphan` 只覆盖响应方向；连接级响应须由写方标为无事务（`wk = None`） | 记录 |
