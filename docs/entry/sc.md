<!-- 语义对应 SC：入口文档中属于这条研究线的片段；见 docs/entry/README.md。 -->

<!-- entry results-main 1260 -->
- **语义对应 SC-I（SC01–SC10）。** SC 检查 TD、SD 1.0 与 HS 三套语义之间的对应，第一轮只处理 TD-L2 的四项主张与 HS-IV-A 的冻结协议域。TD-Σ 的 MDEV/MPAIR 成员谓词 `TSCand.SD_pair`（读方视图是转发视图的前缀）**不是**冻结的 SD 1.0：在一般 PAIR 系统空间上、经固定观察映射 `HSDomain.pi`，两者互不蕴含（`SCPair.sdpair_sd10_incomparable`：应答后关闭的后端满足前者、违反后者，分帧正确而报错方法的后端反之），共同的只是一个充分核心——在写方类上忠实的后端同时满足两者（`SCPair.core_both`）；MPAIR、MDEV 各自可构造系统子域上的关系仍待独立审查。四项主张的请求边界现象都能在冻结的 SD 1.0 上证明：L2-1 在 v0.6 见证上 SD 1.0 边界违例当且仅当偏差跳过 POST /x 的内容（`SCL2.sc01_iff`，是违例与一个行为属性的等价，不是两个安全谓词的等价），L2-2 的逐步转发输出被协议族内的 RFC 后端读成两条、截断后为一条（`SCL2.sc02_violation`、`sc02_capped_safe`），L2-3 代理一跳违例、服务器一跳安全（`SCL2.sc03_proxy_violation`、`sc03_server_safe`），L2-4 被 RFC 后端与 nginx 后端都读成两条（`SCL2.sc04_violation`、`sc04_violation_ngx`）；L2-3 的历史后果（响应归属与缓存）不是请求边界性质，也不在模型内。HS 的 `hs_proto_no` 精确迁移到协议合规子域（写方字节是 `SpecSends`、后端在 `ProtoRecv`）：执行覆盖与性质迁移都已证明（`SCHS.sc07_cover`、`SCHS.sc07_transfer_pi`），覆盖只用到「剩余字节是输入的后缀」（`SCHS.spec_suffix`，由 `Spec.Req` 的定义证明）。有边界违例的观察不是当前冻结 `ProtoExec` 中任何执行的观察（`SCHS.sc07_nogo`；这不说明它在完整形式化协议或 RFC 之外），于是 HS 对四个违例见证给出归因（`SCL2.sc07_attribution`）：L2-1、L2-3 的后端在形式化接收方族之外，L2-2、L2-4 经 RFC 后端 `be_spec strict` 推出写方输出不是规范报文（nginx 接收方的 `ProtoRecv` 成员资格未证）。没有一项被证明是 SD 1.0 的表达限制；路线裁决为证据不足、暂不选择：已有的公共部分是统一观察与共同充分条件，还没有被两种性质共同蕴含的公共安全性质。86 条结果全部不含公理。见 [`sc-i-v1.md`](sc-i-v1.md)。


<!-- entry results-main 1261 -->
- **语义对应 SC-II（SC11–SC20）。** SC-I 的互不蕴含是在一般 PAIR 系统空间上证明的；在 TD-Σ 成员实际可构造、写方合规的系统上，正向蕴含已证，逆向由 SC-III 证明不成立。写方限于 `qw_ok_ctl` 时，MPAIR 上 `SD_pair` 与 SD 1.0 都恒成立（`SCSub.mpair_both`），MDEV 上对每个偏差 `SD_pair` 推出 SD 1.0（`SCSub.mdev_pair_sd10`，桥接条件是「报告写方视图的读取恰好结束在写方末尾」，`SCSub.tight_pair_sd10`）；SD 1.0 成立而 `SD_pair` 不成立的系统在两个子域上都存在（`SCSub.mpair_sd10_not_pair`、`SCSub.mdev_sd10_not_pair`，写方声明的视图与字节不符），合规写方上这一轮只到固定连接上的分离现象（`SCSub.sp_sd10_123`），系统级结论见 SC-III。SC-I 中「`SD_pair` 成立而 SD 1.0 不成立」的反例受观察映射影响：π 把关闭记成消费；关闭感知的读方终点 `SCSub.mends` 在经 `be_mr` 嵌入的读方上与 π 相同（`SCSub.pim_be_mr`），在 `Expect.be_eclose` 族与合规写方上 `SD_pair` 推出其下的 SD 1.0（`SCSub.eclose_pair_sd10m`），在该反例上两种观察判定不同（`SCSub.close_aware_safe`）；对一般关闭型读方的忠实性待外部语义验证。SD 1.0 一般地推出计数界：读方报文多于写方报文就是边界违例（`SCCount.excess_bv`），所以 #605 的 `Excess` 以写入条数为参考数时推出 SD 1.0 违例（`SCCount.excess_hobs`；读方限于 `be_mr`，SC-III 推广到任意读方）。两个谓词有一个共同必要的性质 `SCCount.NoExcess`（`SCCount.common_necessary`）：读方提交的请求数量不超过写方发送的请求数量，是逐条来源完整性的必要条件，单独使用时不保证来源完整性；它不是两者的析取（`SCCount.noexcess_not_or`）。路线判断倾向 C，由 SC-III 正式采用。145 条结果全部不含公理。见 [`sc-ii-v1.md`](sc-ii-v1.md)。

<!-- entry results-main 1262 -->
- **语义对应 SC-III（SC21–SC30）。** `NoExcess` 单独不够作公共安全核心：它恰好等价于「读方报文到写方报文存在单射」（`SCChar.srcby_count`、`SCChar.noexcess_srcby`），是来源性质族中最弱的一个；同一单射加上字节归属就是 SD 1.0（`SCChar.sd10_srcby`），加上视图相等则被 `SD_pair` 推出（`SCChar.pairx_srcview`）。数量、边界、内容三者不独立，数量由另两项中的任一项推出，八种组合出现五种（`SCChar.three_dims`）。SD 1.0 在 π 上对任意后端等价于「读方终点逐条等于写方终点，只允许最后一次读取提前结束」（`SCChar.sd10_aligned`）。合规写方的 MDEV 子域上 SD 1.0 不推出 `SD_pair`，已在系统级证明（`SCDev.mdev_reverse_fails`）；补上「读取覆盖整个写入」与「终点正确则视图正确」就能推出（`SCDev.sd10_content`），两个条件都不能去掉，而在合规 MDEV 上 `SD_pair` 等价于读方终点是写方终点的前缀（`SCDev.mdev_pair_iff`）。SD 一侧已有的 `SDAudit.RequestIntegrity` 在 PAIR 执行上恰好是 SD 1.0 与 `SD_pair` 执行形式的合取（`SCInt.pair_ri_iff`），它一般地推出最终提交到原始提交的单射来源与计数界（`SCCore.ri_srcby`），MH2 自己的 SD 也推出它（`SCCore.sdh2_ri`，策略为整条请求的 `req_sim`），所以它是比 `NoExcess` 更强的公共安全目标，适用于请求方向、有写方参考报文的成员，不需要新的 SD 版本；它不是各成员已经满足的共同保证，PAIR 上是等价，MH2 上只有单向蕴含，其他成员未证。写方报文非空时，关闭感知观察单侧保守（`SCRead.mobs_er_safe`；与 π 的关闭约定相比还要求读方不接受空输入，`SCRead.mobs_zr_safe`）。计数界推广到任意消息读方（`SCRead.mexcess_bv`），MH2 自己的 SD 推出 SD 1.0 与计数界（`SCRead.sdh2_sd10`、`SCRead.sdh2_noexcess`）。路线正式采用 C（异构 Profile、公共安全核心、专用安全性质），保留 SD 1.0，SC 支线不自行启动 SD 2.0，不替换 π；SC 支线阶段性闭合。244 条结果全部不含公理。见 [`sc-iii-v1.md`](sc-iii-v1.md)。

<!-- entry results-proved 1440 -->
- SC01–SC07（SC-I）：TD-Σ 的 `SD_pair` 与 SD 1.0 互不蕴含及其共同充分核心；四项 TD-L2 主张在 SD 1.0 上的实例结论（L2-1 双向，L2-2 截断对照，L2-3 两跳对照，L2-4 两种后端）与安全侧的族结论；RFC 接收方剩余字节的后缀性质；局部执行到 HS 冻结协议执行的覆盖构造、`hs_proto_no` 的迁移、违例观察的不可覆盖性与写方或读方归因；`kw` 与 L2-3 客户端请求是 `SpecSends`。全部不含公理。


<!-- entry results-proved 1441 -->
- SC11–SC19（SC-II）：#605 读方流与 π 读方终点的条数相等；SD 1.0 的计数界（读方报文多于写方报文即违例）及 `Excess` 到 SD 1.0 违例；视图紧致时 `SD_pair` 推出 SD 1.0，`be_spec` 与 `be_xspec` 在 `qw_ok_ctl` 上紧致；MPAIR、MDEV 可构造子域上 SD 1.0 不推出 `SD_pair`；关闭感知观察对不关闭读方与 π 相同、在关闭型读方上消去 SC-I 的反例；共同必要性质 `NoExcess`。全部不含公理。

<!-- entry results-proved 1442 -->
- SC21–SC29（SC-III）：π 上 SD 1.0 的终点刻画及其正反形式等价；来源分配族与 `NoExcess` 的等价；数量、边界、内容八种组合的归类；`Exact` 与 SD 1.0 的关系；合规 MDEV 上逆向蕴含不成立（系统级）与 `SD_pair` 的等价刻画；SD 1.0 推出 `SD_pair` 的条件；关闭感知观察的单侧保守性；`spec_view_mr` 与 `be_spec`、`ngx_mr` 与 `be_ngx` 的一般对应（HO-2、HO-4）；任意读方上的计数界及 MH2、MBRW、MTIME、MSD 的实例；`RequestIntegrity` 在 PAIR 上的分解、它推出的单射来源与计数界，以及 MH2 实例。全部不含公理。

<!-- entry roadmap-done 2060 -->
| 语义对应 SC-I（SC01–SC10） | 四项 TD-L2 主张与 SD 1.0、HS-IV-A 冻结域的逐项对应：局部谓词与 SD 1.0 的关系（互不蕴含、共同充分核心）、实例与族结论、观察语义保持审查、HS 执行覆盖与性质迁移、违例的不可覆盖与归因、原因归属、复用审计、对四条路线的阶段性裁决（证据不足，暂不选择）；`scripts/check-sc.sh` | [`sc-i-v1.md`](sc-i-v1.md) |


<!-- entry roadmap-done 2061 -->
| 语义对应 SC-II（SC11–SC20） | MPAIR、MDEV 可构造子域上 `SD_pair` 与 SD 1.0 的关系（合规写方上正向已证）、#605 读方抽象与 π 的对应、`Excess` 到 SD 1.0 违例、关闭感知观察与 π 的忠实度（分层登记）、请求数量上界作为共同必要性质、路线重评（倾向 C） | [`sc-ii-v1.md`](sc-ii-v1.md) |

<!-- entry roadmap-done 2062 -->
| 语义对应 SC-III（SC21–SC30） | 性质关系矩阵（执行级与系统级）、`NoExcess` 与来源完整性、三个维度的独立性、`Exact` 与 SD 1.0、合规 MDEV 逆向不成立、内容完整性的补充条件、关闭感知观察的保守性、HO-2/HO-4/HO-6 对齐、`RequestIntegrity` 的内容职责、路线裁决（正式采用 C，SC 支线阶段性闭合） | [`sc-iii-v1.md`](sc-iii-v1.md) |

<!-- entry theorems-lines 3600 -->

## 语义对应 SC-I（SC01–SC10）

见 [`sc-i-v1.md`](sc-i-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SCPair.core_both`、`SCPair.core_both_sys` | 在写方类 `W` 上忠实的后端同时满足 `TSCand.SD_pair` 与 SD 1.0 | `faithful_on W be` |
| `SCPair.sdpair_not_sd10`、`SCPair.sd10_not_pair`、`SCPair.sdpair_sd10_incomparable` | 一般 PAIR 系统空间上 `SD_pair` 与 SD 1.0（经 `HSDomain.pi`）互不蕴含 | 具体反例；MPAIR、MDEV 可构造子域未审 |
| `SCL2.sc01_iff`、`SCL2.sc01_both` | L2-1 见证上 SD 1.0 边界违例当且仅当偏差跳过 POST /x 的内容（违例与行为属性的等价）；跳过时两谓词同时失败 | 固定输入、任意偏差 |
| `SCL2.sc01_family`、`SCL2.sc01_rfc_family`、`SCL2.sc04_safe_family` | 安全侧的 SD 1.0 族结论 | 写方类上的忠实性 |
| `SCL2.sc02_violation`、`SCL2.sc02_capped_safe`、`SCL2.sc03_proxy_violation`、`SCL2.sc03_server_safe`、`SCL2.sc04_violation`、`SCL2.sc04_violation_ngx` | L2-2、L2-3、L2-4 的 SD 1.0 实例结论 | 固定实例 |
| `SCHS.spec_suffix` | RFC 接收方留下的剩余字节是输入的后缀 | `spec q x = OAccept r rest c` |
| `SCHS.sc07_cover`、`SCHS.sc07_transfer`、`SCHS.sc07_transfer_pi` | 写方是 `SpecSends`、后端在 `ProtoRecv` 的局部执行被一跳 `ProtoExec` 执行精确覆盖，由 `hs_proto_no` 得 SD 1.0 安全 | 协议合规子域 |
| `SCHS.sc07_nogo`、`SCHS.sc07_writer_or_reader`、`SCL2.sc07_attribution` | 违例观察不被当前 `ProtoExec` 中任何执行产生；四个见证的归因 | 只到当前冻结域 |


<!-- entry theorems-lines 3601 -->

## 语义对应 SC-II（SC11–SC20）

见 [`sc-ii-v1.md`](sc-ii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SCCount.excess_bv`、`SCCount.count_bound` | 读方报文多于写方报文的一跳有边界违例 | 任意 `hop nat` |
| `SCCount.excess_hobs`、`SCCount.excess_pi` | `TSL2B.Excess`（参考数为写入条数）推出 SD 1.0 违例 | 任意读方、任意写方切分 |
| `SCCount.rends_mstream_length` | π 的读方终点与 #605 的读方流条数相同 | — |
| `SCCount.common_necessary`、`SCCount.noexcess_not_or` | `SD_pair` 与 SD 1.0 都推出 `NoExcess`（读方请求数量不超过写入数量）；它不是两者的析取 | 不保证来源完整性 |
| `SCSub.tight_pair_sd10` | 视图紧致时 `SD_pair` 推出 SD 1.0 | `ViewTight F be` |
| `SCSub.mpair_both`、`SCSub.mdev_pair_sd10` | 合规写方上 MPAIR 两者恒成立；MDEV 上 `SD_pair` 推出 SD 1.0 | `F ⊆ qw_ok_ctl` |
| `SCSub.mpair_sd10_not_pair`、`SCSub.mdev_sd10_not_pair` | 可构造子域上 SD 1.0 不推出 `SD_pair` | 写方声明的视图与字节不符 |
| `SCSub.spec_not_tight` | `be_spec` 在不合规写方上不紧致 | 具体写入 |
| `SCSub.pim_be_mr`、`SCSub.eclose_pair_sd10m`、`SCSub.close_aware_safe` | 经 `be_mr` 嵌入的读方上关闭感知观察等于 π；`be_eclose` 族上 `SD_pair` 推出其下的 SD 1.0；SC-I 的反例在其下无违例 | `F ⊆ qw_ok_ctl`；一般关闭型读方的忠实性未证 |
| `SCSub.stream_same_ends_differ`、`SCSub.ends_same_stream_differ` | 同一输入上完整视图流相同而终点不同、终点相同而视图流不同 | 具体输入 |

<!-- entry theorems-lines 3602 -->

## 语义对应 SC-III（SC21–SC30）

见 [`sc-iii-v1.md`](sc-iii-v1.md)。

| 定理 | 结论 | 条件 |
| --- | --- | --- |
| `SCChar.sd10_aligned`、`SCChar.sd10_iff_pos` | SD 1.0 在 π 上等价于读方终点逐条等于写方终点、最后一次可提前结束；否定形式与正面形式等价 | 任意写入、后端、读取次数 |
| `SCChar.srcby_count`、`SCChar.noexcess_srcby`、`SCChar.sd10_srcby`、`SCChar.pairx_srcview` | `NoExcess`、SD 1.0、`SD_pair` 与单射来源的关系 | — |
| `SCChar.noexcess_not_srcview`、`SCChar.three_dims` | 数量与边界都不推出内容来源；三个维度的八种组合 | 见证均为已有 |
| `SCChar.exact_sd10_iff`、`SCChar.sd10_full`、`SCChar.exact_hop_not_sd10` | 读出条数恰好相等时的 SD 1.0；读到末尾时终点全部相等；条数相等不推出 SD 1.0 | 最后一条只到 hop 级 |
| `SCDev.sp_sd10sys`、`SCDev.mdev_reverse_fails` | 合规写方的 MDEV 上 SD 1.0 不推出 `SD_pair` | 系统级，具体系统 |
| `SCDev.sd10_content`、`SCDev.covers_needed`、`SCDev.endview_needed` | SD 1.0 推出 `SD_pair` 的两个补充条件及其必要性 | `BeSuf be` |
| `SCDev.mdev_pair_iff` | `SD_pair` 等价于读取覆盖写入，也等价于终点是写方终点的前缀 | `F ⊆ qw_ok_ctl`，任意偏差与 profile |
| `SCRead.mobs_er_safe`、`SCRead.mobs_zr_safe`、`SCRead.mobs_noclose` | 关闭感知观察不增加违例；不关闭时与忽略关闭相同 | 写方报文非空；第二条要求读方不接受空输入 |
| `SCRead.ho2_same`、`SCRead.ho4_same`、`SCRead.same_eq` | `spec_view_mr` 与 `be_spec`、`ngx_mr` 与 `be_ngx` 取出相同的请求，不关闭时流相等 | — |
| `SCRead.mexcess_bv`、`SCRead.four_not_noexcessm` | 任意读方上多读即 SD 1.0 违例；四项 TD-L2 主张否定各自的计数界 | 后者的写方类只含一条连接 |
| `SCRead.sdh2_sd10`、`SCRead.sdh2_noexcess` | MH2 的 SD 推出 SD 1.0 与计数界 | 写方报文为 `h1_ok` 请求的翻译 |
| `SCInt.pair_ri_iff`、`SCInt.ri_sys`、`SCInt.csi_content` | `RequestIntegrity` 等于 SD 1.0 与 `SD_pair` 的合取；给定 SD 1.0 时 `CommitSemIntegrity` 是内容条款 | PAIR 执行，视图相等为策略 |
| `SCCore.ri_srcby`、`SCCore.ri_count_origin`、`SCCore.csi_not_count` | `RequestIntegrity` 推出满足策略的单射来源与计数界；`CommitSemIntegrity` 单独不给计数界 | 任意链；后者为 SD 已有见证 |
| `SCCore.rim_iff`、`SCCore.sdh2_ri` | 任意读方上 `RequestIntegrity` 的分解；MH2 的 SD 推出它 | 写方报文非空；`h1_ok` 请求，策略 `req_sim` |
| `SCInt.mdev_pair_ri`、`SCInt.mpair_ri` | 合规 MDEV 上 `SD_pair` 等价于 `RequestIntegrity`；合规 MPAIR 上恒成立 | `F ⊆ qw_ok_ctl` |

<!-- entry limitations-scope 3500 -->
- **语义对应（SC-I）**：只处理 TD-L2 的四项主张与 HS-IV-A 的冻结协议域。SD 1.0 上的结论对 L2-1 是固定输入上任意偏差的双向结论，对其余三项是固定实例；族结论只在安全侧（由写方类上的忠实性推出）。观察映射是 HS-I 的 `HSDomain.pi`：写方报文取组件本意发送的那条报文，读方报文按后端留下的剩余字节计算消费；它不含内容（方法、目标、正文），并把关闭时丢弃的字节算作消费（SC-O6）。HS 的迁移只到协议合规子域；TD 写方类是否落在 `SpecSends` 内未证（SC-O1），MPAIR、MDEV 可构造子域上 `SD_pair` 与 SD 1.0 的关系未证（SC-O2），读方统一已由 TD #605 的 `CompStream.mstream` 给出，但 `mstream` 条数与 `rends` 边界观察的一般对应未证（SC-O3b）。违例执行只证明了不在当前 `ProtoExec` 中，不说明它在完整协议或 RFC 之外。L2-3 的响应后果能否由 SD 1.0 表达未定（SC-O5）。见 [`sc-i-v1.md`](sc-i-v1.md) 第 13 节。


<!-- entry limitations-scope 3501 -->
- **语义对应（SC-II）**：可构造子域上的结论分写方范围：合规写方（`qw_ok_ctl`）上正向蕴含已证，MDEV 上逆向的系统级结论见 SC-III；写方不限时 `SD_pair` 是否推出 SD 1.0 未定（桥接条件失败、反例未构造，SC-O7）。关闭感知观察 `SCSub.pim` 是对照映射，不替换 π。`NoExcess` 只覆盖请求条数，不保证来源完整性，不覆盖越界、合并与内容；L2-1 有系统级 `¬NoExcess`，其余三项只在 SC-III 推广后的 `NoExcessM` 上、对只含那一条连接的类成立。见 [`sc-ii-v1.md`](sc-ii-v1.md) 第 13 节。

<!-- entry limitations-scope 3502 -->
- **语义对应（SC-III）**：合规 MDEV 上逆向不成立由一个具体系统给出，不是对每个写方类与偏差的结论；写方不限时 `SD_pair` 是否推出 SD 1.0 仍未定（SC-O7，暂缓）。`Exact` 不推出 SD 1.0 只在 hop 级有见证。关闭感知观察只在写方报文非空时证明了单侧保守（与 π 的约定相比还要求读方不接受空输入），且只表达「完整读取之后关闭」，对真实关闭行为的忠实性未验证（SC-O6）。`RequestIntegrity` 是增强的公共安全目标，不是各成员的共同保证：只在 PAIR（等价于 SD 1.0 与 `SD_pair` 的合取；策略为方法、目标、正文相等，不含头字段）与 MH2（单向，`req_sim`）上实例化，MBRW、MTIME 未做（SC-O10）。L2-4 的计数结论固定了 nginx 读方限值，该参数在 TD 中登记为 OPEN。这些性质都不排除写方报文未被读取或被整条丢弃（送达完整性，SC-O13）。计数性质不适用于没有写方参考数的成员（MRFC、MPS、MRESP），MT1、MTDB、MTDA 未审查（SC-O11）；HO-1、HO-3、HO-5 未做。这些义务保留记录，不阻塞 SC 闭合，也不自动生成下一轮任务。见 [`sc-iii-v1.md`](sc-iii-v1.md) 第 11 节。

<!-- entry architecture-graph 2600 -->
    SC["语义对应 SC<br/>SD_pair ⇄ SD 1.0、HS 复用"] -->|已证：sdpair_sd10_incomparable、core_both、sc01_iff、mdev_pair_sd10、common_necessary| H
    HS -->|复用：hs_proto_no（sc07_cover、sc07_transfer）| SC

<!-- entry architecture-relations 7100 -->
| TD-Σ 成员谓词 `SD_pair` ⇄ SD 1.0（SC-I） | 已证：一般 PAIR 系统空间上互不蕴含（`SCPair.sdpair_sd10_incomparable`），共同充分核心（`SCPair.core_both`）；L2-1 实例上边界违例与跳过行为双向（`SCL2.sc01_iff`） | `theories/SCPair.v`、`theories/SCL2.v` | MPAIR、MDEV 可构造子域上的关系（SC-O2） |
| 局部 PAIR 执行 → HS 冻结协议执行（SC-I） | 已证（协议合规子域）：`SCHS.sc07_cover`、`SCHS.sc07_transfer_pi`；违例观察不在当前 `ProtoExec` 中：`SCHS.sc07_nogo` | `theories/SCHS.v` | TD 写方类与 `SpecSends` 的包含（SC-O1）、关系型接收方（SC-O4） |


<!-- entry architecture-relations 7101 -->
| `SD_pair` ⇄ SD 1.0 在 MPAIR、MDEV 可构造子域上（SC-II） | 已证：合规写方上 MPAIR 重合、MDEV 上 `SD_pair ⇒ SD 1.0`（`SCSub.mpair_both`、`SCSub.mdev_pair_sd10`）；SD 1.0 ⇏ `SD_pair`（`SCSub.mpair_sd10_not_pair`、`SCSub.mdev_sd10_not_pair`）；共同必要性质 `SCCount.NoExcess` | `theories/SCSub.v`、`theories/SCCount.v` | 写方不限时的一个方向（SC-O7） |
| #605 的 `Excess` → SD 1.0（SC-II） | 已证：`SCCount.excess_hobs`、`SCCount.excess_pi` | `theories/SCCount.v` | 读方推广见 SC-III |

<!-- entry architecture-relations 7102 -->
| `SD_pair`、SD 1.0、`NoExcess` 与 `RequestIntegrity`（SC-III） | 已证：PAIR 上 `RequestIntegrity` 等于前两者的合取（`SCInt.ri_sys`）；`NoExcess` 是来源族的最弱成员（`SCChar.noexcess_srcby`）；合规 MDEV 上 SD 1.0 ⇏ `SD_pair`（`SCDev.mdev_reverse_fails`） | `theories/SCChar.v`、`theories/SCDev.v`、`theories/SCInt.v`、`theories/SCCore.v` | MBRW、MTIME 上的 `RequestIntegrity`（SC-O10） |
| TD 消息读方 ⇄ `ReqFwd.backend`；MH2 的 SD → SD 1.0（SC-III） | 已证：`SCRead.ho2_same`、`SCRead.ho4_same`、`SCRead.mexcess_bv`、`SCRead.sdh2_sd10` | `theories/SCRead.v` | HO-1、HO-3、HO-5；MT1、MTDB、MTDA（SC-O11） |

<!-- entry guide-paths 8500 -->

### 语义对应 SC

<!-- entry guide-paths 8510 -->

1. [`sc-i-v1.md`](sc-i-v1.md)：SC-I 报告。第 0 节是结论，第 1 节是结果矩阵，第 2 节是共同的观察映射，第 3–6 节逐项对应 L2-1 到 L2-4，第 8 节是观察语义保持审查，第 9 节是 HS 复用，第 10 节是原因归属，第 12 节是路线裁决与三个研究问题的回答。定理从 `theories/SCPair.v` 的 `SD10`、`core_both`、`sdpair_sd10_incomparable` 读起，再读 `theories/SCHS.v` 的 `sc07_cover`、`sc07_nogo` 与 `theories/SCL2.v` 的 `sc01_iff`、`sc07_attribution`。

<!-- entry guide-paths 8520 -->
2. [`sc-ii-v1.md`](sc-ii-v1.md)：SC-II 报告。第 0 节的表回答「互不蕴含在可构造子域上是否成立」，第 4 节是 SD 1.0 的计数界与 `Excess`，第 5、6 节是 MPAIR、MDEV，第 8 节是关闭约定，第 10 节是共同必要性质，第 11 节是路线重评。定理从 `theories/SCCount.v` 的 `excess_bv`、`common_necessary` 与 `theories/SCSub.v` 的 `tight_pair_sd10`、`mdev_pair_sd10`、`eclose_pair_sd10m` 读起。

<!-- entry guide-paths 8530 -->
3. [`sc-iii-v1.md`](sc-iii-v1.md)：SC-III 报告。第 2 节是执行级与系统级的关系矩阵，第 3 节是 SD 1.0 在 π 上的终点刻画，第 4 节是来源族，第 7 节是合规 MDEV 的逆向与补充条件，第 9 节是 HO 对齐与实例化条件，第 10 节是分层与路线裁决。定理从 `theories/SCChar.v` 的 `sd10_aligned`、`sd10_srcby` 读起，再读 `theories/SCDev.v` 的 `mdev_pair_iff` 、`theories/SCInt.v` 的 `pair_ri_iff` 与 `theories/SCCore.v` 的 `ri_srcby`、`sdh2_ri`。
