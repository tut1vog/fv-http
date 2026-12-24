# 语义对应 SC-II（SC11–SC20）：可构造子域、关闭约定与共同必要性质

SC-II 接着 SC-I（`docs/sc-i-v1.md`，#608）。按评审意见，本轮最高优先级是 SC14、SC15、SC19，核心问题是：SC-I 在一般 PAIR 系统空间上证明的互不蕴含（`SCPair.sdpair_sd10_incomparable`），在 TD-Σ 成员实际可构造的系统子域上是否仍然成立。

新增 Rocq 文件是 `theories/SCCount.v`（25 条）与 `theories/SCSub.v`（34 条）。SC 的五个文件合计 145 条定理、引理与推论，全部闭合，不含公理（`scripts/check-sc.sh`）。SD 1.0、Profile、HS 的协议执行域、TD 的机制等级都没有修改；没有新增历史案例；没有研究最小性与可判定性。SC-O1、SC-O4、SC-O5 继续暂缓；SC-O3a 由 TD 完成，本轮不重复。

**基线（SC11）。** main 6e9c8db，其中已有 #605（`TSL2B`：`CompStream.mstream`、`Excess`、`Exact`、`excess_refutes`）、#608（SC-I）与 #609（TD-L2-II-C，HO-1–HO-6 的出处）。SC-I 的观察映射 π（`HSDomain.pi`，字节串形式 `SCHS.hobs`）不变。本轮把 #605 的读方抽象与 π 接在一起的只有两条等式：`ReqFwd.be_stream_mstream`（#605 之前已有）与 `SCCount.rends_mstream_length`（本轮）。

**后续（SC-III，`docs/sc-iii-v1.md`）。** 本文记录 SC-II 结束时的状态。其中标为未定的合规 MDEV 逆向蕴含（SC-O8）与 SC-O9 已由 SC-III 解决，HO-6 的读方限制已去掉。

## 0. 结论

1. **对用户的核心问题：在合规写方的可构造子域上，正向蕴含已证；逆向在系统级未定。**

   | 方向 | 一般 PAIR 空间（SC-I） | MPAIR 可构造子域（`be_spec q`） | MDEV 可构造子域（`be_xspec d q`） |
   | --- | --- | --- | --- |
   | `SD_pair` 成立而 SD 1.0 不成立 | 已证存在（关闭型后端） | 写方限于 `qw_ok_ctl` 时**不存在**：两者都恒成立（`mpair_both`）。写方不限时**未定** | 写方限于 `qw_ok_ctl` 时**不存在**：`SD_pair ⇒ SD10sys`（`mdev_pair_sd10`）。写方不限时**未定** |
   | SD 1.0 成立而 `SD_pair` 不成立 | 已证存在（报错方法的后端） | **仍存在**（`mpair_sd10_not_pair`），见证写方不在 `qw_ok` | **仍存在**（`mdev_sd10_not_pair`）；写方限于 `qw_ok_ctl` 时：`SD_pair` 失败已证，SD 1.0 只在 1–3 条写入的固定连接上已证（`sp_sd10_123`、`sp_not_pair`） |

   合规写方的 MDEV 子域：`SD_pair ⇒ SD 1.0` 已证；逆向存在固定连接上的分离现象（`sp_sd10_123` 限定了连接长度 1–3 与读取次数 4，`sp_not_pair` 是系统级的 `SD_pair` 失败），两者合起来不足以证明系统级逆向蕴含不成立，系统级关系未定。MPAIR 子域上两者在合规写方时都恒成立，这只说明该域上真值一致，不说明两者语义内容相同。

   「写方不限时未定」的原因已经定位：两个方向之间的桥是 `ViewTight`（报告了写方视图的那一次读取恰好结束在写方末尾），`be_spec` 在 `qw_ok_ctl` 上满足它（`spec_tight`），在不合规写方上不满足（`spec_not_tight`：声明 6 字节、只发 1 字节的分块）。不满足桥接条件不等于存在反例，本轮没有构造出反例。

2. **SC-I 中「`SD_pair` 成立而 SD 1.0 不成立」的反例来自 π 的关闭约定，不来自组件。** π 把「应答后关闭」记成「消费到剩余字节末尾」。改用关闭感知的读方终点 `mends`（读取结束在解析器认定的请求末尾，关闭后不再读取）：对不关闭的读方，它与 π 完全相同（`mends_be_mr`、`pim_be_mr`）；对所有「提前应答并关闭」的读方，`SD_pair` 推出 SD 1.0（`eclose_pair_sd10m`）；SC-I 的反例在关闭感知观察下没有违例（`close_aware_safe`）。这些结论的范围见 §8：观察一致性只对经 `be_mr` 嵌入的读方证明，关闭模型族的性质只对 `Expect.be_eclose` 与 `qw_ok_ctl` 写方证明，π 与 `pim` 的判定差异只在固定实例上证明；`pim` 对一般关闭型读方是否忠实，需要外部语义验证（SC17）。

3. **两个谓词有一个共同必要、且有独立安全含义的性质：请求数量完整性。** `NoExcess F be`：在由 `F` 中写入组成的每条连接上，读方取出的请求不多于写入的请求。`SD_pair ⇒ NoExcess`（`sdpair_noexcess`，经 #605 的 `excess_refutes`），`SD10sys ⇒ NoExcess`（`sd10_noexcess`）。它不是两者的析取：合并写入的后端满足它而两者都不满足（`noexcess_not_or`），所以两条蕴含都不可逆；L2-1 的系统违反它（`l21_not_noexcess`），其余三项的对应范围见 §10。`NoExcess` 保证读方提交的请求数量不超过写方发送的请求数量。它是请求逐条来源完整性的一个必要条件，单独使用时不保证来源完整性：它不约束请求的身份、内容、顺序与逐条来源对应。

4. **SD 1.0 上的计数界是一般定理。** 任意 SD 1.0 一跳（载体为 `nat`）：读方报文多于写方报文就是边界违例（`excess_bv`、`count_bound`）。由此 #605 的共同陈述 `Excess` 以写入条数为参考数时，在任意写方切分上推出 SD 1.0 违例（`excess_hobs`、`excess_pi`）。写方推广到任意字节串列表，读方仍是 `be_mr be`。HO-6 登记为 PARTIAL：SD 1.0 的一般计数界已完成，异构成员的完整实例化未完成（§4）。

5. **SC20：路线 C 的证据明显增强，但本轮仍不作最终选择。** 现在有了一个被两种性质共同蕴含、有独立含义、非平凡的公共性质（请求数量上界；它能否承担公共安全核心的职责仍待验证），这正是 SC-I 缺的那一半。剩余差异集中在内容维度（SD 1.0 不管内容）与不合规写方上（§11）。

## 1. 结果矩阵

| 任务 | 结论 | 状态 | 主要定理 |
| --- | --- | --- | --- |
| SC11 | #605 读方抽象与 π 的对应基线：`be_stream = mstream (be_mr be)`，`length rends = length mstream` | 已证 | `ReqFwd.be_stream_mstream`、`SCCount.rends_mstream_length` |
| SC12 | `mstream` 保留视图、丢掉每次读取的终点；`rends` 保留终点、丢掉视图；两者条数相同。两个方向的信息丢失各有一个输入上的见证 | 已证 | `rends_stream_length`、`stream_same_ends_differ`、`ends_same_stream_differ` |
| SC13 | `Excess`（参考数 = 写入条数）⇒ SD 1.0 违例；SD 1.0 违例 ⇏ `Excess`；SD 1.0 ⇏ `Exact`；`Exact` ⇒ SD 1.0 未研究。HO-6：PARTIAL | 已证 / 由已有定理推出 | `excess_bv`、`excess_hobs`、`excess_pi`、`l21_excess_sd10`、`l23_excess_sd10` |
| SC14 | MPAIR 可构造子域：见第 0 节表 | 部分已证，一格未定 | `mpair_both`、`mpair_sd10_not_pair`、`spec_tight`、`spec_not_tight` |
| SC15 | MDEV 可构造子域：见第 0 节表。合规写方上正向已证，逆向系统级未定 | 部分已证，两格未定（其一有固定连接上的分离现象） | `mdev_pair_sd10`、`xspec_tight`、`mdev_sd10_not_pair`、`sp_sd10_123`、`sp_not_pair` |
| SC16 | 消费、关闭、丢弃的形式区分：`ReqFwd.backend` 无关闭；`be_mr` 丢掉关闭标志；`mends` 区分「读到哪里」与「之后是否再读」 | 已定义并证明基本性质 | `mends`、`mends_be_mr`、`mends_mstream_length`、`mr_eclose`、`eclose_stream` |
| SC17 | 经 `be_mr` 嵌入的读方上 `pim` 与 π 相同；`be_eclose` 族上 `SD_pair` 推出 `pim` 下的 SD 1.0；SC-I 第一个反例上两种观察判定不同；一般关闭型读方的忠实性待外部语义验证 | 已证（前三项） | `pim_be_mr`、`eclose_pair_sd10m`、`close_aware_safe` |
| SC18 | 内容完整性加「视图紧致」推出边界完整性；写方声明不实时，边界完整而内容不完整（系统级）；合规写方时只有固定连接上的分离现象 | 前两项已证，第三项只到固定连接 | `tight_pair_sd10`、`mpair_sd10_not_pair`、`sp_not_pair` |
| SC19 | 共同必要性质 `NoExcess`（请求数量上界，来源完整性的必要条件）：两者都推出它，它不是两者的析取，非平凡 | 已证 | `sdpair_noexcess`、`sd10_noexcess`、`common_necessary`、`noexcess_not_or`、`l21_not_noexcess` |
| SC20 | 路线 C 证据增强；B 在内容维度仍有缺口；D 可容纳；不作最终选择 | 判断 | §11 |

## 2. SC11：对应基线

| 对象 | 定义处 | 本轮的使用 |
| --- | --- | --- |
| 读方抽象 | `CompStream.mreader`、`mstream`（#605 之前已有，#605 用它统一陈述四项见证） | `be_mr be` 是 `ReqFwd.backend` 的消息读方，`mstream (be_mr be) = be_stream be` |
| 共同陈述 | `TSL2B.Excess mr fuel x n := n < length (mstream mr fuel x)`，`Exact` 为等于 | 参考数取写入条数时接到 SD 1.0（§4） |
| `excess_refutes` | `Excess (be_mr be) fuel (qstream ws) (length ws)` 否定 `Refine.NoSmuggle` | 作为 `SD_pair ⇒ NoExcess` 的证明（§10） |
| 观察映射 | `HSDomain.pi`、`SCHS.hobs`（SC-I） | 不变；新增关闭感知的变体 `SCSub.pim`（§8），不替换 π |

基线冻结在 main 6e9c8db。`TSL2B` 的定义与定理按原样引用，没有重写。

## 3. SC12：`mstream` 与 `rends` 各自保留和丢掉的信息

`rends be fuel off x` 与 `be_stream be fuel x` 是同一个递归：每次取 `be x`，前者记下终点 `off + (|x| − |r|)`，后者记下视图 `(m, t, b)`，然后都在剩余字节 `r` 上继续。所以两者条数相同（`SCCount.rends_stream_length`、`rends_mstream_length`）。

| 信息 | `mstream`（`SD_pair` 只看它） | `rends`（SD 1.0 只看它） | 见证 |
| --- | --- | --- | --- |
| 读出几条请求 | 保留 | 保留 | 条数相等（已证） |
| 每条请求的方法、目标、正文 | 保留 | **丢掉** | `SCSub.ends_same_stream_differ`：在一条 GET 上，`SCPair.be_relabel` 与 RFC 后端的终点列表相同、完整视图流不同 |
| 每次读取在字节流上的终点 | **丢掉** | 保留 | `SCSub.stream_same_ends_differ`：在一条 GET 后接 1 字节的输入上，`be_close` 与 RFC 后端的**完整视图流**相同，终点列表分别是 `[27]` 与 `[26]` |
| 读取之后是否关闭 | `be_mr` 丢掉（关闭标志恒为 false） | 不表示 | §7 |

两个见证比较的都是同一输入上两个后端的完整视图流与完整终点列表。注意 SC-I 的两条 GET 实例不是这样的见证：在那里 `be_close` 的完整视图流（一条）与 RFC 后端（两条）不同，`close_aware_safe` 证明的视图流相等是 `be_close` 与其关闭感知版本 `mr_eclose` 之间的，不是与 RFC 后端之间的。

所以 `SD_pair` 与 SD 1.0 看的是同一组读取的两个投影。SC-I 的两个反例分别落在这两个投影各自丢掉的维度上。

## 4. SC13：`Excess`、`Exact` 与边界观察；HO-6

**一般定理（SD 1.0 本身）。** 对任意一跳 `H : hop nat`：

- `count_bound_pos`：`HopSI H ∧ Exclusive (hr H) ⇒ |hr H| ≤ |hw H|`。证明：`Exclusive` 使读方锚点两两不同（`exclusive_nodup`），`StructIntegrity` 使每个读方锚点都是某个写方锚点（`si_incl`），鸽巢（`NoDup_incl_length`）。
- `excess_bv`：`|hw H| < |hr H| ⇒ BoundaryViolation H`（构造性：`Exclusive` 在 `nat` 上可判定，`exclusive_dec`）。
- `count_bound`：`¬BoundaryViolation H ⇒ |hr H| ≤ |hw H|`。

**接到 #605 的共同陈述。** `excess_hobs`：对任意写方报文列表 `ws : list bytes`，`Excess (be_mr be) fuel (xs ws) |ws| ⇒ BoundaryViolation (hobs ws be fuel)`；`excess_pi` 是 `qwrite` 形式。`l21_excess_sd10` 由 `TSL2B.l21_excess` 直接得到 L2-1 的 SD 1.0 违例，不再计算终点。

| 关系 | 结论 | 依据 |
| --- | --- | --- |
| `Excess`（参考数 = 写方报文条数）⇒ SD 1.0 违例 | 已证，对任意读方与任意写方切分 | `excess_hobs` |
| SD 1.0 违例 ⇒ `Excess` | 不成立 | 由已有定理推出：`SCPair.sdpair_not_sd10` 的违例只有一条读方报文对两条写方报文 |
| SD 1.0 ⇒ `Exact`（参考数 = 写入条数） | 不成立 | 由 `SCSub.sp_sd10_123` 的计算：两条写入的连接上只有一条读方报文，SD 1.0 成立 |
| `Exact` ⇒ SD 1.0 | 本轮未研究 | — |
| `Excess` 的参考数不是写入条数时 | 不推出 SD 1.0 违例 | `TSL2B` 的 L2-2、L2-3 参考数来自报告而非写方（`TSL2B` 文件头已说明） |

**HO-6：PARTIAL。** HO-6 要求把 `Excess ⇒ SD` 推广到 `ReqFwd` 形状之外的成员。已完成的是 SD 1.0 的一般计数界：`excess_bv` 对任意 `hop nat` 成立，`excess_hobs` 的写方是任意字节串列表，例如 L2-3 客户端的一条请求（`l23_excess_sd10`，由 #605 的 `l23_excess` 得到）。未完成的是异构成员的完整实例化：`excess_hobs` 的读方仍是 `be_mr be`。要把它用到 L2-2 的 TD 读方，还需要 `CompInst.spec_view_mr lenient` 与 `be_mr (be_spec lenient)` 的对应，这就是 HO-2。`TSCand.SD_h2`（MH2 成员谓词）本身没有处理。

## 5. SC14：MPAIR 可构造子域

`TSCand.sys MPAIR (F, q) = (F, be_spec q)`，`F` 是任意写方类。

**桥接引理（SC14、SC15 共用）。** `ViewTight F be`：对 `F` 中每个写入 `w` 与任意后续字节 `y`，若 `be (qw_bytes w ++ y)` 报告的视图就是 `qw_view w`，则它留下的剩余字节恰好是 `y`。`tight_pair_sd10`：`ViewTight F be ∧ SD_pair (F, be) ⇒ SD10sys F be`。证明：`SD_pair` 给出每条连接上视图流是转发视图的前缀；紧致性逐条把「视图正确」变成「终点等于写方终点」（`tight_rends`），终点列表是写方终点的前缀，SD 1.0 成立（`sd10_of_prefix`）。

| 写方范围 | `SD_pair ⇒ SD 1.0` | `SD 1.0 ⇒ SD_pair` |
| --- | --- | --- |
| `F ⊆ qw_ok_ctl` | 两者都恒成立（`mpair_both`，由 `faithful_ctl_spec` 与 `core_both_sys`） | 同左 |
| `F` 任意 | 未定。桥接条件失败（`spec_not_tight`：写方声明 6 字节的分块、只发 1 字节，`be_spec strict` 读到写方之后，报告的视图仍是写方声明的视图）；没有构造反例 | 不成立（`mpair_sd10_not_pair`） |

**`mpair_sd10_not_pair` 的见证。** `w_lie` 是空的分块请求，但声明的视图带 2 字节正文；它的字节与合规写入 `w_ch` 完全相同（`lie_bytes`）。`be_spec strict` 按字节正确读出、恰好停在写方末尾，所以在 π 下它与 `w_ch` 的连接逐字节一致，SD 1.0 成立（`lie_sd10`）；`SD_pair` 比较视图，失败（`lie_not_pair`）。这里失职的是写方（声明与字节不符），读方没有偏差。

## 6. SC15：MDEV 可构造子域

`TSCand.sys MDEV (F, d, q) = (F, BodyDev.be_xspec d q)`。

| 写方范围 | `SD_pair ⇒ SD 1.0` | `SD 1.0 ⇒ SD_pair` |
| --- | --- | --- |
| `F ⊆ qw_ok_ctl` | **成立**，对每个偏差 `d` 与每个 profile（`mdev_pair_sd10`，由 `xspec_tight`） | `SD_pair` 失败已证（`sp_not_pair`）；SD 1.0 只在 1、2、3 条写入的连接上已证（`sp_sd10_123`），系统级未证 |
| `F` 任意 | 未定（与 MPAIR 同一原因） | 不成立（`mdev_sd10_not_pair`：`rfc_bdev` 下 `be_xspec` 就是 `be_spec`，`xspec_rfc`） |

**`xspec_tight` 为什么成立。** 偏差跳过正文时，报告的视图正文为空：若写方正文非空，视图就不是写方视图，条件不触发；若写方正文为空，跳过不改变剩余字节。所以偏差后端在合规写方上「要么报告错误的视图，要么停在正确的位置」，`SD_pair` 一旦成立，边界也就对了。

**`sp_sd10_123` 的见证（SC18 的核心例子）。** `w_sp` 是合规的 POST，正文 1 字节（空格）。`cl0_all` 把它读成没有正文，留下这 1 字节；这 1 字节加上后面的写入不能构成请求，读方停止。于是只有一条读方报文，从第一个写方锚点开始、在第一个写方末尾之前结束：SD 1.0 成立；视图正文为空、写方正文是空格：`SD_pair` 失败。系统级 SD 1.0 需要「严格解析器拒绝以这个字节开头、后接任意写入的输入」，这是 `Exec.spec` 在开放输入上的性质，本轮没有证明（SC-O8）。

## 7. SC16：消费、关闭与丢弃

| 概念 | 在模型中的表示 | 本轮的形式化 |
| --- | --- | --- |
| 消费 | 后端返回的剩余字节是输入的后缀，读取终点 = 输入长度 − 剩余长度 | π 与 `mends` 共用这一点 |
| 关闭 | `ReqFwd.backend` 没有关闭；`Expect.be_eclose` 用「剩余字节置空」模拟；#605 的 `mreader` 有关闭标志，`be_mr` 把它丢掉 | `mr_eclose early q`：剩余字节是解析器的剩余，关闭标志在 `early` 触发时置位 |
| 丢弃 | 关闭后留在连接上的字节不再被读取 | `mends`：关闭之后不再产生读取终点；被丢弃的字节不归入任何读方报文 |

`mends` 与 `be_stream` 条数相同（`mends_mstream_length`）；`mr_eclose` 报告的视图流与 `be_eclose` 相同（`eclose_stream`）。所以改用 `mends` 不改变 `SD_pair` 看到的任何东西，只改变 SD 1.0 看到的读方报文。

## 8. SC17：π 对关闭行为的忠实程度

| 层次 | 内容 | 状态 | 依据 |
| --- | --- | --- | --- |
| 已证明的观察一致性 | 读方经 `be_mr` 嵌入（关闭标志恒为 false）时，`pim` 与 π 相同 | 已证 | `mends_be_mr`、`pim_be_mr` |
| 已证明的关闭模型族性质 | 写方类 `F ⊆ qw_ok_ctl`、读方为 `Expect.be_eclose early q` 的关闭模型 `mr_eclose early q` 时，`SD_pair` 推出 `pim` 下的 SD 1.0 | 已证 | `eclose_pair_sd10m`、`eclose_stream` |
| 固定实例上的判定差异 | SC-I 的两条 GET、应答后关闭：π 下违例，`pim` 下无违例，`be_close` 与 `mr_eclose` 的视图流相同 | 已证 | `close_aware_safe` |
| 尚待外部语义验证的忠实性 | `pim` 对一般关闭型读方是否忠实：「关闭后的字节被丢弃、不归入任何读方报文」是否符合组件实际语义，模型内无法证明 | 未证 | — |

`close_aware_safe` 中的「视图流相同」比较的是 `be_close` 与 `mr_eclose`（同一组件的两种表示），不是与 RFC 后端。`eclose_pair_sd10m` 的范围是 `be_eclose` 族：任意写方类 `F ⊆ qw_ok_ctl`、任意 `early`、任意 profile。它不覆盖其他关闭方式（例如在正文中途关闭、关闭前部分消费）。

本轮不修改 π，也不修改 SD 1.0；`pim` 只用来说明 SC-I 第一个反例的来源。SC-I 的 SC-O6（关闭时丢弃的字节）因此有了形式答案：需要在读方或映射中显式表示关闭，`mends` 是一种做法，它对不关闭的读方是保守的。

## 9. SC18：请求边界完整性与请求内容完整性

| 命题 | 结论 | 依据 |
| --- | --- | --- |
| 内容完整（`SD_pair`）+ 视图紧致 ⇒ 边界完整（SD 1.0） | 已证 | `tight_pair_sd10` |
| 合规写方上，偏差后端的内容完整 ⇒ 边界完整 | 已证 | `mdev_pair_sd10` |
| 边界完整而内容不完整，写方声明不实 | 已证（系统级，MPAIR 与 MDEV） | `mpair_sd10_not_pair`、`mdev_sd10_not_pair` |
| 边界完整而内容不完整，写方合规、读方丢掉正文 | 只有固定连接上的分离现象：`SD_pair` 的系统级失败已证；SD 1.0 只在连接长度 1–3、读取次数 4 上已证；系统级逆向关系未定 | `sp_not_pair`、`sp_sd10_123` |
| 边界完整 + 每次读取覆盖整个写方 + 「终点正确 ⇒ 视图正确」⇒ 内容完整 | 未证（SC-O9） | — |

因此在合规写方的 MDEV 子域上，正向蕴含（内容完整推出边界完整）已证；逆向存在固定连接上的分离现象（读方「把正文当作没有」：不制造额外请求、不越界，但丢掉了内容），系统级关系未定。这与 SD 1.0 的文件头一致：内容由 `SDAudit.CommitSemIntegrity` 负责，不在 `ChainSmuggling` 里。

## 10. SC19：共同必要性质

**定义。** `NoExcess F be := ∀ fuel ws, Forall F ws → ¬Excess (be_mr be) fuel (qstream ws) |ws|`，等价于读出的请求条数不超过写入条数（`noexcess_iff`）。

| 性质 | 结论 | 依据 |
| --- | --- | --- |
| `SD_pair ⇒ NoExcess` | 已证 | `sdpair_noexcess`（#605 的 `excess_refutes`） |
| `SD10sys ⇒ NoExcess` | 已证 | `sd10_noexcess`（`excess_pi`，即 SD 1.0 的计数界） |
| 共同必要 | 已证 | `common_necessary` |
| 不是析取，两条蕴含都不可逆 | 已证 | `noexcess_not_or`：`be_merge` 把剩余字节全部当作一条请求，满足 `NoExcess`，违反 `SD_pair` 与 SD 1.0 |
| 非平凡 | 已证 | `l21_not_noexcess`：L2-1 的系统违反它 |

**安全含义。** `NoExcess` 保证读方提交的请求数量不超过写方发送的请求数量。它是请求逐条来源完整性的一个必要条件，单独使用时不保证来源完整性：它不约束请求的身份、内容、顺序，也不建立逐条来源对应。它没有用 `SD_pair ∨ SD10` 这种构造：定义只提到读出条数与写入条数，与两个谓词的定义无关。

**四项历史主张与 `NoExcess` 的对应。** `NoExcess` 的形式定义要求写方类 `F : qwrite → Prop`、读方 `be : backend`（经 `be_mr`）、参考数等于实际写入条数。四项分别是：

| 对象 | 当前证据 | 与 `NoExcess` 的关系 |
| --- | --- | --- |
| L2-1 | 系统级 `¬NoExcess Pair.ngx_front (be_xspec cl0_all strict)`（`l21_not_noexcess`） | 系统级，已证 |
| L2-2 | TD 的 `l22_excess`：读方是 `CompInst.spec_view_mr lenient`（不是 `be_mr`），写方是一条 HTTP/2 消息的转换结果（不是 `qwrite`），参考数 1 是消息条数 | 不在 `NoExcess` 的定义域内；要接上需要 HO-2（读方）与 HO-5（写方） |
| L2-3 | TD 的 `l23_excess`：读方是 `be_mr`，写方是客户端的一条请求（字节串），参考数 1 是客户端请求条数 | 执行级：`l23_excess_sd10` 由它推出 SD 1.0 违例；没有系统级 `¬NoExcess`，因为写方不是 `qwrite` 类 |
| L2-4 | TD 的 `l24_excess`：写方是 `qw_bytes uri_write`（`qwrite` 形状），读方是 `NgxNgx.ngx_mr`（不是 `be_mr`），参考数 1 是写入条数；SC-I 的 `sc04_violation_ngx` 是固定实例 | 写方形状符合；读方要接上需要 HO-4；系统构造范围只到含这一条写入的类 |

**它不包含的。** 合并写入（`be_merge`）、越界读取、读错内容、少读请求都不违反 `NoExcess`。它是公共核心，不是完整的安全性质。

## 11. SC20：路线 B、C、D 的重新评价

| 路线 | SC-I 的判断 | SC-II 新增的证据 | 本轮判断 |
| --- | --- | --- | --- |
| B：异构 Profile，共享统一 SD | 支持其组成部分；一般空间上 `SD_pair` 与 SD 1.0 互不蕴含 | 合规写方上，MPAIR 两者重合，MDEV 上 `SD_pair ⇒ SD 1.0`；SC-I 的一个反例是 π 的关闭约定造成的。剩下的差异是内容：SD 1.0 不管内容 | 若「统一 SD」指边界性质，证据增强；若要求覆盖内容，SD 1.0 不够，需要 `CommitSemIntegrity` 一类的成分 |
| C：共享公共安全核心，允许专用性质 | 只有共同**充分**条件 | 共同**必要**、有独立含义的核心 `NoExcess` 已证；`excess_bv` 说明 SD 1.0 本身就推出它 | 证据最强的路线 |
| D：相互关联的安全性质族 | 与已有结果一致 | 两谓词经同一组读取的两个投影相联系（§3），可以看作一个族 | 不排除 |

**裁决：倾向 C，暂不最终选定。** 理由：公共核心目前只到请求数量；内容维度与不合规写方上的一格未定（SC-O7、SC-O8）。「统一安全性质与统一安全观察是两种不同要求」在本轮有了更具体的形式：同一组读取的两个投影（视图与终点）就是两种观察，`NoExcess` 是两者都能看到的那一部分（条数）。

## 12. HO-1–HO-6 的优先级

| 顺序 | 项 | 理由 | 本轮 |
| --- | --- | --- | --- |
| 1 | HO-6：`Excess ⇒ SD` 推广到 `ReqFwd` 之外 | 直接服务 SC13、SC19 | PARTIAL：SD 1.0 的一般计数界与任意写方切分已完成（`excess_bv`、`excess_hobs`）；读方仍是 `be_mr`，异构成员的完整实例化与 `SD_h2` 未做 |
| 2 | HO-2：`be_mr` 与 `spec_view_mr` 在不关闭的请求上一致 | 有了它，`excess_hobs` 可以用到 L2-2 的 TD 读方 | 下一轮首选 |
| 3 | HO-4：`be_mr (be_ngx lim)` 与 `ngx_mr` 的一般对应 | 让 L2-4 的 TD 读方接到 SD 1.0 | 暂缓 |
| 4 | HO-1：`rloop` 在一次读、不提前关闭时等于 `mstream` | TD 内部读方的等价，与 SC 观察对应间接相关 | 暂缓 |
| 5 | HO-5：`H2Stream` 输出与 `ReqFwd.qwrite` | 写方一侧，相当于 SC-O1，评审要求暂缓扩大写方域 | 暂缓 |
| 6 | HO-3：`Exec.spec` 与 `NgxReq.ngx_req` 的关系 | 工作量最大，偏实现模型对应，与本轮问题最远 | 暂缓 |

## 13. 剩余义务

| 编号 | 义务 | 责任 |
| --- | --- | --- |
| SC-O2 | 本轮已部分完成：合规写方上的关系见第 0 节；剩余部分拆为 SC-O7、SC-O8 | — |
| SC-O3b | 部分完成：条数对应（`rends_mstream_length`）与 `Excess ⇒ BV`（`excess_hobs`）已证；读方锚点与 `mstream` 的更细对应未做 | SC |
| SC-O6 | 已有形式答案（§8）；是否把关闭感知观察作为 SD 的正式映射，交给评审决定 | SC / SD |
| SC-O7 | 写方不限时，MPAIR、MDEV 上 `SD_pair ⇒ SD 1.0` 是否成立（桥接条件失败，反例未构造） | SC |
| SC-O8 | `sp_sd10_123` 的系统级版本：严格解析器在开放输入上拒绝以该字节开头的输入 | SC |
| SC-O9 | SD 1.0 加什么条件推出 `SD_pair`（「终点正确 ⇒ 视图正确」与「读取覆盖整个写方」） | SC |
| SC-O1、O4、O5 | 继续暂缓 | — |

## 14. 本轮没有做的事

- 没有修改 SD 1.0、π、Profile、HS 的协议执行域或 TD 的机制等级；`pim` 是新增的对照映射，不替换 π。
- 没有新增历史案例，没有设计通用语义框架，没有研究最小性、可判定性与复杂度。
- 没有在真实软件或环境里复现任何行为；所有结论都是模型内的定理。
- HO-1 到 HO-5 没有做。

## 15. 公理审计

```
scripts/check-sc.sh
sc-count: 145 results in SCCount SCHS SCL2 SCPair SCSub
ok: 145 semantic-correspondence theorems closed under the global context
```

## 16. 评审整改（SC-F06–F10）

| 整改项 | 改动 |
| --- | --- |
| SC-F06 | `NoExcess` 的含义统一改为「读方提交的请求数量不超过写方发送的请求数量；是逐条来源完整性的必要条件，单独使用时不保证来源完整性」（§0、§10、入口文档、README） |
| SC-F07 | 四项历史主张与 `NoExcess` 的对应逐项登记（§10）；新增执行级的 `l23_excess_sd10`；HO-6 登记为 PARTIAL（§0、§1、§4、§12） |
| SC-F08 | 合规写方 MDEV 子域：正向已证，逆向只有固定连接上的分离现象，系统级未定（§0、§1、§9、入口文档、README） |
| SC-F09 | 关闭感知映射的结论分为四层：观察一致性、关闭模型族性质、固定实例判定差异、待外部语义验证的忠实性（§0、§8） |
| SC-F10 | SC12 的两个见证改为同一输入上完整视图流与完整终点列表的比较（`stream_same_ends_differ`、`ends_same_stream_differ`）；注明 `close_aware_safe` 的视图流相等是 `be_close` 与 `mr_eclose` 之间的（§3） |
