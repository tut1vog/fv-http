# 语义对应 SC-III（SC21–SC30）：公共安全核心的充分性与语义分层

SC-III 接着 SC-II（`docs/sc-ii-v1.md`，#612）。核心问题是：`NoExcess` 能否作为公共安全核心，以及还需要哪些独立的安全性质，才能支持不同模型所要求的安全保证。

新增 Rocq 文件是 `theories/SCChar.v`（30 条）、`theories/SCDev.v`（16 条）、`theories/SCRead.v`（33 条）、`theories/SCInt.v`（11 条）与 `theories/SCCore.v`（9 条），共 99 条。SC 的十个文件合计 <!-- sc-count: SCChar SCCore SCCount SCDev SCHS SCInt SCL2 SCPair SCRead SCSub = 244 -->244 条定理、引理与推论，全部闭合，不含公理（`scripts/check-sc.sh`）。SD 1.0、π、Profile、HS 的协议执行域、TD 的机制等级都没有修改。没有构造新的违例实例：分离结论用的组件与写入全部来自 SC-I、SC-II、`HSDomain` 与 `SDTrans`。SC-O7 按评审意见暂缓。

**基线（SC21）。** 分支从 #612 的 999ee9a（SC-II 加 SC-F06–F10）拉出，其中的 main 是 6e9c8db。TD 一侧的对照基线是 #611 的 91d9688（TD-L2-II-D，含 F18–F20）；#611 尚未合入，它的 `TSL2D.v` 不在本分支里，本文只引用，衔接见 §9。

记号：P = `TSCand.SD_pair`，S = `SCPair.SD10sys`（SD 1.0 经 π），N = `SCCount.NoExcess`。

## 0. 结论

**对核心问题的直接回答。** `NoExcess` 只是多个安全性质共享的一个必要结论，不足以承担公共安全核心的职责。现有 SD 1.0 的关联定义可以提供更充分的公共安全目标：`SDAudit.RequestIntegrity`，即边界（SD 1.0）、来源唯一与 `CommitSemIntegrity` 的合取。它同时给出数量、来源、边界和内容（`SCCore.ri_srcby`、`ri_count_origin`），在 PAIR 上等于 SD 1.0 与 `SD_pair` 的合取，在 MH2 上由成员自己的 SD 推出（`SCCore.sdh2_ri`）。它的适用范围是请求方向、有写方参考报文的成员；MRFC、MPS、MRESP 不在其中。

1. **`NoExcess` 是公共的必要性质，单独不够作公共安全核心。** 它恰好是「来源分配」这一族性质中最弱的一个：读方报文到写方报文的单射存在，当且仅当条数不超（`SCChar.srcby_count`）。在同一个单射上要求字节归属，就得到 SD 1.0（`sd10_srcby`）；要求视图相等，得到的性质被 P 推出（`pairx_srcview`）。所以 P 与 S 都推出 N 不是巧合，任何按这种方式定义的性质都推出 N（`srcby_bound`）。反过来 N 加上 S 仍不保证来源的视图正确（`noexcess_not_srcview`）。

2. **还需要的是边界与内容两项，SD 一侧已有的定义恰好等于它们的合取。** 在一次 PAIR 执行上，SD 的 `SDAudit.RequestIntegrity`（取写入为原始提交、视图为内容、相等为策略）成立，当且仅当 SD 1.0 与 P 的执行形式同时成立（`SCInt.ri_pair_iff`；系统形式 `ri_sys`）。MH2 上只有单向：成员自己的 SD 推出以整条请求的 `req_sim` 为策略的 `RequestIntegrity`（`sdh2_ri`）。所以在这两处补足内容不需要新的 SD 版本。它是增强的公共安全目标，不是各成员已经满足的共同保证：一般 PAIR 空间上 `SD_pair` 与 SD 1.0 都不能单独推出它（`sdpair_not_ri`、`sd10_not_ri`）。

3. **合规 MDEV 上的逆向蕴含不成立，已在系统级证明。** SC-II 的 `sp_sd10_123` 只到 1–3 条写入、4 次读取；同一个系统在任意长度的连接、任意读取次数上都满足 SD 1.0（`SCDev.sp_sd10sys`），而 P 失败（`SCSub.sp_not_pair`）。因此该子域上 P 严格强于 S（`mdev_reverse_fails`）。SC-O8 关闭。

4. **两者的差别可以精确指出。** 对任意后端，SD 1.0 在 π 上成立，当且仅当读方终点逐条等于写方终点，只允许最后一次读取提前结束（`SCChar.sd10_aligned`）。在合规 MDEV 上，P 等价于「读方终点就是写方终点的前缀」（`SCDev.mdev_pair_iff`）。差的就是最后一次读取是否完整。

5. **关闭感知观察是单侧保守的。** 在每条写方报文非空的前提下，它不会比「同样分帧但从不关闭」的观察多出违例（`SCRead.mobs_er_safe`）；若读方还不接受空输入，它也不会比 π 的关闭约定多出违例（`mobs_zr_safe`）。没有关闭时与前者相等（`mobs_noclose`，无需这两个前提）。它消去的违例是否真的无害，仍要靠外部语义验证。

6. **HO-2、HO-4 的一般形式已证，HO-6 在限定范围内完成。** 计数界对任意消息读方、任意写方报文列表成立（`mexcess_bv`）；四项 TD-L2 主张各用自己的读方就能否定推广后的 `NoExcessM`（`four_not_noexcessm`）；MH2 自己的 SD 推出 SD 1.0 与计数界（`sdh2_sd10`、`sdh2_noexcess`）。

7. **SC30：正式采用路线 C。** 保留 SD 1.0，SC 支线不自行启动 SD 2.0，不替换 π；SC 支线阶段性闭合。见 §10。

## 1. 结果矩阵

| 任务 | 结论 | 状态 | 主要定理 |
| --- | --- | --- | --- |
| SC21 | 执行级与系统级分开登记；π 上 SD 1.0 的否定形式与正面形式等价 | 已证 | `sys_forms`、`sd10_iff_pos`、`sd10sys_iff_pos` |
| SC22 | `NoExcess` 等价于无约束的单射来源；SD 1.0 等价于按字节归属的来源；计数不推出内容来源 | 已证 | `srcby_count`、`noexcess_srcby`、`sd10_srcby`、`pairx_srcview`、`noexcess_not_srcview`、`srcby_not_order` |
| SC23 | 三个维度不独立：边界、内容各自推出数量；八种组合排除三种，其余五种都出现 | 已证 | `three_dims` |
| SC24 | `Exact` 与 SD 1.0 互不推出（前者只到 hop 级）；两者同时成立时的刻画；读到末尾时推出 `Exact` | 已证 | `sd10_aligned`、`exact_sd10_iff`、`sd10_full`、`exact_hop_not_sd10`、`exact_sd10_not_ends` |
| SC25 | 合规 MDEV 上 SD 1.0 不推出 `SD_pair`（系统级） | 已证，SC-O8 关闭 | `sp_sd10sys`、`mdev_reverse_fails` |
| SC26 | SD 1.0 + 读取覆盖写入 + 终点正确则视图正确 ⇒ `SD_pair`；后两个条件都不能去掉 | 已证，SC-O9 关闭 | `sd10_content`、`covers_needed`、`endview_needed`、`mdev_pair_iff` |
| SC27 | 关闭感知观察单侧保守（写方报文非空；对 π 约定还要求读方不接受空输入） | 已证（保守性）；忠实性待外部验证 | `mends_er`、`mends_zr`、`mobs_er_safe`、`mobs_zr_safe`、`mobs_noclose`、`mobs_zr_strict` |
| SC28 | HO-2、HO-4 一般形式；HO-6 对任意读方；TS-Σ 成员的实例化条件 | 已证，未覆盖的成员已列出 | `ho2_same`、`ho4_same`、`same_prefix`、`same_eq`、`mexcess_bv`、`sdh2_sd10`、`four_not_noexcessm` |
| SC29 | 给定 SD 1.0 时 `CommitSemIntegrity` 就是内容条款；它自身包含 `HopSI`，不是纯内容性质；单独不给数量；`RequestIntegrity` 给出四项 | 已证（一般定理，PAIR 与 MH2 实例） | `ri_srcby`、`ri_count_origin`、`csi_not_count`、`rim_iff`、`sdh2_ri`、`ri_pair_iff`、`csi_content`、`ri_sys`、`sdpair_not_ri`、`sd10_not_ri`、`mdev_pair_ri`、`mpair_ri` |
| SC30 | 正式采用路线 C；SC 支线阶段性闭合 | 已裁决 | §10 |

## 2. SC21：冻结的性质关系矩阵

**两个层级。** 执行级谓词说的是一条连接、一个读取次数；系统级谓词对写方类 `F` 填充的全部连接与全部读取次数量化（`sys_forms`）。

| 性质 | 执行级 | 系统级 |
| --- | --- | --- |
| 内容 | `SCChar.PairX ws be fuel` | `TSCand.SD_pair (F, be)` |
| 边界 | `SCPair.SD10 ws be fuel` | `SCPair.SD10sys F be` |
| 数量 | `SCChar.CountX ws be fuel` | `SCCount.NoExcess F be` |
| 边界 + 内容 | `SCInt.RIX ws be fuel` | `SCInt.RIsys F be` |

执行级成立不推出系统级成立。执行级失败否定系统级，只要那条连接的写入都在 `F` 中。

**系统级关系矩阵。**

| 系统空间 | P ⇒ S | S ⇒ P | P ⇒ N、S ⇒ N |
| --- | --- | --- | --- |
| 一般 PAIR | 不成立（`SCPair.sdpair_not_sd10`） | 不成立（`SCPair.sd10_not_pair`） | 成立（`SCCount.common_necessary`） |
| MPAIR，任意写方 | 未定（SC-O7，暂缓） | 不成立（`SCSub.mpair_sd10_not_pair`） | 成立 |
| MDEV，任意写方 | 未定（SC-O7，暂缓） | 不成立（`SCSub.mdev_sd10_not_pair`） | 成立 |
| MPAIR，合规写方 | 成立（两者恒成立，`SCSub.mpair_both`） | 成立（同左） | 成立 |
| MDEV，合规写方 | 成立（`SCSub.mdev_pair_sd10`） | **不成立**（`SCDev.mdev_reverse_fails`，本轮） | 成立 |

「不成立」指该空间中存在一个系统使蕴含失败，不指每个系统都失败。与 SC-II 相比只有最后一行的逆向一格改变。

**否定形式与正面形式。** SC-I 以来系统级用的是 `¬BoundaryViolation`，证明给出的是 `HopSI ∧ Exclusive`。一般情形下前者只是后者的双重否定（`MTSDCarrier.nbv_iff`）；在 π 上归属可判定，两者等价（`sd10_iff_pos`），以下不再区分。

## 3. SD 1.0 在 π 上到底说了什么

`Aligned cs es`：读方终点列表 `es` 不长于写方终点列表 `cs`；除最后一次外，第 j 次读取的终点等于第 j 条写入的终点；最后一次读取的终点不晚于对应写入的终点。

`sd10_aligned`：对**任意**写入列表、任意后端、任意读取次数，SD 1.0（正面形式）成立当且仅当 `Aligned (cums 0 ws) (pi_ends ws be fuel)`。

理由：π 的读取首尾相接。第 j 次读取的终点是第 j+1 次的起点，SD 1.0 要求每个起点都是某条写入的起点，`Exclusive` 排除重复，于是每次读取只能归属同序号的写入。SD 1.0 的陈述里没有「第 j 条对第 j 条」，这是 π 的结构带来的结论。它是后面 SC22、SC24、SC25、SC26、SC29 的共同工具。

## 4. SC22：`NoExcess` 与请求来源完整性

**审查的已有定义。**

| 定义 | 含义 | 与本轮的关系 |
| --- | --- | --- |
| `SDGeneric.StructIntegrity` / `HopSI` | 每条读方报文归属某条写方报文（起点相同、字节包含） | 字节级来源的存在性 |
| `SDGeneric.Exclusive` | 不同的读方报文起点不同 | 字节级来源的单射性 |
| `SDTrans.E2EOrigin`、`E2EExclusive` | 沿源映射回到原始提交；每个提交至多一次 | 多跳来源；在单跳、恒等源映射下 `E2EExclusive` 由 `Exclusive` 得到（`SCInt.some_inj`） |
| `SDSemPolicy.CommitSemIntegrity` | 唯一归属、唯一来源、内容按策略相关 | 来源加内容（§9） |

**统一的形式。** `SrcBy Rel nr nw`：存在从 `nr` 条读方报文到 `nw` 条写方报文的单射，每一对满足 `Rel`。

| `Rel` | 得到的性质 | 依据 |
| --- | --- | --- |
| 恒真 | 数量上界；系统形式就是 `NoExcess` | `srcby_count`、`noexcess_srcby` |
| 字节归属 `PosRel` | SD 1.0；而且单射必可取恒等 | `sd10_srcby` |
| 视图相等 | `SrcView`；被 `PairX` 推出 | `pairx_srcview` |

`SrcBy` 对 `Rel` 单调（`srcby_mono`），所以 `NoExcess` 是这一族的最弱成员。

**不成立的方向。**

- 数量不推出内容来源，加上 SD 1.0 也不推出：SC-I 的 `be_relabel` 分帧正确但报告另一个方法（`noexcess_not_srcview`）。
- 视图来源不固定顺序：两个元素交换后仍有视图来源，但不是前缀（`srcby_not_order`，这是关于列表的事实，不是组件实例）。所以 `SrcView` 严格弱于「前缀」这一条件。

**`RequestIntegrity` 在这一族中的位置。** 对任意链（原始 hop、最终 hop、源映射、内容、策略），`RequestIntegrity` 推出最终提交到原始提交的一个单射来源，且每一对满足策略（`SCCore.ri_srcby`）；因此最终提交不多于原始提交（`ri_count_origin`），也不多于最后一跳的写方报文（`ri_count_hop`）。这两条不限于单跳，也不限于 PAIR。

结论：「来源完整性」在本项目中不需要新定义。字节级来源就是 SD 1.0，带内容的来源就是 `RequestIntegrity`；`NoExcess` 只是两者共同的计数影子。

## 5. SC23：数量、边界、内容

`three_dims` 把八种组合全部归类：

| 数量 N | 边界 S | 内容 P | 情况 | 见证（均为已有） |
| --- | --- | --- | --- | --- |
| ✓ | ✓ | ✓ | 出现 | `be_spec strict`，合规写方 |
| ✓ | ✓ | ✗ | 出现 | `be_relabel`（SC-I） |
| ✓ | ✗ | ✓ | 出现 | `be_close` 在 π 下（SC-I） |
| ✓ | ✗ | ✗ | 出现 | `be_merge`（SC-II） |
| ✗ | ✗ | ✗ | 出现 | L2-1 的系统（`l21_not_noexcess`） |
| ✗ | S、P 至少一项 ✓ | （同左） | 三种组合都不可能 | `sd10_noexcess`、`sdpair_noexcess` |

所以三者**不是**三个独立维度：数量由另外两项中的任一项推出；真正独立的是边界与内容（在一般 PAIR 空间上）。「✓✗✓」一行依赖 π 的关闭约定；在合规 MDEV 上它不会出现（`mdev_pair_sd10`），在合规 MPAIR 上三项恒成立。

**现有定义对四个维度的表达能力。**

| 定义 | 数量 | 来源 | 边界 | 内容 |
| --- | --- | --- | --- | --- |
| `NoExcess` | ✓ | ✗ | ✗ | ✗ |
| SD 1.0（`HopSI` ∧ `Exclusive`） | ✓ | 字节级 | ✓ | ✗（`noexcess_not_srcview`） |
| `SD_pair` | ✓ | 视图级 | 一般空间上 ✗，合规子域上 ✓ | ✓ |
| `CommitSemIntegrity` | ✗（`SCCore.csi_not_count`） | 存在，但两个提交可共用一个来源 | 只有 `HopSI` | ✓，按策略 |
| `RequestIntegrity` | ✓ | ✓，单射 | ✓ | ✓，按策略 |

`csi_not_count` 用的是 SD 已有的 `SDAudit.integrity_not_exclusive`：两个最终提交来自同一个原始提交。它说明内容条款必须与唯一性条款一起使用。

## 6. SC24：`Exact` 与 SD 1.0（补齐 SC13）

`Exact` 是执行级性质（读出条数恰好等于参考数）；读取次数为 0 时读出 0 条，所以它没有对全部读取次数成立的系统形式。

| 关系 | 结论 | 依据 |
| --- | --- | --- |
| SD 1.0 ⇒ `Exact` | 不成立（SC-II） | `sp_sd10_123` 的两条写入 |
| `Exact` ⇒ SD 1.0 | 不成立，hop 级 | `exact_hop_not_sd10`：SD 自己的 `SDTrans.hopBs`，一条写方对一条读方，读方越过写方末尾。该 hop 没有声称是某个 PAIR 执行的 π 像 |
| `Exact` 成立时的 SD 1.0 | 当且仅当除最后一次外终点全部相等、最后一次不越界 | `exact_sd10_iff` |
| SD 1.0 + 最后一次读取结束在最后一条写入末尾 | 全部终点相等，从而 `Exact` | `sd10_full` |
| `Exact` + SD 1.0 ⇒ 终点相等 | 不成立 | `exact_sd10_not_ends`（SC-II 的 `w_sp`，一条写入） |

PAIR 执行上 `Exact` 不推出 SD 1.0 的具体执行没有给出，因为那需要构造新的违例；`exact_sd10_iff` 已经把缺少的条件写全。

## 7. SC25、SC26：合规 MDEV 的逆向，与 SD 1.0 缺少的条件

**SC25。** 见证系统是 SC-II 的 `w_sp`（合规 POST，正文是一个空格）与 `cl0_all`。第一次读取后剩下空格和后续写入。严格解析器在单独一个空格上等待，在空格后接一条请求时拒绝，而拒绝不因后续字节改变（`Prefix.spec_prefix_reject`），所以读方在任意长的连接上都只读出一条（`sp_first`、`sp_stuck`）。由此得到 `sp_sd10sys`，再由 `sp_not_pair` 得到 `mdev_reverse_fails`。这不是新的违例：该系统满足 SD 1.0，`SD_pair` 的失败 SC-II 已证。

**SC26。** 对从写入起点开始的读取：

- `Covers F be`：不在写入结束之前结束；
- `EndView F be`：若恰好结束在写入末尾，则报告的视图正确。

`sd10_content`：后端留下的是输入的后缀（`SCHS.BeSuf`）时，SD 1.0 + `Covers` + `EndView` ⇒ `SD_pair`。

| 去掉 | 结果 | 见证 |
| --- | --- | --- |
| `Covers` | 不成立 | `covers_needed`（SC25 的系统） |
| `EndView` | 不成立 | `endview_needed`（`be_relabel`） |
| SD 1.0 | 本轮未研究一般情形；合规 MDEV 上可以去掉 | `mdev_pair_iff` |

**合规 MDEV 上的完整刻画**（`mdev_pair_iff`，任意 `F ⊆ qw_ok_ctl`、任意偏差、任意 profile）：以下各项等价——`SD_pair`；SD 1.0 且 `Covers`；`Covers`；读方终点是写方终点的前缀（`EndsPrefix`）。`EndView` 在这里恒成立（`xspec_endview`）。所以在这个子域上，内容是否完整可以只看 π 上的终点，不需要比较视图；原因是偏差后端要么读对并停在末尾，要么把正文整个留下（`xspec_take`）。

## 8. SC27：关闭感知观察的保守性与适用域

对任意消息读方 `mr` 定义两个从不关闭的对照：`er mr`（同样分帧，忽略关闭标志）与 `zr mr`（关闭时吞掉全部剩余字节，即 π 的约定）。`mobs ws mr fuel` 是 `pim` 的字节串形式（`pim_mobs`）。

| 命题 | 依据 | 条件 |
| --- | --- | --- |
| 关闭感知终点是 `er mr` 终点的前缀 | `mends_er` | 无 |
| `er mr` 下 SD 1.0 成立 ⇒ 关闭感知观察下成立 | `mobs_er_safe` | 写方报文非空 |
| `zr mr` 下 SD 1.0 成立 ⇒ 关闭感知观察下成立 | `mobs_zr_safe` | 写方报文非空；读方不在空输入上接受 |
| 没有读取关闭时，与 `er mr` 相同 | `mobs_noclose` | 该执行上 `NoClose` |
| 第二行之逆（`zr mr`）不成立 | `mobs_zr_strict` | SC-I 的两条 GET |

**保守性是单侧的**：在上表的前提下，换用关闭感知观察只会减少违例，不会增加。因此用它证明的安全结论弱于用 π 证明的结论；用它报告的违例，在 π 约定下也是违例。

**适用域。** 要使 `pim` 有意义，读方的表示必须满足：

1. 关闭用关闭标志表示，剩余字节是解析器的真实剩余。若读方用「剩余字节置空」表示关闭（`Expect.be_eclose` 经 `be_mr`），`pim` 与 π 相同，违例仍会报告。
2. 关闭发生在一次完整读取之后。正文中途关闭、关闭前部分消费不在 `mreader` 的表达范围内。
3. 「关闭后的字节被丢弃、不再归入任何请求」符合组件的实际语义。这一条模型内无法证明，仍待外部验证。

本轮不替换 π。

## 9. SC28：HO-2、HO-4、HO-6 与公共性质的实例化条件

**读方对应。** `SameTake mr be`：两者在每个输入上取出相同的视图与剩余，只允许 `mr` 另带关闭标志。

- 一般结论：`mr` 的读方流是 `be` 的前缀（`same_prefix`），没有读取关闭时相等（`same_eq`）；`be` 的 SD 1.0 转移到 `mr`（`same_sd10`）。
- HO-2：`CompInst.spec_view_mr q` 与 `be_spec q`（`ho2_same`），任意 profile。
- HO-4：`NgxNgx.ngx_mr lim early` 与 `be_ngx lim`（`ho4_same`），任意 `lim`、`early`。

**计数界。** `mexcess_bv`：任意读方 `mr`（任意报文类型）、任意字节串列表 `ws`，`Excess mr fuel (xs ws) |ws|` 推出 SD 1.0 违例。`NoExcessM W mr` 是 `NoExcess` 的推广，后者是它的 `be_mr` 特例（`noexcess_embed`）。

**四项历史主张**（更新 SC-II §10 的表）。每项以 TD 的 `Excess` 定理直接否定自己的 `NoExcessM`，写方类都是只含那一条连接的类（`four_not_noexcessm`）：

| 对象 | 读方 | 写方报文 | 范围 |
| --- | --- | --- | --- |
| L2-1 | `be_mr (be_xspec cl0_all strict)` | 一条 `qwrite` 的字节 | 另有整个 `ngx_front` 类上的结论（SC-II） |
| L2-2 | `spec_view_mr lenient` | 一条 HTTP/2 消息逐步转发的输出，作为一条报文 | 该输出不是 `qwrite`（HO-5 未做），也不是 MH2 的 `serialize` 输出 |
| L2-3 | `be_mr` | 客户端的一条请求 | 边界一侧；响应后果不在内 |
| L2-4 | `ngx_mr` | `uri_write` 的字节 | 只含这一条写入 |

**与 #611（TD-L2-II-D，F18–F20）对齐。**

| #611 的结论 | 对本轮的影响 |
| --- | --- |
| F18：`TSL2D.l22_tprofiles`，L2-2 的 `Excess` 在两种消息 Profile、两种读方 Profile 和全部不加 close 的转换 Profile 下成立 | `mexcess_bv` 对任意读方成立，所以这些 Profile 下都得到 SD 1.0 违例，不需要另写见证。#611 合入后可加为一条推论；本 PR 不复制它的定理 |
| F18：`TSL2D.l22_close`，加 close 时 `Excess` 不成立 | 与 §8 一致：读方流在关闭处停止。L2-2 的登记因此以「不加 close」为条件 |
| F18：L2-4 的 nginx 读方限值没有依据，改为 OPEN | `four_not_noexcessm` 的 L2-4 一项固定了 `lim0` 与 `no_early`，只能读作该参数下的模型结论。`ho4_same` 对任意限值成立，不受影响 |
| F19：`l22_profiles` 只断言 `Excess` 与 `Exact`，不断言具体条数 | 本文同样只用 `Excess`，没有引用条数 |
| F20：TD-Σ-L2-C1 冻结清单 | 本轮没有修改 TD 的任何定义；没有重复建设 |

**TS-Σ 成员的实例化条件。** 要用公共计数性质，成员必须给出：一条连接上的写方报文列表（参考数是它的长度）；一个从连接字节取报文的读方。

| 成员 | 是否满足 | 结论 |
| --- | --- | --- |
| MPAIR、MDEV | 是 | `common_necessary` |
| MH2 | 是，写方报文为 `h1_ok` 请求的 `serialize` 输出 | 自身的 SD 推出 SD 1.0 与 `NoExcessM`（`sdh2_sd10`、`sdh2_noexcess`） |
| MBRW | 是，写方为允许的 fetch | `sdbrw_noexcess` |
| MTIME | 是，参考数为完整发送的条数 | 执行级计数界 `sdtime_count` |
| MSD | 已经是 hop | `sdmsd_count` |
| MRFC、MPS | 否：两个读方读同一输入，没有写方参考数 | 不适用 |
| MRESP | 否：响应方向的单条报文 | 不适用 |
| MT1、MTDB、MTDA | 本轮未审查 | 未定 |

**登记状态。** HO-2、HO-4：DONE（上述一般形式）。HO-6：`mreader` 读方与 MH2 已完成；按评审裁决登记为限定范围内完成（请求方向、有写方参考数的成员）；MT1、MTDB、MTDA 未审查，不再要求 SC 补齐。HO-1、HO-3、HO-5 没有做。

## 10. SC29、SC30

**SC29：`CommitSemIntegrity` 能否承担内容完整性。** 按 SD 原定义实例化到一次 PAIR 执行：最终 hop 取 π，原始提交取写入本身（`wself`），源映射取恒等，内容取视图，策略取相等。

| 问题 | 结论 | 依据 |
| --- | --- | --- |
| 给定 SD 1.0，它是否等于内容条款 | 是，与 `PairX` 等价 | `csi_content` |
| 它是否是纯内容性质 | 否，它推出 `HopSI` | `SDAudit.integrity_si` |
| `RequestIntegrity` 是什么 | SD 1.0 ∧ `PairX`；系统级为 S ∧ P | `ri_pair_iff`、`ri_sys` |
| `SD_pair` 能否单独推出它 | 一般空间上不能；合规 MDEV 上等价 | `sdpair_not_ri`、`mdev_pair_ri` |
| SD 1.0 能否单独推出它 | 不能，合规 MDEV 上也不能 | `sd10_not_ri` |
| 合规 MPAIR | 恒成立 | `mpair_ri` |

所以它可以承担内容职责，条件是与 SD 1.0 一起使用，并固定策略与内容观察。PAIR 上的策略是视图相等，头字段不在 `qw_view` 中。

**一般读方与 MH2。** `SCCore.rim_iff`：对任意消息读方、任意非空写方报文列表、任意内容与策略，`RequestIntegrity` 等价于关闭感知观察下的 SD 1.0，加上「第 j 次读出与第 j 条写入满足策略」。`SCCore.sdh2_ri`：MH2 自己的 SD 推出它，写方是 `h1_ok` 请求的翻译，策略是整条请求的 `req_sim`（含头字段）。因此同一个已有定义覆盖了两个形状不同的成员，只有内容类型与策略不同。

**对核心问题的回答。** `NoExcess` 不能单独作为公共安全核心。分层如下：

| 层 | 性质 | 由什么推出 | 职责 |
| --- | --- | --- | --- |
| 数量 | `NoExcess` / `NoExcessM` | 边界或内容中的任一项 | 各成员共享的必要结论；用于否定，不用于保证 |
| 边界 | SD 1.0 | — | 每条请求从写方报文起点开始且不越界 |
| 内容 | `PairX`，或给定 SD 1.0 时的 `CommitSemIntegrity` | — | 请求的方法、目标、正文 |
| 边界 + 来源 + 内容 | `RequestIntegrity` | PAIR 上是上两层的合取；MH2 上由成员的 SD 推出 | 增强的公共安全目标（请求方向、有写方参考报文的成员） |
| 生命周期 | `pim` | — | 关闭感知观察映射的候选，不是安全性质；单侧保守（前提见 §8） |
| 送达 | `Complete` | — | 独立的送达完整性要求；上面各层都不推出它 |

**共同必要性质与公共安全目标的区别。** `NoExcess` 是多种安全性质共享的必要结论，由 §9 列出的成员性质推出。`RequestIntegrity` 是更强的目标：成员要另行证明，不能默认成立。

| 成员 | `RequestIntegrity` 的状态 |
| --- | --- |
| PAIR（MPAIR、MDEV 的系统形状） | 已证等价于 SD 1.0 ∧ `SD_pair`（`ri_sys`） |
| 合规 MPAIR | 恒成立（`mpair_ri`） |
| 合规 MDEV | 与成员自己的 SD 等价（`mdev_pair_ri`） |
| MH2 | 单向：成员自己的 SD 推出它（`sdh2_ri`） |
| MBRW、MTIME | 未做 |
| MSD、MT1、MTDB、MTDA | 未审查 |
| MRFC、MPS、MRESP | 没有写方参考报文，本文的实例化不适用 |

**不覆盖的方向：送达完整性。** 上面所有性质都只约束读方已经取出的请求，不要求每条写方报文都被取出（`SDGeneric.Complete`）。读方提前停止，或关闭后丢弃一整条报文，都不违反 `NoExcess`、SD 1.0、`SD_pair` 或 `RequestIntegrity`；`pim` 下尤其如此，因为被丢弃的字节不归入任何读方报文。HS 在 #613、#617 中把同一问题登记为 HS-O22。

**与 HS 的接口（#617，47c40dc，尚未合入，仅引用）。** π 的读取由定义首尾相接；HS 的规范生命周期域中这是定理（`HSHead.n_contiguous`），该域的观察因此等于 H1 观察（`HSHead.npi_faithful`）。`HSHead.req_head` 说明请求的方法与目标取自它的头部，可作为以后把来源与内容接到 HS 域的接口；本轮没有做这一步。

**SC30：路线裁决。**

| 路线 | 本轮新增证据 | 判断 |
| --- | --- | --- |
| A：统一 Profile 与统一 SD | 本轮没有支持它的证据 | 不采用 |
| B：异构 Profile，共享统一 SD | `RequestIntegrity` 在 PAIR 上是 S ∧ P，在 MH2 上由其 SD 推出，可作请求方向的统一目标；但 MRFC、MPS、MRESP 没有写方参考数，合规 MDEV 上 S 严格弱于 P | 不能覆盖全部成员；保留为边界安全层面的方案 |
| C：公共核心加专用性质 | 计数性质推广到任意读方，覆盖 MPAIR、MDEV、MH2、MBRW、MTIME、MSD；它不充分已有明确见证 | **正式采用**。边界安全由 SD 1.0 定义，增强的公共安全目标是 `RequestIntegrity`，策略由成员声明；`NoExcess` 是其必要结论，用于快速否定 |
| D：相互关联的性质族 | `SrcBy` 给出族的统一形式，三个成员的强弱关系已证 | 作为 C 的组织方式，不单独推进 |

**正式裁决（研究负责人，2026-12-24 评审）。**

- **正式采用路线 C**：异构 Profile、公共安全核心、专用安全性质。冻结的是项目架构方向；`RequestIntegrity` 的跨成员适用范围仍以已有证明为准。
- 路线 A 不采用。路线 B 保留为边界安全层面的方案。路线 D 允许作为组织方式，不单独推进。
- 保留 SD 1.0，作为请求边界安全定义；SC 支线不自行启动 SD 2.0。这一条只约束 SC 支线，不是项目全局决策：SC 证明了现有定义可以组合以及它们之间的部分逻辑关系，没有证明这些定义的组合足以排除研究范围内的全部 HTTP Desync 现象。整体安全定义的现实充分性由 SD-II 独立研究，不受本裁决限制。
- 不替换默认观察映射 π；`pim` 保留为关闭感知观察映射的候选。
- HS 的研究目标不变：对形式化 HTTP 的每个执行证明 `¬ChainSmuggling`。`RequestIntegrity`、内容完整性与送达完整性都不是 HS 得出请求走私结论的前置条件。
- SC 支线阶段性闭合，不下达 SC-IV。未完成义务保留记录，不自动生成下一轮研究任务；HF 或 HS 在具体条款上遇到无法表达的观察或无法复用的性质时，再按需使用 SC 的成果。

## 11. 剩余义务与处置

处置按评审裁决登记。以下义务都不阻塞 SC 闭合。

| 编号 | 义务 | 处置 |
| --- | --- | --- |
| SC-O1 | TD 写方类与 `SpecSends` 的包含关系 | 按实际协议形式化的需要处理 |
| SC-O3b | 读方锚点与 `mstream` 的更细对应 | **关闭**（`sd10_aligned`、`same_ends`，请求方向） |
| SC-O4 | 关系型接收方 | 暂缓 |
| SC-O5 | L2-3 的响应后果 | 留给响应方向的协议形式化 |
| SC-O6 | `pim` 对真实关闭行为的忠实性（模型内保守性见 §8） | 留给生命周期语义与实现对应 |
| SC-O7 | 写方不限时，MPAIR、MDEV 上 P ⇒ S | 暂缓，不研究不受限写方空间 |
| SC-O8 | `sp_sd10_123` 的系统级版本 | **关闭**（`sp_sd10sys`） |
| SC-O9 | SD 1.0 加什么条件推出 `SD_pair` | **关闭**（`sd10_content`）；一般情形下 SD 1.0 能否由另两个条件代替未研究，不再列为义务 |
| SC-O10 | `RequestIntegrity` 在 PAIR 之外的实例化：MH2 已证（`sdh2_ri`），MBRW、MTIME 未做 | 暂缓 |
| SC-O11 | MT1、MTDB、MTDA 是否有计数性质的实例化 | 暂缓 |
| SC-O12 | 把 #611 的 `l22_tprofiles` 接到 `mexcess_bv` | #611 合入后按需维护 |
| SC-O13 | 送达完整性（`Complete`），与 HS-O22 对应 | 交由 HS、HF 在协议语义范围内处理 |

## 12. 本轮没有做的事

- 没有修改 SD 1.0、π、Profile、HS 的协议执行域或 TD 的机制等级。
- 没有构造新的违例实例，没有扩大协议域，没有新增历史案例。
- 没有在真实软件或环境里复现任何行为；所有结论都是模型内的定理。
- 没有研究任意不合规写方上的 P ⇒ S（SC-O7）。

## 13. 公理审计

```
scripts/check-sc.sh
sc-count: 244 results in SCChar SCCore SCCount SCDev SCHS SCInt SCL2 SCPair SCRead SCSub
ok: 244 semantic-correspondence theorems closed under the global context
```

## 14. 评审整改（SC-F11–F13）

| 整改项 | 改动 |
| --- | --- |
| SC-F11 | 摘要与结果矩阵补上关闭感知保守性的前提：写方报文非空；对 π 约定还要求读方不接受空输入（§0、§1、§8） |
| SC-F12 | 区分共同必要性质 `NoExcess` 与增强的公共安全目标 `RequestIntegrity`，按成员登记证明范围；HO-6 登记为限定范围内完成（§0、§9、§10、入口文档、README） |
| SC-F13 | SC30 改为正式裁决：采用路线 C，保留 SD 1.0，SC 支线不自行启动 SD 2.0，不替换 π，SC 支线阶段性闭合；剩余义务按裁决登记（§10、§11） |
