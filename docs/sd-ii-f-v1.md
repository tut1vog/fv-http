# SD-II-F：请求来源与处理授权的语义可靠性（SD251–SD260）

SD-II-E 的独立保证只在内容观察层面（SDII-F25）：两个方法、目标、内容相同的请求对它们是同一个。本轮把来源换成执行中的事件关系，并把同样的问题带到授权：

- 命题 D：$S_{\mathrm{content}}(e)\Rightarrow S_{\mathrm{origin}}(e)$？
- 命题 E：$\neg\mathrm{Gated}(e)\Rightarrow\neg S_{\mathrm{authorization}}(e)$？

定义与证明：`theories/SFOrigin.v`（来源）、`theories/SFDiscard.v`（HS 上的处理与丢弃）、`theories/SFAuth.v`（授权）。登记：`evidence/sd-ii-f/soundness.json`；检查：`make check-sd-ii-f`。

**基线。** SD-II-A 到 SD-II-E 已合入 main，本分支以 main 为目标。第一轮评审（版本 2527aed）有条件通过，并给出了 SD260 的裁决（第 5 节）；第二轮复核（版本 3ae67f3）通过 F30–F34 与 SD256-A、B；本版是最后一轮整改 SDII-F35–F37 与 SD256-C（第 3 节、第 7 节）。见证中的后端都是字节上的抽象函数；没有在任何实现或真实环境中复现任何行为。SD 1.0 及其他冻结数据没有修改。

## 0. 结论

1. **命题 D 不成立：内容一致推不出事件来源一致**（`content_not_origin`）。SD-II-E 的 `hidden_safe` 执行满足 `IsoSafe`，但它的第二次读取消费了两个写出的字节（`hidden_not_origin`）；`dupread_safe` 的读取不消费任何字节，没有来源（`dupread_not_origin`）。所以这两个 SD-II-E 的反例在事件层面确实是来源异常：内容观察看不出来，不等于来源安全。
2. **在 `ConsHonest` 下命题 D 成立**（`cons_origin`）：`ConsHonest` ∧ 写出属于 `W` ∧ `IsoSafe` ⇒ `OriginEv`。
3. **消费不是处理（SD255、SD256）。** SC 的 `be_close` 回答第一个请求后关闭，它消费了第二个请求的字节但只处理了第一个；它的读取有两个来源（`close_not_origin`）。PAIR 模型只记录消费，没有关闭、丢弃或“处理了哪些字节”的事件，所以 `OriginEv` 把这次正常的关闭判为来源混合。`OriginEvD` 只是一个允许**最后一次被观察到的读取**额外消费的候选，不是丢弃事件（SDII-F30）。处理与丢弃改在 HS 的执行事件上陈述（`SFDiscard`）：HS 上每个被消费而未处理的字节都由一次显式的 `KS_abandon` 计入（`o_account`、`skip_by_abandon`），关闭保持全部计数（`close_keeps`）；先放弃再关闭是可达的（`terminal_abandon`），被放弃的字节此后不进入任何提交区间（`abandoned_stays`）；在 HS-IV-C2 的见证上，`kpi` 的消费来源不成立，已提交请求的来源 `ProcOrigin` 成立（`o_bad_compare`）。
4. **命题 E 不成立：R6 的检查缺失不推出授权失效**（`auth_not_gated`）。SD-II-D 的 `sel_control` 运行在一个“检查 `true` 对任何请求都不要求”的策略下：`AuthSafe`、`R3int`、`TransportIntegrity` 都成立，`Gated` 不成立，于是 `H1Integrity` 不成立。这是第一次在同一次运行上，由一个独立写出的授权保证说明当前候选的 R6 会把满足授权要求的行为判为违反。`AuthSafe` 本身是本轮写出的候选，它是否是恰当的授权标准没有证明。
5. **事件来源推出 SD 1.0（SD254）**：`origin_sd10`：$\mathrm{OriginEv}\Rightarrow SD_{1.0}$，对任意后端成立，不需要任何读取器前提。所以每个 SD 1.0 违反都是事件来源违反（`sd10_violation_origin`）：SD 1.0 对事件来源是可靠的。反方向不成立（`sd10_not_origin`）：读取边界与写出对齐、但报告的内容不是写出的内容的执行满足 SD 1.0，不满足 `OriginEv`。证明不用内容条件（SDII-F33）：`ConsumptionOrigin`（单一来源、来源单射）就推出 SD 1.0（`consumption_sd10`），而且恰好等价于 SD 1.0 加上“没有空读取”（`consumption_iff`）。所以在 `pi` 上，SD 1.0 违反的意思是：观察到的字节消费不能同时做到单一来源与来源单射，或者有一次空读取。注意第 3 节：这里的消费区间由读取器报告的长度重建，`OriginEv` 本身对合法关闭过强。
6. **反方向（SD258）**：每个检查对每个请求都要求、并且通过的检查守卫后端执行的视图（`R3dec_strict`）时，R6 推出 `AuthSafe`（`gated_auth`）。所以 `Gated` 是 `AuthSafe` 在“全部检查全局强制”时的充分条件。

## 1. 事件来源（SD251、SD252）

连接上的每个字节由一个写出产生：写出 $i$ 产生字节 $[\mathrm{prev}\ cs\ i,\ cs_i)$，$cs$ 是 `cums 0 ws`。读取 $j$ 消费字节 $[\mathrm{prev}\ es\ j,\ es_j)$，$es$ 是 `pi_ends`，即读取器函数实际消费的字节。`srcs j` 是产生了读取 $j$ 所消费的某个字节的写出的列表（`ovl`：两段区间有公共字节）。

$$\mathrm{OriginEv}\iff\forall j,\ \exists i,\ \mathrm{srcs}\ j=[i]\land \mathrm{proc}_j=\mathrm{sent}_i,\quad\text{且不同读取的来源不同}$$

这里的来源是“字节由谁产生、被谁消费”这一事件关系，不是从内容相等反推出的，也不用 SD 1.0 的锚点：读取可以从一个写出的中间开始，只要它消费的字节都来自同一个写出。检查脚本核对 `OriginEv` 与 `srcs` 的正文不含 `Owns`、`HopSI`、`Exclusive`、`StructIntegrity`。

## 2. 内容一致与来源一致（SD253、SD254）

| 定理 | 执行 | `IsoSafe` | `OriginEv` | 原因 |
| --- | --- | --- | --- | --- |
| `hidden_not_origin` | SD-II-E 的 `hidden_safe` | 成立 | 不成立 | 第二次读取的来源是 `[0; 1]` |
| `dupread_not_origin` | SD-II-E 的 `dupread_safe` | 成立 | 不成立 | 第一次读取的来源是 `[]` |
| `close_not_origin` | SC 的 `be_close` | 成立 | 不成立 | 读取的来源是 `[0; 1]`；见第 3 节 |
| `cons_origin` | `ConsHonest` 的读取器 | 成立 | 成立 | 每次读取恰好消费对应的写出 |

SD254：在这三个执行上，SD 1.0 的违反读法（`Hidden`、`DupRead`、`Overread`）与 `OriginEv` 的违反同时出现，这不是巧合：

| 定理 | 内容 |
| --- | --- |
| `origin_sd10` | $\mathrm{OriginEv}\Rightarrow$ `SD10pos`，任意 `ws`、`be`、`fuel` |
| `sd10_violation_origin` | $\neg SD_{1.0}\Rightarrow\neg\mathrm{OriginEv}$ |
| `sd10_not_origin` | 反方向的反例：`be_blank` 恰好读完唯一的写出，报告空的方法与目标；SD 1.0 成立，`OriginEv` 不成立 |

证明（`origin_aligned`）：单一来源的读取有字节，所以读取不为空；不为空的读取只消费写出产生的字节（`rends_bound`，对任意后端，包括返回的剩余部分不是后缀的后端）；单一来源的读取落在那个写出之内（`within`）；读取是相继的，加上来源互不相同，读取 $j$ 的来源只能是写出 $j$，并且除最后一次外每次读取都结束在写出的终点，这就是 `SCChar.Aligned`，由 `sd10_aligned` 得到 SD 1.0。证明只用 `OriginEv` 的第一个与第三个条件（单一来源与单射），不用内容条件（SDII-F33）：

| 定理 | 内容 |
| --- | --- |
| `origin_consumption` | `OriginEv` ⇒ `ConsumptionOrigin` |
| `consumption_sd10` | `ConsumptionOrigin` ⇒ `SD10pos`，任意后端 |
| `sd10_violation_consumption` | $\neg SD_{1.0}\Rightarrow\neg$ `ConsumptionOrigin` |
| `consumption_iff` | `ConsumptionOrigin` ⇔ `SD10pos` ∧ `NonEmpty`（每次读取至少消费一个字节） |
| `sd10_empty_read` | 只差 `NonEmpty`：`be_stay` 的唯一读取不消费字节，SD 1.0 成立，`ConsumptionOrigin` 不成立 |
| `consumption_not_origin` | 内容条件是独立的：`be_blank` 满足 `ConsumptionOrigin`，不满足 `OriginEv` |

**独立意义的范围。** `srcs` 用的区间来自 `pi_ends`，即 `rends` 由读取器每步报告的剩余长度算出的位置。对返回任意剩余字节串的抽象读取器，这些区间只是长度观察重建的消费；要把它们读作“这些字节真的被这次读取消费”，还需要剩余部分是输入的后缀。`rends_bound` 不需要这一点（它只用到区间不为空），但区间的字节解释需要。本轮没有建立与实现的对应。

## 3. 消费、丢弃与处理（SD255）

`close_not_origin` 中，`be_close` 的读取器在回答后把剩余字节全部消费并丢弃。`pi` 忠实于读取器的消费，所以 `srcs` 把被丢弃的第二个请求算作来源。正常的关闭因此同时违反 SD 1.0 与 `OriginEv`。要把“合法关闭”与“把别人的字节当作自己的请求处理”区分开，需要执行中有丢弃事件；PAIR 模型与 `pi` 都没有。HS 的 `HSKeep` 有放弃字节的步骤（`KS_abandon`），可以作为这个事件在 HS 上的来源。

**`OriginEvD`：允许末次读取额外消费的候选（SDII-F30、F31）。** 定义：读取 $j$ 从某个写出 $i$ 的起点开始、报告写出 $i$ 的内容；它消费了字节的其他写出都在 $i$ 之后，并且只能是最后一次被观察到的读取；不同读取的起点不同。

它**没有**引入丢弃事件：定义里没有连接关闭、没有丢弃动作、没有“处理用了哪些字节”的记录，也区分不了读取器正常停止与 fuel 用完。所以它允许的是“最后一次被观察到的读取涉及后续写出”，不是“终止时丢弃了未用的字节”。另外它直接写入了起点一致与起点互异，这与 SD 1.0 的锚点条件很接近，所以下面两个见证不满足它，部分是定义本身的结果。上一版“只允许关闭时的丢弃”的结论撤回。

| 定理 | 内容 | 性质 |
| --- | --- | --- |
| `origin_d` | `OriginEv` ⇒ `OriginEvD` | 一般 |
| `close_origin_d` | `be_close` 满足 `OriginEvD`，违反 SD 1.0 | 见证 |
| `hidden_not_d` | `be_hid` 的第二次读取从字节 25 开始，不满足 `OriginEvD` | 见证 |
| `dupread_not_d` | `be_dup` 的两次读取起点相同，不满足 `OriginEvD` | 见证 |

“所有 `Hidden` 执行都违反 `OriginEvD`”“所有 `DupRead` 执行都违反 `OriginEvD`”没有证明，登记为 OPEN（SDII-F32）。按 F31，丢弃感知的标准不再在 `OriginEvD` 上发展，而是在 HS 的事件上陈述（下面）。

### SD256：HS 上的消费、处理与丢弃（`SFDiscard`）

HS 的执行比 PAIR 多记录了几件事：提交（`KS_commit`）处理从它开始处（`HSObs.o_starts`）到结束处（`k_ends`）的字节；放弃（`KS_abandon`）消费字节而不提交，只在连接打开、并且在途请求已经被回答之后才可以；关闭与中止（`KS_close`、`KS_abort`）不消费字节。注意评审指出的一点：`KS_abandon` 之后连接仍然打开，它不是终止。

**SD256-A：三种字节。** 在 HS 的状态 $o$ 上：

- 消费的字节：$[0,\ k\_pos)$；
- 处理的字节：各次提交的区间 $[\mathrm{start}_j,\ \mathrm{end}_j)$（`ospans`）；
- 放弃的字节：由 `KS_abandon` 事件计入 `k_skip` 的字节。

| 定理 | 内容 |
| --- | --- |
| `o_account` | 每个可达状态上：提交区间有序、互不相交、都在 `k_pos` 之下（`chain`），并且 处理字节数 + `k_skip` = `k_pos` |
| `skip_by_abandon` | 只有 `KS_abandon` 改变 `k_skip`，并且它要求连接打开、在途请求已回答 |
| `close_consumes_nothing`、`close_keeps` | `KS_close`、`KS_abort` 保持全部计数（`k_sent`、`k_deliv`、`k_read`、`k_pos`、`k_ends`、`k_skip`），连接变为关闭；这不代表关闭之前没有消费或放弃 |
| `o_decompose` | SDII-F35：交付 = 读取 + 已交付未读取；读取 = 消费 + 已读取未消费（缓冲）；消费 = 提交 + 放弃 |

所以在 HS 上，字节分成四类：已交付未读取、已读取未消费、已消费并放弃、已消费并进入提交区间；“被消费但没被提交”不是集合差：每个这样的字节都是一次显式的放弃事件的对象，而且没有任何提交处理过它。HS 能提供的信息到此为止：它不记录请求被回答时依据了哪些字节（HS-F53：头部阶段是抽象标记），也不记录被放弃的字节是不是一个完整请求。

**SD256-B：同一执行的两种观察。** 已提交请求的来源 `ProcOrigin` 只用写出与处理区间陈述（`SpanOrigin`，区间的来源由 `ssrc` 计算，与 `srcs` 相同的重叠判定）：每次提交处理的字节来自同一个写出，不同提交处理不同的写出。定义里没有起点或锚点（F31）。`KConsOrigin` 是把同一条件放在 `kpi` 由结束位置重建的区间上。HS-IV-C2 的见证 `HSObs.o_bad`（回答第一个请求，放弃它的字节，提交第二个请求）：

| 判定 | `kpi` | `opi` / 执行事件 |
| --- | --- | --- |
| SD 1.0（`HopSI`） | 不成立（`kpi_bad_violates`） | 成立（`opi_bad_sound`） |
| 消费来源 | 不成立：区间 $[0, kL)$ 的来源是写出 0 和 1 | — |
| 处理来源 `ProcOrigin` | — | 成立：唯一的提交 $[kg, kL)$ 只来自写出 1 |
| 丢弃 | — | 放弃的字节 $[0, kg)$ 正是写出 0；连接仍打开；没有提交处理它们 |

（`o_bad_compare`。）这说明在这个执行上，`kpi` 的 SD 1.0 违反是消费观察的结果：被放弃的字节被 `kpi` 归到了下一个请求的读取里，而执行事件表明它们没有进入任何提交。连接没有关闭，所以“只有关闭时的 `Overread` 可以豁免”不适合作为一般设计原则；要看的是字节是否参与了安全相关的处理。HS-IV-C2 已把它登记为 MODEL_OBSERVATION_VIOLATION，这里补上了处理来源的一侧。没有证明的是：请求 0 的回答依据的确实是写出 0 的字节，所以不能把这个执行整体判为安全。

**`ProcOrigin` 的范围（SDII-F37）。** `ospans` 是提交区间，所以 `ProcOrigin` 的严格含义是**已提交请求的字节来源完整性**。它不覆盖：头部检查时看过的字节（`KS_head` 只是阶段标记）、提前响应（`KS_prov`、`KS_final`）所依据的内容、应用实际处理的内容、未提交的请求引起的安全相关决定。

`ProcOrigin` 是否一般地推出 `opi` 上的起点一致（`HopSI`）没有证明：提交之间可以有放弃的空隙，单一来源与单射不再迫使提交从写出的起点开始（与 `origin_aligned` 不同，那里的读取是相继的）。登记为 OPEN。

**SD256-C：终止时的放弃（SDII-F36）。** 上一版“HS 没有消费后再关闭的步骤”过强：`KS_close` 自身不消费字节，但放弃与关闭是独立的步骤，可以先放弃再关闭；关闭时也可以有已读取未消费的字节（$k\_pos<k\_read$）。

| 定理 | 内容 |
| --- | --- |
| `terminal_abandon` | 可达执行（严格域与非严格域都可达）：写出并交付两个 GET，全部读取，标记第一个请求的头部，回答它，放弃它的 `kg` 个字节，关闭。放弃 `kg > 0` 字节，`k_pos < k_read`（第二个请求在缓冲中），没有提交；此后的任何执行都不会把被放弃的字节放进提交区间 |
| `abandoned_stays` | 一般：在可达状态上已消费、且不在任何提交区间里的字节，此后的任何执行（提交、放弃、关闭）都不会把它放进提交区间 |
| `closed_no_commit` | 关闭之后没有新的提交 |

所以对 HS 的执行，

$$Overread(e)\land TerminalAbandon(e)\land NoCommitOfAbandoned(e)$$

中的最后一项总是成立（`abandoned_stays`），不论终止与否。这是一条**提交来源**保证：被放弃的字节不进入任何已提交请求。它不说明被放弃的字节没有参与提前响应或应用层的决定，HS 不记录这些（SDII-F37）。处理来源的完整保证（包括请求 0 的回答依据）保留为局限，不在 SD-II-F 中解决。

## 4. 有效授权（SD257–SD259）

在 SD-II-D 的联合运行上：

$$\mathrm{AuthSafe}(Req)\iff\forall i,q,\ Req(q,\mathrm{back}_i)\Rightarrow\exists k\,i'\,v,\ \mathrm{anc}(k,i',1,i)\land \mathrm{chk}(k,i',v,q)\land g(q,k,\mathrm{back}_i)$$

后端读到的每个请求，只要策略对它要求检查 $q$（`Req` 是后端执行的请求的函数，不是前端检查列表的函数），就有一个它的祖先（事件关系 `anc`）上的 $q$ 检查，而且 $q$ 的守卫在后端执行的视图上成立。定义中没有 `Gated` 或 `GatedSel`。

| 定理 | 内容 |
| --- | --- |
| `gated_auth` | `R3dec_strict` ∧ ∀q `Gated` ⇒ `AuthSafe`（任意 `Req`） |
| `auth_not_gated` | 命题 E 的反例：`AuthSafe` ∧ `R3int` ∧ `TransportIntegrity` ∧ ¬∀q `Gated` ∧ ¬`H1Integrity` |

`auth_not_gated` 用 SD-II-D 的 `u0`（一个 GET、RFC 后端、204 回答）与前端判定 `negb`：只执行检查 `false`。策略的守卫为真、检查域为空，所以 `R3int` 平凡成立。

**非平凡的对照（SDII-F34，`auth_control`）。** 检查 `false` 是路径授权：守卫 `ga` 在规范化路径等于 `w_get` 的路径（“/”）时成立，只读取 `HPath`（`HISem.Reads`）；策略对 GET 请求要求它，对其他请求不要求；检查 `true` 对任何请求都不要求。`auth_control` 证明：守卫接受 `w_get` 的视图（`v_pub`），拒绝只在路径上不同的视图 `v_adm`（路径 “/a”）；策略要求 GET 做这项检查，不要求 POST（`v_post`）；在 `u0` 上、前端只做策略要求的检查时，`AuthSafe`、`R3int`、`TransportIntegrity` 成立，全局 `Gated` 不成立，`H1Integrity` 不成立。`AuthSafe` 要求存在检查记录，所以它只适用于能用检查记录表达的授权方式。

## 5. SD260 裁决（评审，版本 2527aed；R6 的最终裁决见 3ae67f3 复核）

| 性质 | 裁决 | 定位 |
| --- | --- | --- |
| SD 1.0 | 保留冻结 | 请求边界结构完整性 |
| `HopSI` | 保留 | 单跳结构归属 |
| `Exclusive` | 独立保留 | 排除重复提交起点 |
| `OriginEv` | 保留 | 消费来源完整性 |
| `OriginEvD` | 重点发展，暂不冻结 | 允许有依据丢弃的来源完整性候选（本版按 F30、F31 改为 HS 上的 `ProcOrigin` 方向） |
| `IsoSafe` | 保留 | 内容观察完整性 |
| `R1Exact` | 维持此前裁决 | 协议精确消费正确性 |
| `Gated` | 限制适用范围 | 全局强制检查策略的特例；撤销其作为通用安全要求的候选资格 |
| `GatedSel` | 保留候选 | 选择性检查覆盖 |
| `AuthSafe` | 优先发展 | 有效授权保证候选 |
| `H1Integrity` | 不冻结 | 第一版联合安全性质实验模型 |

R6 的最终裁决（3ae67f3）：`Gated` 仅适用于全局强制检查策略；`GatedSel` 是选择性检查覆盖候选；`AuthSafe` 是基于检查记录的授权有效性候选；`H1Integrity` 保留为历史模型，不直接升级为 SD 2.0。全局 `Gated` 的普遍必要性已获否定答案（`auth_not_gated`、`auth_control`），不再研究。

关闭豁免：批准研究方向，不批准一般性结论；第二轮复核进一步指出，在不关闭的执行上同样可能出现消费观察上的 SD 违反与提交来源完整同时成立（`o_bad_compare`）。研究原则：当超出消息范围的字节确实被丢弃、并且没有参与当前或后续请求的处理时，不应仅凭该消费范围判定发生了处理来源违反；关键是有独立证据的丢弃行为，连接关闭本身不足以证明此前没有来源混合。SD-II-G 暂不启动。

## 6. 局限

- 一跳、一条连接；来源只由字节的产生与消费定义，没有客户端身份与授权上下文。
- `OriginEv` 把消费当作处理（第 3 节），对合法关闭过强；`OriginEvD` 不是丢弃事件，并直接写入了起点条件；PAIR 的消费区间是长度观察。
- HS 上的 `ProcOrigin` 只覆盖已提交请求，只在一个见证上判定；它与 SD 1.0 的一般关系没有结论。被放弃的字节不进入提交区间是一般结论，但它们是否参与了提前响应或应用层决定，HS 不记录。
- `AuthSafe` 是候选，只适用于能用检查记录表达的授权；`auth_control` 的守卫只读路径，策略只有两项检查。
- 见证都是小的抽象执行。

## 7. 整改（第一轮评审，版本 2527aed）

| 编号 | 要求 | 处理 |
| --- | --- | --- |
| SDII-F30 | `OriginEvD` 没有引入丢弃事件 | 定位改为“允许末次读取额外消费的候选”，在 Rocq 注释与第 3 节写明它没有关闭、丢弃与处理记录；撤回“只允许关闭时的丢弃”；关闭与丢弃交给 SD256（`SFDiscard`） |
| SDII-F31 | `OriginEvD` 直接写入起点一致与起点互异 | 不再在 `OriginEvD` 上发展；处理来源 `ProcOrigin` 只用写出与处理区间陈述，没有起点条件；它能否推出起点一致登记为 OPEN |
| SDII-F32 | `hidden_not_d`、`dupread_not_d` 只是见证 | 登记为见证；一般性结论（所有 `Hidden`/`DupRead` 违反 `OriginEvD`）登记为 OPEN |
| SDII-F33 | 提炼 `ConsumptionOrigin` | `origin_consumption`、`consumption_sd10`、`sd10_violation_consumption`，另外证明了 `consumption_iff`（等价于 SD 1.0 ∧ 无空读取）；第 2 节写明区间解释的范围 |
| SDII-F34 | `AuthSafe` 需要非平凡授权对照 | `auth_control`：只读路径的守卫，接受与拒绝的视图，需要与不需要检查的请求，满足 `AuthSafe` 而违反全局 `Gated` 的运行 |
| SDII-F35 | 修正 HS 关闭语义：区分四类字节 | `o_decompose`（三条分解，第三条复用 `o_account`）、`close_keeps`；改正“关闭时剩下的字节只是没有被读取” |
| SDII-F36 | 终止执行分析 | `terminal_abandon`（先放弃再关闭的可达见证，带缓冲字节）、`abandoned_stays`（一般）、`closed_no_commit`；限定为提交来源保证 |
| SDII-F37 | `ProcOrigin` 的解释范围 | 第 3 节与 `SFDiscard` 的注释写明：已提交请求的字节来源完整性，不覆盖头部检查、提前响应、应用处理、未提交请求 |

## 8. SD 1.0 的数学意义（总结）

在 PAIR 执行域 $\pi$ 上，对任意写出、任意后端、任意读取次数（`consumption_iff`，不要求后端符合 RFC，不要求 `ConsHonest`）：

$$ConsumptionOrigin\iff SD_{1.0}\land NonEmpty$$

所以在所有读取都非空的执行上，SD 1.0 恰好刻画了相继读取的字节消费来源的单一性（每次读取只涉及一个写出）与排他性（不同读取的来源不同）。消费区间是 `pi` 由读取器报告的剩余长度重建的区间，它与真实字节的对应需要剩余部分是输入后缀等额外依据。冻结定义不修改。

| SD 1.0 违反能说明什么 | 结论 |
| --- | --- |
| 请求边界结构异常 | 已证（定义） |
| 消费来源异常 | 已证，非空读取下等价（`consumption_iff`） |
| 请求内容序列异常 | 有条件（`SSOrigin.cons_violation`） |
| 已提交请求使用了错误来源 | 不一定：`o_bad_compare` 中 `kpi` 判违反而 `ProcOrigin` 成立 |
| 实际处理使用了错误来源 | 尚未一般证明 |
| 请求授权失效 | 尚未建立一般联系 |
| 真实实现存在安全漏洞 | 不能直接推出 |
