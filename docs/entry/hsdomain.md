<!-- HS 执行域完整性审计 HSD：入口文档中属于这次审计的片段；见 docs/entry/README.md。HS 主线的片段在 hs.md。 -->

<!-- entry results-main 1873 -->
- **HS 执行域完整性审计 HSD-I。** 不证明新的定理。按用户 2026-12-30 的裁决，HS 的最终目标改为对 HTTP/1.1、HTTP/2、HTTP/3 分别回答 $\forall e\in Exec_{\mathrm{RFC}}^{v},\ \neg Desync_{2.0}(e)$，并在三种执行域上各给一个二值结论：双端满足 MUST 级义务、双端同时遵守 SHOULD、接收方合规而对端输入不受信任；答案为 NO 时再找必要的额外条件及其规范依据。限定域上的定理只是阶段性成果。审计同时给出可接受限制的标准：RFC 义务与版本、拓扑可以作为最终前提，额外部署策略只用于条件结论，只看正常完成、排除取消与重置、只看正文完整到达、预设边界一致、预设归属正确都不允许，HF 尚未表达的标准行为登记为覆盖缺口。接收方域的安全谓词与前两个域不同，分服务器接收请求、客户端接收响应两个方向，它的 YES 不是 MUST 域 YES 的加强。审计完成时九格全部 OPEN；此后 HTTP/1.1 的 MUST、SHOULD 两格已归档为 NO（见 HSD-F05、F09 一条）。HTTP/1.1 在 SD 2.0 一侧还没有接入；完整接入要经 `HFXRun.xlift_from`、`QARead.run_std`、`TRPledge.pledged_core`、`TRUnits1.sourced1` 与 `TRUnits.units_core`，同时覆盖边界承诺与无来源消费。HTTP/2 的冻结单连接等价式 `TRUnits2.src2_core` 对 `HSH2Origin.H2Normal` 的每条执行直接适用，尚未写成 HS 的定理。HTTP/3 只有四条具体执行接到冻结的等价式。HTTP/1.1 的空闲 408（`TRKindEx.idle_astray` 是经过代理的见证）是 MUST 域与 SHOULD 域的 NO 候选，当时裁定五项条件完成前维持 OPEN，现已完成；RFC 9112 §9.2 的关联 MUST 只针对有多个未答请求的客户端。HTTP/3 的响应先于请求（`TRDesyncThree.ahead1_astray`）暂不判定为标准允许。见 [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)。

<!-- entry limitations-scope 4051 -->
- **HS 的执行域（HSD-I）**：HS 现有的 HTTP/1.1、HTTP/2、HTTP/3 结论都在限定域上，不能写成 HTTP 标准本身没有 SD 2.0 失步。过窄、会阻止最终 YES 的限制有：双端模型的客户端只写规范写法的请求（`HFClientConn.KStep`，待 HF 核对）、条件定理用到的 `HSSides.ClientSeen` 与 `HFMulti.Framings`、HTTP/2 的 `HSH2Cond.Faithful` 要求两端重置一致、HTTP/3 的声明由人工选定并排在执行末尾（`HSH3Core.acts`）；`HFLimits.CloseOn408` 是部署策略。三个版本都还没有定义接收方域。需要 HF 扩展的有 HTTP/2 与 HTTP/3 的推送、CONNECT、拒绝与 GOAWAY 的语义，HTTP/3 的 0-RTT，以及两者响应的生成来源（待 HS671 裁定）。逐项清单与 RFC 条款见 [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)。

<!-- entry roadmap-done 2661 -->
| HS 执行域完整性审计 HSD-I | 最终目标与三种执行域；可接受限制的标准；H1、H2、H3 各自的执行域定义、限制与 RFC 依据、未表达的行为、额外前提、可由已有定理消除的限制、需要 HF 扩展的语义。下一阶段：HTTP/1.1 接入冻结 SD 2.0、空闲 408 的单连接规范判定（P0），用 `TRUnits2.src2_core` 接入 HTTP/2、写出两个方向的接收方域（P1） | [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md) |

<!-- entry guide-paths 9106 -->
- 想知道 HS 的某个结论覆盖了 HTTP 标准的哪一部分、离最终目标还差什么：读 [`hs-domain-audit-v1.md`](hs-domain-audit-v1.md)（HSD-I）。先读第一、二节的三种执行域与限制标准，再读第四节的总表，最后按版本读第五至七节。

<!-- entry guide-paths 9107 -->
- 想知道 HTTP/1.1 的 HS 判定现在是什么、靠什么解释：先读 [`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) 第二节（空闲 408 的 NO），再读 [`hs-domain-iii-a-v1.md`](hs-domain-iii-a-v1.md) 的两张准入表，最后读 [`hs-domain-iii-b-v1.md`](hs-domain-iii-b-v1.md) 开头的结论与第二节（III-A 执行域下方法未知时的拒绝使每一格都是 NO，以及 §9.3.2 的裁决怎样把形式化域与完整 RFC 合规域分开）。

<!-- entry results-main 1874 -->
- **HSD-II：HTTP/1.1、HTTP/2 接入冻结 SD 2.0，空闲 408 的单连接判定。** HTTP/1.1 的每条 HF 执行上，冻结 SD 2.0 的核心成立当且仅当没有失步，含接收方的边界承诺与无来源消费（`HSDOne.one_core`；在 HS 的四个域上为 `HSDOne.rfc_core`、`both_core`、`keep_core`、`should_core`）；无来源单位为空由 `HSDOne.one_sourced` 说明。HTTP/2 的冻结单连接等价式在 `HSH2Origin.H2Normal` 的每条执行上成立（`HSDTwo.h2_core`）。空闲 408：一条单连接执行在 `HSBoth.DomBoth` 与 `HSHccFix.ExecRfc` 中，服务器什么都没读到就写出 408，客户端把它读作唯一在途请求的响应，冻结的失步成立、核心不成立，失步来自客户端的使用（`HSDIdle.idle_verdict`）。用户已批准规范解释（RFC 9112 §9.2 的顺序关联、恰有一个未答请求、RFC 9110 §15.5.9 的重发是 MAY），用户复验了五项定理：在形式化模型（`ExecRfc`、`DomBoth`）上，HTTP/1.1 的 MUST 域与 SHOULD 域两格为 **NO**；原批准解释下的完整 RFC 合规域在 HSD-F05、F09 关闭后也归档为 **NO**（见下一条及其限定）。含义是：标准合规义务，连同 SHOULD，不足以排除 SD 2.0 的事务归属失步。这不是请求走私，也不涉及任何真实实现。下一步是找出排除它所需的额外条件，并区分排除这一条反例与排除整个域内的失步。见 [`hs-domain-ii-v1.md`](hs-domain-ii-v1.md)。

<!-- entry roadmap-done 2662 -->
| HSD-II：接入冻结 SD 2.0 与空闲 408 | HTTP/1.1 接入（`HSDOne`）、HTTP/2 接入（`HSDTwo`）、空闲 408 的五项（`HSDIdle`）；两个方向的接收方域只有定义方案 | [`hs-domain-ii-v1.md`](hs-domain-ii-v1.md) |

<!-- entry theorems-lines 3900 -->
### `theories/HSDOne.v`

`events`、`std_run`、`one_shape`、`Src1`、`Desync1`、`one_core`、`one_sourced`、`one_asked`、`desync1_is`、`run_core`、`rfc_core`、`both_core`、`keep_core`、`should_core`。

<!-- entry theorems-lines 3901 -->
### `theories/HSDIdle.v`

`rfc_path`、`stray_xrun`、`stray_jrun`、`stray_both`、`stray_rfc`、`stray_desync1`、`stray_not_core`、`idle_verdict`。

<!-- entry theorems-lines 3902 -->
### `theories/HSDTwo.v`

`h2_core`、`h2_unsourced_written`。

<!-- entry results-main 1875 -->
- **HSD-F05、F09：HTTP/1.1 的首个标准级否定结果。** 换上满足 RFC 9110 §6.6.1（Date）、§8.3（Content-Type）、§10.1.5（User-Agent）、§15.5（4xx 说明错误及其临时性）的报文，竞争时序与失步机制不变，执行仍在 `DomBoth` 与 `ExecRfc` 中，冻结的失步成立（`HSDIdle2.idle2_verdict`）。用户已验收这四项（2026-12-30），并提出 HSD-F09：`idle2_` 停在服务器写完响应、尚未关闭的状态。`HSDClose.closed_` 把它延伸到两端都关闭（RFC 9112 §9.6），失步仍然成立（`HSDClose.closed_verdict`）；在 HSD-III-A 的解释 S₀、S₁ 下，客户端宽松时 MUST、SHOULD 两格都是 NO（`HSDClose.closed_zcounter`）。用户据此批准（2026-12-30）：原批准解释下的完整 RFC 合规域上，HTTP/1.1 的 MUST、SHOULD 两格为 **NO**，即遵守 MUST 和 SHOULD 仍不足以保证没有 SD 2.0 失步。限定：采用已批准的空闲 408 规范解释；失步指冻结的 SD 2.0；时钟、生成时间与向用户显示错误说明是已接受的模型外事实；完整合规性包含人工规范审查，尚未全部转化为 Rocq 定理。所有规范解释的统一结论仍为 OPEN，是否属于标准的设计缺陷不作判断。见 [`hs-domain-f05-v1.md`](hs-domain-f05-v1.md)。

<!-- entry theorems-lines 3903 -->
### `theories/HSDIdle2.v`

`fine_u`、`why_len`、`late2_text`、`idle2_run`、`idle2_xrun`、`idle2_jrun`、`idle2_no_refusal`、`idle2_both`、`idle2_rfc`、`idle2_desync`、`idle2_desync1`、`idle2_not_core`、`idle2_unread`、`idle2_fields`、`idle2_verdict`。

<!-- entry theorems-lines 3905 -->
### `theories/HSDClose.v`

`closed_run`、`idle2_open`、`closed_shut`、`closed_end`、`closed_no_refusal`、`closed_trace`、`closed_both`、`closed_rfc`、`closed_desync`、`closed_desync1`、`closed_not_core`、`closed_answers`、`closed_zero`、`closed_not_client`、`closed_zadmit`、`closed_zcounter`、`closed_verdict`。

<!-- entry limitations-scope 4053 -->
- **空闲 408 见证的规范核对（HSD-F05）**：`HSDIdle2.idle2_` 的报文满足复验列出的四项 RFC 9110 义务，但模型没有时刻，Date 的值是否就是响应的生成时间、源站是否有时钟、用户代理是否向用户显示正文都不能在模型内表达；前两项和显示正文已由用户接受为登记的模型外事实。这份核对也不是对全部 SHOULD 的穷举。服务器状态 `WLast`（`HFServerConn.wmode`）只表示服务器负有关闭的义务，不表示已经关闭，所以停在 `WLast` 的执行不能单独用作 RFC 9112 §9.6 的合规见证，要用 `HSDClose.closed_`。完整 RFC 合规域上 HTTP/1.1 的两格 NO 只在已批准的空闲 408 规范解释下成立，并包含人工规范审查；所有规范解释的统一结论、S₂ 解释与严格客户端策略仍为 OPEN。见 [`hs-domain-f05-v1.md`](hs-domain-f05-v1.md)。

<!-- entry roadmap-done 2664 -->
| HSD-F05、F09：空闲 408 见证的 RFC 合规核对 | 满足 Date、Content-Type、User-Agent 与 4xx 说明义务的见证（`HSDIdle2`），竞争时序与失步机制不变；延伸到两端关闭，并接入 HSD-III-A 的多解释准入（`HSDClose`）；原批准解释下 HTTP/1.1 的 MUST、SHOULD 两格已归档为 NO | [`hs-domain-f05-v1.md`](hs-domain-f05-v1.md) |

<!-- entry results-main 1876 -->
- **HSD-III-A：空闲 408 的多解释语义。** HF 与冻结的 SD 2.0 都不改，规范解释只决定执行是否准入：服务器参数 S（严格时不为 `Idled` 记录作出响应，判定点在生成），客户端参数 C（严格时恰有一个未答请求的客户端不把 408 用作最终响应，只依据客户端自己的状态，`HSDInterp.client_local`）。原域改写为同一条事件轨迹上的检查，与 `ExecRfc`、`DomBoth` 双向对应（`HSDInterp.trace_exec`、`exec_trace`）。原见证当且仅当 S、C 都宽松时被准入（`HSDInterp.stray_admit`），S 在生成 408 时排除它，C 在客户端读取时排除它；八格都非空（`HSDInterp.all_inhabited`）。只有“宽松、宽松”一行在两个层级上是 NO，其余六格只是排除了旧见证，仍为 OPEN。精确的零到达另分 S₀、S₁、S₂（一律允许、只允许首次请求、一律不允许）：原见证是首次请求的零到达（`HSDInterp.stray_zero`），所以 S₀、S₁ 在客户端宽松时两个层级都是 NO（`HSDInterp.stray_zcounter`），S₂ 仍为 OPEN。C 严格没有条文支持，是策略对照；服务器的严格解释都待裁决。见 [`hs-domain-iii-a-v1.md`](hs-domain-iii-a-v1.md)。

<!-- entry limitations-scope 4052 -->
- **空闲 408 的多解释判定（HSD-III-A）**：四种组合是实验组合，不是经过审定的规范解释集合。HSD-III-B 之后，在 III-A 固定的执行域下八格都是 NO（`HSDHead.all_counter`，完整 RFC 合规域另行归档），但严格解释下的 NO 来自方法未知时的拒绝，不是空闲 408；所以“HTTP/1.1 的安全结论依赖空闲 408 的解释”仍不能成立，也不能由此推出相反的结论。日志投影的信息损失在 HF 的运行上不出现（`HSDZero.zero_idled_iff`，依赖客户端只发严格文法的请求）。客户端收到 408 后的重发没有模拟。见 [`hs-domain-iii-a-v1.md`](hs-domain-iii-a-v1.md)、[`hs-domain-iii-b-v1.md`](hs-domain-iii-b-v1.md)。

<!-- entry roadmap-done 2663 -->
| HSD-III-A：空闲 408 的多解释语义 | A01–A10：条文与解释登记、S 与 C 两个参数、轨迹域及其与原域的对应、参数化准入、原见证的准入充要条件、对照与非空、两张表 | [`hs-domain-iii-a-v1.md`](hs-domain-iii-a-v1.md) |

<!-- entry theorems-lines 3904 -->
### `theories/HSDInterp.v`

`stepok_snoc`、`stepok_less`、`trace_path`、`trace_exec`、`trace_both`、`path_trace`、`exec_trace`、`both_trace`、`xstep_log`、`xrun_refusal`、`client_local`、`cview_client`、`admit_lax`、`admit_mono`、`admit_level`、`safe_down`、`counter_up`、`safe_counter`、`stray_server_at`、`stray_client_at`、`stray_admit`、`stray_counter`、`unread_admit`、`unread_no_desync1`、`unread_server`、`decided_strict`、`normal_run`、`normal_admit`、`all_inhabited`、`all_arrived`、`first_all`、`first_zero`、`zero_idled`、`idled_zero`、`zadmit_mono`、`zadmit_any`、`admit_zero`、`zsafe_strict`、`zall_inhabited`、`stray_zero`、`stray_zadmit`、`stray_zcounter`。

<!-- entry results-main 1877 -->
- **HSD-III-B（第一部分）：在 HSD-III-A 固定的执行域下，S₂ 的判定是 NO；完整 RFC 合规域上仍为 OPEN。** 服务器只收到 HEAD 请求行的两个八位组就超时，作出请求级的 408，按非 HEAD 方法带内容成帧，客户端按自己的 HEAD 只取头部（冻结 SD 2.0 的 `D_message`）。这是 HS309 的执行写成事件（`HSDHead.head8`）；它没有 `Idled` 条目，读 408 时客户端的 `c_wait` 有两个条目，所以 S₂ 配任一客户端（严格按 `c_wait` 计数）、MUST 与 SHOULD 两层都是 NO（`HSDHead.s2_counter`），HSD-III-A 两张表每一格都是 NO（`HSDHead.all_counter`），而且各格共用同一条反例（`HSDHead.common_counter`），服务器在 408 时停止读取并说 close 也一样（`HSDHead.close_counter`）；补齐 HSD-F05 的 Date、Content-Type、User-Agent、错误说明与 HSD-F09 的关闭后仍成立（`HSDHead2.head9_verdict`）。这个 NO 不是标准级定论：用户裁决（2026-12-30）完整 RFC 合规域以 H₁ 为主要解释，即 RFC 9110 §9.3.2 对实际 HEAD 请求的响应一律适用；这些见证都给 HEAD 的响应带内容，在 H₁ 下全部被排除。完整 RFC 合规域上，只有 S₀、S₁ 配宽松客户端是 NO（来自空闲 408 的完整见证，请求是 GET），S₂ 与严格客户端各格为 OPEN。另外证明：在 HF 的运行上 S₂ 与 `ServerIdled` 准入同一批执行（`HSDZero.zero_idled_iff`，依赖客户端只发严格文法的请求）；决定空闲后才到达新字节的执行被决定时判定的 S₂ 排除，作答时判定的 S₂ 两层都是 NO（`HSDLate.at_counter`）；S₂ 下没有 `DA_none`、`DA_passed_none`（`HSDUnasked.admitz_no_unasked`）；`BoundaryB` 在 HF 的每条运行上成立（`HSDBound.run_boundary`）。见 [`hs-domain-iii-b-v1.md`](hs-domain-iii-b-v1.md)。

<!-- entry limitations-scope 4053 -->
- **S₂ 的 NO 与 §9.3.2（HSD-III-B）**：`HSDHead.head8` 的服务器在读不出方法时按非 HEAD 带内容作答，只在服务器知识解释 H₀ 下准入。完整 RFC 合规域采用 H₁（本项目的解释裁决，现行主解释是约束发送字节的 H₁-发送，见 [FS-I-A](fs-i-a.md#rulings)；不表示 IETF 已解决争议），`head8`、`head8c` 与字段完整的 `HSDHead2.head9` 都被排除，H₁ 的形式化、它与 `HFMulti.Framings` 的关系以及那里 S₂ 的判定见第二部分（[`hs-domain-iii-b2-v1.md`](hs-domain-iii-b2-v1.md)，待评审）。严格客户端按 `c_wait` 计数，已登记但未发送的请求也算在内，但 `HSDSent.head8w` 中两个请求都已完整写出，所以形式化域上严格各格的 NO 不依赖这种计数方式；按已发送请求计数的定义是 `HSDSent.ClientStrictSent`，`head8w` 在两种计数下都是严格执行（`HSDSent.head8w_both_counts`）。`head8c` 只证明服务器主动关闭，没有证明双端完整关闭（HSD-F12）。`Date` 的值是否为响应时刻、正文是否说明了错误，模型不能说明。见 [`hs-domain-iii-b-v1.md`](hs-domain-iii-b-v1.md)。

<!-- entry roadmap-done 2664 -->
| HSD-III-B（第一部分）：S₂ 的判定 | B01–B04：零到达刻画、决定后到达的字节、S₂ 与 `ServerIdled` 等价；B05–B08：无请求而作整类排除、`BoundaryB`；III-A 执行域下 S₂ 两层 NO（方法未知时的拒绝），每格 NO；完整 RFC 合规域（H₁）上 S₂ 与严格客户端为 OPEN | [`hs-domain-iii-b-v1.md`](hs-domain-iii-b-v1.md) |

<!-- entry theorems-lines 3910 -->
### `theories/HSDZero.v`

`head_crlf`、`req_crlf`、`octets_crlf`、`octets_split`、`texts_rest`、`texts_no_crlf`、`blank_crlf_head`、`take_parts`、`take_at_boundary`、`idled_nothing`、`idled_zero_wait`、`idled_taken`、`zero_idled_iff`、`admit_idled_iff`、`safe_idled_iff`。

<!-- entry theorems-lines 3911 -->
### `theories/HSDLate.v`

`late_run`、`late_xrun`、`late_no_refusal`、`late_trace`、`late_desync`、`late_desync1`、`late_answers`、`late_zrule`、`late_zrule_at`、`late_admit_at`、`late_not_admit`、`at_counter`、`at_weaker`。

<!-- entry theorems-lines 3912 -->
### `theories/HSDUnasked.v`

`nonempty_len`、`removelast_snoc_len`、`ent_snoc`、`ent_snoc_any`、`take_none`、`spos_take`、`removelast_snoc_ge`、`got_mono`、`bi_fresh`、`bi_server`、`enter_client`、`run_bi`、`told_in`、`back_snoc`、`rest_some`、`unasked_idled`、`idled_not_tunnel`、`switch_not_idled`、`idled_no_back`、`idled_no_unasked`、`idled_no_da_none`、`znone_no_unasked`、`admitz_no_unasked`。

<!-- entry theorems-lines 3913 -->
### `theories/HSDBound.v`

`begun_snoc`、`run_texts`、`req_empty`、`passed_empty`、`seq_cut`、`req_self`、`passed_self`、`reads_self_reading`、`at_mode`、`len_concat`、`skipn_cons_nth`、`boundary_here`、`in_removelast`、`skipn_same`、`run_boundary`。

<!-- entry theorems-lines 3914 -->
### `theories/HSDHead.v`

`head8_run`、`head8_xrun`、`head8_refusal`、`head8_trace`、`g8_framed`、`head8_desync`、`head8_desync1`、`head8_no_idle`、`firstn_some`、`head8_zrule`、`head8_idled`、`head8_strict`、`head8_admitz`、`head8_admit`、`s2_counter`、`all_counter`、`no_cell_safe`、`head8c_run`、`head8c_xrun`、`head8c_refusal`、`head8c_close408`、`head8c_says_close`、`head8c_trace`、`gc_framed`、`head8c_desync`、`head8c_desync1`、`head8c_zrule`、`head8c_idled`、`head8c_strict`、`head8c_admitz`、`head8c_admit`、`close_counter`、`common_counter`、`common_close`。

<!-- entry theorems-lines 3915 -->
### `theories/HSDHead2.v`

`hu_split`、`why9_len`、`t9_text`、`head9_run`、`head9_xrun`、`head9_refusal`、`head9_close408`、`head9_trace`、`g9_framed`、`head9_desync`、`head9_desync1`、`head9_not_core`、`head9_zrule`、`head9_idled`、`head9_strict`、`head9_admitz`、`head9_admit`、`head9_fields`、`head9_end`、`head9_verdict`、`s2_counter9`。

<!-- entry theorems-lines 3916 -->
### `theories/HSDSent.v`

`head8w_run`、`head8w_xrun`、`head8w_refusal`、`head8w_trace`、`head8w_desync`、`head8w_desync1`、`head8w_no_idle`、`head8w_zrule`、`head8w_idled`、`head8w_strict`、`head8w_admitz`、`head8w_admit`、`s2_counter`、`all_counter`、`no_cell_safe`、`head8w_sent`、`head8w_common`、`head8w_strict_sent`、`head8w_both_counts`。

<!-- entry guide-paths 9108 -->
- 想知道以决定时刻判断的 S₂ 为什么在历史限定域（H₁-生成）上是 YES、这个 YES 依赖哪些前提：读 [`hs-domain-iii-b2-v1.md`](hs-domain-iii-b2-v1.md)。先读开头的结论与第一节的前提表，再按第三至六节读四项核心事实。

<!-- entry results-main 1878 -->
- **HSD-III-B（第二部分，用户评审通过）：历史限定域（H₁-生成）上，决定时判定的 S₂ 每一格是 YES。** 按 FS-I-A 的 D3、D4，这是带特定附加约束的安全定理，不代表正式认可的 RFC 多解释执行域，见[三类结论](fs-i-a.md#h1-status)。下文的 H₁ 都约束生成的文本。 用户审定的表述：在 fv-http 的单连接 HTTP/1.1 形式化执行模型中，只要客户端发送严格文法的请求，服务器遵守实际 HEAD 请求的内容与报文边界义务，并在决定空闲时禁止零到达的 408 响应，则所有执行均不存在 SD 2.0 定义的失步；该结论不依赖额外的客户端 408 使用策略或双端 SHOULD 合规条件。 H₁ 形式化为两项只读服务器响应实例的义务：HEAD 请求的响应没有内容（`HSDH1.H1sem`，RFC 9110 §9.3.2），为它生成的完整文本在它自己的头部结束处结束（`HSDH1.H1wire`，RFC 9112 §6.3 第 1 项；这是生成文本的约束，与只约束实际发送字节的读法是否等价未证明，HSD-F17）；空分块 408 `head8k` 满足前者、违反后者并且失步，所以第三部分证明 HF 运行上 H₁-wire 推出 H₁-sem（`HSDWireSem.wire_sem`），所以 H₁ 等价于 H₁-wire 一项。现有 `Ends_` 证明的成帧接口要求过强，放宽为 `HSDEndsH.FramingsH` 后由 H₁ 在每条 HF 运行上给出（`HSDH1Frame.h1_framings`）。S₂ 与 H₁ 下：客户端不丢弃字节、两端响应边界一致（`HSDStraight.h1_s2_ends`），每个响应字节归属同号请求（`HSDHop.s2_hop`），两端在同一响应离开 HTTP（`HSDOut.s2_out`），连同 `BoundaryB` 得到冻结 SD 2.0 的核心（`HSDVerdict.s2_h1_core`），边界承诺不增加失步（`HSDPledge.core_desync1`）。所以 MUST、SHOULD 两层，宽松、严格两种客户端，都没有失步（`HSDVerdict.s2_h1_safe`），且每格非空（`s2_h1_cells`）。证明不用层级和客户端选择（`s2_h1_run`）。前提：HF 的单连接执行模型、客户端只发严格文法的请求、无中介的拓扑、S₂ 在决定空闲时判定（作答时判定配 H₁ 与宽松客户端两层 NO，`HSDLateH1.at_h1_counter`；配严格客户端未判定，HSD-F18）、H₁ 的两项定义。H₁ 固定、客户端宽松时 S₀、S₁ 是 NO 而 S₂ 是 YES：在当前 HF 模型和所研究的候选解释之间，安全判定依赖解释选择。S₀、S₁ 配宽松客户端是 NO，配严格客户端也是 NO（第三部分，`HSDStrict.h1_strict_counter`）。见 [`hs-domain-iii-b2-v1.md`](hs-domain-iii-b2-v1.md)。
  **HSD-III-B（第三部分）：H₁ 下的判定表补全，并化简 H₁。** S₀、S₁ 配严格客户端两层都是 NO：客户端流水线发出两个 GET 并都写完，服务器在什么都没收到时决定空闲并发 408，严格客户端只在恰有一个未答请求时拒用 408，于是把它当作第一个 GET 的响应（`HSDStrict.pipe_`；按 `c_wait` 计数与按已发送计数都是严格客户端，`pipe_strict`、`pipe_strict_sent`；H₁ 空真成立，`pipe_h1`；冻结失步，`pipe_desync1`）。所以在 H₁ 下，S₂ 每格 YES，S₀、S₁ 每格 NO（`HSDStrict.h1_table`），判定只取决于服务器解释，与层级和客户端选择无关。另外，HF 运行上 H₁-wire 推出 H₁-sem（`HSDWireSem.wire_sem`）：服务器生成的每个响应实例都是它按自己读到的方法写出的文本（`gen_text`），文本在头部结束处结束就没有字节留给正文。所以 H₁ 等价于 H₁-wire 一项（`h1_is_wire`），而 `head8k` 仍说明单有 H₁-sem 不够（`wire_only`）。用户评审通过（A），HTTP/1.1（HSD-III-B）阶段性冻结。用户审定的两条表述：$XRun(e)\land S_2(e)\land H_{1,\mathrm{wire}}(e)\Rightarrow\neg Desync_{2.0}(e)$；$Safe_{H_1}(L,S,C)\iff S=S_2$，后者只针对已定义的三个服务器选择、两个客户端选择和两个合规层级，不说明 S₂ 是所有可能安全策略中的最弱条件。见 [`hs-domain-iii-b3-v1.md`](hs-domain-iii-b3-v1.md)。

<!-- entry limitations-scope 4054 -->
- **S₂ 的 YES（HSD-III-B 第二部分）**：只对 HF 的单条 HTTP/1.1 连接、只发严格文法请求的客户端、无中介拓扑、决定时判定的 S₂ 与约束生成文本的 H₁ 成立。两者现在都是 Unresolved（FS-I-A 的 D3、D4），主解释是约束发送字节的 H₁-发送，所以这个 YES 不能推广到正式认可的 RFC 多解释执行域，那里需要重新判定。解释裁决不表示 IETF 已解决 §9.3.2 的争议。`Date`、`Content-Type`、`User-Agent`、错误说明（HSD-F05）、408 后的关闭与重发、超限判断（外部契约 `LimitExceeded`）仍由人工审查，没有形式化，结论不依赖也不覆盖它们。`H1wire` 约束的是服务器生成的响应文本，不直接刻画已发送或最终成功发送的字节（HSD-F17）；H₁-wire 能否推出 H₁-sem 未证明，第三部分证明了 HF 运行上 H₁-wire 推出 H₁-sem（`HSDWireSem.wire_sem`），H₁ 就是 H₁-wire；两项不是各自必要的条件。作答时判定的 S₂ 配严格客户端未判定，作答时的 NO 仍受 F05 限制（HSD-F18）。S₀、S₁ 配严格客户端在 H₁ 下是 NO（第三部分）。见 [`hs-domain-iii-b2-v1.md`](hs-domain-iii-b2-v1.md)。
  **H₁ 化简与严格客户端（HSD-III-B 第三部分）**：`wire_sem` 只说生成文本，不改变 HSD-F17：生成文本的约束严格强于只约束实际发送字节的读法（`FSHead.sent_weaker`）；在后一种读法下，冻结的 SD 对一次两端字节一致的执行判出失步（`FSHead.sent_counter`，HSD-F20），所以这里的 YES 不能搬过去。严格客户端各格的四项 NO 是 HF 模型上的结论，`pipe_` 没有 #1028 那样完整的 RFC 报文与关闭审查，也没有服务器关闭事件，完整关闭延伸未证（HSD-F19）；它们依赖流水线，不流水线的严格客户端配 S₀、S₁ 没有单独判定。冻结后保留三项覆盖问题：F17、非流水线客户端、到 SD 2.1 的正式迁移。见 [`hs-domain-iii-b3-v1.md`](hs-domain-iii-b3-v1.md)。

<!-- entry roadmap-done 2665 -->
| HSD-III-B（第二、三部分）：S₂ 在 H₁ 下的判定与整张表（评审通过，阶段性冻结） | B11–B20、F13–F20：H₁ 的定义与化简（H₁ ⇔ H₁-wire）、成帧接口的放宽、`Straight_`、`Ends_`、`HopB`、`Out_`、边界承诺；决定时判定的 S₂ 各格 YES，S₀、S₁ 各格 NO（含严格客户端）；作答时判定配宽松客户端 NO | [`hs-domain-iii-b2-v1.md`](hs-domain-iii-b2-v1.md)、[`hs-domain-iii-b3-v1.md`](hs-domain-iii-b3-v1.md) |

<!-- entry theorems-lines 3920 -->
### `theories/HSDH1.v`

`h1_base`、`not_sem_by`、`head8_not_h1`、`head8c_not_h1`、`head8w_not_h1`、`stray_sem`、`stray_wire`、`stray_h1`、`h1_lax_counter`、`r408z_wrote`、`head8z_run`、`head8z_xrun`、`head8z_refusal`、`head8z_trace`、`head8z_sem`、`head8z_wire`、`head8z_h1`、`head8z_not_framings`、`head8z_fine`、`head8z_admit`、`h1_not_framings`、`h1_domain`、`head_octets_empty`、`head_close_none`、`framings_sem`、`tk_text`、`rk_wrote`、`head8k_run`、`head8k_xrun`、`head8k_refusal`、`head8k_trace`、`head8k_sem`、`gk_framed`、`head8k_desync`、`head8k_desync1`、`head8k_admit`、`head8k_not_wire`、`sem_counter`、`head_octets_wire`、`wire_keeps_head`、`hcl_octets`、`hte_octets`、`wire_keeps_fields`、`framings_wire`、`framings_h1`、`head_known_h1`、`sem_not_wire`。

<!-- entry theorems-lines 3921 -->
### `theories/HSDPledge.v`

`pledge_core`、`pledges_add_none`、`desync1_iff`、`core_desync1`。

<!-- entry theorems-lines 3922 -->
### `theories/HSDEnds.v`

`framings_g`、`framed_back`、`cut_client_at`、`framings_front`、`asked_text`、`closes_last`、`offered`、`next_read`、`ends_answered`。

<!-- entry theorems-lines 3923 -->
### `theories/HSDWire.v`

`line_nil`、`chunked_nil`、`body_nil_tr`、`wire_as_head`。

<!-- entry theorems-lines 3924 -->
### `theories/HSDEndsH.v`

`framings_h`、`head_close_no`、`framings_front`、`asked_text`、`closes_last`、`offered`、`next_read`、`ends_h`。

<!-- entry theorems-lines 3925 -->
### `theories/HSDH1Frame.v`

`wrote_one_not_101`、`refusal_not_101`、`h1_framings`、`h1_ends`。

<!-- entry theorems-lines 3926 -->
### `theories/HSDStraight.v`

`ser_prefix`、`ser_last`、`idle_no_tunnel`、`bodying_sent`、`gens_sent`、`row_le`、`after_count`、`extra_none`、`s2_straight`、`h1_straight`、`h1_s2_ends`。

<!-- entry theorems-lines 3927 -->
### `theories/HSDHop.v`

`ni_with`、`nth_out`、`nth_removelast`、`len_removelast`、`reads_not_body`、`reads_rest`、`reads_idle`、`reads_from`、`next_at`、`run_ni`、`back_new`、`run_back`、`s2_hop`。

<!-- entry theorems-lines 3928 -->
### `theories/HSDOut.v`

`wrote_fin`、`marks_fin`、`tunnel_head`、`resp_tunnel`、`octets_tunnel`、`close_tunnel`、`bodying_method`、`give_tunnel`、`s2_out`。

<!-- entry theorems-lines 3929 -->
### `theories/HSDVerdict.v`

`s2_h1_core`、`s2_h1_safe`、`s2_h1_cells`、`s2_h1_run`。

<!-- entry theorems-lines 3930 -->
### `theories/HSDLateH1.v`

`late_h1`、`at_h1_counter`。

<!-- entry results-proved 2058 -->
### 边界承诺不增加失步：`HSDPledge.pledge_core`、`HSDPledge.pledges_add_none`、`HSDPledge.core_desync1`

HF 的每条运行上，若 `Core (Wire t)` 成立，加上冻结 SD 2.0 的边界承诺续行之后核心仍成立（`pledge_core`，续行直接用 `HSDBound.run_boundary`，不要求续行也满足 S₂ 或 H₁）；所以承诺不增加失步（`pledges_add_none`），`Core (Wire t)` 推出 ¬`Desync1`（`core_desync1`）。这是独立于 S₂ 与 H₁ 的一般结果，冻结续行集没有收窄（HSD-III-B B19）。

<!-- entry results-proved 2059 -->
### HF 上 S₂ 与 H₁ 推出无失步：`HSDVerdict.s2_h1_run`、`HSDVerdict.s2_h1_safe`、`HSDVerdict.s2_h1_cells`

任一 HF 运行，只要在决定空闲时禁止零到达的 408（`ZRule ZNone`）并满足 H₁，就没有冻结 SD 2.0 的失步（`s2_h1_run`）。这里的 H₁ 约束生成的文本，因此这是带特定附加约束的安全定理，不覆盖[正式认可的多解释执行域](fs-i-a.md#h1-status)；不需要双端 SHOULD、客户端严格 408 策略、`Steady`、`HeadKnown`、`Framings` 或 `Straight_`。经 `TRHop.hop_is` 的四项：`HSDBound.run_boundary`、`HSDStraight.h1_s2_ends`、`HSDHop.s2_hop`、`HSDOut.s2_out`。MUST、SHOULD 两层与两种客户端各格非空（`s2_h1_cells`）。范围见 [`hs-domain-iii-b2-v1.md`](hs-domain-iii-b2-v1.md) 第一节。

<!-- entry results-proved 2060 -->
### H₁ 下判定只取决于服务器解释：`HSDStrict.h1_table`、`HSDWireSem.h1_is_wire`

H₁ 下，决定时判定的 S₂ 在 MUST、SHOULD 两层和两种客户端上都没有失步，S₀、S₁ 在每一格都有失步（`h1_table`）。HF 运行上 H₁ 等价于 H₁-wire（`h1_is_wire`）。

<!-- entry theorems-lines 3931 -->
### `theories/HSDStrict.v`

`pipe_run`、`pipe_xrun`、`pipe_no_refusal`、`pipe_trace`、`pipe_desync`、`pipe_desync1`、`pipe_strict`、`pipe_strict_sent`、`pipe_answers`、`pipe_zrule`、`pipe_h1`、`pipe_admit`、`h1_strict_counter`、`h1_table`。

<!-- entry theorems-lines 3932 -->
### `theories/HSDWireSem.v`

`rbody_nil`、`octets_head_empty`、`close_head_empty`、`gen_text`、`wire_sem`、`h1_is_wire`、`wire_only`。

<!-- entry results-main 1880 -->
- **HSD-IV-A（用户评审通过）：HTTP/1.1 的 S₂ + H₁ 在 SD 2.1 下是有条件的 YES。** 执行域与 HSD-III-B 相同，即 S₂-决定与 H₁-生成的历史限定域，不能推广到[正式认可的多解释执行域](fs-i-a.md#h1-status)。 在没有代理的一条 HTTP/1.1 连接上，SD 2.1 的判定是 `TRRelay.Desync_on (TRLinks.pledge1 …)`，执行是 `TRMade1.RRun`。S₂ 与 H₁ 下，线路能看见的部分没有失步（`HSDSd21.s21_rest`），所以 SD 2.1 的失步只剩八位组被错用（`s21_is`）。客户端的归档编号等于服务器生成时的请求编号，这一项可以推出（`s21_counted`）。再加上两项端点内部的来源前提：服务器的每个字节是为它被计入的请求生成的（`Made_in_turn`），客户端按归档使用每个字节（`Used_as_filed`），就没有 SD 2.1 失步（`s21_safe`）。在同一条线路执行 `head8z` 上，只改登记就能让判定在有失步和无失步之间变化（`s21_need`），所以连接投影决定不了 SD 2.1 的判定；但两项前提不是各自必要的条件，来源 1、使用 1 的登记也没有失步（`s21_both_off`）。前提不是空真（`s21_fine`）。在两项前提下新旧版本一致（`s21_agree`）。判定登记：S₂ + H₁ 允许全部合法登记时 SD 2.1 为 NO（仅指当前形式化登记域，不是 RFC 的缺陷），加两项端点前提为 YES，要求登记忠实于真实程序为 OPEN（归 IV）。SD 2.0 的裁决不变。见 [`hs-domain-iv-a-v1.md`](hs-domain-iv-a-v1.md)。

<!-- entry limitations-scope 4056 -->
- **S₂ + H₁ 的 SD 2.1 结论（HSD-IV-A）**：结论有条件，并且只属于 S₂-决定与 H₁-生成的历史限定域。`Made_in_turn` 与 `Used_as_filed` 是端点内部的事实，线路推不出它们，与真实程序行为的对应由 IV 负责，未证明。`Used_as_filed` 只约束已登记的使用，不保证所有字节都被使用。HSD-III-B 第三部分的 S₀、S₁ NO 没有迁到 SD 2.1。见 [`hs-domain-iv-a-v1.md`](hs-domain-iv-a-v1.md)。

<!-- entry roadmap-done 2667 -->
| HSD-IV-A：S₂ + H₁ 迁到 SD 2.1（评审通过） | 线路部分沿用 SD 2.0 的 YES；SD 2.1 失步 ⇔ Astray；`Counted_alike` 可以推出；加上 `Made_in_turn`、`Used_as_filed` 后无 SD 2.1 失步且新旧一致；连接投影决定不了判定；前提非空 | [`hs-domain-iv-a-v1.md`](hs-domain-iv-a-v1.md) |

<!-- entry results-proved 2061 -->
### S₂ + H₁ 在 SD 2.1 下有条件地无失步：`HSDSd21.s21_safe`、`HSDSd21.s21_need`、`HSDSd21.s21_fine`

一条 HF 运行，满足决定时判定的 S₂ 与约束生成文本的 H₁（历史限定域），并且服务器的来源登记、客户端的使用登记都正确，就没有 SD 2.1 失步。在同一条线路执行上，保留另一项时来源登记错或使用登记错都会产生 SD 2.1 失步；两者一起错开、彼此一致时又没有失步。

<!-- entry theorems-lines 3933 -->
### `theories/HSDSd21.v`

`stray_astray`、`xrun_of`、`s21_rest`、`s21_is`、`s21_counted`、`s21_safe`、`z_run`、`z_zrule`、`z_ready`、`z_filed`、`z_begun`、`zt_run`、`zt_conn`、`zt_takes`、`zt_octet`、`z_gens`、`zt_turn`、`zt_filed`、`zt_astray`、`z_h1`、`zt_is`、`s21_fine`、`s21_need`、`s21_cells`、`s21_both_off`、`s21_agree`。

