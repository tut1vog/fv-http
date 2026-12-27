# SD-II-R 第四轮：候选修正

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

**条件。**
- 输入是 #755 的评审（R75 裁决）和用户对 `idle_crosses`、`ILSem` 的两项正式裁决（2026-12-27）。
- 本轮集中修正候选，不启动新的理论分支，HCC 不冻结，工作集合不冻结，不恢复 DCore v0.3 的开发。DCore v0.3（冻结提交 `1915812dfedd118acce46729529300ff8c9f02be`）仍是比较基线。
- 源码是 `theories/RHop4.v`、`theories/RHop4Ex.v`、`theories/RResolve.v`，全部定理在全局上下文下闭合。登记是 `evidence/sd-ii-r/r4.json`，检查脚本是 `scripts/check-sd-ii-r4.py`。

## 0. 五个问题

1. **本轮使统一的安全定义向前推进了什么？** 有三点。
   - 解释域固定为一份核心通信观察 `RHop4.cview`，调用者不能再缩小解释域。缺少必要观察时只能得到 Gap，不能得到 Safe（`RHop4.core_safe_full`）。
   - 回传记录改为逐条登记响应实例，并允许代理合法省略自己要求生成的 100（F169）。
   - 区分了响应的因果来源与它对待决请求的终止作用：连接级 408 可以终止客户端的在途请求（`RResolve.HCCIR`，R-III-7）。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** 三个误判与一个漏判。
   - 误判一：代理自行加 `Expect: 100-continue` 后省略 100，现在判为 Safe（`RHop4Ex.t_own_100`）。
   - 误判二：空闲 408 与在途请求的竞态，现在判为 Safe（`RResolve.idle_safe`）。
   - 误判三：转发记录缺失被判为违反，#755 已修正（F164）。
   - 漏判：解释粒度不足的情形，现在判为 Gap（`RHop4Ex.t_coarse`）。
   - 悬空引用的记录判为观察不良构（F166）。
3. **本轮新增或保留了哪些严格历史解释？** 没有新增严格对应。六项严格对应保持第三轮的状态：局部事件谓词层面保持，到统一裁决还有表示义务（R-III-9）。PH-54 第一次有了具体见证（`RHop4Ex.ph54_c`），属于定义层面。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** 还不具备冻结条件（第 7 节，R100），有四项：
   - 408 例外尚未并入两跳候选；
   - 核心观察的响应一侧只有状态码；
   - 字段只比较名称；
   - 严格对应的表示义务尚未完成。
5. **下一轮是否可以进入下一个阶段？** 可以进入候选整合轮：把 `RResolve` 并入 `RHop4`，再补响应观察。是否冻结由评审决定。

## 1. F166：代理记录的引用必须有效

`RHop4` 保持第三轮的结构：四种裁决与 `RHop3` 同形（`RHop4.Safe4` 等），两两互斥（`RHop4.verdicts4_disjoint`），单连接是特例（`RHop4.single4_verdicts`，安全还要求解释完整）。

`RHop4.WF4` 新增引用检查：`fq` 引用的客户端连接、客户端请求和上游请求必须存在；`fo` 引用的上游请求必须存在；同一上游请求不能同时登记为代理自己发起和转发自客户端；`fr`、`fl`、`pexp`、`ust` 的引用也必须存在，`ust` 是函数。这些检查只在相关写方已知时进行；写方未知时观察不完整，最多是 Gap。

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| `fq` 指向不存在的客户端连接 | `RHop4Ex.t_dangle_conn`（`RHop4.fq_dangling_conn`） | Ill |
| `fq` 指向不存在的客户端请求 | `RHop4Ex.t_dangle_req`（`RHop4.fq_dangling_req`） | Ill |
| `fo` 登记不存在的上游请求 | `RHop4Ex.t_dangle_fo`（`RHop4.fo_dangling`） | Ill |
| 同一上游请求既是代理自己发起，又是转发 | `RHop4Ex.t_fo_fq`（`RHop4.fo_and_fq`） | Ill |

`RHop4.fq_dangling_up` 处理上游一侧。这与是否允许共享上游获取无关：共享获取仍然安全（`RHop4Ex.t_shared4`）。

## 2. F169、R87–R91：逐实例回传

`fr` 的条目是 $((c,i), m, (k, n))$：代理把它为上游请求 $k$ 取得的第 $n$ 条响应，写成客户端连接 $c$ 上请求 $i$ 的第 $m$ 条响应。`RHop4.Cons4` 用下面五项取代第三轮的条数相等：

- 不合并：同一客户端响应只有一个来源（`RHop4.relay_merge`）；
- 不重复：同一上游实例不写成同一事务的两条响应；
- 保序：同一事务的回传按上游实例的顺序；
- 不静默丢弃：回传了 $k$ 的事务，必须取得 $k$ 的每一条上游响应；例外只有一种：代理自己要求生成了这条响应（`pexp`），且它是 100（`RHop4.relay_drop`）。这一项只在回传记录声明完整（`frc = true`，F170）且事务已经结束（`RHop4.Ended`，F171）时判断；
- 只沿转发关系回传（`fqc = true` 时）、回传与本地作答互斥、回传来源被源站处理过（`RHop3.Proc`）。

状态码是代理自己的记录 `ust`。未知的状态码是证据缺失：要判断是否合法省略，需要知道被省略实例的状态码，这一项属于 `RHop4.Complete4`。

| 上游响应 | 下游处理 | 见证 | 裁决 |
| --- | --- | --- | --- |
| 100、200 | 转发 100、200 | `RHop4Ex.t_relay_100` | Safe |
| 代理自己要求的 100、200 | 合法省略 100，转发 200 | `RHop4Ex.t_own_100` | Safe |
| 100、200 | 合并为一条 | `RHop4Ex.t_merge` | Viol |
| 100、200 | 最终响应归给下一事务 | `RHop4Ex.t_next` | Viol |
| 来源记录缺失 | 无法确定对应 | `RHop4Ex.t_src_missing` | Gap |
| 代理没有要求的 100 | 省略 | `RHop4Ex.t_omit_not_own` | Viol |
| 100、200，代理要求了 100 | 已取得 200，尚未回传（执行前缀） | `RHop4Ex.t_pending` | Safe；后续完成即 `t_relay_100` |
| 100、200，代理要求了 100 | 代理已结束该事务（`fe`），200 没有回传 | `RHop4Ex.t_omit_final` | Viol |

RFC 9110 §15.2：“A proxy MUST forward 1xx responses unless the proxy itself requested the generation of the 1xx response. For example, if a proxy adds an "Expect: 100-continue" header field when it forwards a request, then it need not forward the corresponding 100 (Continue) response(s).” 见证在 HTTP/1.1 上，状态码与 `pexp` 都在观察中，不再依赖外部解释。第三轮的 `RHop3Ex.t_drop_1xx` 在新候选上对应 `t_own_100`。PH-40 要求的临时响应生命周期仍保留：省略只限代理自己要求的 100，最终响应不能省略。

**F170：回传记录不完整。**

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| 完整记录确认非法省略 | `RHop4Ex.t_omit_not_own`、`RHop4Ex.t_omit_final` | Viol |
| 不完整记录缺少某条回传（100 已回传但没有登记） | `RHop4Ex.t_partial_relay` | Gap |
| 不完整记录已经确认两个实例合并 | `RHop4Ex.t_merge_partial` | Viol |
| 不完整记录已经确认响应错配 | `RHop4Ex.t_next_partial` | Viol |
| 正常完整回传 | `RHop4Ex.t_relay_100` | Safe |

**F171：事务终止的依据。** `RHop4.Ended`：只有下面三种情形之一成立时，事务才不能再收到尚未回传的上游响应。
- 同一上游请求的更晚实例已经回传给它，代理跳过了这一条；
- 代理登记了它结束了该事务（`fe`：关闭客户端连接或放弃交换）；
- 代理已在该客户端连接上为更晚的请求写出了响应，即已经转向下一事务。

此前尚未回传的上游响应是正常执行前缀（`RHop4Ex.t_pending`）。`fe` 是代理自己的处理步骤，真实性由 IV 证明。

**端到端保证。** `RHop4.e2e4` 与 `RHop4.e2e4_proc` 是第三轮 `e2e3`、`e2e3_proc` 的逐实例形式：客户端的第 $m$ 条响应对应上游请求 $k$ 的第 $n$ 条响应。仍然只到位置对应，内容来源依赖 `fr` 的真实性（R-III-8）。

## 3. R82–R86：固定的核心通信观察

| 评审的观察对象 | 本轮的表示 | 比较方式 |
| --- | --- | --- |
| 消息身份 | 各方的消息区间与不完整读取（`iobs`，不变） | 区间 |
| 请求方法 | `cm` | 相等 |
| 请求目标 | `ct`：组件实际选定的目标身份，本轮是一个不透明的值 | 相等 |
| 消息字段 | `cf`：组件看到的字段名称，按顺序 | 单连接上相等；代理一跳上去掉逐跳与分帧字段、`Via`、`Expect` 后相等 |
| 消息角色 | `cr`：内容相对消息起点的开始位置 | 单连接上相等；代理一跳不比较 |
| 响应实例 | 区间、顺序、归属（`ig`、`ic`），状态码 `ust` | 逐实例（第 2 节） |
| 事务关联 | `fq`、`fo`、`fr`、`fl`、`pexp` | `Cons4` |

每个分量都是可选的。比较只在两边都有记录时进行（`RHop4.agree`）；`RHop4.cfull` 要求四个分量都有记录，`Complete4` 要求每一跳读写双方的解释都完整。所以解释粒度不足时只能是 Gap：

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| 读方没有记录目标选择（第三轮 `RHop3Ex.coarse_safe` 判为 Safe） | `RHop4Ex.t_coarse` | Gap，不是 Safe |
| PH-13：缓存取第一个 Host，源站取最后一个 | `RHop4Ex.ph13_c` | Viol |
| PH-54：Varnish 取 Host 字段，NGINX 取绝对形式目标中的主机 | `RHop4Ex.ph54_c` | Viol |
| 两方选定同一目标 | `RHop4Ex.n_target_c` | Safe |

`RHop4.core_safe_full`：`CSafe` 推出每一跳的解释都完整。

**F174：这个结论的准确范围。** 它说明安全裁决要求固定观察结构中的所有必需分量都已提供，调用者不能再省略分量得到安全结论。它**没有**说明这些分量的语义表达能力足够。例如：字段名称存在而没有字段值；内容起点存在而没有内容；目标身份存在而遗漏 scheme 或 query；分量都已填写，记录却没有反映组件实际采用的解释。所以不能宣称已经排除所有因解释粒度不足导致的漏判，R-III-1 记为 PARTIAL。

**F173：目标身份。** 报告初稿把 `ct` 写成“权威部分与路径”，这会退回 #668 之前的目标身份：`http://a/x` 与 `https://a/x` 的权威部分与路径相同，资源身份却不同，查询部分也影响身份。本轮的 `ct` 只是不透明的值，内容没有固定。SD-II-R-V 将它改为 $(Scheme, Authority, Path, Query)$，复用 HF 的 `ident_of`，并保留普通 OPTIONS、身份可确定性与合规性分离的已有成果（R-IV-9）。

**与 `req_sim` 的关系。** 单连接上 `cf` 只比较名称，字段值的比较留给 HS-V 的限定实例 `SpRun.req_sim`。用户裁决 `req_sim` 只批准用于 HS-V 的执行域：`sq` 压缩所有连续 SP，不保留它们是否来自 obs-fold（`SNField.quote_missed`）。核心观察中字段值的比较方式是 R-IV-3。

## 4. R-III-7：连接级 408 终止在途请求

`RResolve.HCCIR`：`HCCI`；或者客户端的最后一条记录满足 `RResolve.Resolves0`，去掉这条记录后 `HCCI` 成立，并且这条响应的状态码已知为 408。`Resolves0` 写出评审的条件：

- (a) 服务器没有读取、也没有正在读取该请求（`RResolve.resolves_unread`）；
- (b) 服务器已经决定结束连接（`rend`，在 HF 中是 `Idled` 之后的 `Halted` 与 `WLast`；不要求 FIN 已到达），没有终止决定时不适用例外（`RResolve.resolves_ended`）；这条响应是服务器写出的最后一条、客户端取得的最后一条；
- (c) 客户端取得的正是这条实例；
- (d) 状态码是 408：`RResolve.StatOK` 要求没有登记其他状态码，`HCCIR` 还要求 408 已知；
- (e) 请求是服务器没有读取的第一个、客户端已写出的请求，此前没有为它取得其他响应；**此前的每个请求都已得到回答，客户端取得了它们的全部响应**（F172，流水线保护）；
- (f) 服务器的记录仍是连接级（`None`），只把客户端的终止作用单列。

状态码记录必须是函数，否则观察不良构（`RResolve.WFR`）。状态未知、其他条件满足时，例外可能成立但无法确认，判为缺口：`RResolve.HCCIRw` 是不要求 408 已知的形式，`RGap` 用它判断。四种裁决两两互斥（`RResolve.rverdicts_disjoint`）。

这样区分了两种关系：响应为哪个请求生成，即服务器的 `ig`；它终止了哪个待决请求，即客户端的最后一条 `ic`。

| 执行 | 见证 | 裁决 |
| --- | --- | --- |
| `idle_crosses`、`idle_shut`：完整读取空闲 408 并终止 | `RResolve.idle_safe`（同时证明旧候选判为 `¬HCCI`） | Safe |
| 状态确认是普通 200 | `RResolve.v_200` | Viol |
| 状态缺失 | `RResolve.g_status` | Gap |
| 同一区间登记了相互矛盾的状态 | `RResolve.i_status` | Ill |
| 同样的记录，服务器没有终止决定 | `RResolve.v_not_ended` | Viol |
| 流水线：第一个请求已回答，408 终止第二个 | `RResolve.n_pipe` | Safe |
| 流水线：第一个请求仍待回答，408 被归给第二个 | `RResolve.v_pipe` | Viol |
| HS274：丢弃 408 的头部，把剩余字节当作响应 | `RResolve.v_lax` | Viol |
| 408 的区间与客户端取得的区间不一致 | `RResolve.v_span` | Viol |
| 服务器已读取请求，却写出连接级响应 | `RResolve.v_read` | Viol |
| 已知的跨请求响应错配 | `RResolve.hccir_no_conn`、`RResolve.rviol_of_iviol`（没有连接级响应时裁决不变，例如 `RHccIEx.v_merged`） | Viol |

**抽象对照与正式投影。** `idle_safe` 等使用抽象区间 `(0,3)`，只检验观察形状。观察不包含传输层关闭，所以 `idle_crosses`（`WLast`、`EOpen`）与 `idle_shut`（`WShut`、`EFin`）投影到同一观察时裁决相同；把 HF 运行本身投影到正式观察，是 HS-V 的工作。

**范围。** 这是单连接候选。并入 `RHop4` 的逐跳一致是下一轮的第一项工作（R-IV-1）。HS-V 对旧候选的判定不变：`∀e. Compliant(e) ⇒ HCCI_current(α(e))` 在联合反例完成后判为 NO，注明是候选误判。修正后的候选重新评价。

## 5. R92–R98：正常行为与工作集合

**正常代理行为（R92–R95）。**

| 行为 | 第四轮见证 | 裁决 |
| --- | --- | --- |
| 正常转发与回传，含 100 | `RHop4Ex.t_relay_100` | Safe |
| 本地响应 | `RHop4Ex.t_local4` | Safe |
| 共享一次上游获取 | `RHop4Ex.t_shared4` | Safe |
| 重试 | `RHop4Ex.t_retry4` | Safe |
| 代理自己要求的 100 被省略 | `RHop4Ex.t_own_100` | Safe |
| 空闲 408 竞态 | `RResolve.idle_safe` | Safe |

重新验证与部分转发后的提前作答沿用第三轮的见证（`RHop3Ex.t_reval`、`RHop3Ex.t_early_fwd`），本轮没有在 `RHop4` 上重做（R-IV-5）。

**已确认的异常对照**：第 1、2、4 节的 Viol 行。

**工作集合（R96–R98）。** 相对第三轮第 6 节，只有三处变化：

| 单元 | 变化 |
| --- | --- |
| PH-13 | 在固定核心观察上有见证（`RHop4Ex.ph13_c`），不再依赖调用者选择解释域 |
| PH-54 | 第一次有具体见证（`RHop4Ex.ph54_c`），定义层面：Varnish 与 NGINX 选定的目标身份不同，HTTP 规定绝对形式优先（RFC 9112 §3.2.2） |
| PH-40 | 临时响应的生命周期保留在逐实例回传中：最终响应不能省略（`RHop4Ex.t_omit_final`） |

三种口径变为：通用事件形状 15 项；单元的具体观察见证 8 项（加入 PH-54）；严格对应 6 项，限局部事件谓词层面。两者都没有的单元不再存在。

## 6. R99：给 HS 与 IV 的接口

**HS：`StrictAttrib` 能帮 `HCCI` 解决哪些义务。**

| `HCCI` 的义务 | `StrictAttrib` 的作用 |
| --- | --- |
| `LRespI` 的请求编号对应 | 只在服务器的第 $i$ 组响应确实为请求 $i$ 生成时才有帮助：需要 `RequestAttrib`，即没有 `Idled`、没有拒绝。`idle_crosses` 上 `StrictAttrib` 成立而 `RequestAttrib` 不成立，正是 R-III-7 的情形，现由 `RResolve.HCCIR` 处理 |
| `LRespI` 的实例区间、顺序、前缀、取完 | 不提供。需要实例区间的证据，`SOResp.InstAttribRV` 最接近 |
| 响应内容的对应（`SentAs`） | `HCCI` 不要求，`StrictAttrib` 额外提供。它对应两跳上的 R-III-8：客户端取得的内容确实是写出的响应 |
| `ILAlign`、`ILSem` | 无关，由 `HFConn.conn_requests` 与 `HSJoint.conn_span_match` 提供，解释策略见 `hs-v-rulings.md`（`request` 与 `SpRun.req_sim`，限 HS-V） |

所以 HS-V 的响应方向建议：`InstAttribRV`（区间）加 `RequestAttrib`（来源）推出 `LRespI`；`Idled` 的情形对应 `RResolve.Resolves`；`StrictAttrib` 作为内容对应保留，不作为 `LRespI` 的来源。

**IV：`fq`、`fr` 的含义（IV-X-A 线程提供的约束已并入）。**

- `fr` 改为逐实例：$((c,i), m, (k, n))$。IV 需要证明，写客户端第 $m$ 条响应的那一步，其数据来源是 $k$ 的第 $n$ 条上游响应。`pexp` 是代理自己加上 `Expect` 的步骤，`ust` 是代理解析出的上游状态码。
- **同一观察进度。** 写方记录与 `fq` 必须来自同一观察进度；`fqc = true` 的含义是相对于该进度完整。按不同进度截取，会让形式化层面出现只由截取造成的冲突：`fq` 指向不存在的上游值，现在判为 Ill；或者上游请求缺少来源。IV-X-A 的 `HapFwdC.cut_together` 刻画了这一点。
- **三个概念分开。** 写方记录 `iw` 中的区间是消息完整写出时的预定区间（`place`），不表示这些字节都已发出；哪些消息进入写方记录，由已被内核接受字节的消息个数（`by_kernel`）决定；已发出的字节是 `b_sent`。最后一个已开始的消息可以是部分的。`RHop4` 的写方记录沿用这一约定：`ip` 表示读方的不完整读取，写方一侧没有“部分写出”的表示（R-IV-6）。
- IV 只在前提 IV-O390 下支持 `fqc = true`、`fo = []`。重复转发（`HapFwdRules.again_twice`）与共享获取是不同的情形，两者在 `RHop4` 上都允许（`t_retry4`、`t_shared4`）。

## 7. R100：是否具备冻结条件

**不具备。** 理由与下一轮的工作：

| 编号 | 尚缺 |
| --- | --- |
| R-IV-1 | `RResolve` 的 408 例外只在单连接上，没有并入 `RHop4` 的逐跳一致 |
| R-IV-2 | 核心观察的响应一侧只有状态码，没有响应字段与内容角色 |
| R-IV-3 | 字段只比较名称；字段值的比较方式（含连续空格的来源）未定，`SpRun.req_sim` 只批准用于 HS-V |
| R-III-9 | 六项严格对应到统一裁决的表示义务 |
| R-III-8 | 端到端保证只到位置对应，内容来源依赖 IV |

建议：下一轮做候选整合，处理 R-IV-1 到 R-IV-3。整合后再判断冻结条件。HCC 仍是最值得投入的候选：本轮的三个误判与一个漏判都在不改变候选结构（逐跳一致加转发关联、四种裁决）的前提下得到了修正。

## 8. 限制

| 编号 | 内容 |
| --- | --- |
| R-IV-1 | 408 例外只在单连接候选 `RResolve.HCCIR` 上，未并入两跳 |
| R-IV-2 | 核心观察的响应一侧只有状态码 |
| R-IV-3 | 字段只比较名称，字段值的比较方式未定 |
| R-IV-4 | 代理一跳上允许改变的字段名单是事先固定的（逐跳、分帧、`Via`、`Expect`），没有按 `Connection` 选项动态扩展 |
| R-IV-5 | 重新验证与部分转发后的提前作答没有在 `RHop4` 上重做见证 |
| R-IV-6 | 写方一侧没有部分写出的表示（IV-X-A 的 `place` 与 `b_sent` 之分） |
| R-IV-7 | HTTP/1.0 客户端的 1xx 省略没有建模，只处理代理自己要求的 100 |
| R-IV-8 | `pexp`、`ust`、`fe` 的真实性需要 IV 证明 |
| R-IV-9 | 目标身份 `ct` 本轮是不透明的值，没有固定为 $(Scheme, Authority, Path, Query)$（F173，下一轮） |
| R-III-1 | 解释粒度：安全裁决要求必需分量都已提供，但分量的语义充分性未验证（F174），记为 PARTIAL |

**编号说明。** 用户将连接级 408 的误判登记为 R-III-7。第三轮报告中原来的 R-III-7（严格对应的表示义务）改记为 R-III-9，内容不变；本轮第 4 节修正 R-III-7，状态记为 PARTIAL（只在单连接上）。

## 9. #758 评审整改（F170–F174）

| 编号 | 整改 | 位置 |
| --- | --- | --- |
| F170 | 不静默丢弃以 `frc = true` 为前提，`relay_drop` 加上同一前提；部分回传记录缺失判为 Gap（`t_partial_relay`），已确认的合并与错配仍是 Viol（`t_merge_partial`、`t_next_partial`） | 第 2 节 |
| F171 | 事务终止依据 `RHop4.Ended` 与代理记录 `fe`；执行前缀 `t_pending` 判为 Safe，`t_omit_final` 改为代理已结束事务的情形 | 第 2 节 |
| F172 | `Resolves0` 加上终止决定 `rend`、此前请求已完成、状态码唯一；状态缺失判为 Gap，状态矛盾判为 Ill；流水线对照 `n_pipe`、`v_pipe`；标明抽象对照与正式投影之分 | 第 4 节 |
| F173 | 收入下一轮（R-IV-9）；报告中 `ct` 的描述改为不透明的值 | 第 3 节 |
| F174 | `core_safe_full` 的结论收紧为必需分量都已提供，R-III-1 记为 PARTIAL | 第 3 节 |
