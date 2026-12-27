# SD-II-R 第五轮：统一候选整合与冻结审查

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 #758 的评审（R100 裁决）进行，范围是 R101–R130，以及 #762 评审的 SD-II-R-FINAL（F176–F181，见第 SD-II-R-FINAL 节）。登记在 `evidence/sd-ii-r/r5.json`，由 `scripts/check-sd-ii-r5.py` 检查。冻结基线锚点仍是 `1915812dfedd118acce46729529300ff8c9f02be`。不开展一般多跳理论、可判定性、最小性或新的评价体系。

## 五个问题

1. **本轮使统一的安全定义向前推进了什么？** 第四轮的三块（两跳候选、单连接上的 408 例外、核心观察）合成一个候选，并在 SD-II-R-FINAL 中收为唯一的正式入口 `HCCv1`：`HCCv1.Observation`、`HCCv1.WF`、`HCCv1.Complete`、`HCCv1.Consistent` 与 `HCCv1.Safe`、`HCCv1.Viol`、`HCCv1.Gap`、`HCCv1.Ill`，视图、方法与终止的提取都已固定。`RHop5` 把 408 例外与终止决定并入逐跳判断，回传来源是 `Proc ∨ ConnInst`；`RResp5` 给出响应观察；`RField5` 用 SD-II-N 的字段比较与 HF 的端到端关系替换只比名字的字段分量和固定的逐跳名单；`RCore5` 把目标身份固定为 HF 的 origin、路径与查询。每一层只增加条件，第四轮的裁决作为特例保留（`RHop5.lift_verdicts`、`RResp5.viol5_violv`、`RResp5.bare_cons`）。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** 上游对空闲连接的 408 可以终止代理的在途事务而不要求源站读过请求（`RHop5Ex.t_up408`），普通响应仍要求 `Proc`（`RHop5Ex.v_up_plain`）；两行 Accept 的合法合并不误判，引号内空格被压缩能识别（`RField5.combine_same`、`RField5.quote_differs`）；`http` 与 `https` 是不同目标（`RCore5.scheme_kept`）；提前响应是安全的，把请求余下部分当新请求读是违反（`RPrefix5.early_ok`、`RPrefix5.early_desync`）。SD-II-R-FINAL 又解决了四处：同一组件对同一响应只能记一个状态码，组件之间不一致是违反（F176，`HCCv1.StatWF`）；请求内容起点恢复为视图分量，PH-24 的消息角色冲突重新可判（F177）；代理自己加上 `Expect: 100-continue` 并省略 100 是安全的，而且只在代理自己作出这一决定时才被允许（F178，`HCCv1.ExpectTie`、`HCCv1Ex.n_own100`、`HCCv1Ex.v_expect_unowned`）；目标身份无法确定时不算完整（F179，`HCCv1Ex.g_target`）。
3. **本轮新增或保留了哪些严格历史解释？** 六项严格对应保持在事件谓词层面。其中三项（PH-01、PH-09、PH-23）从 SD-II-L 的历史事件表示（`H1Joint.jexec` 上的 `SLHist.StartInside`、`SLHist.TwoInOne`）推到了第五轮的联合判定，并在 `HCCv1` 上重新证明（`HCCv1.ph23`、`HCCv1.ph01`），有 `HCCv1` 上的非空实例（`HCCv1Ex.v_ph23`、`HCCv1Ex.v_ph01`）。PH-09 复用 PH-23 的谓词。F-026 的端到端后果引用第三轮的 `RHop3Ex.t_f026`（`RHist5.ph23_consequence`），不是第五轮的新结果。本轮没有新增严格的非边界历史对应。统计见第 F181 节。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** 没有。R101–R130 与 F175 已完成；#762 评审列为阻塞冻结的 F176、F177、F178、F180 已完成，F179、F181 也已完成。剩下的限制都已明确登记，属于适用范围、IV 的观察真实性或历史证据不足；评审已把它们裁定为不阻塞冻结（第 R130 节与冻结清单）。
5. **下一轮是否可以进入下一个阶段？** 可以。用户在最终验收中批准冻结 HCC v1（入口 `HCCv1`），SD-II-R 闭合（见第“冻结裁决”节）。HS 与 IV 接入 HCC v1；SD-II 的下一阶段是 SD-II-S，在冻结的 HCC v1 上验证历史解释能力。

**每增加一项通信观察，都要说明它如何帮助辨别参与组件之间的消息身份、协议解释或事务归属冲突**（评审第七节）。不把 HCC 扩成一般的 HTTP 正确性规约。

## 计划

| 编号 | 任务 | 状态 |
| --- | --- | --- |
| R101–R105 | F170–F174（#758 上完成；F173 在本轮） | F170–F172、F174 完成；F173 见下 |
| R106–R110 | 408 例外、终止决定与逐实例归属并入统一候选：区分 `GeneratedFor`、`Resolves`、`RelayedFrom`；上游连接级 408 没有 `Proc` 时仍可终止代理的在途事务，同步检查 `Cons4` 的 `Proc` 与 `e2e4_proc` 的范围 | 候选与首批对照完成，见下 |
| R111–R115 | 响应观察：实例身份与区间、状态码、关联请求方法、内容角色与边界、安全相关字段、终止状态、回传来源；优先 PH-39、PH-40、HS274、`idle_crosses` | 完成；PH-39、HS274、`idle_crosses` 的见证在 `HCCv1Ex` 上（见 SD-II-R-FINAL 节） |
| R116–R120 | 目标身份、字段值、内容与 Trailer：复用 SD-II-N；多行字段合法合并不误判，引号内空格被压缩能识别；逐跳字段名单改由 HF 转发关系给出 | 完成（目标身份见 R116 节，字段、内容与 Trailer 见 R117–R120 节） |
| R121–R124 | 执行前缀、提前响应、共享获取、重试与重新验证 | 完成，见下 |
| R125–R127 | 工作集合复核；PH-23 从已审查的历史事件表示推到统一违反裁决，并分开请求边界事实与 F-026 端到端后果 | 完成，见下 |
| R128–R129 | HS、IV 可直接引用的正式接口 | 完成，见下 |
| R130 | 冻结条件审查 | 完成：具备冻结条件，入口为 `HCCv1`，见 R130 节与冻结清单 |
| F176–F181 | #762 评审：状态码绑定、消息角色、代理自加 Expect、目标不可确定、单一正式入口、历史统计校准 | 完成，见 SD-II-R-FINAL 节 |

## R116（F173）：目标身份

`theories/RCore5.v`：目标观察 `RCore5.tview` 取 SD-II-N 的结果，分两部分：
- 类别 `SNTarget.tclass_of`：可构造身份、没有权威部分、范围外（CONNECT、权威形式、星号形式、面向整个服务器的 OPTIONS；普通 OPTIONS 在范围内）；
- 身份 `SNTarget.hident`：`HFOrigin.ident_of` 给出的 origin（scheme、host、port）、规范化路径与规范化查询。

类别不是 HTTP/1.1 合规性，`SNTarget.Compliant` 仍然分开。核心观察 `RCore5.cview5` 用它替换不透明的目标值，比较方式是 `RCore5.cok5`。

| 情形 | 定理 | 结论 |
| --- | --- | --- |
| `http://a/x` 与 `https://a/x`（#668） | `RCore5.scheme_kept` | 不同目标 |
| `/x?a` 与 `/x?b` | `RCore5.query_kept` | 不同目标 |
| `http://a/x` 与 `/x` 加 `Host: a` | `RCore5.forms_agree` | 同一目标 |
| `Host: a` 与 `Host: b`（PH-13） | `RCore5.host_choice` | 不同目标 |
| 目标观察不同 | `RCore5.target_conflict` | 不满足 `cok5` |

它帮助辨别的是**协议解释冲突**：两个组件对同一消息选定了不同的资源身份。资源映射与缓存键（B 类）仍不在范围内。

## R106–R110：408 例外并入统一候选

`theories/RHop5.v`：`RHop5.hop5` 在 `hop4` 上为每一跳加上终止决定与状态码记录。三种关系分开：

| 关系 | 表示 |
| --- | --- |
| `GeneratedFor`：响应为哪个请求生成 | 读方自己的 `ig`（`Some k`，或连接级的 `None`） |
| `Resolves`：响应终止了哪个待决请求 | 每一跳的 `RResolve.Resolves0`，带该跳的终止决定与状态码 |
| `RelayedFrom`：代理把哪个上游实例写成了客户端响应 | `fr` |

- 一致性条件是 `RHop5.Cons5`：每一跳按 `RHop5.HCCIxR` 判断：`HCCIx`，或者 `RResolve` 的例外加上该跳的其他组件。
- 回传的来源保证（`RHop5.relay_source`）：普通上游响应仍要求 `Proc`；只有连接级的上游实例（`RHop5.ConnInst`）免去这一要求。在按 `HCCIxR` 判断的一跳上，这种实例只能是起终止作用的 408。
- 完整性要求每条连接级响应的状态码已知（`RHop5.Complete5`），所以完整的观察上，例外需要已知的 408（`RHop5.complete_408`）。
- 第四轮是没有终止数据的特例：没有连接级响应时，四种裁决与 `RHop4` 一致（`RHop5.lift_verdicts`）。

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| 源站对空闲上游连接写出自己的 408，终止了代理的上游请求（源站从未读取），代理回传给客户端 | `RHop5Ex.t_up408` | Safe |
| 同样的回传，来自源站从未读取的请求的普通响应 | `RHop5Ex.v_up_plain` | Viol（仍要求 `Proc`） |
| 第四轮的正常回传 | `RHop5Ex.lift_relay_100` | Safe |
| 第四轮的合并 | `RHop5Ex.lift_merge` | Viol |

它帮助辨别的是**事务归属冲突**：一个响应只有在为某个请求生成、或者按协议终止某个待决请求时，才能归给这个请求。

连接级实例只能是起终止作用的响应：一条连接上一个响应区间只生成一次，所以一致的写方不会把连接级响应记作某个请求的响应（`RHop5.conn_unrecorded`）；回传可用的连接级上游实例只能是按例外终止待决请求的那条响应，它的已知状态码是 408（`RHop5.conn_inst_resolves`，R-V-6）。

尚未完成：`e2e4_proc` 的对应形式。

### F175：此前请求必须已取得最终响应（#758 复审）

`RResolve.Resolves0` 原来只要求此前每个请求至少有一条响应，并且客户端取得了全部响应。但有响应不等于有最终响应：只取得 100 的请求仍在等待最终响应，RFC 9112 §9.2 要求把响应关联到第一个尚未收到最终响应的请求。修正如下：

- 例外的弱形式（判断违反时用）要求 `RResolve.FinalOK`：此前每个请求的最后一条响应如果状态已知，就必须是最终响应（不小于 200）。
- 例外的强形式（判断安全时用）要求 `RResolve.FinalKnown`：这些状态都已知。
- 两跳候选中，逐跳判断 `RHop5.HCCIxR` 带上 `FinalOK`；完整性 `RHop5.Complete5` 要求在例外适用之处这些状态都已知，所以完整的观察上最终性已知（`RHop5.complete_final`）。

| 此前请求的响应 | 408 归给下一个请求 | 对照 |
| --- | --- | --- |
| 已完整取得 200 | Safe | `RResolve.n_pipe`（状态记录现在包含此前的 200） |
| 已完整取得 100、200 | Safe | `RResolve.n_pipe_100` |
| 只取得 100 | 例外不适用，Viol | `RResolve.v_pipe_100` |
| 没有取得任何响应 | 例外不适用，Viol | `RResolve.v_pipe` |
| 已取得响应，最终性未知 | Gap | `RResolve.g_pipe_final` |

这些是一般观察上的抽象对照。HF 可达的观察上这一反例是否可达，没有在这里证明。

## R111–R115：响应观察

`theories/RResp5.v`：`RResp5.rhop` 在 `hop5` 上为每条连接加两组响应视图，一组是响应方对自己写出的响应的记录，一组是请求方对自己记下的响应的记录。七项要求的落点：

| 要求 | 表示 |
| --- | --- |
| 实例身份与区间 | 不变：`ig`、`ic` 的区间与归属 |
| 状态码 | 视图的 `rs` |
| 关联请求方法 | 视图的 `rmeth`，并在 `RResp5.ConnWF` 中与组件自己的请求视图绑定 |
| 内容角色与边界 | `rrole`（中间或最终响应）、`rbnd`（无内容、长度、分块、读到关闭） |
| 安全相关字段 | 同一连接上五项都必须一致（`RResp5.Agree`）；回传保留 `rs`、`rrole`、`rmeth`（`RResp5.RelayV`） |
| 终止状态 | `rclose`：组件认为这条响应之后连接结束 |
| 回传来源 | 不变：`fr`，以及第五轮的 `Proc ∨ ConnInst` |

具体的视图是 `RResp5.rview`。每个字段说明了它帮助发现哪类冲突：

- `rs` 与 `rrole` 对应**事务归属**：哪条响应结束哪个请求，包括 `RResolve` 的 408 与 PH-23、PH-40、HS274 的 100。
- `rmeth` 对应**协议解释**：对 HEAD 的响应没有内容，不论长度字段怎么写。
- `rbnd` 对应**消息身份**：PH-40 的前端把 100 当作读到关闭为止。
- `rclose` 对应**终止状态**：`RResolve` 的终止决定，以及 `idle_crosses`。

`rbnd` 与 `rclose` 是逐跳的成帧信息，回传时可以改变。这一层不是响应的一般正确性规范，只记录上面四类冲突需要的部分。

视图层只增加条件。第五轮的违反仍是违反（`RResp5.viol5_violv`），安全的观察对第五轮也安全（`RResp5.safev_safe5`）。没有记录视图时，四种裁决的约束部分与第五轮相同（`RResp5.bare_cons`、`RResp5.bare_wf`）；但只要有响应，就不完整（`RResp5.bare_not_complete`）。

下面的对照都建立在第四轮的正常回传（100 与 200）上。这次回传在区间与归属上是安全的（`RHop5Ex.lift_relay_100`）。

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| 各组件的视图一致且已知 | `RResp5Ex.s_views` | Safe |
| 没有记录视图 | `RResp5Ex.g_bare` | Gap |
| 代理把源站写出的无内容 100 当作读到关闭为止（PH-40 的解释），区间恰好一致 | `RResp5Ex.v_bnd` | Viol |
| 代理把上游的中间响应作为最终响应写给客户端 | `RResp5Ex.v_role` | Viol（回传条款） |
| 代理改写回传的 200 的逐跳成帧（上游给长度，对客户端用分块） | `RResp5Ex.v_reframe_ok` | Safe |
| 客户端把对 GET 请求的响应记作对 HEAD 的响应 | `RResp5Ex.i_meth` | Ill（组件自身记录矛盾） |
| 代理把中间的 100 记作连接在其后结束，随后又写出 200 | `RResp5Ex.i_close` | Ill（终止状态与终止决定矛盾） |

`v_bnd` 说明，PH-40 的解释冲突在区间恰好重合时也能判出来。它只是事件形状，不是 PH-40 的历史对应。PH-40 的严格对应仍是缺口（F131），历史前提的问题留待 R125–R127 处理。

终止状态只有一处表示（R-V-1）：响应方视图中的 `rclose` 必须就是它的终止决定（`RHop5` 的 `crs`、`urs` 的第一分量），而且只能出现在它的最后一条响应上（`RResp5.EndWF`，属于观察良构性）。代理把 100 记作连接在其后结束，却在后面写出了 200、也没有决定结束，它自己的记录矛盾，判为 Ill（`RResp5Ex.i_close`）。

PH-39、HS274、`idle_crosses` 在整合候选上的见证见 R-V-2、R-V-3 节。

## R117–R120：字段值、内容与 Trailer

`theories/RField5.v`：请求视图 `RField5.qview` 有六个分量：方法、目标（R116 的 `tview`）、字段、内容、Trailer、内容起点（F177）。比较都复用 SD-II-N：

- 同一连接上（`RField5.qok`），字段按 HF 的读法比较（`SNField.FKeep`，对每个字段名）：列表字段比成员，非列表字段逐字节比值。内容是去掉传输编码之后的内容；Trailer 与字段同样比较。
- 跨代理回传（`RField5.qfwd`），必须保持的字段由 HF 的端到端关系给出（`SNField.e2e`）：不被收到的 Connection 点名，不是已知的逐跳字段，也不是 HF 的代理重新生成的字段。第四轮的固定名单 `RHop4.hop_names` 不再使用。
- 任何违反 `qfwd` 的回传都使第五轮候选判为 Viol（`RField5.fwd_conflict`）。

| 情形 | 见证 | 结论 |
| --- | --- | --- |
| 两行 Accept 与合并后的一行 | `RField5.combine_same` | 相同，不误判 |
| 引号内两个空格被压缩成一个 | `RField5.quote_differs` | 不同，能识别 |
| 非列表字段的两行被合并 | `RField5.single_not_combined` | 不同 |
| 代理去掉 Connection 点名的选项，重新生成 Connection 与 Host | `RField5.drop_option_ok` | 保持了必须保持的字段 |
| 同一次回传，按第四轮的固定名单判断 | `RField5.fixed_list_misjudged` | 误判为改动 |
| 代理改动端到端字段的值，第四轮只比名字 | `RField5.value_change_missed` | 第四轮放过，本轮判为违反 |
| 代理增加了客户端没有发的端到端字段 | `RField5.added_field` | 违反 |
| 内容不同 | `RField5.content_differs` | 不一致 |
| Trailer 值不同 | `RField5.trailer_differs` | 不一致 |
| 回传保持内容与端到端 Trailer，同时改写逐跳字段 | `RField5.trailer_relay_ok` | 保持 |

它帮助辨别的是**消息身份**与**协议解释**的冲突：同样的字节被读成不同的字段，或者回传改变了下一跳被要求做的事。这一层不规定组件该怎样处理字段。

限制：`opts_of` 只按 Connection 的成员（转成小写）计算选项；把 `qview` 代入具体观察的见证在 `RInteg5` 与 `HCCv1Ex` 中；回传时改变内容的授权（RFC 9110 §7.7，`SNField.ContentIntegrity` 中的授权）不在 `qfwd` 中，所以改变内容的代理在这里一律判为违反。

## R121–R124：执行前缀、提前响应与正常代理行为

`theories/RPrefix5.v`。

**R121，执行前缀。** 客户端到目前为止只记下了前一部分响应时，按这一前缀判断。条件是客户端按请求顺序记录响应（`RPrefix5.Ordered`）。在这个条件下，完整观察满足 `HCCI` 时，前缀也满足（`RPrefix5.hcci_cprefix`）；反过来，前缀上发现的违反不会被后面的记录消除（`RPrefix5.cprefix_viol`）。顺序条件不能去掉：`RPrefix5.unordered_prefix` 给出一个完整观察满足 `HCCI`、前缀却不满足的例子。在那个例子里，客户端先记下请求 1 的响应，再记下请求 0 余下的响应。这一节只处理客户端记录的前缀；写方与读方的前缀还没有处理。

**R122，提前响应。** 服务器可以在还没读完一个请求时就回答它（`RPrefix5.early_ok`：Safe）。如果它随后把这个请求剩下的部分当作一个新请求读取，读取就不再跟随写方，请求条款被违反（`RPrefix5.early_desync`：Viol）。这是事件形状，不是对任何具体实现的复现。

**R123–R124，正常代理行为在第五轮中保持安全。**

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| 代理自己回答 | `RPrefix5.local5` | Safe |
| 两个客户端请求共用一次上游获取 | `RPrefix5.shared5` | Safe |
| 重试上游请求 | `RPrefix5.retry5` | Safe |
| 重新验证：代理自己回答客户端，再向上游发自己的请求（`fo`），不回传那个响应 | `RPrefix5.reval4`、`RPrefix5.reval5` | Safe |

重新验证时，`HCC` 只确认代理自己的请求是另一个事务，不和客户端的请求比较。304 是否正确更新了缓存不在 `HCC` 之内，由 HF 的缓存验证理论处理（`HFCacheValidate`）。

## R125–R127：工作集合复核与完整历史链条

`theories/RHist5.v`。

**完整链条。** SD-II-L 为登记事实固定的历史表示是联合执行 `H1Joint.jexec` 上的谓词，`x_cw` 是前端写出的请求，`x_sr` 是后端读到的请求，表示约定是 `H1Joint.WF`。本轮给出到观察的映射 `RHist5.Rep`：上游观察的写方写出 `x_cw`，读方读到 `x_sr`。只用到请求一侧，边界事实不需要任何响应。

| 单元 | 历史事件表示 | 到统一裁决 | 非空 |
| --- | --- | --- | --- |
| PH-23 | `SLHist.TwoInOne (x_cw x) (x_sr x)`（F-025、F-110：一个请求成了两个） | `RHist5.ph23_viol5`（第五轮 Viol），`RHist5.ph23_violv`（加响应层的 Viol） | `RHist5.ph23_inhabited`、`RHist5.ph23_verdict` |
| PH-09 | 同一谓词（SD-II-L 把 PH-09 与 PH-23 登记在同一谓词下） | `RHist5.ph23_viol5` | 同上 |
| PH-01 | `SLHist.StartInside (x_cw x) (x_sr x)`（F-007） | `RHist5.ph01_viol5` | `RHist5.ph01_inhabited` |

408 例外不能让这些观察变为一致：例外只改变写方的记录，不改变读取（`RHist5.ph23_hccixr`、`RHist5.ph01_hccixr`）。

**边界事实与 F-026 后果分开。** `ph23_viol5` 的前提只涉及上游连接，不涉及客户端连接、回传或响应。F-026 的后果（每个用户收到另一个用户请求的响应，而两个客户端连接各自一致）是另一条陈述，只在一次具体执行上成立（`RHist5.ph23_consequence`，即 `RHop3Ex.t_f026`）。它是后果，不是 Viol 的前提。

外部依据仍是 SD-II-L 声明的那一条：历史表示忠实于来源这一点不在这里证明。

**20 个单元的复核。** 下表只列出本轮有变化的单元，其余单元的等级与第三、第四轮相同（`evidence/sd-ii-r/r5.json` 的 `units` 列出全部 20 个单元）。

| 单元 | 本轮变化 |
| --- | --- |
| PH-01、PH-09、PH-23 | 从事件谓词层面的严格对应升为完整链条 |
| PH-05、PH-18、PH-19 | 仍是事件谓词层面的严格对应：SD-II-L 没有为它们登记 `jexec` 上的事实，所以不能套用 `ph01_viol5` |
| PH-40 | 新增解释层面的事件形状 `RResp5Ex.v_bnd`；严格对应仍是缺口（F131） |
| PH-13 | 目标身份改用 `RCore5.tview`，`RCore5.host_choice` 给出同一冲突 |

计数：事件形状 15 项，具体见证 8 项，严格对应 6 项，其中 3 项已建立到第五轮联合判定。完整统计见第 F181 节。

## R128–R129：给 HS 与 IV 的接口

**HS 可直接引用的结论。**

| 用途 | 定理 |
| --- | --- |
| 四种裁决两两互斥 | `RHop5.verdicts5_disjoint`、`RResp5.verdictsv_disjoint` |
| 回传来源：普通响应要求 `Proc`，只有连接级实例免去 | `RHop5.relay_source` |
| 完整观察上，例外要求已知的 408 | `RHop5.complete_408` |
| 第四轮的结论在没有连接级响应时保持 | `RHop5.lift_verdicts` |
| 响应层只增加条件 | `RResp5.viol5_violv`、`RResp5.safev_safe5` |
| 一处视图冲突或回传改变安全字段即违反 | `RResp5.view_conflict`、`RResp5.up_view_conflict`、`RResp5.relay_conflict` |
| 回传改变必须保持的字段即违反 | `RField5.fwd_conflict` |
| 前缀上的违反不被后续记录消除 | `RPrefix5.cprefix_viol` |
| 请求边界事实到统一裁决 | `RHist5.ph23_viol5`、`RHist5.ph01_viol5` |

HS-V 的两项裁决（R-III-7 与 ILSem 策略）不变。`idle_crosses` 的终止状态在响应层由 `rclose` 表示，并与终止决定绑定（`RResp5.EndWF`）。

**IV 的观察义务。** 下面这些记录都是组件自己的记录。候选把它们当作可信的观察，它们的真实性要由 IV 证明：

| 记录 | 含义 | 引入 |
| --- | --- | --- |
| `iw`、`ir`、`ip`、`ig`、`ic` | 写方写出与读方读到的区间和解释，响应为哪个请求生成，写方把响应记作哪个请求的 | 第一轮 |
| `cobs` | 其他组件的划分及其相关性标记 | 第一轮 |
| `fq`、`fo`、`fr`、`fl`、`fqc`、`frc` | 代理的转发、自发请求、逐实例回传、本地作答与完整性声明 | 第三、第四轮 |
| `pexp`、`ust`、`fe` | 代理自己要求的 100、上游响应的状态码、已结束的事务 | 第四轮 |
| `crs`、`urs` | 每一跳的终止决定与连接级响应的状态码 | 本轮 |
| `cvw`、`uvw` | 每条连接上响应方写出的与请求方记下的响应视图 | 本轮 |
| `qview` 的各分量 | 方法、目标、字段、去掉传输编码后的内容、Trailer、内容起点 | 本轮 |

IV-X-A 在 #756 中指出的写方部分写出（`place` 与 `b_sent` 之分）仍未表示（R-IV-6）。

## R-V-2、R-V-3：整合候选上的完整对照

**R-V-2，所有层在同一具体观察上**（`theories/RInteg5.v`）。请求视图是 `RField5.qview`，包括方法、`RCore5` 的目标身份、按 `SNField.FKeep` 比较的字段、内容、Trailer 与内容起点。回传按 `RField5.qfwd` 判断，两跳候选带 408 例外与终止决定，响应视图是 `RResp5.rview`。客户端发出带 `Connection: x-o`、`X-O: 1`、`X-A: 1` 的 GET。代理去掉选项后转发，源站回答 200，代理回传。

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| 正常转发与回传 | `RInteg5.i_safe` | Safe |
| 代理在转发时改动端到端字段 `X-A` | `RInteg5.i_value` | Viol（字段条款） |
| 代理把源站的 200 作为 204 回传 | `RInteg5.i_status` | Viol（响应回传条款） |

**R-V-3，响应层上的 408 竞态与 HS274**（`theories/RFreeze5.v`）。

| 情形 | 见证 | 裁决 |
| --- | --- | --- |
| `idle_crosses` 的抽象形状，在代理的客户端连接上：代理没有读到客户端的 GET，决定结束连接，写出自己的 408，客户端把它当作 GET 的响应；视图一致，代理认为连接在 408 之后结束，这正是它的终止决定 | `RFreeze5.idle5` | Safe |
| HS274：客户端丢掉 408 的头部，把余下部分当作 GET 的响应 | `RFreeze5.hs274_5` | Viol |
| 同样的记录，但代理没有决定结束，视图却说连接结束 | `RFreeze5.idle5_no_end` | Ill |
| PH-39 的跨组读取（`RHop3Ex.v_cross_i`）出现在任何良构整合观察的客户端一跳上 | `RFreeze5.ph39_5`（一般定理 `RFreeze5.client_violv`） | Viol |

区间是抽象形状，HF 运行本身的投影由 HS-V 负责。

**R-V-9，未完成读取的区间**（IV-X-B 的 IV-F139）。整合候选的观察良构性要求每个未完成读取的区间非空、起点在终点之前（`RResp5.IpOK`，属于 `RResp5.WFV`）。这只是候选允许的区间；区间是否落在实际收到的字节之内，是实现能否产生这个区间的问题，由 IV 证明。`RHccI.CompatRI` 不变。

## R130：冻结条件审查

**具备冻结条件，建议冻结为 HCC v1。** 冻结的对象是唯一的正式入口 `HCCv1`（SD-II-R-FINAL 节）。它由下面这些部分组成：

| 部分 | 定义 |
| --- | --- |
| 观察与良构性 | `HCCv1.Observation`（`RResp5.rhop`）；`HCCv1.WF` = `RResp5.WFV`（含 `RHop5.WF5`、`RResp5.ConnWF`、`RResp5.EndWF`、`RResp5.IpOK`）加 `HCCv1.StatWF` |
| 一致性 | `HCCv1.Consistent` = `RResp5.ConsV`（转发关系为 `HCCv1.fwd1`）加 `HCCv1.ExpectTie`。`RResp5.ConsV`：逐跳 `RHop5.HCCIxR`（`HCCIx` 或带最终性的 408 例外）、转发与逐实例回传关联、回传来源 `Proc ∨ ConnInst`、同一连接上的视图一致 `RResp5.Agree`、回传保留安全字段 `RResp5.RelayV` |
| 完整性 | `HCCv1.Complete` = `RResp5.CompleteV`（请求用 `RField5.qfull`，响应用 `RResp5.rfullc`）加 `HCCv1.ConnLevelFull` |
| 裁决 | `HCCv1.Safe`、`HCCv1.Viol`、`HCCv1.Gap`、`HCCv1.Ill`，两两互斥（`HCCv1.verdicts_disjoint`）；它们建立在 `RResp5.SafeV`、`RResp5.ViolV`、`RResp5.GapV`、`RResp5.IllV` 之上（`RResp5.verdictsv_disjoint`） |
| 视图实例 | 请求 `RField5.qview`，比较用 `RField5.qok`、`RField5.qfwd`（`HCCv1.fwd1` 在此之上允许代理自己的 Expect）；响应 `RResp5.rview`，比较用 `RResp5.rokc`、`RResp5.rfwdc` |

理由：

- 第四轮复审列出的 P0 项都已完成：R-IV-1、R-IV-2（包括 F175）、R-IV-3、F173。P1 项也都已完成：R-III-9 迁移了三项严格对应，HS、IV 的接口已经对齐，20 项工作集合已经回归。
- 冻结审查中发现的 R-V-1、R-V-2、R-V-3、R-V-6、R-V-9 都已关闭；#762 评审的 F176–F181 都已关闭（R-V-11 到 R-V-16）。
- 每一层都保持了第四轮的结论（`RHop5.lift_verdicts`、`RResp5.viol5_violv`），候选结构从第三轮起没有改变。
- 剩下的限制分三类，按 #758 复审的说法都可以作为明确限制保留：
  - 适用范围：R-V-4、R-V-7、R-V-8、R-IV-7；
  - IV 的观察真实性：R-IV-6、R-IV-8；
  - 历史证据不足：R-V-5、R-III-9 的其余三项、R-III-1。

冻结后不再改动定义。新的现象如果需要新的观察分量，就作为 HCC v1 之外的扩展单独评审。

## SD-II-R-FINAL：F176–F181（#762 评审）

`theories/HCCv1.v` 是唯一的正式入口，`theories/HCCv1Ex.v` 是其上的关键回归。HS 与 IV 以后只引用这个入口。

**入口。**

| 名称 | 定义 |
| --- | --- |
| `HCCv1.Observation` | `RResp5.rhop`，请求视图 `RField5.qview`，响应视图 `RResp5.rview` |
| `HCCv1.WF` | `RResp5.WFV`（方法提取 `qm`、`rmeth`，终止提取 `rclose`）加 `HCCv1.StatWF` |
| `HCCv1.Complete` | `RResp5.CompleteV`（`RField5.qfull`、`RResp5.rfullc`）加 `HCCv1.ConnLevelFull` |
| `HCCv1.Consistent` | `RResp5.ConsV`（连接上 `RField5.qok`，回传 `HCCv1.fwd1`，响应 `RResp5.rokc`、`RResp5.rfwdc`）加 `HCCv1.ExpectTie` |
| `HCCv1.Safe`、`HCCv1.Viol`、`HCCv1.Gap`、`HCCv1.Ill` | `WF ∧ Complete ∧ Consistent`、`WF ∧ ¬Consistent`、`WF ∧ ¬Complete ∧ Consistent`、`¬WF`；两两互斥（`HCCv1.verdicts_disjoint`） |

适用范围：HTTP/1.1，一个代理，一条上游连接，HF 能确定身份的目标。CONNECT、authority 形式与 asterisk 形式在域外，这是明确的域声明：这类目标的视图永远不完整（`HCCv1.unsupported`）。

**F176，状态码绑定。** 状态码出现在三处：`RHop5` 的 `crs`、`urs`（终止决定与连接级响应），`RHop4` 的 `ust`（代理记下的上游状态码），以及 `RResp5.rview` 的 `rs`。本轮不合并它们，而是在良构性中加上同一组件、同一实例的一致条件 `HCCv1.StatWF`：请求方在 `crs`、`urs` 中记下的状态码就是它对同一响应的视图中的 `rs`；代理在 `ust` 中为上游第 `n` 个响应记下的状态码就是它对该响应的视图中的 `rs`。另外，`RResp5.ConnFull` 对连接级响应只要求有视图，本轮加上 `HCCv1.ConnLevelFull`：连接级响应可以不知道方法，但状态码、角色、边界与终止都必须已知。

**F177，消息角色。** `RField5.qview` 恢复了第三轮 `cview` 中的内容起点（`qs`），同一连接上必须一致（`RField5.qok`），回传时不比较（逐跳成帧）。PH-24 的正反对照在 `HCCv1` 上重新证明。

**F178，代理自加 Expect。** 回传关系 `HCCv1.fwd1` 是 `RField5.qfwd`，或者是：客户端的请求没有 Expect，代理转发的请求的 Expect 恰好是 `100-continue`，去掉 Expect 后满足 `qfwd`（`HCCv1.AddsExpect`）。`HCCv1.ExpectTie` 把这一放宽绑定到代理自己的决定：转发不满足 `qfwd` 时，这个上游请求必须在 `pexp` 中；在 `pexp` 中的请求必须是代理自己加上了 Expect。没有使用无条件的 Expect 忽略名单。

**F179，目标不可确定。** `RField5.qfull` 要求目标的类别是 `TIdent` 且身份已知。`Some (TV TUnsupported None)` 与 `TNoAuth` 都不完整（`HCCv1.unsupported`、`HCCv1.undetermined`）。域内的不可确定目标在没有其他冲突时判为 Gap（`HCCv1Ex.g_target`，两个 Host 字段，`HCCv1Ex.g_target_class`）。

**F180，关键回归都在 `HCCv1` 上。**

| 对照 | 见证 | 裁决 |
| --- | --- | --- |
| 正常的流水线请求：客户端在一条连接上连发两个 GET，代理按序转发、回传两个 200 | `HCCv1Ex.n_pipeline` | Safe |
| 合法的代理字段处理：去掉 Connection 指名的选项，保留端到端字段 | `HCCv1Ex.n_fields` | Safe |
| 代理改动端到端字段 | `HCCv1Ex.v_value` | Viol |
| 代理把 200 回传为 204 | `HCCv1Ex.v_relay_status` | Viol |
| 代理自己加上 `Expect: 100-continue`，上游回 100 与最终响应，代理只回传最终响应（F178） | `HCCv1Ex.n_own100` | Safe |
| 同样的 Expect，但 `pexp` 中没有代理的决定 | `HCCv1Ex.v_expect_unowned` | Viol |
| `idle_crosses`：408 的登记与视图一致 | `HCCv1Ex.n_idle` | Safe |
| HS274 | `HCCv1Ex.v_hs274` | Viol |
| PH-24：写方与读方的内容起点一致 | `HCCv1Ex.n_ph24` | Safe |
| PH-24：同一区间，内容起点不同（消息角色冲突） | `HCCv1Ex.v_ph24` | Viol |
| PH-39：跨组读取 | `HCCv1Ex.v_ph39` | Viol |
| PH-23：一次写出被读成两个请求 | `HCCv1Ex.v_ph23`（一般定理 `HCCv1.ph23`） | Viol |
| PH-01：读取起点落在写出之内 | `HCCv1Ex.v_ph01`（一般定理 `HCCv1.ph01`） | Viol |
| 例外需要的状态码缺失 | `HCCv1Ex.g_status` | Gap |
| 同一组件对同一响应登记 408、视图却是 200 | `HCCv1Ex.i_status` | Ill |
| 代理把上游的最终响应登记为 100 | `HCCv1Ex.i_ust` | Ill |
| 两个组件对同一响应的状态码不一致 | `HCCv1Ex.v_status` | Viol |
| 目标身份不可确定 | `HCCv1Ex.g_target` | Gap |

一般结论：`HCCv1.safe_of_safev`（`RResp5` 上的 Safe 在状态码绑定、连接级完整且没有代理自加 Expect 时就是 `HCCv1` 上的 Safe），`HCCv1.viol_of_cons5`，`HCCv1.viol_unowned`，`HCCv1.stat_ill_client`，`HCCv1.stat_ill_up`，`HCCv1.client_viol`。

## F181：历史统计

| 项目 | 数量 | 说明 |
| --- | --- | --- |
| 历史基准 | 47 | SD-II-L 的历史基准 |
| 协议层工作集合 | 20 | `units` |
| 局部严格对应 | 6 | 事件谓词层面 |
| 已建立到第五轮联合判定的历史机制 | 3 | PH-01、PH-09、PH-23 |
| 已在最终冻结实例完整复核 | 3 | PH-01、PH-09、PH-23 在 `HCCv1` 上（`HCCv1.ph01`、`HCCv1.ph23`），有 `qview`、`rview` 上的非空实例（`HCCv1Ex.v_ph01`、`HCCv1Ex.v_ph23`） |
| 新增严格的非边界历史对应 | 0 | |

校准：

- PH-23 有 `RHist5.ph23_violv`（响应层的 Viol）。PH-09 复用 PH-23 的谓词，没有单独的定理。PH-01 给出第五轮的 Viol（`RHist5.ph01_viol5`），再经 `RResp5.viol5_violv` 提升；在 `HCCv1` 上两者都由 `HCCv1.viol_of_cons5` 得到。
- `RHist5` 的非空实例（`RHist5.ph23_inhabited`、`RHist5.ph01_inhabited`）用的是第三轮的视图 `RHccIEx.fv`，不在 `qview`、`rview` 上。`qview`、`rview` 上的非空实例是本轮的 `HCCv1Ex.v_ph23`、`HCCv1Ex.v_ph01`。
- `RHist5.ph23_consequence` 就是第三轮的 `RHop3Ex.t_f026`，不是第五轮的新结果。

## 冻结清单

| 检查项 | 状态 |
| --- | --- |
| 唯一正式入口 `HCCv1`，名称为 Observation、WF、Complete、Consistent、Safe、Viol、Gap、Ill | 完成 |
| 视图、方法提取、终止提取都已固定，不再是参数 | 完成 |
| 四种裁决两两互斥（`HCCv1.verdicts_disjoint`） | 完成 |
| F176 状态码绑定与连接级完整，五项对照 | 完成 |
| F177 内容起点与 PH-24 正反对照 | 完成 |
| F178 代理自加 Expect 与反例 | 完成 |
| F179 不可确定目标与域外声明 | 完成 |
| F180 关键回归都在 `HCCv1` 上 | 完成 |
| F181 历史统计与报告校准 | 完成 |
| 所有定理不依赖公理（Print Assumptions：Closed under the global context） | 完成 |
| 不阻塞冻结的限制都已登记：IV 观察真实性、HS 全域、PH-05/18/19、全部历史的严格解释、HTTP/1.0、敏感响应字段、所有内容变换、多上游、H2/H3、可判定性与最小性 | 完成 |
| HCC 标为已冻结 | 已批准冻结（用户最终验收，审核提交 `0bd617f5718b2e6ee2dda0e9a19eb24073121613`） |

## 冻结裁决

用户审查了审核提交 `0bd617f5718b2e6ee2dda0e9a19eb24073121613`，作出以下裁决：

| 决策项 | 裁决 |
| --- | --- |
| F176–F181 | 通过，另登记 R-V-17、R-V-18 两项观察局限 |
| HCC v1 研究候选冻结 | 批准 |
| 唯一正式入口 | `theories/HCCv1.v` |
| DCore v0.3 | 保留为历史比较基线 |
| HS、IV 接入 HCC v1 | 批准 |
| 正式发布为 SD 2.0 | 暂不批准 |
| 进一步扩充候选理论 | 暂停 |
| 下一阶段 | SD-II-S：冻结候选的历史解释能力验证 |

适用范围：对外陈述 HCC v1 的结论须引用固定实例 `HCCv1.Observation`、`HCCv1.WF`、`HCCv1.Complete`、`HCCv1.Consistent`、`HCCv1.Safe`、`HCCv1.Viol`、`HCCv1.Gap`、`HCCv1.Ill`；参数化的 `RHop5`、`RResp5` 等只作为证明依赖。`¬Safe` 不蕴含 `Viol`：观察不足、观察不良构或无法完成安全证明，都不能直接解释为 HTTP Desync。合法终止是其他一致性要求的适用规则，不是第五类安全目标。

冻结锚点：与 DCore v0.3 相同，HCC v1 冻结于本 PR 合入 main 的提交，由 SD-II-S 的登记记录该提交及其与审核提交的对应。冻结的 Rocq 定义与审核提交相同，收尾提交只改文档与登记。

历史解释能力的初始评价基线：原始范围内历史现象 47，Kettle 主论文子集 24，协议层工作集合 20，通用事件形状 15，单元级具体观察见证 8，局部严格历史对应 6，已在最终 HCC v1 实例完整复核 3，新增严格非边界历史对应 0。事件形状与具体见证有重叠，不相加。证据边界：历史材料到事件表示的忠实性仍包含人工审查；PH-09 与 PH-23 共享事件谓词及其非空证明；PH-23 的 F-026 用户级后果没有最终实例上的严格历史蕴含。不得把这三项说成已完整形式化证明了三个现实软件漏洞的全部执行过程。

## 限制

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| R-V-1 | `rclose` 与终止决定绑定（`RResp5.EndWF`） | DONE |
| R-V-2 | 所有层在同一具体观察上实例化（`RInteg5`） | DONE |
| R-V-3 | HS274、`idle_crosses`、PH-39 在整合候选上的见证（`RFreeze5`） | DONE |
| R-V-4 | 执行前缀只处理客户端的记录，写方与读方的前缀未处理 | OPEN |
| R-V-5 | PH-05、PH-18、PH-19 没有 SD-II-L 的 `jexec` 事实，完整链条只有三项 | OPEN |
| R-V-6 | 连接级实例只能是终止作用的 408（`RHop5.conn_inst_resolves`） | DONE |
| R-V-7 | 回传改变内容的授权（RFC 9110 §7.7）不在 `qfwd` 中，改变内容的代理一律判为违反 | OPEN |
| R-V-8 | 响应视图没有响应字段（如 CL-063、F-123 的敏感响应字段） | OPEN |
| R-V-9 | 未完成读取的良构性（IV-X-B 移交，IV-F139）：整合候选要求区间非空、起点在终点之前（`RResp5.IpOK`）；区间是否在实际收到的字节之内由 IV 证明 | DONE |
| R-V-10 | 转发关系的粒度（IV-X-B 移交，IV558）：`FwdCorr` 在 `ser_ok` 下保持定界、正文、目标、下一跳、环路判断、Max-Forwards、100-continue 期待，不确定持久连接，不约束 Upgrade、TE、带下划线的字段。本轮的 `RField5.qfwd` 与此一致：持久连接与升级是逐跳决定（`rclose`、`rbnd` 不要求跨跳相同，Upgrade、TE 是 HF 的已知逐跳字段）。带下划线的字段在 `qfwd` 中按普通端到端字段比较，比 `FwdCorr` 严格；`FwdMore` 不作为通用转发定义 | OPEN |
| R-V-11 | F176：同一组件对同一响应实例只记一个状态码（`HCCv1.StatWF`）；连接级响应除方法外都必须已知（`HCCv1.ConnLevelFull`） | DONE |
| R-V-12 | F177：请求内容起点作为视图分量，PH-24 正反对照在 `HCCv1` 上（`HCCv1Ex.n_ph24`、`HCCv1Ex.v_ph24`） | DONE |
| R-V-13 | F178：代理自加 Expect 由 `pexp` 决定（`HCCv1.ExpectTie`、`HCCv1Ex.n_own100`） | DONE |
| R-V-14 | F179：目标身份不可确定时不完整（`RField5.qfull`、`HCCv1.undetermined`、`HCCv1Ex.g_target`）；CONNECT、authority 与 asterisk 形式在域外（`HCCv1.unsupported`） | DONE |
| R-V-15 | F180：唯一正式入口 `HCCv1` 与其上的关键回归（`HCCv1Ex`） | DONE |
| R-V-16 | F181：历史统计与报告校准 | DONE |
| R-V-17 | 部分观察下的状态码一致性：`HCCv1.StatWF` 经响应视图联系 `urs`、`ust` 与 `rs`；视图缺失时两套辅助状态记录之间没有直接的一致性检查，可能影响 Gap、Ill 与 Viol 的分类（不影响 Safe） | OPEN |
| R-V-18 | Expect 决定与缺失字段观察：`HCCv1.ExpectTie` 在 `pexp` 登记时要求 `HCCv1.AddsExpect`，后者需要两侧字段都已给出；一侧字段缺失时，原本应进一步确认的观察可能判为违反。留待冻结后的部分观察评价检验 | OPEN |
| R-IV-1 | 408 例外并入两跳（`RHop5`） | DONE |
| R-IV-2 | 响应观察（`RResp5`）与 408 例外的最终性（F175）；响应字段仍缺（R-V-8） | PARTIAL |
| R-IV-3 | 字段值的比较方式（`RField5`），已在具体两跳观察上实例化（`RInteg5`、`HCCv1Ex`） | DONE |
| R-IV-4 | 固定逐跳名单改为 HF 的端到端关系（`RField5.qfwd`） | DONE |
| R-IV-5 | 重新验证在第五轮重做（`RPrefix5.reval5`）；部分转发后的提前作答只在单连接上（`RPrefix5.early_ok`） | PARTIAL |
| R-IV-6 | 写方部分写出未表示 | OPEN |
| R-IV-7 | HTTP/1.0 客户端的 1xx 省略未建模 | OPEN |
| R-IV-8 | 代理记录的真实性需要 IV 证明，本轮新增 `crs`、`urs`、`cvw`、`uvw` | OPEN |
| R-IV-9 | 目标身份固定为 HF 的 origin、路径与查询（`RCore5`） | DONE |
| R-III-1 | 解释粒度：必需分量都已提供，语义充分性未验证 | PARTIAL |
| R-III-9 | 严格对应到统一裁决的表示义务：PH-01、PH-09、PH-23 完成，其余三项见 R-V-5 | PARTIAL |
