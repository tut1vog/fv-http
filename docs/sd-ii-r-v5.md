# SD-II-R 第五轮：统一候选整合（进行中）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 #758 的评审（R100 裁决）进行，范围是 R101–R130。本文件在开发中，阶段完成时补上五个问题、登记与检查脚本。不开展一般多跳理论、可判定性、最小性或新的评价体系。

**每增加一项通信观察，都要说明它如何帮助辨别参与组件之间的消息身份、协议解释或事务归属冲突**（评审第七节）。不把 HCC 扩成一般的 HTTP 正确性规约。

## 计划

| 编号 | 任务 | 状态 |
| --- | --- | --- |
| R101–R105 | F170–F174（#758 上完成；F173 在本轮） | F170–F172、F174 完成；F173 见下 |
| R106–R110 | 408 例外、终止决定与逐实例归属并入统一候选：区分 `GeneratedFor`、`Resolves`、`RelayedFrom`；上游连接级 408 没有 `Proc` 时仍可终止代理的在途事务，同步检查 `Cons4` 的 `Proc` 与 `e2e4_proc` 的范围 | 候选与首批对照完成，见下 |
| R111–R115 | 响应观察：实例身份与区间、状态码、关联请求方法、内容角色与边界、安全相关字段、终止状态、回传来源；优先 PH-39、PH-40、HS274、`idle_crosses` | 观察与首批对照完成；PH-39、HS274、`idle_crosses` 的见证未做，见下 |
| R116–R120 | 目标身份、字段值、内容与 Trailer：复用 SD-II-N；多行字段合法合并不误判，引号内空格被压缩能识别；逐跳字段名单改由 HF 转发关系给出 | 完成（目标身份见 R116 节，字段、内容与 Trailer 见 R117–R120 节） |
| R121–R124 | 执行前缀、提前响应、共享获取、重试与重新验证 | 完成，见下 |
| R125–R127 | 工作集合复核；PH-23 从已审查的历史事件表示推到统一违反裁决，并分开请求边界事实与 F-026 端到端后果 | 未开始 |
| R128–R129 | HS、IV 可直接引用的正式接口 | 未开始 |
| R130 | 冻结条件审查 | 未开始 |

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

- 每一跳按 `RHop5.HCCIxR` 判断：`HCCIx`，或者 `RResolve` 的例外加上该跳的其他组件。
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

尚未完成：在 `RHop5` 上证明连接级实例只能是起终止作用的 408（目前只有说明，没有定理）；`e2e4_proc` 的对应形式。

## R111–R115：响应观察

`theories/RResp5.v`：`RResp5.rhop` 在 `hop5` 上为每条连接加两组响应视图，一组是响应方对自己写出的响应的记录，一组是请求方对自己记下的响应的记录。七项要求的落点：

| 要求 | 表示 |
| --- | --- |
| 实例身份与区间 | 不变：`ig`、`ic` 的区间与归属 |
| 状态码 | 视图的 `rs` |
| 关联请求方法 | 视图的 `rmeth`，并在 `ConnWF` 中与组件自己的请求视图绑定 |
| 内容角色与边界 | `rrole`（中间或最终响应）、`rbnd`（无内容、长度、分块、读到关闭） |
| 安全相关字段 | 同一连接上五项都必须一致（`RResp5.Agree`）；回传保留 `rs`、`rrole`、`rmeth`（`RResp5.RelayV`） |
| 终止状态 | `rclose`：组件认为这条响应之后连接结束 |
| 回传来源 | 不变：`fr`，以及第五轮的 `Proc ∨ ConnInst` |

每个字段说明了它帮助发现哪类冲突：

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

`v_bnd` 说明，PH-40 的解释冲突在区间恰好重合时也能判出来。它只是事件形状，不是 PH-40 的历史对应。PH-40 的严格对应仍是缺口（F131），历史前提的问题留待 R125–R127 处理。

尚未完成：PH-39、HS274、`idle_crosses` 在 `rhop` 上的见证；`rclose` 与 `RHop5` 的终止决定（`crs`、`urs` 的第一分量）之间的绑定。

## R117–R120：字段值、内容与 Trailer

`theories/RField5.v`：请求视图 `RField5.qview` 有五个分量：方法、目标（R116 的 `tview`）、字段、内容、Trailer。比较都复用 SD-II-N：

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

限制：`opts_of` 只按 Connection 的成员（转成小写）计算选项；把 `qview` 代入具体的 `hop5` 观察的见证还没有做，目前由 `fwd_conflict` 给出一般的结论；回传时改变内容的授权（RFC 9110 §7.7，`SNField.ContentIntegrity` 中的授权）不在 `qfwd` 中，所以改变内容的代理在这里一律判为违反。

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
