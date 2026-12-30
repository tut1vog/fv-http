# SD-TR-V-D：HTTP Desync 语义边界

**状态：TR65–TR74 已完成，已验收。** 用户已裁决：采用 `Sync` 作为 HTTP Desync 的核心定义；HCC-X v0.3 暂不启动；SD 2.0 暂不冻结，继续验证核心的充分性。HCC-X v0.2、`TRJoint.Good`、`Judge`、`BoundaryOK`、`EndAt` 与 SD-TR-V-C 的全部定理都没有修改；改变的是对它们的归类。

> **定义。** HTTP Desync 是指，在实际发生的 HTTP 通信过程中，参与方已经作出的消息分界、协议状态、事务身份或消息归属解释，无法共同成立于同一条符合实际通信因果关系的事务历史中。

判断标准：转换错误是否破坏了通信双方对消息、协议状态或事务关系的共同解释？破坏了，才是 Desync；否则是内容、表示或授权错误，归独立的完整性性质。

## 结论

| 问题 | 结果 | 依据 |
| --- | --- | --- |
| 核心能否与内容完整性分开 | **能。** 原来的 `Transformation` 只有一项（中间响应与最终响应的区分）属于核心 | `TRSync.faithful_split`、`TRSync.sync_good` |
| 换掉内容会不会改变 Desync 判定 | **不会**，只要归属、所用响应、响应种类与连接上的事件不变 | `TRSync.substitution`、`TRSyncMake.same_routes` |
| 字节全部相同时能否区分归属 | **能。** 两个可达执行每个八位组都相同，一个全部正确，一个是 Desync | `TRSyncEx.same_octets_apart` |
| v0.2 是否漏掉 Desync | **两个执行域内都不漏** | `TRSyncMake.desync_conflict`、`TRSyncRun.conflicts_desync` |
| v0.2 是否多报 | 首轮域不多报；代理自产表示时会把内容问题也判为冲突 | `TRSyncMake.conflict_in_step`、`TRSyncEx.refused_in_step` |
| 历史 21 项违反 | **17 项属于 Desync，4 项视效果而定** | 第五节 |
| v0.3 是否仍有必要 | **不必要**；用户裁决暂不启动 | 第八节 |

这些都是模型内的结果，不是对任何实现的结论。全部证明不含公理和未完成的证明。

## 一、三类性质（TR65）

$$\mathrm{Sync}(h)=\mathrm{Boundary}\land\mathrm{Attribution}\land\mathrm{ProtocolState}\land\mathrm{TransactionLink}\land\mathrm{EndGrounded}$$

$$\mathrm{Integrity}(h)=\mathrm{Representation}\land\mathrm{FieldSemantics}\land\mathrm{AuthorizedTransform}$$

$$\mathrm{Desync}(E)\iff\neg\exists h,\ \mathrm{Realizes}(E,h)\land\mathrm{Sync}(h)$$

$$\mathrm{CommunicationIntegrity}(E)\iff\exists h,\ \mathrm{Realizes}(E,h)\land\mathrm{Sync}(h)\land\mathrm{Integrity}(h)$$

| 类别 | 问的是什么 | 定义 |
| --- | --- | --- |
| 事务一致性 | 双方对消息、状态和事务关系的解释能否共同成立 | `TRSync.Sync`、`TRSync.Desync` |
| 消息完整性 | 告诉读者的内容对不对，转换是否获准 | `TRSync.Integrity`、`TRSync.CommunicationIntegrity` |
| 协议合规性 | 是否遵守 RFC 的每条要求 | 由 HF 的协议语义负责，这里不重新定义。它与前两类没有一般的蕴含关系，本轮也没有证明这种关系 |

- 一致性与完整性必须由**同一条**实际历史同时满足，不能各找一条。
- 完整性成立则没有 Desync（`TRSync.integrity_in_step`）；反向不成立（`TRSyncEx.stray_in_step`）。
- 失步不可修复：有合法后续的历史，每个前缀都合法（`TRSync.sync_prefix`、`TRSync.desync_stays`）。

**适用前提**：执行属于已建立忠实历史对应的执行域。没有这种对应的执行登记为域外或建模缺口，不判为 Desync；否则，参考模型表达不了的执行也会被当作失步。下文的定理都带有执行可达这一前提。

## 二、`Transformation` 的逐项分类（TR66）

| 原有义务 | 归入 | 说明 |
| --- | --- | --- |
| 中间响应仍是中间响应，最终响应仍是最终响应 | **核心**：`ProtocolState` | `TRSync.SameKind`。它决定读者认为事务是否结束 |
| 状态码（种类不变时） | 完整性：`FieldSemantics` | 200 变 403 只是告诉错了 |
| 转发时的内容 | 完整性：`FieldSemantics` | |
| 字段与 Trailer | 完整性：`FieldSemantics` | 影响分界的部分由 `Boundary`、`EndGrounded` 另行检查 |
| 编码与长度如实描述表示 | 完整性：`Representation` | `TRRep.Describes`、`TRJoint.content_of` |
| 自产表示的来源与授权 | 完整性：`AuthorizedTransform` | 允许哪些转换由外部关系给出，不固定为解码后相等 |

这不是解释，而是等价：`Faithful` 恰好是上面各项的合取（`TRSync.faithful_split`）。

**已写好的转换来源证明保留**，移入内容完整性层：`theories/TRInteg.v`、`theories/TRIntegMake.v`。它们包括：转换关系作为参数、未知来源只判证据不足、允许补上正确的长度。`TRInteg.allfit_kinds` 说明这一层与核心的衔接。用户已撤回“`TRMakeEx.stray_passes` 是 SD 的遗漏”这一裁决；与所选响应无关的自产内容只违反授权。

## 三、`TransactionLink` 与 `ProtocolState`（TR67）

**`TransactionLink`**（`TRSync.TransactionLink`）：发给一个下游事务的回答，它所用的响应必须是上游连接上为**同一事务**写出的那个请求的响应。它是实例之间的对应，不比较内容。

- 合法的转发、重新序列化、自产内容都满足它。
- 代理本地生成的回答：模型中每个回答都要登记所用的响应，因此没有上游响应的纯本地回答**尚不能表示**。
- 只在回答至少写出一个八位组之后才要求。选了但什么都没发，不是通信。

**`ProtocolState`**（`TRSync.ProtocolState`）包括三项：

1. 响应的种类保持不变。这一项对每次登记的转换都要求，包括尚未写出的。
2. 某个事务得到最终响应之后，不再有别的响应归给它。
3. 一端认为连接已切换，当且仅当另一端确实因这个请求切换了。

第三项在两个执行域内都已证明不会违反（`TRSyncRun.no_tunnel`、`TRSyncMake.never_switched`），因为域内没有协议切换。对 HF 的一般连接执行没有证明。

**与原参考规约的差别。** `Sync` 与 `Integrity` 合起来，等于 `Good` 再加上第 2、3 项、`TransactionLink` 和授权（`TRSync.sync_good`）。两个执行域内 `Good` 已经蕴含核心（`TRSyncMake.good_in_step`、`TRSyncRun.run_sync_good`）；域外 `TransactionLink` 更严，见第九节的争议。

## 四、内容替换不变性与它的反面（TR68、TR69）

**不变性。** 两条历史若满足以下条件，则同时一致或同时失步（`TRSync.substitution`）：

- 事务的动作与各条上游连接上的事件相同；
- 每次转换属于同一事务，用同一位置的响应，响应种类相同。

操作、状态码、字段、内容、编码、长度、Trailer 都可以任意不同。在自产表示的域内结论更强：两个执行的请求、源站和代理都可以不同，只要发送次序和“谁得到了哪条响应”相同，判定就相同（`TRSyncMake.same_routes`）。

**适用条件不能省。** 如果换掉的内容改变了长度，从而移动了消息的结尾，连接上的事件就不同了，定理不适用，也不应适用。

**反面。** 判定不能只看字节：

| 见证 | 相同的部分 | 结果 |
| --- | --- | --- |
| `TRSyncEx.same_octets_apart` | 所有连接与所有回答的每个八位组 | 用自己的响应：一致且内容正确；用另一事务的响应：Desync |
| `TRSyncEx.made_or_taken` | 上游连接与写出的回答，内容都是 `other` | 代理自己编造：只违反授权；取自另一事务：Desync |

所以登记“用了哪条响应”是核心所必需的证据，登记“编码与长度”不是。

## 五、历史 21 项逐项检查（TR71）

对象是 SD-II-K 登记为“违反”的 21 项（[`sd-ii-k-v1.md`](https://github.com/tut1vog/fv-http/blob/f4c29c61d087354218a584bbc4d657cba691f0ff/docs/sd-ii-k-v1.md)）。归类按已登记的违反事实进行，属于**定义层**判断；没有逐项把历史事实形式化映射到 `Sync`。

| 单元 | 已登记的违反事实 | 违反的核心条件 | 归类 |
| --- | --- | --- | --- |
| PH-01、03、04、05、07、19、20、21 | 后端在前端认定的结尾之前结束请求，剩余字节成为下一条请求 | 消息边界 | Desync |
| PH-06 | 后端把第二条请求的开头当作第一条的内容 | 消息边界 | Desync |
| PH-08、33 | 超时作答后，把稍后到达的剩余字节当作新请求 | 消息边界 | Desync |
| PH-18 | 缓存命中时未读完的请求内容被当作下一条请求 | 消息边界 | Desync |
| PH-32 | 服务器忽略内容长度，内容成为下一条请求的前缀 | 消息边界 | Desync |
| PH-09、23 | 上游的一条请求在下游被读成两条 | 消息边界、事务身份 | Desync |
| PH-40 | 100 Continue 被当作最终响应 | 协议状态 | Desync |
| PH-42 | 流水线响应的次序被打乱 | 消息归属 | Desync；历史事实仍是条件性的 |
| PH-10 | 字段对前端不可见，对后端可见 | 本身没有 | **视效果而定** |
| PH-24 | 降级后内容的起点不同 | 首部与正文的分界，见第九节 | **视效果而定** |
| PH-29 | 方法中的空格改变了请求行 | 本身没有 | **视效果而定** |
| PH-30 | 空格开头的字段名在降级后成为续行 | 本身没有 | **视效果而定** |

**合计 17 项属于 Desync，4 项视效果而定。** 这里的 17 项是按已登记的机制归类为 Desync 的数量，不是 17 项无条件的历史证明；其中 PH-42 的历史依据仍是条件性的。其余 4 项需要额外的通信效果才能认定，它们原来都依靠 `R3sem`，即字段或方法的解释不同。

- PH-10、PH-30：被隐藏或合并的字段若是 `Content-Length`、`Transfer-Encoding` 一类，结尾会移动，按消息边界判为 Desync（与 PH-01、PH-05、PH-06 相同）；若是普通字段，只是字段解释不同。
- PH-29：请求行改变后，若仍是同一条请求、同样的结尾，只是请求语义被改；若方法在普通方法与 HEAD、CONNECT 之间变化，响应的结尾或协议状态会不同，属于 Desync。
- PH-06 的登记事实包含“后一条请求被读入”。只有双方互相等待而没有误读时，是停滞，不是已发生的 Desync。

现有的联合历史只登记响应的转换，不登记请求的改写。所以这 4 项目前没有形式化见证，也不能由 `Integrity` 判定。

## 六、同一元素的两种作用（TR72）

| 元素 | 作为内容 | 作为分界、状态或身份 | 依据 |
| --- | --- | --- | --- |
| 目标 | 请求了什么资源；弄错是路由或语义错误 | 不参与核心。核心只对应事务实例，不对应资源 | `TRSyncMake.same_routes` 允许请求不同 |
| 方法 | 请求的语义 | 同样的响应字节，对 HEAD 是完整响应，对 GET 不是 | `TRSyncEx.method_roles` |
| 状态码 | 200 变 403：一致，但内容不对 | 最终响应变 100：Desync | `TRSyncEx.status_roles` |
| 长度 | HEAD 响应中的长度只描述表示 | GET 响应的长度决定结尾，长度变小会留下剩余字节 | `TRSyncEx.length_roles` |

规则是统一的：**看它是否改变消息的结尾、事务是否结束，或消息归谁。** 不按字段名分类。`Host`、`Content-Encoding`、`Connection` 按同一规则处理，本轮没有为它们单独给出见证。

## 七、重新评价 PR #913，并与 `Good`、v0.2 比较（TR70、TR73）

| SD-TR-V-C 的见证 | 当时的结论 | 现在的归类 | 依据 |
| --- | --- | --- | --- |
| HEAD 沿用旧长度 | 只说明 v0.2 相对当时的联合参考有遗漏 | 一致，仅表示错误。**不是漏掉的 Desync** | `TRSyncEx.old_length_in_step` |
| 编码没有登记，观察不可区分 | 没有判定器能裁决 `Good` | 两个执行都一致。对核心而言，最终观察**足以**裁决 | `TRSyncEx.same_seen_in_step`、`TRSyncMake.final_judge` |
| 合法的重新编码被判 Viol | v0.2 误拒 | 一致。以 Desync 为准仍是误报 | `TRSyncEx.refused_in_step` |
| 与所选响应无关的自产内容 | 当时列为参考机的遗漏 | 一致，仅违反授权。已撤回“遗漏” | `TRSyncEx.stray_in_step` |
| 回答给错事务，无论转换是否也有错 | 归属错误 | Desync | `TRSyncEx.astray_out` |
| 上游响应未知 | v0.2 误报 Viol | 仍应判证据不足。响应种类不变时，关联冲突不需要上游响应也能判定 Desync | `TRMakeDark.viol_split`、`TRSyncMake.assoc_core` |

`final_judge` 的前提是源站只给出最终响应。它说明所需信息都在观察里，没有给出算法。

**与 v0.2 比较：**

| 执行域 | v0.2 的冲突 | v0.2 的 Safe |
| --- | --- | --- |
| 首轮两跳域，不自产表示 | 恰好是 Desync（`TRSyncRun.conflicts_desync`） | 已了结且没有 Desync（`TRSyncRun.safe_desync`） |
| 含 HEAD 与自产表示，任意代理 | 包含所有 Desync（`TRSyncMake.desync_conflict`）；多出的只涉及读者被误导或长度（`TRSyncMake.conflict_in_step`） | 已了结且没有 Desync（`TRSyncMake.safe_in_step`，要求请求目标都已知） |

这两项都**不需要** SD-TR-V-C 中 `Usual` 的各项条件。原来列出那些条件，是为了让 v0.2 与内容正确性也精确对应。

在代理保持响应种类时，v0.2 中单独的关联冲突 `FConfA` 就恰好是 Desync（`TRSyncMake.assoc_core`）。

三种性质在两个域内的状态：

| 性质 | 首轮两跳域 | 自产表示域 |
| --- | --- | --- |
| Desync 必然触发 v0.2 的冲突 | 已证 | 已证 |
| v0.2 的冲突必然是 Desync | 已证 | **不成立** |
| Safe 排除 Desync | 已证 | 已证，要求请求目标都已知 |

## 八、裁决（TR74）

用户已裁决：采用核心定义；v0.3 暂不启动；SD 2.0 暂不冻结。`Integrity` 保留为独立成果，不是 Desync 成立的必要条件。

**1. 采用 `Sync` 作为 HTTP Desync 的核心定义。** 理由：它与用户给出的四种一致性逐项对应；错误不可修复；内容可替换而判定不变；字节相同也能区分归属；在两个域内与已有结果相容，没有推翻任何定理。

**2. HCC-X v0.3 对 Desync 核心不必要。** v0.2 在两个域内都不漏 Desync，Safe 可靠。原计划的三处修改重新评价如下：

| 原计划的修改 | 对核心是否必要 | 处理 |
| --- | --- | --- |
| 同时登记编码与长度 | 否 | 留给内容完整性，不进入 HCC-X 核心 |
| 允许重新编码 | 否，但 v0.2 把它判为 Viol | 不放宽规则；改为说明冲突属于哪一类 |
| 上游响应未知判为证据不足 | 否，Safe 不变 | 在派生分类中单列为证据不足 |

用户同时批准为 v0.2 增加一个**派生的冲突分类**，v0.2 的定义不变，见 [SD-TR-V-E](sd-tr-v-e.md)：`DesyncConflict` 是已证明的事务失步，`IntegrityConflict` 是已证明的内容、字段或表示错误，`EvidenceGap` 是证据不足。同一观察可以同时属于多类，证据不足不能覆盖已经成立的失步。不能把所有 `FConfA` 都等同于 Desync：`TRSyncMake.assoc_core` 依赖响应种类保持不变等条件。

**3. 暂不设 SD 2.0。** 边界、结束与协议切换在两个域内由系统构造保证，核心的这几项还没有在可能出错的执行上受到检验。

## 九、曾有争议的归类

| 情形 | 归为 Desync 的理由 | 不归的理由 | 裁决 |
| --- | --- | --- | --- |
| 源站颠倒次序作答，代理按八位组的真实来源交付（`TRSyncEx.order_disputed`） | HTTP/1.1 连接上，双方只能按次序对应请求与响应（RFC 9112 §9.3.2）；按这个对应，每条都给错了 | 每个客户端拿到的确实是源站为它生成的内容；`Good` 接受 | **已裁决：属于 Desync。** 由 `TransactionLink` 拒绝；代理事后补偿不能消除。这是构造的历史，不是可达执行 |
| PH-24：首部与内容的分界不同，但整条消息的结尾相同 | 分界也是消息边界的一部分，双方对哪些字节是内容看法不同 | 没有字节移到别的消息，事务关系与状态不变 | **已裁决：条件性 Desync。** 消息内部的结构分界不单独加入核心。若消息实例、起止位置、下一条消息的位置、所属事务都相同，协议状态也相容，这是 HTTP 消息解释的差异；一旦改变归属、结束位置或协议状态，就是 Desync |

源站乱序作答的几种情形：

| 情形 | 裁决 |
| --- | --- |
| 源站先处理完 B 再处理完 A，仍按 A、B 的次序写出 | 不属于 Desync |
| 源站按 B、A 写出，客户端按 A、B 接收 | Desync |
| 源站按 B、A 写出，代理凭额外信息恢复了正确交付 | Desync，最终交付正确 |
| HTTP/2 的不同流颠倒完成次序，流身份正确 | 不属于 Desync |

前三项的依据是 RFC 9112 §9.2 与 §9.3.2：接收方把响应归给最早的、尚未得到最终响应的请求，服务器必须按收到请求的次序写出响应。这张表是裁决，除第三项的构造历史外没有逐项形式化。

## 十、限制

- **两项条件的生效时刻不一致**：`TransactionLink` 只在回答写出至少一个八位组后才要求，`ProtocolState` 的响应种类对尚未写出的转换也要求。前者可能延迟识别源站的乱序作答，后者可能把可撤销的内部选择提前判错。两处已由 [SD-TR-V-E](sd-tr-v-e.md) 确认，修正后的 `Sync2` 已采用为核心定义。
- `Closes` 允许同一事务再次登记同一条最终响应。它没有区分“同一响应分几次写出”与“同一最终响应被完整重复交付”，后者确实没有分量承担，见 [SD-TR-V-E](sd-tr-v-e.md)。

- `Sync` 与通俗意义上的 Desync 是否一致，靠定义对照与第五节的逐项检查支持，不是定理。
- 目标命题“满足事务一致性的执行不会错位、混淆或失步”按定义成立；本轮证明的是它不受内容转换影响，且错误不可修复。没有证明某类代理一定满足 `Sync`。
- 两个域内只有归属与响应种类可能出错。边界、结束与协议切换总是正确，核心的这几项没有可达的反例。
- 联合历史只登记响应的转换，不登记请求的改写；纯本地生成的回答不能表示。
- `Closes` 按登记顺序陈述，只涉及归给同一事务的响应。
- 没有多条上游连接、边收边转发、缓存、重试、HTTP/2 与 HTTP/3。单侧 HTTP/2 流映射到错误的 HTTP/1.1 事务，只在首轮域中以归属错误出现。
- 历史 21 项的归类是定义层判断，没有新的历史证据。

## 十一、任务与文件

| 编号 | 结果 | 依据 |
| --- | --- | --- |
| TR65 | 三类性质分开定义 | 第一节，`theories/TRSync.v` |
| TR66 | `Transformation` 的每项义务已归类，并证明等价 | `TRSync.faithful_split`、`TRSync.transformation_split` |
| TR67 | 两个独立定义，错误不可修复 | `TRSync.state_prefix`、`TRSync.link_prefix` |
| TR68 | 历史与执行两层的不变性 | `TRSync.content_free`、`TRSyncMake.same_routes` |
| TR69 | 两组可达见证 | `theories/TRSyncEx.v` |
| TR70 | 各见证重新归类 | 第七节 |
| TR71 | 17 项属于，4 项视效果而定 | 第五节 |
| TR72 | 四种元素的两种作用 | 第六节 |
| TR73 | 与 `Good`、v0.2 在两个域内比较 | `theories/TRSyncMake.v`、`theories/TRSyncRun.v` |
| TR74 | 已裁决：采用核心定义；v0.3 暂不启动；SD 2.0 暂不冻结 | 第八节 |
