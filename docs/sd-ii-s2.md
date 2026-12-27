# SD-II-S 第二轮：工作集合其余单元在冻结 HCC v1 上的评价

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮按 SD-II-S-I 评审第九节的顺序进行：先把 PH-05、PH-18、PH-19 迁到 HCC v1，再用额外组件的划分重新评价 PH-03、PH-07，用固定的目标身份重新评价 PH-54，然后检查其余的边界、字段与响应单元，最后汇总各单元不能定为严格的原因。HCC v1 不改（冻结锚点与第一轮相同：合并提交 `2a69a5a54c4176b9418e89d1a96b7df80cf93d5f`，审核提交 `0bd617f5718b2e6ee2dda0e9a19eb24073121613`，登记核对候选文件的 SHA-256）。定理在新文件 `theories/SHist2.v`、`theories/SHist2Ex.v` 中，登记在 `evidence/sd-ii-s/s2.json`，由 `scripts/check-sd-ii-s2.py` 检查。只使用 `evidence/eval/evidence.json` 中冻结的公开事实，不复现任何现象。

## 五个问题

1. **本轮使统一的安全定义向前推进了什么？** 定义没有改变。工作集合的 20 个单元现在都在冻结的 HCC v1 上有了事实谓词、推导、非空实例和针对性对照。请求边界的三种形状（读取起点落在写出之内、读取越过下一条写出的起点、额外组件的划分与读取冲突）和字段集合的分歧，都直接写在 HCC v1 的观察上，不再经过 SD-II-L 的 `jexec`。
2. **本轮解决了哪项现实 HTTP 语义或安全定义问题？** 三个问题。CL.0 类事实（PH-05、PH-18）用写方的内容起点 `qs` 表示“把内容当作下一个请求的开头”。PH-03、PH-07 的防火墙划分进入 HCC v1 的上游组件观察 `ux`，“同一段字节”这个标记有了来源依据（F-149、F-151）。PH-54 用 HCC v1 的固定目标身份表示：绝对形式优先（RFC 9112 §3.2.2）。检查中发现固定身份会接受空主机的 `http` 目标，而 RFC 9110 §4.2.1 要求接收方拒绝。本轮只登记这一点（S2-4），不修改 HCC v1。
3. **本轮新增或保留了哪些严格历史解释？** 用户复审批准四项严格对应：PH-05、PH-18（限进入 Pingora 的 HTTP/1.1 一跳）、PH-19（限降级后的 HTTP/1.1 一跳），以及 PH-10（限字段可见性分歧）。PH-10 是继 PH-24 之后，HCC v1 上第二项严格的非请求边界历史对应。PH-33 未获批准：Varnish 与 Apache 的事实被混用，已分开登记，两个实例都是条件对应。其余七项条件对应保持不变。第一轮的 PH-13、PH-39 经复审保留条件性。HCC v1 上已批准的严格对应因此从 4 项增加到 8 项。
4. **距离当前阶段交付还剩哪些真正的阻塞项？** 本轮已通过复审，合入。严格对应的范围限于已形成完整读取的实例（S2-7），部分读取与超时（PH-06、PH-22、PH-33）转入第三轮。
5. **下一轮是否可以进入下一个阶段？** 可以。用户已批准 SD-II-S 第三轮。

## 方法

方法与第一轮相同。每个单元给出事实谓词 `F_h`（HCC v1 观察上的谓词）、冻结事实、表示（属于经过审查的外部依据，不在 Rocq 中），以及三条定理：

- 推导：`forall e, HCCv1.WF e -> F_h e -> HCCv1.Viol e`；
- 非空：存在良构观察满足 `F_h`（`SHist2Ex.*_inhabited`）；
- 针对性对照：一个由自身证明为一致（或 Safe）的观察，在它上面直接证明 `F_h` 不成立（`SHist2Ex.c*`）。`SHist2.controls2`（Safe 推出事实不成立）只由推导与裁决互斥得到，不代替针对性对照。

几条请求事实先推出 `SHist2.ReadInside`：PH-01 的边界形状，直接写在观察上。由它推出违反用的是 `SHist2.read_inside`，408 例外也已覆盖（`SHist2.inside_not_hccixr`：408 例外只改写方的记录，不改读取）。

## 结果

| 单元 | 冻结事实 | 事实谓词 | 推导 | 非空 | 对照 | 等级 |
| --- | --- | --- | --- | --- | --- | --- |
| PH-05 | F-058、F-059、F-210、F-226、F-227、F-228 | `SHist2.BodyAsNext` | `SHist2.body_next` | `SHist2Ex.ph05_inhabited` | `SHist2Ex.c05` | 严格（已批准） |
| PH-18 | F-139、F-140、F-141、F-143 | `SHist2.BodyAsNext` | `SHist2.body_next`、`SHist2.body_next_client` | `SHist2Ex.ph05_inhabited` | `SHist2Ex.c05` | 严格（已批准），限进入 Pingora 的 HTTP/1.1 一跳 |
| PH-19 | F-015、F-017、F-018、F-019 | `SHist2.EarlyCut` | `SHist2.early_cut` | `SHist2Ex.ph19_inhabited` | `SHist2Ex.c19` | 严格（已批准），限降级后的 HTTP/1.1 一跳 |
| PH-03 | F-148、F-149、F-261 | `SHist2.ComponentSplit` | `SHist2.component_split` | `SHist2Ex.ph03_inhabited` | `SHist2Ex.c03` | 条件 |
| PH-07 | F-150、F-151 | `SHist2.ComponentSplit` | `SHist2.component_split` | `SHist2Ex.ph07_inhabited` | `SHist2Ex.c03` | 条件 |
| PH-54 | F-224、F-225 | `SHist1.TargetSplit` | `SHist2.ph54` | `SHist2Ex.ph54_inhabited` | `SHist2Ex.c54` | 条件 |
| PH-06 | F-091、F-092、F-095、F-154、F-155 | `SHist2.ReadOver` | `SHist2.read_over` | `SHist2Ex.ph06_inhabited` | `SHist2Ex.c06` | 条件 |
| PH-22 | F-175、F-176、F-177 | `SHist2.ReadOver` | `SHist2.read_over` | `SHist2Ex.ph06_inhabited` | `SHist2Ex.c06` | 条件 |
| PH-10 | F-088；F-085（术语依据） | `SHist2.FieldSplit` | `SHist2.field_split` | `SHist2Ex.ph10_inhabited`、`SHist2Ex.ph10b_inhabited` | `SHist2Ex.c10` | 严格（已批准），限字段可见性分歧 |
| PH-20 | F-021、F-022、F-023 | `SHist2.EarlyCut` | `SHist2.early_cut` | `SHist2Ex.ph19_inhabited` | `SHist2Ex.c19` | 条件 |
| PH-21 | F-062、F-063 | `SHist2.BodyAsNext` | `SHist2.body_next` | `SHist2Ex.ph05_inhabited` | `SHist2Ex.c05` | 条件 |
| PH-32 | F-064、F-065、F-066、F-070 | `SHist2.BodyAsNextO`（客户端一跳） | `SHist2.body_next_client` | `SHist2Ex.ph05_inhabited` | `SHist2Ex.c05` | 条件 |
| PH-33（Varnish） | F-073 | `SHist2.EarlyCut` | `SHist2.early_cut` | `SHist2Ex.ph19_inhabited` | `SHist2Ex.c19` | 条件 |
| PH-33（Apache） | F-074、F-077 | `SHist2.EarlyCut` | `SHist2.early_cut` | `SHist2Ex.ph19_inhabited` | `SHist2Ex.c19` | 条件 |

工作集合的其余七项沿用已有结论：PH-01、PH-09、PH-23 是 HCC v1 上的严格对应（`HCCv1.ph01`、`HCCv1.ph23`）；PH-24 严格（已批准）；PH-13、PH-39、PH-40 见第一轮。

## 一、PH-05、PH-18、PH-19 迁到 HCC v1

冻结时这三项是局部事件谓词层面的严格对应。SD-II-L 没有为它们登记 `jexec` 上的事实，所以没有到 HCC v1 的完整链条（R-V-5）。本轮不经过 `jexec`，直接在 HCC v1 的上游一跳上写事实谓词。

**PH-05（CL.0）。** F-058 说前端按 Content-Length 转发，后端完全忽略它，把内容当作第二个请求方法的开头。F-227、F-226 是同一机制的另一实例（前端带上 GET 的内容，后端不读取），F-210 说转发的内容被源站当作下一个请求。表示（`SHist2.BodyAsNext`）如下：

- 写方的第 `j` 个请求是 `(a, b)`，内容从 `a + n` 开始（写方视图的 `qs`），内容不空；
- 读方有一次不空的读取恰好从 `a + n` 开始。

这次读取的起点落在写出之内，所以推出 `ReadInside`（`SHist2.body_inside`），再推出违反（`SHist2.body_next`）。F-058 逐字给出了两种读法和后果。

**PH-18（Pingora 缓存命中）。** F-140 说启用缓存时，读完请求内容的逻辑在命中时被跳过；F-141 说未读的内容留在 HTTP/1.1 连接上；F-143 说它被误当作下一个请求的开头。事实谓词与 PH-05 相同，读方是 Pingora。来源只给出部分拓扑（F-139：同一 HTTP/1.1 连接上的后续请求），所以给了两条推导：Pingora 是上游一跳的读方时用 `SHist2.body_next`；Pingora 是代理、读的是客户端一跳时用 `SHist2.body_next_client`。两种情况下事实谓词都只涉及进入 Pingora 的那一跳。

**PH-19（H2.CL，Netflix）。** F-017 说前端降级时不核对 content-length；F-018 说后端因此提前结束请求，剩余数据被当作另一个请求的开头。表示（`SHist2.EarlyCut`）如下：

- 写方的第 `j` 个请求是 `(a, b)`；
- 读方的第 `j` 个请求是 `(a, b')`，`a < b' < b`；
- 读方有一次不空的读取从 `b'` 开始。

推导是 `SHist2.early_cut`（经 `SHist2.cut_inside` 推出 `ReadInside`）。与 PH-24 一样，限降级后的 HTTP/1.1 一跳，“同一请求”采用该次降级交换的局部编号。

三项的对照是 `SHist2Ex.c05`、`SHist2Ex.c19`：读方取走写方的整个请求，内容也读完。观察一致，事实不成立。

## 二、PH-03、PH-07：额外组件的划分

Q 阶段与 SD-II-R-I 的结论是：PH-03、PH-07 在带组件观察的判定上可以推出违反（`RHccI.xparse_start_inside`、`RHccI.xparse_two_in_one`），但两个标记 `cduty`（组件的解析是协议或安全决定）与 `csame`（作用于这条连接的同一段字节）需要事实单独支持（R-I-7、R-I-10）。

在 HCC v1 上，组件观察就是上游一跳的 `ux`。事实谓词 `SHist2.ComponentSplit` 要求 `ux` 中有一个相关组件，它的划分与读方的读取构成 `StartInside` 或 `TwoInOne`。推导是 `SHist2.component_split`，组件在列表中的位置不限（`SHist2.comp_not_hccix`），408 例外也已覆盖（`SHist2.comp_not_hccixr`）。组件观察用 `SHist2Ex.ex` 表示，良构与一致分别由 `SHist2Ex.wf_ex`、`SHist2Ex.consistent_ex` 给出。

- **PH-03（IIS 48K，F-148、F-149、F-261）。** 防火墙 FW-1 把超过 49152 字节的部分当作内容，IIS/5.0 在该处结束请求，开始解析新请求。非空实例 `SHist2Ex.ph03_inhabited`：写方没有记录，即攻击者的客户端；防火墙把 `[0, 6)` 当作一条报文，IIS 读出 `[0, 3)`、`[3, 6)`。
- **PH-07（CRLF SP CRLF，F-150、F-151）。** 防火墙把后续行当作续行，即一条报文；IIS/5.0 把同一输入解释为两个请求（`SHist2Ex.ph07_inhabited`）。

标记的依据：

| 标记 | 依据 | 结论 |
| --- | --- | --- |
| `csame` | F-149 说的“it”与 F-151 说的“this input”是同一段输入：FW-1 与 IIS/5.0 对同一段字节作出两种解释 | 有依据 |
| `cduty` | 冻结事实只把 FW-1 称为防火墙（F-149、F-261），没有说它的划分决定了它的放行或拦截 | 没有依据 |

所以两项仍是条件对应，但前提从两个缩小为一个：防火墙的消息划分是它的协议或安全决定的依据（S2-3）。没有标记时事实不成立（`SHist2Ex.ph03_marks`）。对照 `SHist2Ex.c03`：防火墙与 IIS 作同样的划分，观察一致，事实不成立。

PH-03 的另外两组事实另作说明。F-145 至 F-147 是缓存服务器取最后一个 Content-Length、Web 服务器取第一个，没有给出读取边界。F-259、F-260 中，代理按第二个 Content-Length 取 54 字节内容，Web 服务器按第一个认为没有内容。这正是 `BodyAsNext` 的前半；后半（下一次读取从内容起点开始）没有逐字陈述。

## 三、PH-54：固定的目标身份

F-224 说 Varnish 忽略请求行中畸形的绝对 URI，从 Host 字段取主机；F-225 说 NGINX 宽松地解析畸形 URI，从中取主机，忽略 Host 字段。HCC v1 比较的是每一方自己确定的身份（`RCore5.tview_of`，绝对形式优先，RFC 9112 §3.2.2）。非空实例 `SHist2Ex.ph54_inhabited` 如下：

- NGINX 的视图来自绝对形式 `http://b/x`，身份是 `b`；
- Varnish 的视图来自 Host 字段 `a`；
- 两个身份不同，`SHist1.TargetSplit` 成立，推导 `SHist2.ph54`。

这个见证用的是正常的绝对形式目标，没有表示历史材料中的畸形 URI，所以只是条件性的机制见证。对照 `SHist2Ex.c54`：绝对形式 `http://a/x` 与 Host 字段 `a` 是两种形式、同一身份（`SHist2Ex.tabs_ta`），观察一致，事实不成立。

等级仍是条件性，比 SD-II-R 的“潜在”前进了一步，有了具体观察与对照。缺的有三项：

- 拓扑：哪一方写、哪一方读，冻结事实没有给出；
- 两个身份不同：与 PH-13 相同，URI 中的主机与 Host 字段的值是否不同，来源没有逐字说明；
- 后果：来源没有给出。

**固定身份的一个缺口。** `SHist2Ex.empty_host`：对 `http://b@/x`，固定身份给出 `TIdent`，主机为空。RFC 9110 §4.2.1 要求接收方把空主机的 `http` URI 当作无效而拒绝。所以一个记录了这种身份的观察会被当作目标完整。`https` 相同（`SHist2Ex.empty_host_https`，RFC 9110 §4.2.2）。

复审裁决（F192）：接受这一发现，归类为目标身份解释的适用范围缺口，不是已证明的漏判。两个组件可能一致地实现了同一种不合规行为，由此推不出它们之间发生了失步。所以：

1. HCC v1 保持冻结。
2. HTTP 与 HTTPS 的空主机限制一并登记（S2-4）。
3. HF 的最终定义已有拒绝义务：`HFResource.HttpUri` 要求 `http`、`https` URI 的主机不空（`HFResource.http_uri_ok_iff` 给出可判定的检查），注释写明“发送方不写、接收方拒绝”；服务器一侧有 `HFServerInterim.empty_target`、`HFServerInterim.deny_head`（绝对形式优先，主机为空时拒绝）。缺口在 HCC v1 使用的身份构造 `SNTarget.hident`、`SNTarget.tclass_of`：它们没有引用 `HttpUri`，所以 HF 的义务没有传到 HCC v1 的身份上。HF 不改。
4. 后续候选在无法判定有效资源身份时优先判为 `Gap`。
5. 不把所有 RFC 不合规行为都直接判为 `Viol`：消息处理是否正确与是否失步是两个问题（DCore v0.1 的教训）。

## 四、其余单元

**PH-06（0.CL）。** F-091 说前端看不到 Content-Length，把后续数据当作第二个请求的开头；F-092 说后端看得到，等待内容。表示为 `SHist2.ReadOver`：后端的一次读取越过前端下一条写出的起点（`SNSource.Straddles`），推导 `SHist2.read_over`（408 例外见 `SHist2.over_not_hccixr`）。条件性：推导要求这次读取完成。F-092、F-093 说通常的结果是死锁，F-095 用的是假设语气（“would result in”）；Watchfire 的 F-154、F-155 给出了代理的假设和后果，没有给出后端读取的边界。

**PH-22（FrameShifter 黑洞）。** F-177 说代理发出内容不完整的 HTTP/1 请求；F-176 说随后转发的请求被当作内容，从未被处理。形状同样是 `ReadOver`，但“从未被处理”说明源站这次读取可能一直没有完成，属于部分读取（`ip`），而 `ReadOver` 只看完成的读取。部分读取越过写方边界的情形本轮没有推导（S2-2）。

**PH-10（字段集合）。** F-088：ALB 后的 IIS，被混淆的畸形 Host 字段 ALB 看不到，后端看得到。表示（`SHist2.FieldSplit`）：前端写出的第 `j` 个请求与后端的第 `j` 次读取是同一个请求，两方的字段列表都已记录，且在某个字段名上的值不同（`RField5.fsame` 不成立）。ALB 的字段列表里没有这个 Host，后端的有，所以 Host 一名的值不同，无论请求中是否另有正常的 Host。推导 `SHist2.field_split`：`qok` 要求字段列表 `fsame`。拓扑（F-088：ALB 转发给 IIS）和两种读法都已陈述，复审批准为严格（F-088；F-085 是 H-V 术语的依据：被遮蔽的字段一方可见、另一方不可见）。严格的范围：同一跳、同一请求、双方的字段解释都已观察到、Host 字段的可见性差异使字段值序列不同。不据此宣称双方选择了不同资源，也不宣称某项授权检查已经失效。`SHist2Ex.ph10b_inhabited` 是更贴近历史的见证（F190）：双方都看到普通字段，后端另外识别出前端看不到的 Host。F-200、F-201（Python 把单独 CR 当作字段分隔符）没有给出写方，不计入。

**PH-20（H2.TE，ALB）。** F-022 说降级后后端以 TE 为准，提前结束请求内容；F-023 说后端提前停止解析，可以重定向任意用户。形状是 `EarlyCut`。条件性：剩余数据成为下一次读取的开头没有逐字陈述，是从后果（重定向任意用户）推断的。

**PH-21（H2.0，amazon.com）。** F-062 说对发往 `/b/` 的请求忽略 CL；F-063 说其他用户的完整请求被存入攻击者的购物清单。形状是 `BodyAsNext`。条件性，原因同 PH-20：下一次读取从内容起点开始，是从 F-063 的后果推断的。

**PH-32（客户端侧 desync，Akamai）。** F-070 说 Akamai 发重定向时忽略 Content-Length，把内容留在连接上；F-065 说第一个请求使浏览器的连接失步。这一跳是浏览器到前端，读方是前端，用客户端一跳上的 `SHist2.body_next_client`。条件性：下一次读取从留下的内容开始，由“留在连接上”和 F-065 推断，没有逐字陈述。

**PH-33（暂停 desync）。** 复审后分为两个实例（F191），不把不同实现的内部执行事实拼成一条对应：

- **Varnish（F-073）。** Varnish 超时后只读了半个请求却保留连接，客户端随后发送的后半部分被当作新请求。机制描述明确，但超时时只读了部分请求，不必然意味着读方把这一部分登记成了一条完整的 HTTP 请求，而 `EarlyCut` 要求读方的第 `j` 个请求是一次完整读取。超时前的读取是完整消息、部分读取还是放弃处理，来源没有说明。条件性，前提是超时前的读取是一条完整读取；不需要这一前提的推导（部分读取或放弃）转入第三轮。
- **Apache（F-074、F-077）。** F-074 说 Apache 在服务器自行生成响应的端点上同样受影响，F-077 说针对独立 Apache 站点的攻击成功。两者不能说明 Apache 有 F-073 描述的全部内部读取行为。条件性，前提是 Apache 的读取行为与 Varnish 相同。

## 不严格的原因

| 原因 | 单元 | 能否在模型中补齐 |
| --- | --- | --- |
| 关键读法由后果推断，没有逐字陈述 | PH-20、PH-21、PH-32 | 否，需要来源 |
| 读方的读取没有完成（死锁或黑洞），`ReadOver` 只看完成的读取 | PH-06、PH-22 | 部分可以：推导部分读取越过写方边界的情形（S2-2） |
| 组件标记 `cduty` 没有依据 | PH-03、PH-07 | 否，需要来源 |
| 拓扑没有给出，两个身份不同没有逐字陈述，没有后果 | PH-54 | 否 |
| 两个目标身份不同没有直接依据（F-216 的“另一主机”是整理者的解释） | PH-13 | 第三轮复核来源（F187） |
| `OverRead` 要求此前的响应都已正确对应，F-033 没有说明 | PH-39 | 可以：第三轮证明不要求共同前缀的一般命题（F188） |
| 超时前的读取是否完整；Apache 缺内部读取事实 | PH-33 | 部分可以：第三轮处理部分读取与放弃 |
| 后端视图中的状态码是不是 100 没有逐字陈述 | PH-40 | 否 |
| 从 F-025 推出 F-026 缺后端逐条回答、前端按序回传的前提 | PH-23 的 F-026 | 否，需要来源 |

这些都是证据或表示方面的缺口，HCC v1 的定义本身没有阻止任何一项。唯一的定义缺口是 S2-4（固定身份接受空主机），它不影响本轮任何一项推导。

## 复审裁决（F189–F193）

| 单元 | 申请 | 裁决 |
| --- | --- | --- |
| PH-05 | 严格 | 批准：来源明确说内容被当作下一个请求的开头 |
| PH-18 | 严格 | 批准，限进入 Pingora 的 HTTP/1.1 一跳 |
| PH-19 | 严格 | 批准，限降级后的 HTTP/1.1 一跳 |
| PH-10 | 严格 | 批准，限字段可见性分歧，不扩展到目标身份 |
| PH-33 | 严格 | 不批准：Varnish 与 Apache 的事实被混用（F191） |

**F189，完整读取。** `BodyAsNextO` 与 `EarlyCutO` 都要求后续读取在 `ir` 中，即完整读取。所以这次批准的严格对应限于已经形成完整后续读取的实例；只开始了下一次解析、尚未读完的执行不在其内（S2-7）。第三轮处理这一点，同时处理 S2-2 的 PH-06、PH-22。HCC v1 不需要修改：`ILAlign` 已经分别约束 `ip` 的起点与终点。

**严格对应的证据边界。** 历史材料到观察事实的映射经过人工审查；从观察事实到 `HCCv1.Viol` 的蕴含由 Rocq 证明。

## 统计

| 指标 | HCC v1 冻结时 | 本轮裁决后 |
| --- | --- | --- |
| 原始历史基准 | 47 | 47 |
| 协议层工作集合 | 20 | 20 |
| 在 HCC v1 上有事实谓词、推导、非空与针对性对照的单元 | 3 | 20 |
| 已批准的严格对应 | 3 | 8 |
| 非请求边界的严格对应 | 0 | 2（PH-24、PH-10） |
| 工作集合中剩余的条件对应 | — | 12 |

八项严格对应：PH-01、PH-05、PH-09、PH-10、PH-18、PH-19、PH-23、PH-24。其中六项属于请求边界机制，两项是此前在统一候选上没有严格对应的语义分歧。第一轮结束时在 HCC v1 上有完整表示的是七个不同的历史单元（PH-01、PH-09、PH-23 与第一轮的五个单元中 PH-23 的 F-026 重复），不是八个。

## 限制

| 编号 | 内容 | 状态 |
| --- | --- | --- |
| S2-1 | 复审已定级：PH-05、PH-18、PH-19、PH-10 严格，PH-33 两个实例条件性 | DONE |
| S2-2 | 部分读取越过写方边界（PH-06、PH-22）没有推导 | OPEN |
| S2-3 | PH-03、PH-07：防火墙的划分是否决定它的放行或拦截（`cduty`），冻结事实没有给出 | OPEN |
| S2-4 | HCC v1 的固定身份接受空主机的 `http`、`https` 目标（`SHist2Ex.empty_host`、`SHist2Ex.empty_host_https`），RFC 9110 §4.2.1、§4.2.2 要求拒绝；HF 已有拒绝义务（`HFResource.HttpUri`），没有传到 `SNTarget` 的身份构造；HCC v1、HF 未修改 | OPEN |
| S2-5 | PH-20、PH-21、PH-32 的下一次读取由后果推断 | OPEN |
| S2-6 | PH-18 的拓扑只给出部分，PH-32 在客户端一跳上：推导只涉及进入读方的那一跳 | OPEN |
| S2-7 | 严格对应限于已形成完整后续读取的实例；部分读取的后续解析没有覆盖（F189） | OPEN |
| S2-8 | PH-33 的 Varnish 实例：超时前的读取是完整消息、部分读取还是放弃处理没有来源；Apache 实例缺内部读取行为的事实（F191） | OPEN |
| R-V-5 | PH-05、PH-18、PH-19 没有到 HCC v1 的完整链条：本轮直接在 HCC v1 上推导，不经过 `jexec`，复审批准 | DONE |
