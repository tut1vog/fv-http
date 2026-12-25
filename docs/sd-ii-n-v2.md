# SD-II-N 报告：字段与消息内容的安全语义（第二轮）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮研究的问题：两个 HTTP 组件对同一条消息的字段或内容理解不同，什么时候构成违反？源码是 `theories/SNField.v`，登记是 `evidence/sd-ii-n/fields.json`，检查程序是 `scripts/check-sd-ii-n2.py`。全部定理在全局上下文下闭合（Print Assumptions）。第一轮（请求目标）见 [`sd-ii-n-v1.md`](sd-ii-n-v1.md)。

本报告不预设以下任意两项等价：字段表示不同、字段解释不同、消息内容不同、安全决定失效、Desync 发生。它们之间的联系逐项依据 HTTP 语义建立（第 6 节），只建立到“某个决定可以看到这一差异”为止。

## 0. 结论

1. **字段的独立语义取自 HF。** 列表字段按成员读（`Spec.list_elems`），所以接收方合并的多行（RFC 9110 §5.3，`HFField.Combines`）含义相同。其他字段按值逐字节读：在引号字符串内每个字节都有含义（RFC 9110 §5.6.4，`HFMessage.Means`）。`FKeep n fs fs'` 表示字段 `n` 含义相同。修订后（SDII-F94，第 11.1 节），Accept-Encoding 还要比较字段是否存在：只比较成员会把“没有这个字段”和“字段存在但值为空”看成相同，而 RFC 9110 §12.5.3 给两者不同的含义。
2. **`hnf` 的字段规范形两头都错。** 它逐行比较、修剪空白并压缩空格串。
   - 误判：接收方合并两行 Accept，违反 `R3keep`，含义不变（`combine_misjudged`）。
   - 漏判：引号字符串内两个空格读成一个，满足 `R3keep` 与 `R3sem`，值已经改变（`quote_missed`）。
3. **HF 自己的合法代理转发违反 `R3keep`。** `HFProxy.relay_req` 移除 Connection 及其所列选项，把 chunked 换成长度，并加上 Via。`HFProxy.relay_req_ok` 证明这满足 `FwdReq`。对一切按 Proxy 角色可接纳的策略，这次转发都违反 `R3keep`（`fwd_misjudged`），原因是 Via 等字段在 `HIAdmit` 中没有授权依据。候选 `R3h` 在这次转发上成立。
4. **谁可以改什么，按角色区分（SD346-F）。** 线路一跳上没有人可以改变消息，所以比较所有字段，包括分帧字段：只有读方看到的 Transfer-Encoding 违反 `R3h`（`wire_te`）。代理一跳上只比较端到端字段（`e2e`，RFC 9110 §7.6.1，`HFProxy.EndToEnd`）；其余字段由代理重新生成，是否合规由 `HFProxy.FwdReq` 判断，属于协议要求。
5. **内容取 HF 的 `ms_content`（SD344-C）。** 内容是去掉传输编码之后的数据，即视图的 `vcontent`。线路上的分帧（chunked 或长度）不是内容；怎样解释内容（Content-Encoding、Content-Type）在字段里。`R3keep` 的内容部分已经是这个意义，内容转换的误判都来自分帧字段（第 3 点）。未经授权的内容改变违反 `ContentIntegrity`；被授予内容的一步可以改变内容（`content_grant`）。这只是授权对照，说明授权豁免会生效；HF 还没有具体的合法内容转换语义，所以“有 HTTP 依据的内容转换被正确接受”登记为依赖 HF 的任务（第 11.4 节）。视图的内容与字段就是 HF `request_msg` 的 `ms_content` 与 `ms_headers`（`vcontent_ms`）。
6. **候选 `R3h`（SD349）。** 它由五部分组成：`SourceExists`、`MethodKept`、`TargetIntegrity`（第一轮的 `R3tc`）、`FieldIntegrity`、`ContentIntegrity`。它与 `R3keep` 互不蕴含（`keep_h_apart`）。
7. **差异与决定的联系（SD348）。**
   - 内容不同，当且仅当存在一个只读内容的判断，对一个视图成立、对另一个不成立（`content_decision`）。
   - 列表字段含义相同，当且仅当它的成员的每一种读法都相同（`field_decision`，即 `HFField.generic_ok` 的读法）。
   
   这两个定理只证明**观察可区分性**：证明中构造的判断就是“等于其中一个视图”，对任何两个不同的对象都能这样构造。它们不说明有独立依据的决定失效（SDII-F95）。第 11.2 节用一个预先定义的 HTTP 决定（内容编码协商，RFC 9110 §12.5.3）做对照：`R3h` 保持它（`ae_hop`），但字段差异不一定改变它（`ae_dup`），而它的改变也只是协议决定的改变，不是安全授权失效。SD348 部分完成。

## 1. `hnf` 实际保持了什么（SD344-F）

`hnf (HField nm)` 是 `SDSemPolicy.fnorm (field_values nm fs)`：

- 名字为 `nm` 的各行，按顺序，名字不区分大小写；
- 每个值修剪两端空白，并把连续的 SP 压成一个。

它与 HF 的读法有三处不同：

| 方面 | `hnf` | HF | 后果 |
| --- | --- | --- | --- |
| 多行与合并 | 逐行比较 | 列表字段按成员读，合并不改含义（`HFField.combine_elems`） | 误判（`combine_misjudged`） |
| 值内的空白 | 压缩 SP 串 | 逐字节；引号字符串内的空白有含义 | 漏判（`quote_missed`） |
| 哪些字段要保持 | 全部，授权只能按名字静态给出 | 代理只转发端到端字段，其余重新生成（`HFProxy.FwdReq`） | 误判（`fwd_misjudged`） |

第三行的原因在于授权是静态的：Connection 所列的选项按消息变化，而 `HIAdmit` 的 Proxy 角色只能对固定的逐跳名单给出依据，Via、Content-Length 则没有依据。

## 2. 具体对照（SD345-F、SD345-C）

| 定理 | 一跳 | 改变 | `R3keep` | `R3h` |
| --- | --- | --- | --- | --- |
| `fwd_misjudged` | 代理（HF `relay_req`） | 移除 Connection 与 X-Foo，chunked 换成长度，加 Via | 对一切 Proxy 可接纳策略都不成立 | 成立 |
| `combine_misjudged` | 线路 | 两行 Accept 合并为一行 | 不成立 | 成立 |
| `quote_missed` | 线路 | `filename="a  b"` 读成 `filename="a b"` | 成立（`R3sem` 也成立） | 不成立 |
| `wire_te` | 线路 | 只有读方看到 `Transfer-Encoding: chunked` | — | 不成立 |
| `content_grant`（授权对照） | 线路、内容被授予的一步 | 内容改变 | — | 线路上不成立；被授予时 `ContentIntegrity` 成立 |
| `ae_missed`（F94） | 线路 | Accept-Encoding 从无到有、值为空 | 不成立 | 修订前成立，修订后不成立 |
| `regen_unchecked`（F96） | 代理 / 线路 | 保留 chunked，另加 Content-Length: 5 | — | 代理一跳成立（`FwdReq` 不成立），线路一跳不成立 |

`e2` 直接构造两个视图。`fwd_misjudged` 的第二个视图来自 HF 的 `relay_req`，并有 `FwdReq` 证明；其余对照没有证明来自同一个 HF 合法执行。

## 3. 谁可以改变什么（SD346-F）

| 一跳 | 必须保持的字段（`covered`） | 其余字段 |
| --- | --- | --- |
| 线路 `Wire` | 全部（Host 由目标部分判断） | — |
| 代理 `Proxy` | 端到端字段 `e2e`：不在 Connection 所列选项、`HFProxy.hop_known`、`HFProxy.remade_req` 中 | 由代理重新生成，合规性由 `HFProxy.FwdReq` 判断 |
| 网关 | 同代理，另加按部署授予的方面（`gT` 与 `granted`） | 同上 |

这里区分了三件事：
- 逐跳字段处理与重新生成：协议要求，由 `FwdReq` 判断；
- 正常代理转换：端到端字段不变；
- 未经授权的语义改变：违反 `FieldIntegrity`。

分帧字段在线路一跳上仍然比较，因为同一字节的写方与读方对 Transfer-Encoding 或 Content-Length 看法不同，正是历史现象的来源（第 7 节）。

## 4. 候选 `R3h`（SD349）

| 部分 | 内容 | 来源 |
| --- | --- | --- |
| `SourceExists` | 每个读到的消息都有来源 | 第一轮 |
| `MethodKept` | 未授予方法时方法不变 | `R3keep` 的方法部分 |
| `TargetIntegrity` | 第一轮的目标完整性 | `R3tc` |
| `FieldIntegrity` | 该跳必须保持且未被授予的字段（Host 除外）满足 `FKeep` | 本轮 |
| `ContentIntegrity` | 未授予内容时内容（`ms_content`）不变 | 本轮 |

`R3keep` 保留为旧版回归基线。`DCore02`、`DCore02t` 不改；`R3h` 尚未接入联合定义。

## 5. 违反可靠性（SD347-F、SD347-C）

| 方向 | 结论 | 定理 |
| --- | --- | --- |
| $\neg R3keep$ ⇒ 字段含义改变 | 不成立 | `combine_misjudged`、`fwd_misjudged` |
| $R3keep$ ⇒ 字段含义保持 | 不成立 | `quote_missed` |
| $R3keep$ ⇒ $R3h$，$R3h$ ⇒ $R3keep$ | 都不成立 | `keep_h_apart` |
| 原始内容不同 ⇒ 未授权时 `ContentIntegrity` 不成立 | 成立 | `content_differs`、`content_grant` |
| 内容不同 ⇒ Desync | 没有证明，也不假定 | — |

`FieldIntegrity` 的违反，按定义就是某个必须保持的字段含义改变，这一点不计为新的可靠性成果。它的安全意义在第 6 节。

## 6. 差异与决定（SD348）

- `content_decision`：两个视图内容不同，当且仅当存在一个只读内容（`HISem.Reads` 只依赖 `HContent`）的判断，对一个成立、对另一个不成立。
- `field_decision`：列表字段 `FKeep` 成立，当且仅当它的成员的每一种读法 `g (list_elems ...)` 都相同。这是 HF 认为合并不改变含义的那一类读法（`HFField.generic_ok`）。

两者合起来只说明：`R3h` 的字段与内容部分报告的差异，在观察上可以区分。证明中的判断由被比较的视图本身构造，所以这不是“独立安全决定失效”（SDII-F95）。预先定义的决定见第 11.2 节。

## 7. 历史覆盖回归

基线维持：研究范围 47，定义层覆盖 21，Kettle 子集 16/24，限定历史对应 4，条件性历史对应 1，直接依据 Kettle 事实的限定对应 2。

| 单元 | 发生差异的部分 | `R3h` 的依据 | 与第一轮相比 |
| --- | --- | --- | --- |
| PH-10 | 只有后端看到的字段 | 线路一跳上任何非 Host 字段：`wire_field_differs`（分帧字段同样适用，`wire_te`）；Host 变体见第一轮 `host_variants` | 线路一跳上覆盖分帧字段变体；代理一跳上只覆盖端到端字段 |
| PH-24 | 内容起点 | `content_differs` | 不变 |
| PH-29 | 方法 | `method_differs` | 不变 |
| PH-30 | 成为续行而消失的字段，以及前一字段的值 | 线路一跳上：`wire_field_differs` | 同 PH-10 |

四项都是定义层判断，已提交复核。每项需要的字段语义前提见第 11.5 节；本轮 `R3h` 的统计在逐项确认后才正式接受。没有发现覆盖退化，但有一个前提：这些单元的差异都发生在线路一跳上，这与 SD-II-K 的登记（`HIAdmit.wire_differs`）一致。如果某个历史变体的差异发生在代理重新生成的字段上，`R3h` 不覆盖它，而交给 `FwdReq` 的协议一致性。

## 8. 五个问题

1. **改善了哪项定义？** 字段部分改为 HF 的读法（列表字段按成员，其他字段逐字节），并按角色区分要保持的字段；内容部分明确为 HF 的 `ms_content`，与分帧、内容编码分开。
2. **哪种违反获得了新的独立安全意义？** 本轮没有。`content_decision`、`field_decision` 只是观察可区分性。对预先定义的内容编码协商决定，`R3h` 能保持它（`ae_hop`），但字段差异不一定改变它（`ae_dup`），而它的改变是协议决定的改变，不是安全授权失效（第 11.2 节）。
3. **哪些正常行为误判得到解决或被发现？** 解决了两项误判：HF 合法代理转发（`fwd_misjudged`），以及接收方合并字段（`combine_misjudged`，修订后仍成立，另有 `ae_combine`）。发现并修订了两项漏判：引号字符串内的空白（`quote_missed`），以及 Accept-Encoding 的缺失与空值（`ae_missed`）。
4. **新增了哪些严格历史对应？** 没有。四项依据 `R3keep` 的定义层单元保持，PH-10、PH-30 的分帧变体在线路一跳上被覆盖。
5. **HS 获得了哪些可以直接使用的成果？** `ae_hop`：在 `R3h` 必须保持 Accept-Encoding 的一跳上，内容编码协商的结果不变。`fwdreq_keeps`：任何满足 `HFProxy.FwdReq` 的转发，只要代理不阻断字段、不转换内容，就满足 `R3h` 在代理一跳上的方法、字段与内容部分。另外有 `R3h` 的五部分定义。

## 9. 局限与给 HF 的反馈

- 字段的含义只区分列表字段与其他字段，没有逐个字段的语法（例如参数顺序、大小写不敏感的参数名）。
- `FKeep` 不判断 Set-Cookie 这类逐行字段之外的特殊读法。
- 代理一跳上的非端到端字段 `R3h` 不检查（`regen_unchecked`）；它们的安全意义由下一个线路一跳承担（第 11.3 节）。
- 给 HF 的问题：RFC 9110 §5.3 允许接收方合并多行，但 `HFProxy.FwdReq` 的 `fq_fields` 要求端到端字段的值逐行相同，所以代理转发时合并多行不满足 `FwdReq`。是否应当允许，需要 HF 确认。本轮只在线路一跳的读方上使用合并。
- 内容只比较字节，不涉及内容编码的解码等价。
- SD-II-O 的 SD351、SD352、SD354 本轮没有开始。

## 10. 任务状态

| 任务 | 状态 |
| --- | --- |
| SD344-F 审查 `hnf` 的字段规范形 | 完成 |
| SD345-F 正常字段处理对照 | 完成：字段名大小写（`field_values`）、空白、合并、逐跳删除、Via；重复字段的单值读法未覆盖 |
| SD346-F 字段转换授权 | 完成 |
| SD347-F 字段违反可靠性 | 完成 |
| SD344-C 内容的独立定义 | 完成 |
| SD345-C 正常内容转换 | 部分完成：分帧转换（chunked 换成长度，`fwd_misjudged`）完成；有 HTTP 依据的内容转换依赖 HF，暂缓；`content_grant` 只是授权对照 |
| SD347-C 内容违反可靠性 | 完成 |
| SD348 复用决定成果 | 部分完成：`content_decision`、`field_decision` 是观察可区分性；预先定义的决定对照 `ae_hop`、`ae_dup`；没有证明安全授权失效 |
| SD349 修订 R3 候选 | 完成：`R3h` |
| SD350 汇总 | 本报告第 0 节与第 5 节 |

## 11. 第二轮评审整改（SDII-F94 至 F98）

### 11.1 F94：字段缺失与空字段

`Spec.list_elems` 丢掉空成员，所以修订前的 `FKeep`（现在叫 `FKeep0`）把下面两种情况看成相同：

| 情况 | `field_values` | `list_elems` | RFC 9110 §12.5.3 |
| --- | --- | --- | --- |
| 没有 Accept-Encoding | `[]` | `[]` | 任何内容编码都可以接受 |
| Accept-Encoding 为空值 | `[[]]` | `[]` | 不希望使用内容编码，只接受 identity |

- `ae_missed`：两个视图之间，`FKeep0` 对每个非 Host 字段双向成立；用独立的协商语义 `ae_ok` 计算，gzip 在前者可以接受（`Some true`），在后者不可以（`Some false`）。修订后的 `FKeep` 与 `R3h` 能区分两者。`hnf` 本来就保留空值，所以 `R3keep` 也能区分，这是修订前 `R3h` 相对 `R3keep` 的退化。
- 修订：`FKeep` 对 `presence_lists` 中的列表字段另外比较“字段是否存在”。修订后的 `FKeep` 蕴含 `FKeep0`（`fkeep_old`），所以修订只是更严格。目前 `presence_lists` 只有 Accept-Encoding。其他列表字段没有推广：要逐个按 RFC 判断缺失与空值是否不同（例如 Accept 的空值含义 RFC 没有明说），登记为开放项。
- 正常合并仍被接受：`combine_misjudged`（两行 Accept）修订后仍成立；`ae_combine`：两行 Accept-Encoding 合并为一行，`FKeep` 双向成立。
- `appear_differs`：只有一方看到的字段，如果是带非空成员的列表字段、`presence_lists` 中出现的字段或非列表字段，`FKeep` 不成立。只带空成员的列表字段不在此列。
- 已向 HF 登记：`list_elems` 不保留字段是否存在，不能单独表达所有列表字段的含义。

`ae_ok` 是本轮为对照写的片段：只读不带参数的成员，带权重等参数的成员返回 `None`（不在片段内）。

### 11.2 F95：预先定义的决定

`content_decision`、`field_decision` 保留，定位为观察可区分性。`field_decision` 现在加上前提：字段不在 `presence_lists` 中。

预先定义的决定是“响应可否使用内容编码 c”（`ae_ok`，RFC 9110 §12.5.3）。它由 HTTP 规定，不由候选定义构造。

| 结论 | 定理 |
| --- | --- |
| `FKeep` 保持的字段，这个决定分不出来 | `ae_decided` |
| 在 `R3h` 必须保持 Accept-Encoding 且未授予的一跳上，下一个组件的决定与本组件相同 | `ae_hop` |
| 修订前的 `FKeep0` 保持，决定却改变 | `ae_missed` |
| `FKeep` 看到差异（`gzip` 与 `gzip, gzip`），决定不变 | `ae_dup` |

所以，字段差异本身不足以推出这个决定改变。这个决定的改变也只是协议决定的改变：响应可能使用客户端不接受的编码。它不是 SD-II-G/H 意义上的安全授权（`HISem` 中受检查保护的决定 `R3dec_strict`）失效。本轮没有找到一个由字段差异推出安全授权失效的例子，SD348 记为部分完成。

### 11.3 F96：代理重新生成的字段

`regen_unchecked`：`q0` 经代理转发，保留 `Transfer-Encoding: chunked`，又加上 `Content-Length: 5`（正文只有 2 个字节）。

- `FwdReq` 不成立（`fq_length`）。
- 把这一跳当作代理时，`R3h` 成立，因为 Content-Length 由代理重新生成，不在 `covered` 中。
- 把这一跳当作线路时，`R3h` 不成立。

这说明“有权重新生成”在 `R3h` 中被实现成了“不比较”。重新生成的字段，安全保证由谁承担：

| 字段 | 承担的条款 |
| --- | --- |
| 分帧字段（Content-Length、Transfer-Encoding） | 代理写出后，下一跳是线路一跳：写方与读方对这些字节的读法由 `FieldIntegrity`（线路）以及 DCore 的边界部分 R1、R2 判断 |
| Connection、Via、Max-Forwards、代理凭据 | 只有协议要求（`FwdReq`）。它们改错了是协议一致性缺陷，`R3h` 不把它算作 Desync |

角色的绑定：`R3h` 把每一跳的角色 `roles` 当作参数，策略的授权由 `HIAdmit.Admissible` 与角色联系，但 `R3h` 本身不检查角色是否属实。同一对视图，按代理一跳成立、按线路一跳不成立（`regen_unchecked`），所以角色必须由部署拓扑给出，是 `R3h` 的前提。网关与代理一样，另加按部署授予的方面。

区分：代理把分帧字段改错，若下一跳的写方与读方读法一致，只是协议一致性缺陷；若读法不同，`R3h` 在线路一跳上发现它。`R3h` 在代理一跳上不发现它，这是定义的覆盖范围，不是漏判。我们不把 `FwdReq` 放进 DCore。

### 11.4 F97：内容

- `content_change` 改名为 `content_grant`，定位为授权对照。
- `vcontent_ms`：`HFMessage.request_msg cx q = Some m` 时，`ms_content m` 就是 `vcontent (fview_of q)`，`ms_headers m` 就是 `vfs (fview_of q)`。`fview_of` 取 `req_body`，HF 的 `request_msg` 也取 `req_body`。
- 分帧转换（传输编码，chunked 换成长度）不改变内容，由 `fwd_misjudged` 的 `fq_body` 部分支持。内容转换（例如改变 Content-Encoding 后重新编码）改变内容，HF 目前只有 `px_transforms` 标志，没有具体语义，登记为依赖 HF 的任务，暂缓。

### 11.5 F98：历史单元的前提

| 单元 | 需要的前提 | 本轮的依据 | 复核 |
| --- | --- | --- | --- |
| PH-10 | 只有后端看到的字段，要么带非空成员的列表字段，要么在 `presence_lists` 中，要么不是列表字段 | `appear_differs`；实例 `wire_te`（Transfer-Encoding: chunked） | 前提对已登记的分帧变体成立；只带空成员的列表字段变体不覆盖 |
| PH-24 | 两个起点读出的内容字节不同 | `content_differs`；实例 `ph24_inst` | 内容字节恰好相同时不覆盖 |
| PH-29 | 方法不同 | `method_differs` | 接受 |
| PH-30 | 前一字段的读法改变，或消失的字段读法改变 | 实例 `ph30_inst`：Accept 的成员改变，以空格开头的那一行消失，两者都使 `FKeep` 不成立 | 前提对实例成立 |

基线仍是上一轮的 21/47、Kettle 16/24。本轮 `R3h` 的统计等逐项复核后再接受。

### 11.6 来自 IV 的独立证据

IV-VI 的 `SafeWit.dev_safe`（`implementations/lifecycle/SafeWit.v`，配合 `NgxTwoHF.ngx_two_taken_iff` 与 `NgxTwoSafe.ngx_two_safe_direct`，报告见 `docs/iv-vi-f.md` 的“协议符合性与边界安全的分离”一节，随 IV 的 PR 合入）证明：在当前双请求模型中，存在不符合 HF 持久连接义务、但在指定写方边界下满足 SD 1.0 请求安全性质的执行。这是“协议偏差不等于安全违反”的一项独立实现证据，与本节 `regen_unchecked`、`ae_dup` 的结论方向一致。

### 11.7 开放项

- 除 Accept-Encoding 之外的列表字段，缺失与空值是否不同，逐个按 RFC 判断。
- 由字段或内容差异推出 SD-II-G/H 意义上的安全授权失效：本轮没有找到例子。
- 有 HTTP 依据的内容转换：依赖 HF。
- 下一步的问题：即使准确形式化了字段的含义，哪些字段语义差异应纳入 Desync 的核心定义。

### 11.8 验收结果（在第三轮的 PR 中登记）

- 第 11.5 节的四个单元在 `R3h` 下的定义层对应登记为 `ACCEPTED`，前提保留。统计正式接受：研究范围 47，定义层覆盖 21/47，Kettle 子集 16/24，限定严格历史对应 4，条件性严格历史对应 1，本轮新增严格对应 0。`ph24_inst`、`ph30_inst` 是形式化结构对照，不升级为严格历史蕴含。
- 第 11.3 节“后续线路承担安全保证”登记为 SD-II-O 的待证明义务 `O-SDIIO-1`：要证明后续线路存在、角色绑定正确、代理写出的消息对应下一条线路的写方观察。
- `SafeWit.dev_safe` 接受为协议偏差与 SD 1.0 边界安全可以分离的独立模型证据，结论不延伸到完整 DCore。
- `FieldIntegrity` 不冻结为 Desync 核心条款：`ae_dup` 说明它对一个独立协议决定可能要求过强。
