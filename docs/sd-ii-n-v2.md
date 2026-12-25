# SD-II-N 报告：字段与消息内容的安全语义（第二轮）

> 长期指导原则：fv-http 的目标是建立一个具有严格数学基础、能够统一解释已有 HTTP 请求走私与 Desync 研究成果、尤其是 James Kettle 系列研究的安全定义，并最终使用它证明 HTTP 协议及具体实现能够提供哪些安全保证。

本轮研究的问题：两个 HTTP 组件对同一条消息的字段或内容理解不同，什么时候构成违反？源码是 `theories/SNField.v`，登记是 `evidence/sd-ii-n/fields.json`，检查程序是 `scripts/check-sd-ii-n2.py`。全部定理在全局上下文下闭合（Print Assumptions）。第一轮（请求目标）见 [`sd-ii-n-v1.md`](sd-ii-n-v1.md)。

本报告不预设以下任意两项等价：字段表示不同、字段解释不同、消息内容不同、安全决定失效、Desync 发生。它们之间的联系逐项依据 HTTP 语义建立（第 6 节），只建立到“某个决定可以看到这一差异”为止。

## 0. 结论

1. **字段的独立语义取自 HF。** 列表字段按成员读（`Spec.list_elems`），所以接收方合并的多行（RFC 9110 §5.3，`HFField.Combines`）含义相同。其他字段按值逐字节读：在引号字符串内每个字节都有含义（RFC 9110 §5.6.4，`HFMessage.Means`）。`FKeep n fs fs'` 表示字段 `n` 含义相同。
2. **`hnf` 的字段规范形两头都错。** 它逐行比较、修剪空白并压缩空格串。
   - 误判：接收方合并两行 Accept，违反 `R3keep`，含义不变（`combine_misjudged`）。
   - 漏判：引号字符串内两个空格读成一个，满足 `R3keep` 与 `R3sem`，值已经改变（`quote_missed`）。
3. **HF 自己的合法代理转发违反 `R3keep`。** `HFProxy.relay_req` 移除 Connection 及其所列选项，把 chunked 换成长度，并加上 Via。`HFProxy.relay_req_ok` 证明这满足 `FwdReq`。对一切按 Proxy 角色可接纳的策略，这次转发都违反 `R3keep`（`fwd_misjudged`），原因是 Via 等字段在 `HIAdmit` 中没有授权依据。候选 `R3h` 在这次转发上成立。
4. **谁可以改什么，按角色区分（SD346-F）。** 线路一跳上没有人可以改变消息，所以比较所有字段，包括分帧字段：只有读方看到的 Transfer-Encoding 违反 `R3h`（`wire_te`）。代理一跳上只比较端到端字段（`e2e`，RFC 9110 §7.6.1，`HFProxy.EndToEnd`）；其余字段由代理重新生成，是否合规由 `HFProxy.FwdReq` 判断，属于协议要求。
5. **内容取 HF 的 `ms_content`（SD344-C）。** 内容是去掉传输编码之后的数据，即视图的 `vcontent`。线路上的分帧（chunked 或长度）不是内容；怎样解释内容（Content-Encoding、Content-Type）在字段里。`R3keep` 的内容部分已经是这个意义，内容转换的误判都来自分帧字段（第 3 点）。未经授权的内容改变违反 `ContentIntegrity`；被授予内容的一步（转换代理，RFC 9110 §7.7）可以改变内容（`content_change`）。
6. **候选 `R3h`（SD349）。** 它由五部分组成：`SourceExists`、`MethodKept`、`TargetIntegrity`（第一轮的 `R3tc`）、`FieldIntegrity`、`ContentIntegrity`。它与 `R3keep` 互不蕴含（`keep_h_apart`）。
7. **差异与决定的联系（SD348）。**
   - 内容不同，当且仅当存在一个只读内容的判断，对一个视图成立、对另一个不成立（`content_decision`）。
   - 列表字段含义相同，当且仅当它的成员的每一种读法都相同（`field_decision`，即 `HFField.generic_ok` 的读法）。
   
   这说明一个差异能使哪些决定失效，但没有说明 Desync 由此发生。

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
| `content_change` | 线路、内容被授予的一步 | 内容改变 | — | 线路上不成立；被授予时 `ContentIntegrity` 成立 |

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
| 原始内容不同 ⇒ 未授权时 `ContentIntegrity` 不成立 | 成立 | `content_differs`、`content_change` |
| 内容不同 ⇒ Desync | 没有证明，也不假定 | — |

`FieldIntegrity` 的违反，按定义就是某个必须保持的字段含义改变，这一点不计为新的可靠性成果。它的安全意义在第 6 节。

## 6. 差异与决定（SD348）

- `content_decision`：两个视图内容不同，当且仅当存在一个只读内容（`HISem.Reads` 只依赖 `HContent`）的判断，对一个成立、对另一个不成立。
- `field_decision`：列表字段 `FKeep` 成立，当且仅当它的成员的每一种读法 `g (list_elems ...)` 都相同。这是 HF 认为合并不改变含义的那一类读法（`HFField.generic_ok`）。

两者合起来说明：`R3h` 的字段与内容部分报告的差异，恰好是某个按 HTTP 语义读取的决定可以看到的差异。它不说明这个决定在实际部署中存在，也不说明 Desync 发生。

## 7. 历史覆盖回归

基线维持：研究范围 47，定义层覆盖 21，Kettle 子集 16/24，限定历史对应 4，条件性历史对应 1，直接依据 Kettle 事实的限定对应 2。

| 单元 | 发生差异的部分 | `R3h` 的依据 | 与第一轮相比 |
| --- | --- | --- | --- |
| PH-10 | 只有后端看到的字段 | 线路一跳上任何非 Host 字段：`wire_field_differs`（分帧字段同样适用，`wire_te`）；Host 变体见第一轮 `host_variants` | 线路一跳上覆盖分帧字段变体；代理一跳上只覆盖端到端字段 |
| PH-24 | 内容起点 | `content_differs` | 不变 |
| PH-29 | 方法 | `method_differs` | 不变 |
| PH-30 | 成为续行而消失的字段，以及前一字段的值 | 线路一跳上：`wire_field_differs` | 同 PH-10 |

四项都是定义层判断，已提交复核。没有发现覆盖退化，但有一个前提：这些单元的差异都发生在线路一跳上，这与 SD-II-K 的登记（`HIAdmit.wire_differs`）一致。如果某个历史变体的差异发生在代理重新生成的字段上，`R3h` 不覆盖它，而交给 `FwdReq` 的协议一致性。

## 8. 五个问题

1. **改善了哪项定义？** 字段部分改为 HF 的读法（列表字段按成员，其他字段逐字节），并按角色区分要保持的字段；内容部分明确为 HF 的 `ms_content`，与分帧、内容编码分开。
2. **哪种违反获得了新的独立安全意义？** 字段与内容部分的违反，恰好是某个按 HTTP 语义读取的决定可以看到的差异（`content_decision`、`field_decision`）。没有证明 Desync 由此发生。
3. **哪些正常行为误判得到解决或被发现？** 解决了两项误判：HF 合法代理转发（`fwd_misjudged`），以及接收方合并字段（`combine_misjudged`）。发现了一项漏判：引号字符串内的空白（`quote_missed`）。
4. **新增了哪些严格历史对应？** 没有。四项依据 `R3keep` 的定义层单元保持，PH-10、PH-30 的分帧变体在线路一跳上被覆盖。
5. **HS 获得了哪些可以直接使用的成果？** `fwdreq_keeps`：任何满足 `HFProxy.FwdReq` 的转发，只要代理不阻断字段、不转换内容，就满足 `R3h` 在代理一跳上的方法、字段与内容部分。另外有 `R3h` 的五部分定义。

## 9. 局限与给 HF 的反馈

- 字段的含义只区分列表字段与其他字段，没有逐个字段的语法（例如参数顺序、大小写不敏感的参数名）。
- `FKeep` 不判断 Set-Cookie 这类逐行字段之外的特殊读法。
- 代理一跳上的非端到端字段完全交给 `FwdReq`，`R3h` 不检查。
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
| SD345-C 正常内容转换 | 完成：chunked 换成长度（`fwd_misjudged`）、授予的内容转换（`content_change`） |
| SD347-C 内容违反可靠性 | 完成 |
| SD348 复用决定成果 | 完成：`content_decision`、`field_decision` |
| SD349 修订 R3 候选 | 完成：`R3h` |
| SD350 汇总 | 本报告第 0 节与第 5 节 |
