# HTTP 协议形式化 HF-II-E（HF81–HF90）：内容协商

HF 的最终目标与验收标准见 [`hf-goals.md`](hf-goals.md)。HF-II-E 覆盖 RFC 9110 §12（内容协商）：客户端怎样表达偏好，服务器怎样选择表示，Vary 怎样说明选择的依据，以及客户端收到什么。

协商建立在 HF-I 的抽象应用与 HF-II-C 的表示定义之上，没有另立一套响应语义。服务器怎样选择是一个关系，不是一种算法。

新增四个 Rocq 文件，共 152 条结论。HF 全部文件<!-- hf-count: HFAccept HFAccess HFAddress HFAgent HFAuth HFAuthority HFCheck HFClient HFConditional HFContext HFExact HFExchange HFField HFGenerate HFMedia HFMessage HFMethod HFMultipart HFNegotiate HFNegotiated HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVary HFVersion HFVia = 1488 -->共 1488 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFAccept.v` | HF82–HF87 | 权重、四个偏好字段的文字与读法、优先级与有效权重 |
| `theories/HFVary.v` | HF88 | Vary 的生成义务、选择的依据，以及交给缓存的接口 |
| `theories/HFNegotiate.v` | HF81、HF89 | 协商关系 `Negotiates` 与一个参考算法 |
| `theories/HFNegotiated.v` | HF81、HF89、HF90 | 进行协商的服务器、它的各种响应、完整往返、响应式协商与 415 |

## 0. 结论

1. **服务器的选择是一个关系。** `Negotiates` 由偏好、可用的表示与选择三者决定。它允许服务器忽略某些或全部字段，允许 406，也允许把选择交给客户端。参考算法 `choose` 在 SHOULD 级满足它（`choose_ok`），另有例子说明同一请求可以有两种正确的选择（`ex_free`）。
2. **四个字段的每份合法文字恰有一种读法**（`accept_read`、`prefs_read`）。有效权重也是关系，因为 RFC 没有给参数不同的两个媒体范围排序（`precedence_open`）。
3. **服务器发来的表示，在客户端看来同样合用。** 某个表示在服务器考虑的字段上全都合格时，200 带来的表示也是如此，并且客户端按收到的 Content-Type、Content-Encoding 与 Content-Language 自行判断时，结论相同（`negotiated_trip`）。
4. **这样的往返总是存在。** 对进行协商的资源，客户端可以发送的 GET 与 HEAD 都有满足本轮全部要求的往返，不论带有什么条件与范围（`trip_exists`，前提见第 2.3 节）。
5. **Vary 说明选择的依据，缓存可以直接引用。** 存储的响应与后来的请求在 Vary 所列字段上一致时，服务器会作出同样的选择（`vary_reuse`、`negotiated_reuse`）。漏掉一个字段的 Vary 不满足要求，并有具体的反例（`ex_short_vary`）。
6. **406 只在没有合用的表示时出现**（`negotiated_406`）。没有合用的表示时，服务器也可以忽略偏好，照常发送。
7. **条件请求与范围请求照常成立。** 206 的各部分取自被选中的表示（`negotiated_206`）；强标签相同的两个表示内容相同，不论协商结果是否相同（`tags_tell`，前提是 `TagsMarked`）。

关系对 RFC 文字的忠实性不是定理，依据是第 5 节的追溯与评审。

## 1. 三类内容分开

| 类别 | 例子 | 位置 |
| --- | --- | --- |
| 协议规则 | 偏好字段的文法、更具体者优先、权重 0 表示不可接受、代理不得生成 `*` | `AcceptField`、`PrefField`、`Rated`、`VarySent` |
| 应用或部署的选择 | 有哪些表示、考虑哪些字段、怎样排序、不合用时是否回答 406、是否希望响应被选择性复用 | `negotiator` 的 `ng_avail`、`ng_heeds`、`ng_sel`、`ng_reuse` |
| 外部事实 | 媒体类型的参数是否区分大小写、语言范围的匹配方案、编码的算法、用户是否控制语言偏好 | `ab_ci`、`scheme_of_ranges`、`coders`、`LanguageAsked` |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

- 客户端写出的偏好字段符合发送方的文法，`q` 写在最后，至多三位小数（`accept_written`、`prefs_written`、`weight_written`）。写出后读回，得到原来的偏好（`ask_read`）。
- 加上偏好字段的请求仍满足 `ClientReq`（`ask_request`；TRACE 除外，哪些字段敏感由客户端决定）。
- 服务器的 200 用 HF-II-C 的 `Described` 描述所发的表示，因此类型、编码、语言与验证器都属实。响应可以写成 HTTP/1.1（`serve_exists` 的 `Wire`）。
- Vary 的每个成员都是 token，发送时没有空成员（`vary_written`）。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 服务器不协商，或忽略某些字段 | `ng_heeds` 不列出它们；`ignores` |
| 没有合用的表示时，忽略这个字段照常发送，或回答 406 | `Negotiates` 的 `kept` 与 `NoneFits` |
| 按权重、自己的排序或客户端的地址选择 | `any_that_suits`；地址等属于服务器状态 |
| 把选择交给客户端，用 300 或 406 给出清单 | `Listed`、`ListTrue`、`reactive_trip` |
| 没有合用的内容编码时，不加编码发送 | `plain`、`PlainDue` |
| 字段不存在，表示没有偏好；字段存在但为空，是另一种含义 | `wishes` 的 `None` 与 `Some []`；`absent_fits`、`empty_wants_none` |
| 一个表示有多种内容编码或面向多种语言的读者 | `CodingsWeight`、`LanguagesWeight` |
| 语言用不同的方案匹配 | `scheme_of_ranges`；`basic` 与 `lookup` 是两个实例 |
| Vary 为 `*`，或有意不列出某些字段 | `SelectedBy` 的两种情形与 `quiet` |
| 响应中的 Accept-Encoding 说明服务器接受哪些编码 | `TakesTrue`、`Refuses415` |

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

协商依赖请求，而 HF-I 的抽象应用对每个资源与状态只有一个表示。这里不修改 `app`，而是把服务器的状态与它正在回答的请求放在一起：`negotiated` 由任意应用构造出一个新的应用。已经对全部应用证明的结论因此直接适用。没有协商的资源仍与原来相同（`not_negotiated`）。

`NegExchange` 同时要求 `Exchange` 与 `Shows`，是协商服务器的入口。

- 存在同时满足两者的回答，不论请求带有什么条件与范围（`serve_exists`）。前提是：原应用的数据合法（`ServerOk`），协商的部分合法（`NegotiatorOk`），服务器实现并允许 GET，副作用总能发生，目标的确定不依赖条件与范围字段，对 HEAD 与 GET 相同；选择交给客户端时，服务器没有自己首选的位置。
- 加上客户端的请求与直接往返，也存在（`trip_exists`）。
- 具体的例子有三个客户端：一个得到带内容编码的英文页面，一个得到德文页面，一个得到它要求的 406（`ex_trips`、`ex_refused`）。

## 3. 偏好字段（HF82–HF87）

**权重与优先级。** 权重以千分之一为单位，没有写出时是 1。`Rated` 对四个字段都适用：与对象匹配、且没有更具体的匹配成员时，这个成员的权重就是有效权重；没有成员匹配时是 0。`rate` 取其中一个，`ratings` 列出全部（`rated_iff`）。成员的次序不影响结果（`rated_order`）。

**Accept。** 媒体范围复用 HF-II-C 的媒体类型文法。任何名为 `q` 的参数都读作权重，不论位置。`*/sub` 不是合法的范围。范围的参数是条件：类型须带有它们，也可以有别的参数。等同的媒体类型得到同样的权重（`type_weight_same`）。

**Accept-Charset。** 该字段已废弃。服务器仍能读取它；没有规定客户端必须发送。没有 charset 参数的表示不受它影响。

**Accept-Encoding。** `identity` 表示没有编码。它没有被提到时可以接受，但没有权重数值；只有 `identity;q=0`，或者 `*;q=0` 而没有单独列出 `identity`，才排除它（`identity_excluded`）。空字段表示不想要任何编码（`empty_wants_none`）。`x-gzip` 与 `gzip` 是同一编码，沿用 HF-II-C。

**Accept-Language。** RFC 9110 把匹配方案留给实现，并引用 RFC 4647。这里方案是参数，给出基本过滤与查找两种，两者对同一请求可以给出不同的权重（`rfc_languages`）。扩展过滤没有写出，可以作为另一个实例。

## 4. 协商、Vary 与往返（HF81、HF88–HF90）

**协商关系。** 每个维度上，一个表示或者合用，或者不合用（`fits_or_not`）。选中的表示须在服务器保留的字段上全都合用；服务器放弃一个字段，只能是因为再加上它就没有表示合用。因此，只要有表示在全部字段上合用，就不能发送不合用的，也不能回答 406（`suits_if_possible`、`not_406`）。服务器不考虑的字段不受约束，这是 RFC 明确允许的。

**参考算法。** `choose` 逐个字段筛选，再按给定的排序取最高者。排序是参数，`by_weight` 只是一种。所选的表示在合用者中排序最高（`choose_best`）。`standard` 用它构造一个完整的协商服务器，Vary 列出它读取的全部字段（`standard_ok`）。

**Vary 与缓存的交接。** 两边使用同一个定义，不需要 HF-IV 重新解释：

| 内容 | 位置 | 归属 |
| --- | --- | --- |
| 选择只依赖哪些字段 | `Basis`、`SelectedBy` | 本轮 |
| Vary 的文字、生成义务与代理的限制 | `VarySent` | 本轮 |
| 请求与存储响应的匹配 | 已有的 `Cache.vary_match`；`match_agrees` 说明它就是所列字段一致 | 本轮证明对应 |
| 匹配时服务器会作同样的选择 | `vary_reuse`、`negotiated_reuse` | 本轮 |
| 何时存储、何时复用、怎样验证 | — | HF-IV |

一致性按 RFC 9111 §4.1 比较合并后的各行，忽略两端空白，与已有模块相同。`*` 从不匹配（`star_no_match`）。Vary 多列字段只减少复用，不会造成错误（`basis_more`）。304 与 206 的 Vary 与 200 相同，所以依据不变（`vary_partial`）。

有意不列出的字段（`quiet`）不能由缓存得知，所以 `vary_reuse` 要求两个请求在这些字段上也一致。§12.5.5 明确允许这种省略，例如 Authorization。

**响应。** `Shows` 规定各状态码与选择的关系：406 对应没有合用的表示，300 对应交给客户端选择，200 描述并带有选中的表示。这些响应以及 206、304 都要遵守 Vary 的要求。

**响应式协商。** 清单属实时，客户端取其中一项，得到的就是对应的表示，不需要发送偏好（`reactive_trip`）。清单的格式是外部事实。

**415。** 因内容编码拒绝请求时，响应用 Accept-Encoding 说明接受哪些编码；因其他原因拒绝时不得带有它。客户端因此能分辨两种原因（`tells_apart`），按该字段改用编码后，不会再因编码被拒绝（`retry_accepted`）。

## 5. 解释决定与偏差

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q46 | §12.5.1 的例子给 `text/html;level=3` 的权重是 0.7，而字段中只有 `text/*;q=0.3` 与 `*/*;q=0.5` 与它匹配 | 按正文的规则取 0.3。0.7 来自旧版 RFC 的例子，那里的字段包含 `text/html;q=0.7`。表中其余五行与规则一致（`rfc_table`） |
| HF-Q47 | 带参数的媒体范围是否要求参数完全相同 | 不要求。类型须带有范围中的参数，另有其他参数也可以。例如 `text/html;level=1` 匹配带 charset 的同一类型 |
| HF-Q48 | 两个范围的参数不同、又都匹配时，哪个更具体 | RFC 没有规定，两个权重都允许。先比较类型与子类型，再比较参数的包含关系 |
| HF-Q49 | 一个表示有多种内容编码时权重是多少 | 每种编码都可接受，它才可接受；数值取其中一种的权重。RFC 只规定单个编码 |
| HF-Q50 | 一个表示面向多种语言的读者时 | 其中一种语言可接受就可以；没有标明语言时不受该字段影响 |
| HF-Q51 | 存在但为空的 Accept、Accept-Charset 或 Accept-Language | 没有成员匹配，按 §12.4.3 的规则权重为 0。RFC 只对空的 Accept-Encoding 专门作了说明。服务器仍可忽略这样的字段 |

本轮没有发现旧定义与 RFC 不符之处。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的编号。该文件是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 246 | 覆盖：可以发送，也可以不发送 | `ask_fields`、`ask_request` | — |
| 247 | 覆盖 | `AcceptSent`、`PrefSent`、`weight_written` | — |
| 248 | 覆盖 | `AcceptSent` 的 SHOULD 级 | — |
| 249 | 覆盖 | `AcceptMember`、`accept_read` | — |
| 250、251 | 覆盖 | `PrefMember`、`CharsetWeight`、`CodingWeight` | — |
| 252 | 覆盖 | `PlainDue`、`Negotiates` | — |
| 253 | 覆盖 | `Refuses415`、`tells_apart` | — |
| 254 | 覆盖：用户能否控制是外部事实 | `LanguageAsked` | — |
| 255 | 覆盖 | `VarySent` 的 `vs_proxy` | — |
| 256 | 部分：Vary 的含义与匹配已对应；复用与验证的规则 | `match_agrees`、`vary_reuse` | HF-IV |
| 257 | 覆盖：是否希望被选择性复用由服务器决定 | `VarySent` 的 `vs_origin` | — |

以前阶段转来的条目：

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 128 | 覆盖：何时可以用 415 拒绝，以及响应怎样说明 | `CodingRefused`、`Refuses415` | — |
| 31 | 偏好字段已处理：合并多行不改变偏好；Vary 同样 | `wishes_combined`、`vary_combined` | — |

§12 中没有 RFC 2119 关键词的规则也已写出：更具体的范围优先、`*` 的含义、没有字段表示没有偏好、`identity` 与空的 Accept-Encoding、406 与忽略字段的选择。

### 已知限制

- 协商的往返定理覆盖直接连接。经代理时，转发保持字段的结论见 HF-I-D，没有另写协商的版本。
- 协商只针对 GET 与 HEAD。其他方法的响应也可以协商，尚未写出。
- `received_fits` 与 `negotiated_trip` 的客户端判断，要求服务器按标准的规则比较媒体类型参数，并且类型未知时不发送 Content-Type。
- 协商资源的 `Shows` 不约束 200、206、300、304、406 以外的响应的 Vary。
- `Refuses415` 是独立的要求，没有并入 `Exchange`。
- 缺省的字符集、扩展过滤与客户端对清单的自动选择没有写出。

## 7. 仍保留的边界

| 问题 | 归属 |
| --- | --- |
| 缓存依据 Vary 的存储、选择与验证 | HF-IV |
| 100、正文与早期响应的时序，chunked 与 trailer 的组合 | HF-III |
| 代理自己的 407 接入完整往返 | HF 最终组合前 |
| 统一的角色合规入口，引用 `AuthExchange` 与 `NegExchange` | HF 最终验收前 |

## 8. 独立性

导入闭包仍在 RFC 层内，不含安全概念、TD、实现模型或 Profile（`scripts/hf-imports.py`）。
