# HTTP 协议形式化 HF-II-C（HF61–HF70）：表示语义

HF 的最终目标与验收标准见 [`hf-goals.md`](hf-goals.md)。HF-II-C 覆盖 RFC 9110 §8：表示由数据与元数据组成，内容类型、编码、语言、位置和长度各说明什么，验证器何时可以依赖，以及 multipart/byteranges 的全部布局。

表示沿用 HF-I-B 的 `repr`，没有另立一套消息语义。multipart 直接修改了 HF-I-A 的 206 定义与 HF-I-D 的读取定义。

新增四个 Rocq 文件，共 127 条结论；`HFRegress` 增加七条。HF 全部文件<!-- hf-count: HFAddress HFAgent HFAuthority HFCheck HFClient HFConditional HFContext HFExact HFExchange HFField HFGenerate HFMedia HFMessage HFMethod HFMultipart HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFResource HFRole HFRouted HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVersion HFVia = 1122 -->共 1122 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFMedia.v` | HF62–HF64 | 媒体类型与它的文字，两个媒体类型何时相同，字符集，Content-Type 的发送与使用 |
| `theories/HFMultipart.v` | HF70 | multipart 正文与各部分的合法布局及其唯一读法 |
| `theories/HFRepr.v` | HF61、HF65–HF68 | 内容编码、语言、Content-Location、Content-Length 的含义，HF-II-B 转来的义务 |
| `theories/HFValidator.v` | HF61、HF69 | 强弱验证器、Last-Modified 何时可靠、验证器的生成、整个表示的往返 |

## 0. 结论

1. **媒体类型的每种合法写法都读出同一含义**（`media_read`），文法与含义的关系一致（`media_iff`）。RFC 给出的四种 `text/html;charset=utf-8` 写法相同（`four_same`）；类型、子类型与参数名不分大小写，参数值是否区分大小写由参数的定义决定（`SameMedia`）。
2. **按 Content-Encoding 的顺序逆向解码，得到的就是编码前的数据**（`representation_data`）。前提是编码不丢失信息，字段按应用顺序列出编码。顺序颠倒时结果不同（`coding_order`）。
3. **Content-Location 不改变请求的目标。** PUT 只改变自己的目标，不改变内容来源的资源（`put_not_reverse`）。响应中的 Content-Location 属实，并且响应带有完整表示时，客户端不必再发一次 GET（`location_saves_get`）；206 带来的是其中的若干段（`location_part`）。
4. **验证器相同何以说明数据相同，现在有了依据。** 源服务器只要遵守「不满足强验证器条件的标签必须标为弱」，两次 GET 得到同一强标签时内容就相同（`strong_same`），不同时间取得的部分属于同一表示（`parts_same`）。HF-I-D 合并部分响应时把后者当作前提。
5. **Last-Modified 在 §8.8.2.2 的条件下是强验证器**（`lm_strong_same`）；一秒内修改两次时则不是（`same_second`）。生成的 Last-Modified 不晚于同一条消息的 Date（`lm_not_after_date`）。
6. **multipart/byteranges 的合法布局都被接受，并且只有一种读法**（`multi_read`、`part_one`、`holds_one`）。布局包括带引号的边界串、前导与结尾文字、分隔行后的空白、各部分字段的任意次序与大小写、折行，以及 Content-Range 中带前导零的数字。每份合法正文都有读法（`legal_read`）。没有覆盖的是 MIME 注释，条目 335 因此仍记为部分覆盖。
7. **表示从服务器写出到客户端读回保持不变。** 在直接往返中，客户端解码后得到原来的数据，类型、语言与验证器也相同（`describe_ok`、`rep_arrives`）。参考算法写出的每个字段都符合字段文法（`describe_sendable`）。

关系对 RFC 文字的忠实性不是定理，依据是第 5 节的追溯与评审。

## 1. 三类内容分开

| 类别 | 例子 | 位置 |
| --- | --- | --- |
| 协议规则 | 媒体类型与语言标签的文法、编码的次序、何时必须标为弱标签、Last-Modified 不晚于 Date | `MediaText`、`is_language`、`EncodingSent`、`TagsMarked`、`LastModSent` |
| 应用或部署的选择 | 接受哪些编码、选择哪个表示、弱标签把哪些表示归为一组、边界串 | `CodingRefused`、`a_cur`、`WeakGroups`、`BoundaryOk` |
| 外部事实 | 各编码的算法、内容的真实类型、两个资源是否属于同一所有者、两个时间是否来自同一时钟、资源的历史 | `coders`、`known`、`owner`、`LS_entry`、`Past` 与 `history` |

## 2. 类型、编码与语言（HF61–HF66）

**Content-Type。** 消息有内容、发送方又知道其类型时应当给出（`CtypeSent`），可以用任何一种同义写法（`SameMedia`）。长度为零的内容也是内容，与没有内容不同（`empty_is_content`）。接收方有这个字段时使用它；没有时可以当作 `application/octet-stream`，也可以检查数据（`TypeTaken`）。发送方说明了类型，接收方得到的类型与它含义相同（`type_agreed`）；发送方使用参考写法时，得到的结构完全相同（`type_exact`）。

**参数。** 不同名称的参数可以交换次序（`params_swap`）。charset 不分大小写（`charset_same`）；multipart 的 boundary 区分大小写。

**内容编码。** `coders` 把每种编码写成关系与它的逆，只要求不丢失信息（`lossless`），不形式化 gzip 等算法。`x-gzip` 与 `x-compress` 按 SHOULD 等同于新名称（`old_names`）。表示的其他元数据说明的是编码之后的数据，因此 `repr` 的 `p_data` 就是编码后的字节。

**Content-Language。** 语言标签使用 RFC 5646 的完整文法。没有这个字段时，内容面向所有读者（`Audience`）；列出多种语言时，面向其中每一种（`treaty`）。

## 3. 位置、长度与验证器（HF67–HF69）

**响应中的 Content-Location。** `ContentFor` 列出客户端可以把内容当作哪个资源的表示。指向目标自身时，内容是目标的当前表示；指向别处时，只有两个资源属于同一所有者才可以相信，而 HTTP 无法判断这一点。`Carries` 说明内容与表示数据的关系：206 是其中的若干段，单范围与 multipart 都一样；HEAD、204 与 205 的响应没有内容，不作要求；其他响应是全部数据。200 会生成的 Content-Location 属实时，对应的 206 也属实（`location_partial`）。

**请求中的 Content-Location。** 它只是上下文：`ContextOnly` 要求保存的表示与目标不受它影响。服务器仍可以把它记在别处。

**Content-Length。** 有内容时是内容的长度；对 HEAD，是 GET 本来会发送的长度；1xx、204 与 CONNECT 的 2xx 不得有它（`length_says`）。304 的情形沿用 HF-I-A 的 `Length304`。

**验证器。** `TagsMarked` 对资源所有时间的所有表示提出要求。它是源服务器的义务，条件请求、范围请求与部分响应的合并都依赖它。Last-Modified 有两种方式可以判断为强：源服务器知道那一秒内没有第二次修改；或者存储的响应的 Date 至少晚一秒，且两个时间来自同一时钟。生成规则见 `lm_stamp_ok` 与 `tag_stamp_ok`。Date 与 Last-Modified 取自同一个生成时间（`Originated`），参考算法同时满足两者的规则（`described_dated`）。标签只能含 etagc 字符，因此总能连同强弱标记读回（`tag_read`、`describe_tag`）。没有时钟的服务器不得生成 Last-Modified，除非时间由别的系统给出。

## 4. multipart/byteranges（HF70）

`MultiBody` 按 RFC 2046 §5.1.1 描述正文，`PartText` 描述一个部分。发送方不得在分隔行后加空白，接收方必须接受；两者的差别是一个参数，发送方的写法都能被接收（`sent_received`）。

各部分的字段可以折行。按 RFC 822 §3.1.1，展开时去掉 CRLF、保留其后的空白，这与 HTTP 的 obs-fold 换成空格不同。`Unfolds` 是展开关系，`unfold_text` 计算它，结果唯一（`unfold_iff`、`unfold_one`）。生成关系也允许折行；参考算法仍写成一行（`part_printed`）。

Content-Range 的合法文字由 `RangeText` 给出，数字可以带前导零。`parse_content_range` 恰好读出这些文字（`range_text_iff`），`content_range` 是其中一种写法。单范围的 206、416 与 multipart 的各部分都使用这个关系。各部分的 Content-Type 与 200 的含义相同即可（`SameType`）。

`Gen206` 原来只接受一种固定的字节布局，`Holds206` 也只读这一种。现在两者都使用上面的关系。参考算法没有改变，它的写法是其中之一（`multi_printed`）。服务器发出的各部分，客户端无论怎样读，得到的都是这些部分（`gen206_only`）。

## 5. 解释决定与偏差

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q37 | Content-Type 重复或不合文法时，接收方取什么类型 | RFC 只说明了常见做法与它的风险，没有规定结果，所以 `TypeTaken` 不给出类型 |
| HF-Q38 | 有 Content-Type 时，接收方可否改用从数据猜出的类型 | `TypeTaken` 是按字段取类型的标准接收方。RFC 描述了改用其他类型的做法并指出风险，没有禁止它；不在 `TypeTaken` 中不等于违反 RFC |
| HF-Q39 | 同名参数出现多次怎么办 | 文法允许，含义由参数定义。`SameMedia` 比较同名参数的全部值及其次序；charset 与 boundary 必须恰好一个 |
| HF-Q40 | multipart 各部分的字段能否折行 | 按评审裁决接受。RFC 9110 §14.6 引用 RFC 2046 §5.1，后者的各部分使用 RFC 822 的字段；RFC 9112 对 obs-fold 的限制只针对 HTTP/1.1 的消息字段。参考生成器只写一行 |
| HF-Q41 | 「同一时钟」如何判断 | `LS_entry` 假定 Date 与 Last-Modified 用同一个时钟，这是充分条件。RFC 允许的另一种依据，即两者相差足够大，尚未形式化 |

**HF-D12，multipart 的布局。** 旧的 `Gen206` 与 `Holds206` 要求 Content-Type 恰好是 `multipart/byteranges; boundary=` 加不带引号的边界串，各部分的字段、次序与空白也固定，RFC 允许的其他写法都被排除。现在全部接受。回归在 `HFRegress.hf_d12`。`boundary_ok` 另外要求各部分的 Content-Type 可以写成一行。

**HF-D13，Content-Range 的数字与折行。** 旧定义要求 Content-Range 恰好是 `content_range` 写出的文字。`bytes 00-09/100` 与 `bytes 0-9/100` 含义相同，却被单范围与 multipart 的定义排除；折行的部分字段没有读法。回归在 `HFRegress.hf_d13`。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的编号。该文件是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 122 | 覆盖：发送方是否知道类型是外部事实 | `CtypeSent`、`ctype_sent` | — |
| 123 | 覆盖 | `TypeTaken` | — |
| 124 | 覆盖 | `MediaText`、`media_iff` | — |
| 125 | multipart/byteranges 已覆盖；其他 multipart 类型的正文未覆盖 | `MultiBody` | 其他类型由各自的规范定义 |
| 126、127 | 覆盖 | `EncodingSent`、`encoding_sent`、`encode_again` | — |
| 128 | 部分：何时可以拒绝已写出；没有接入 `Exchange`，415 的一般情形见 `SMediaType` | `CodingRefused` | HF-II（内容协商） |
| 129、130 | 覆盖 | `coding_name`、`old_names` | — |
| 131、132 | 覆盖 | `Audience`、`LanguageSent` | — |
| 133、134 | 覆盖，沿用已有结论 | `ClientReq` | — |
| 135 | 覆盖 | `HeadOf`、`length_says` | — |
| 136 | 覆盖，沿用已有结论 | `Length304` | — |
| 137、138 | 覆盖 | `Framed`、`length_says` | — |
| 139 | 覆盖，沿用已有结论 | `write` | 流式响应归 HF-III |
| 140 | 覆盖：数字按数学值读取，没有上限 | `length_exact` | 实现的整数宽度由实现满足 |
| 141、142 | 覆盖，沿用已有结论 | `FwdResp`、`cl_fwd_ok` | — |
| 143 | 覆盖 | `ContentFor`、`LocationTrue` | — |
| 144、146 | 覆盖：写成对应用的要求 | `ContextOnly`、`context_not_stored`、`put_not_reverse` | POST 等方法的含义由应用定义 |
| 145 | 覆盖：其他用途不在 `a_cur` 中 | `ContextOnly` | — |
| 147 | 覆盖：何时可以替代由资源所有者判断 | `WeakGroups` | — |
| 148、150–152 | 覆盖 | `LastModSent`、`lm_not_after_date`、`lm_stamp_ok` | 「相差足够大」的依据未形式化（HF-Q41） |
| 149 | 部分：时间不晚于 Date 已覆盖；「尽量接近生成 Date 的时刻」取决于实现何时读取时间 | `lm_value` | 由实现满足 |
| 153 | 覆盖 | `TagsMarked`、`TagSent`、`tag_read` | — |
| 154 | 覆盖，见 HF-II-B | `std_permitted` | — |
| 155 | 覆盖：能否判断变化由服务器决定 | `tg_sent`、`tag_stamp_ok` | — |
| 330 | 覆盖 | `Holds206`、`holds_one` | — |
| 335 | 部分：布局、折行与数字写法已覆盖；各部分字段中的 MIME 注释未覆盖 | `Gen206`、`MultiBody`、`FieldText`、`PartFor`、`legal_read` | HF 最终覆盖审计前补齐或说明 |

HF-II-B 转来的条目：

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 31 | 表示字段已处理：合并多行不改变编码与语言；其余表示字段是单值 | `combine_rep` | 其他字段 HF-II |
| 36 | 表示元数据已处理：丢弃过大的字段后，类型、编码与位置不变 | `drops_meta` | 认证 HF-II；缓存 HF-IV |
| 45、47 | 媒体类型的参数已处理 | `media_read`、`media_written` | 其他字段 HF-II |
| 88 | 已处理：扩展字段是否面向所有接收方由参数 `wide` 给出 | `relay_scope_with` | — |

### 已知限制

- `CtypeSent`、`EncodingSent`、`LastModSent`、`TagSent`、`ContextOnly` 与 `LocationTrue` 是对消息或应用的独立要求，没有并入 `Exchange`。统一的角色合规入口在 HF 最终验收前给出。
- `rep_arrives` 是直接往返；经代理时，代理可能变换内容，非变换代理的情形由 `relay_sees` 与 `relay_exact` 给出，没有另写成表示的定理。
- 各部分的 Content-Type 与 200 的比较（`SameType`）只把 charset 的值当作不分大小写，其余参数值按字节比较。
- 206 其余字段与 200 的比较仍是逐字节的，因为比较对象是同一服务器会生成的 200。
- 内容编码的算法、媒体类型与字符集的登记表、字符编码的解码不在范围内。
- 内容协商（§12）怎样选择表示尚未处理，`a_cur` 直接给出被选中的表示。

## 7. 仍保留的边界

| 问题 | 归属 |
| --- | --- |
| 内容协商与 Vary（§12）、认证（§11）、其余请求与响应字段（§10） | HF-II |
| chunked、流式响应与 trailer 的组合 | HF-III |
| 存储的响应、验证与部分缓存 | HF-IV |
| 统一的角色合规入口 | HF 最终验收前 |

## 8. PR #638 评审整改

| 编号 | 处理 |
| --- | --- |
| HF-F40 | 新增 `Unfolds`、`FieldText`；`PartText` 改用它们；`part_one`、`holds_one`、`gen206_only` 在扩大后的定义域中重新证明；新增 `legal_read`；条目 335 改为部分覆盖 |
| HF-F41 | `LastModSent` 与 Date 共用生成时间 `Originated`；`lm_not_after_date`；评审给出的时间顺序是回归 `hf_f41` |
| HF-F42 | `TagSent` 与 `AboutOk` 要求 etagc；`tag_read`、`describe_tag` 使用已有的 `etag_roundtrip`；反例 `tag_quote` |
| HF-F43 | `LocationTrue` 改用 `Carries`；`location_saves_get` 限于完整表示；新增 `location_part` 与 `location_partial`；同时满足 `Gen206` 与 `LocationTrue` 的见证是 `hf_f43` |
| HF-F44 | `CtypeSent` 使用 `SameMedia`，并以 `has` 区分有无内容；`type_agreed` 证明含义相同，`type_exact` 保留精确往返 |
| HF-F45 | `RangeText` 与 `range_text_iff`；`RangeField` 用于单范围与 multipart；416 同样处理；部分的 Content-Type 用 `SameType` |

## 9. 独立性

导入闭包仍在 RFC 层内，不含安全概念、TD、实现模型或 Profile（`scripts/hf-imports.py`）。
