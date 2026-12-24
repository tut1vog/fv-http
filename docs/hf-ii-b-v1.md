# HTTP 协议形式化 HF-II-B（HF51–HF60）：字段系统与通用消息语义

HF 的最终目标与验收标准见 [`hf-goals.md`](hf-goals.md)。HF-II-B 覆盖 RFC 9110 §5 与 §6：字段由什么定义，字段值怎样读写，多行字段怎样组合，一条消息由哪几部分组成，trailer 与 Date 怎样生成和使用。定义不依赖某个协议版本的分帧；chunked、连接与流式传输归 HF-III。

新增七个 Rocq 文件，共 186 条结论；`HFRegress` 增加三条，另修正五个已有文件中的定义。HF 全部文件<!-- hf-count: HFAddress HFAgent HFAuthority HFCheck HFClient HFConditional HFContext HFExact HFExchange HFField HFGenerate HFMessage HFMethod HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFResource HFRole HFRouted HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFVersion HFVia = 997 -->共 997 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFSyntax.v` | HF54 | quoted-string、列表、参数、可选与坏空白的通用文法 |
| `theories/HFField.v` | HF51–HF53、HF55、HF56 | 字段定义、名称与值、多行组合、未知字段、长度限制、字段中的 URI、连接选项的范围 |
| `theories/HFMessage.v` | HF57 | 与版本无关的抽象消息，请求的三种写法是同一条消息，消息的完整性 |
| `theories/HFExact.v` | HF57 | 发送方写出的消息在每一跳都逐字节读回 |
| `theories/HFVersion.v` | HF57 | 请求与响应使用哪个版本，怎样读未知的次版本 |
| `theories/HFTrailer.v` | HF58 | trailer 的生成、使用与转发 |
| `theories/HFGenerate.v` | HF59、HF60 | Date，生成的消息不违反重复规则，直接与经过代理的完整往返 |

## 0. 结论

1. **字段值的读法对一切合法写法有效。** 列表、quoted-string、参数都用「含义与文字的关系」定义，读取算法对文法允许的每种写法都读出同一含义（`recv_iff`、`quoted_reads`、`params_read`）。发送方的写法是接收方必须接受的写法的一部分（`send_recv`）。
2. **合并多行字段保持通用列表的读取结果。** 列表成员及其顺序不变，只有一行的字段值不变（`combine_elems`）。前提是前一行的引号已经闭合；反例见 `open_quote`。这不等于任何字段的含义都不变：字段定义的读法满足 `CombineOk` 时，读出的结果才不变（`combine_reads`）。按列表成员读取的字段都满足（`generic_ok`），只取第一行或逐行读取的不满足（`not_combine_ok`）。Set-Cookie 不得合并（`cookies_not_combined`）。
3. **消息的字段值按原字节比较。** 引号内的空格是内容，`"a  b"` 与 `"a b"` 不是同一个值（`spaces_count`）。HF 的发送方写出的请求与响应，接收方逐字节读回（`read_exact`、`sees_exact`），直接往返与经代理的往返都是如此（`direct_exact`、`relay_exact`）。
4. **一个请求的三种写法是同一条消息。** 发给源服务器的写法、发给代理的写法、HTTP/2 与 HTTP/3 传送的各部分，方法、目标、字段、正文与 trailer 都相同（`one_message`）。这里不涉及后两个版本的编码。
5. **trailer 不能改变已经作出的决定。** 按 RFC 9110 的标准字段定义，无论接收方怎样处理 trailer，header 部分的每个字段都保持原值，所以依据 header 所作的路由、分帧、认证与条件判断都不变（`std_not_merged`、`choices_stand`）。
6. **源服务器的 Date 有独立的规范关系**，参考算法遵守全部 SHOULD（`stamp_ok`）。加上 Date 的响应仍是合法的写法，客户端读到的就是服务器写出的响应（`generated_direct`）；经过有时钟的代理，客户端总能读到 Date（`relay_dated`）。
7. **修正三处旧偏差**（第 5 节）：合法的空 Allow 曾被排除（HF-D9），转发关系没有约束 trailer（HF-D10），服务器写响应时不能补 Date（HF-D11）。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 三类内容分开

| 类别 | 例子 | 位置 |
| --- | --- | --- |
| 协议规则 | 列表的文法、哪些字段可以重复、哪些可以放进 trailer、何时必须有 Date | `Recv`、`std`、`TrailerGen`、`OriginDate` |
| 应用或部署的选择 | 长度上限、代理屏蔽哪些字段、是否保留 trailer、是否生成 trailer | `limits`、`px_blocks`、`TrailerUse`、`needed`、客户端认为哪些响应含义相同（`same`，须满足 `DropContract`） |
| 外部事实 | 时钟的读数、扩展字段的定义、认证方案是否允许把认证信息放进 trailer、对端支持的最高主版本、连接是否因错误而关闭 | `clock`、`defs`、`std au`、`server`、`arrival` |

## 2. 字段（HF51–HF56）

**定义。** 字段定义 `fdef` 说明三件事：是列表、单值还是只能分行的字段；能否放进 trailer；trailer 中的值怎样并入 header。`std` 给出 RFC 9110 与 9111 的字段，以及 HTTP/1.1 的连接字段，此外只有 Set-Cookie；其余名称没有定义，即扩展字段。`defs` 是参数，扩展规范可以加入自己的定义。

**名称与值。** 名称不分大小写（`names_case`）。`Takes` 从一行的字节得到字段值：去掉两端空白，CR、LF、NUL 或者使消息被拒绝，或者换成空格；其他控制字符可以保留；0x80 以上的字节原样保留（`takes_clean`、`takes_opaque`）。已有的 HTTP/1.1 读取器在每个 profile 下都遵守它（`line_takes`）。

**组合。** `Combines` 是接收方可以做的合并，它对通用列表的读取结果没有影响；有专用文法的字段须由负责该字段的阶段证明自己的读法满足 `CombineOk`。`LinesOk` 是发送方何时可以重复一个名称。没有定义的字段不能重复，因为发送方不知道它是不是列表。

**空白。** 可选空白应写成一个空格或省略（`SendList`、`join_tidy`）；接收方可以在使用或转发之前把任何合法列表改写成这种形式，成员不变（`respaced`）。`=` 两边的坏空白由接收方去掉，发送方的写法中没有（`bad_white_space`）。

**扩展字段。** 忽略一个不认识的字段，就是行为与没有它时相同（`Ignores`）。协议中读取字段的各部分都满足（`protocol_ignores`）。代理原样转发不认识的字段，除非 Connection 点名或配置要求屏蔽（`unknown_req_forwarded`、`unknown_resp_forwarded`）。客户端可以发送任何没有定义的字段（`extension_sent`）。

**限制。** 协议没有规定上限，`limits` 由实现给出，分三种长度：

| 长度 | 计算方式 |
| --- | --- |
| 字段行 | 名称与值的字节数；冒号、两侧空白与行尾属于 HTTP/1.1 的语法，不计入 |
| 字段值 | 同名各行组合后的长度，每个分隔符按逗号加空格计两个字节（`value_size`） |
| 字段区段 | 区段中所有字段行之和 |

三项全部满足才算没有超限（`fits_iff`）。服务器遇到超限的请求必须答 4xx，不能丢掉字段后继续处理（`ServerLimit`）。每行与区段都合规、组合后的值超限的请求也被拒绝（`value_too_large`）。

**客户端的取舍。** 客户端可以丢弃或截断过大的字段行，条件是分帧与响应含义不变。哪些响应含义相同由客户端判断，写成参数 `same`；`DropContract` 规定这个判断必须满足什么：

- 它至少区分所有受保护字段的值；
- 允许丢弃的字段，去掉一行前后含义相同；
- 允许截断的字段，截断前后含义相同。这与丢弃是两项许可：可以没有的字段，截短后可能说的是另一件事（`cut_is_not_drop`）。

满足契约的客户端，取舍之后含义不变（`drops_same`），受保护字段既不能丢弃也不能截断（`protected_kept`）。契约可以满足：只丢弃提示性字段与不认识的字段即可（`ref_contract`）。标准响应字段的分类与依据：

| 类别 | 字段 | 依据 |
| --- | --- | --- |
| 分帧与连接 | Content-Length、Transfer-Encoding、Connection、Upgrade | §5.4 明文 |
| 内容是什么 | Content-Type、Content-Encoding、Content-Language、Content-Location、Content-Range | §8.3–§8.7、§14.4 |
| 是哪个表示 | ETag、Last-Modified | §8.8：此后的条件请求依赖它们 |
| 下一步做什么 | Location、Retry-After、Allow | §10.2、§15.5.6 |
| 认证 | WWW-Authenticate、Proxy-Authenticate、Authentication-Info、Proxy-Authentication-Info | §11.6、§11.7 |
| 选择、年龄与复用 | Vary、Age、Date、Cache-Control、Expires | §6.6.1、§12.5.5、RFC 9111 §5 |
| 提示性，不受保护 | Accept-Ranges、Server、Via、Trailer | §14.3、§10.2.4、§7.6.3、§6.6.2 |

§4.1 建议的 URI 长度 8000 字节是对实现的要求，写成 `UriSupport`。

## 3. 消息（HF57、HF58）

抽象消息 `message` 由控制数据、版本、header、正文与 trailer 组成。请求的控制数据是方法与目标 URI，不是请求目标的文字；响应的控制数据是状态码，原因短语没有含义。`Means` 比较两条消息：不比较版本，也不比较只关于一条连接的字段和 Host；字段值逐字节比较。需要忽略空白差异时，由该字段的文法决定（`recv_reads`、`respaced`、`bad_white_space`）。

折行（obs-fold）换成空格是解析时的事，由 `Spec.Fields` 规定。HF 的发送方不写折行，所以读回的与写出的完全相同。HF-I 的 `req_sim` 只保证相差连续空格，作为较弱的传输关系保留；`HFExact` 补上了它缺少的部分。

- 客户端发出的请求，服务器读出后含义不变（`sent_reads`）。
- 代理转发之后，方法、目标、正文与面向所有接收方的字段不变，版本是代理自己的（`forward_means`）。
- 有显式长度时，声明的内容全部到达才算完整；以关闭连接为界时，关闭不是传输错误才算完整（`close_delimited`、`length_incomplete`）。
- 相同的字节作为 HEAD 与 GET 的响应，读出的正文不同，因此客户端必须记住请求（`head_or_get`）。

版本规则在 `HFVersion`：客户端发送自己支持的最高版本，主版本不超过已知的服务器能力；只有正常请求表明服务器处理不当之后才可以降级（`ClientVersion`）。服务器用不超过请求主版本的最高版本（`ServerVersion`），所以 1.0 的请求得到 1.1 的响应（`answer_to_10`）。次版本不认识时按已知的最高次版本处理（`ReadAs`）；HTTP/1.1 的持久连接、Host 与正文长度规则对次版本 1 及以上完全相同（`later_minor`）。

trailer 的规则：

| 一方 | 规则 | 定义与结论 |
| --- | --- | --- |
| 发送方 | 分帧能够承载；每个字段的定义允许；同名字段在 header 与 trailer 中合起来不违反重复规则；SHOULD 用 Trailer 字段预告，不放用户代理必需的字段 | `TrailerGen`、`MessageLinesOk`、`trailer_gen_ok` |
| 接收方 | 丢弃、单独保存，或按字段定义给出的方法并入 header | `TrailerUse`、`not_merged`、`may_merge` |
| 代理 | 可以全部丢弃；保留的必须是收到的，且不被 Connection 点名 | `TrailersOk`、`forwarded_permitted`、`forwarded_lines` |

§5.3 的重复规则针对整条消息。单值字段在两个区段各出现一次也违反规则（`once_in_each`）；列表字段可以两处都有（`list_in_both`）；只在 trailer 中的 ETag 合法（`etag_in_trailer`）。

标准字段中，ETag 与 Accept-Ranges 可以放进 trailer；Authentication-Info 与 Proxy-Authentication-Info 要认证方案允许才行（`std_permitted`）。TE 中的 `trailers` 只对一条连接有效，代理转发时表达的是自己的能力（`own_te`）。

## 4. 生成与完整往返（HF59、HF60）

`clock` 区分没有时钟与有时钟，后者带有生成开始与发送的时刻。`OriginDate` 要求：没有时钟就不得生成 Date；有时钟时 2xx、3xx、4xx 必须有；1xx 与 5xx 可以有；值是 IMF-fixdate；SHOULD 级还要求它落在生成开始与发送之间。

两条完整往返的定理把本轮的规则与 HF-I 的客户端、检查、应用、代理、接收连在一起：

- `generated_direct`：直接往返存在；服务器写出的响应满足 `OriginDate`，客户端读到的就是这个响应，没有字段违反重复规则。
- `generated_relay`：经过一个代理时，代理发出的请求与响应也都不违反重复规则，客户端读到的是代理实际写出的响应。它要求代理能够转发这个请求。

连接选项不得指向面向所有内容接收方的字段，例如 Cache-Control（`OptScope`）；自己的选项都合规的代理，转发后的消息也合规（`relay_scope`）。字段中的 http(s) URI 不得带 userinfo（`CleanRefs`）；能作为请求目标发送的 URI 都能写进字段（`clean_uri`）。

## 5. 解释决定与偏差

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q29 | 发送方不认识的字段能否重复 | 不能：§5.3 要求字段定义允许列表，发送方必须知道这一点。代理转发收到的多行不受影响，因为它不是新生成的 |
| HF-Q30 | 多行合并时引号没有闭合怎么办 | 当前的合并算法以引号闭合为必要前提：否则下一行会落进引号里，列表成员改变。字段是否还需要别的前提，由 `CombineOk` 逐字段确定 |
| HF-Q31 | §5.6.1.2 所说「合理数量」的空元素是多少 | 关系接受任意多个；数量上限是实现限制，由 HF56 的 `limits` 一类参数约束，不算语法错误 |
| HF-Q32 | Content-Length 是单值还是列表 | 单值：发送方不得重复。接收方合并相同的重复值是 RFC 9110 §8.6 另外给的许可，沿用 `Spec` 的定义 |
| HF-Q33 | Date 的「最佳近似」有多近 | 在开始生成与发送之间。更宽的误差是时钟精度，属于外部事实 |
| HF-Q34 | 抽象消息是否比较空格 | 比较：字段值保留原有字节。只有字段文法允许时才规范化空白；折行的替换属于解析关系。原先「连续空格视为一个」的决定已撤销 |
| HF-Q35 | 哪些字段「面向内容的所有接收方」 | RFC 只举了 Cache-Control。`content_wide` 是目前覆盖的集合：描述表示与缓存的标准字段。它不是完整清单，扩展字段须由自己的定义说明是否面向所有接收方，此项尚未形式化 |
| HF-Q36 | 服务器没有不超过请求主版本的版本 | SHOULD 没有可选对象，只要求不发送自己不支持的版本 |

**HF-D9，空 Allow。** RFC 9110 §10.2.1 允许 Allow 为空，表示资源不允许任何方法。`H1Ser.no_empty_elems` 把空行当作空元素而拒绝，HF-I 的 `AppWire` 因此要求 Allow 非空。现在按名称检查：列表字段可以只有一个空行，Accept-Ranges 除外，它的文法至少有一个成员；与其他行并列的空行仍被拒绝。`AppWire` 不再排除空 Allow。回归在 `HFRegress.hf_d9`。代理在收到的空 Via 后追加自己的成员会产生空元素，所以 `relay_resp_some` 多一个前提。

**HF-D10，转发中的 trailer。** `HFProxy` 的 `FwdReq` 与 `FwdResp` 没有提到 trailer，任何字段都可以出现在转发后的 trailer 中。现在加上 `TrailersOk`。参考代理一直丢弃 trailer，算法没有改动。回归在 `HFRegress.hf_d10`。

**HF-D11，写响应时的 Date。** `HFReceive.Writes` 要求服务器写出的字段除 Content-Length 外与应用给出的相同，这样有时钟的服务器无法遵守 §6.6.1。现在应用没有给出 Date 时，服务器可以补上。`direct_sees` 因此把 Date 单列。回归在 `HFRegress.hf_d11`。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的编号。该文件是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

### §5

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 29、30 | 覆盖 | `unknown_req_forwarded`、`unknown_resp_forwarded`、`Ignores`、`protocol_ignores` | — |
| 31 | 部分：通用列表的读取结果已覆盖，前提是前一行的引号已闭合；有专用文法的字段须证明 `CombineOk` | `Combines`、`combine_elems`、`combine_reads` | 表示字段 HF-II-C；其余 HF-II 各字段；Set-Cookie 只登记为不得合并 |
| 32 | 覆盖：代理保留各行及其顺序 | `FwdReq`、`FwdResp`、`order_counts` | — |
| 33 | 覆盖 | `LinesOk`、`MessageLinesOk`、`write_lines`、`relay_req_lines`、`relay_resp_lines` | — |
| 34 | 部分：模型中服务器先读完整个请求才处理；没有表达边读边处理的服务器 | `Turn`、`AskedOn` | HF-III（流式处理） |
| 35 | 覆盖：字段行、组合后的字段值与区段分别限制 | `fits_iff`、`ServerLimit`、`limit_decided`、`value_too_large` | 上限值由实现给出 |
| 36 | 部分：判断必须满足的契约与标准字段的保护范围已覆盖；`same` 与完整的响应含义一致，尚未证明 | `ClientDrops`、`DropContract`、`drops_same`、`protected_kept` | 表示 HF-II-C；认证 HF-II；缓存 HF-IV |
| 37、39–41 | 覆盖 | `Takes`、`takes_legal`、`takes_opaque`、`takes_clean` | — |
| 38 | 不约束实现：对象是新字段的规范作者；标准字段的值由各自的文法限定 | — | — |
| 42–44 | 覆盖：空元素的数量没有上限（HF-Q31） | `Send`、`Recv`、`recv_iff` | — |
| 45 | 列表已覆盖；其他文法元素中的可选空白随各字段定义 | `SendList`、`join_tidy` | HF-II-C 至 F（各字段） |
| 46 | 覆盖：标准字段中 RWS 只用于 Via，折行另见 `Spec` | `HFVia.via_text` | — |
| 47 | 列表已覆盖 | `respaced` | HF-II-C 至 F（各字段） |
| 48–50 | 覆盖通用读法；auth-param 的完整文法未覆盖 | `BadParam`、`bad_white_space` | HF-II（认证字段） |
| 51 | 覆盖 | `quoted_reads` | — |
| 52、53 | 覆盖，沿用已有结论 | `quote_string_ok`、`SenderRules.quote_string_minimal`、`SenderRules.quote_comment_minimal` | — |
| 54–57 | 覆盖，沿用已有结论 | `Conditional.http_date`、`Conditional.rfc850_year_window`、`Origin.imf_render_roundtrip` | — |

### §6

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 58 | 覆盖解析与解释；缓存时的使用未覆盖 | `Sees`、`head_or_get` | HF-IV（缓存） |
| 59–61 | 覆盖：服务器的能力与降级的依据是外部事实 | `ClientVersion`、`client_version` | — |
| 62、63 | 覆盖 | `ServerVersion`、`server_version` | — |
| 64 | 覆盖 | `ReadAs`、`later_minor` | — |
| 65 | 覆盖 | `TrailerGen`、`std_permitted`、`early_not_sent` | — |
| 66 | 覆盖 | `TrailerUse`、`not_merged` | — |
| 67 | 覆盖：哪些字段必需由服务器判断 | `tg_needed` | — |
| 68 | 不约束实现：对象是字段规范的作者；生成方不得跨 header 与 trailer 重复非列表字段，已覆盖 | `tg_lines`、`MessageLinesOk` | — |
| 69 | 覆盖 | `TrailerUse`、`kept_order`、`trailer_members` | — |
| 70 | 覆盖：时钟精度是外部事实（HF-Q33） | `od_near`、`stamp_ok` | — |
| 71、72 | 覆盖 | `OriginDate`、`stamp_ok`、`date_wrong` | — |
| 73 | 转发已覆盖；写入缓存未覆盖 | `fr_dated`、`relay_dated` | HF-IV（缓存） |
| 74 | 转发已覆盖 | `fr_date`、`fr_date_made` | HF-IV（缓存） |
| 75 | 覆盖 | `agent_date` | — |
| 76 | 覆盖 | `tg_announced`、`announced` | — |

### 前几轮转来的条目

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 10 | 覆盖：写成对实现上限的要求 | `UriSupport` | 由实现满足 |
| 18 | 覆盖：请求目标、Host 与三个含 URI 的字段；Referer 的其他规则未覆盖 | `CleanRefs`、`clean_uri` | HF-II（Referer） |
| 88 | 部分：标准字段中的 `content_wide` 已覆盖；扩展字段缺少契约（HF-Q35） | `OptScope`、`relay_scope` | HF-II-C |
| 空 Allow | 已处理（HF-D9） | `AppWire`、`hf_d9` | — |
| trailer 字段的语义 | 已处理 | `HFTrailer` | chunked 编码与流式写出归 HF-III |

### 已知限制

- HF 的往返仍是 HTTP/1.1、Content-Length 定界，因此往返中的消息没有 trailer。`TrailerGen` 与 `TrailerUse` 是独立的规范关系，与 chunked 的组合归 HF-III。
- `one_message` 比较的是 HTTP/2、HTTP/3 所传送的各部分，没有覆盖它们的帧、字段压缩与错误处理。
- `ServerLimit` 只规定状态码的范围，没有接入 `Exchange`；超限时的响应内容沿用 HF-I 的错误响应规则。
- `CleanRefs`、`OptScope`、`ClientVersion` 与 `TrailerGen` 是对单条消息的要求，没有并入 `ClientReq` 或 `Writes`。
- 各字段自己的值文法只引用已有模块；尚无模块的字段归 HF-II-C 至 F。
- `extension_sent` 与 `agent_date` 不含 TRACE 与 OPTIONS，它们对字段另有规则。

## 7. 仍保留的边界

| 问题 | 归属 |
| --- | --- |
| 有专用文法的字段证明 `CombineOk`；扩展字段是否面向所有接收方 | HF-II-C 至 F |
| 客户端判断的 `same` 与完整响应含义一致 | HF-II、HF-IV |
| 统一的角色合规入口：服务器、客户端与代理各自须同时满足的全部规则 | HF 最终验收前 |
| multipart 的其他合法写法（条目 335） | HF-II-C |
| Via 身份保持与其他防循环机制（条目 84，HF-Q20） | HF-II |
| 多请求、连接复用、流水线、流式响应、chunked、426、Upgrade 与 CONNECT 隧道 | HF-III |
| 缓存代理与部分缓存响应 | HF-IV |

## 8. PR #630 评审整改

| 编号 | 处理 |
| --- | --- |
| HF-F35 | `limits` 分为字段行、组合后的字段值与区段；分隔符按两个字节计；回归 `value_too_large` |
| HF-F36 | `TrailerGen` 改用 `MessageLinesOk`；回归 `once_in_each`、`list_in_both`、`etag_in_trailer` |
| HF-F37 | `Means` 逐字节比较字段值；`HFExact` 证明每一跳逐字节读回；`generated_direct` 相应加强；回归 `spaces_count`、`spaces_arrive` |
| HF-F38 | `SafeOk` 换成 `DropContract`，丢弃与截断分开；给出受保护字段与依据；条目 36 改为部分覆盖并登记剩余义务 |
| HF-F39 | `combine_same` 改名 `combine_elems`，只声称保持通用列表的读取结果；字段级契约 `CombineOk`；条目 31 改为部分覆盖 |

## 9. 独立性

导入闭包仍在 RFC 层内，不含安全概念、TD、实现模型或 Profile（`scripts/hf-imports.py`）。
