# HTTP 协议形式化 HF-II-D（HF71–HF80）：上下文字段与认证框架

HF 的最终目标与验收标准见 [`hf-goals.md`](hf-goals.md)。HF-II-D 覆盖 RFC 9110 §10（请求与响应的上下文字段）和 §11（认证框架），以及 §15.5.2、§15.5.4、§15.5.8 中 401、403、407 的有关义务。

认证建立在已有的抽象应用、代理转发、重定向与恢复关系之上，没有另立一套消息语义。具体的认证算法、凭据真伪与验证结果是外部契约；HTTP 层规定的是字段、角色、状态码和消息处理。

新增四个 Rocq 文件，共 213 条结论；`HFRegress` 增加一条。HF 全部文件<!-- hf-count: HFAccess HFAddress HFAgent HFAuth HFAuthority HFCheck HFClient HFConditional HFContext HFExact HFExchange HFField HFGenerate HFMedia HFMessage HFMethod HFMultipart HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFRepr HFRequestFields HFResource HFResponseFields HFRole HFRouted HFStatus HFSyntax HFTarget HFTargetUri HFTrailer HFTrip HFTurn HFUri HFValidator HFVersion HFVia = 1336 -->共 1336 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFAuth.v` | HF76、HF79 的文法 | challenge、credentials 与 auth-param 的文字及其唯一读法 |
| `theories/HFAccess.v` | HF77–HF80 | 源服务器、客户端与代理各自的认证义务，以及完整的两轮认证 |
| `theories/HFRequestFields.v` | HF71–HF73 | Expect、From、Referer、User-Agent、TE |
| `theories/HFResponseFields.v` | HF74、HF75 | Allow、Location、Retry-After、Server |

## 0. 结论

1. **challenge 列表的两层逗号不产生歧义。** 列表的成员之间与参数之间都用逗号分隔，RFC 说这种歧义无害。现在每份合法的字段值都恰有一种读法（`challenges_read`、`challenges_one`），按 RFC 嵌套文法写出的值也包括在内，不论它分成几行（`field_received`）。
2. **执行认证检查的服务器对缺少有效凭据的请求只能回答 401。** 关系 `AuthExchange` 同时要求 `Exchange` 与 `Challenged`；在 SHOULD 级，凭据缺失、无效或不完整时，它允许的每个回答都是带有适用 challenge 的 401，并且方法没有执行（`auth_refused`）。这样的回答总是存在（`auth_exists`，前提见第 3 节）。单独的 `guarded` 只增加可选的回答，不强制拒绝（`guard_not_enforced`）。
3. **源服务器收到的凭据，正是方案为它发出的一个 challenge 给出的凭据。** 这对直接连接与经一个代理都成立（`auth_direct`、`auth_relay`），并有一个完整的两轮认证例子（`door_opens`）。
4. **自动复用的凭据仅用于原有 origin。** 前提是认证方案没有显式扩展保护空间，且这次发送不是直接回应 challenge；用户明确配置的凭据另行处理（`stays_home`）。同一服务器的两个 realm 是两个保护空间（`realms_apart`）；自动重定向时不沿用旧凭据（`redirect_creds`）。
5. **代理用掉给它的凭据，不改动给源服务器的凭据**（`proxy_consumes`、`proxy_leaves`）。
6. **Expect 有明确的合法处理集合。** HTTP/1.1 请求期待 100 且后面有正文时，源服务器不能不作答就等待正文（`head_not_waiting`）；HTTP/1.0 请求中的期待被忽略（`head_old`）。
7. **安全页面的 URI 不会出现在不安全的请求中，用户信息与片段从不出现在 Referer 中**（`secure_stays`、`referer_clean`）。前者对请求中实际的目标成立（`context_secure`）。
8. **Allow 与方法的能力一致。** 405 的 Allow 恰好列出资源支持的方法，被拒绝的方法不在其中（`allow_405`）；状态不变时，列出的方法不会因方法本身被拒绝（`allow_usable`）。

关系对 RFC 文字的忠实性不是定理，依据是第 5 节的追溯与评审。

## 1. 三类内容分开

| 类别 | 例子 | 位置 |
| --- | --- | --- |
| 协议规则 | challenge 的文法、401 必须带 challenge、代理不得修改 Authorization、何时不得发送 Referer | `Challenges`、`Challenged`、`FwdReq`、`RefererOk` |
| 应用或部署的选择 | 资源是否受保护、支持哪些方案及其强弱、是否发送 User-Agent、多个代理是否共同认证 | `guard`、`wallet`、`UserAgentOk`、`ProxyStep` 的 `coop` |
| 外部事实 | 凭据是否正确、方案怎样由 challenge 得到凭据、方案是否允许字段出现在 trailer、From 的邮箱文法 | `gd_judge`、`wl_creds`、`InfoOk` 的 `tr`、`Mailbox` |

## 2. 三个问题

### 2.1 合法性：满足规约的生成结果是否符合对应的文法和语义？

`RequestContext` 与 `ResponseContext` 把本轮对一个请求、一个响应的全部要求列在一起。每个字段都要求符合发送方的文法：没有空的列表成员，没有坏空白，realm 写成 quoted-string，同一 challenge 中参数名不重复，Referer 不带用户信息与片段，Retry-After 是数字或首选格式的日期。

核对这个问题时发现并补上了两处。`Challenges` 起初没有要求参数名不重复，允许发送 `Basic realm="a", realm="b"`；现在不能发送，仍可读取（`twice_not_sent`）。Expect、TE 与 Allow 起初只有接收方的文法；现在发送方另有不含空成员的要求（`ExpectSent`、`TeSent`、`AllowTrue`）。

参考写法都在规约之内：`challenges_written`、`creds_written`、`referer_made_ok`、`software_written`、`allow_written`、`delay_written`、`date_written`。HF 的参考错误响应满足 `ResponseContext`（`err_fields`），为此修正了 HF-D14。

请求的目标也在其中：`TargetSaid` 要求所说的目标 URI 就是请求表达的 URI，因此关于 Referer 的结论对服务器还原出的目标成立。

### 2.2 充分性：RFC 允许的重要行为是否都能在规约中表达？

| RFC 允许的行为 | 规约中的位置 |
| --- | --- |
| 一次给出多个 challenge，分在一行或多行，参数也可以跨行；401 以外的响应也可以带 WWW-Authenticate | `Challenges`、`Challenged` 的 `cd_field` |
| 权限不足时用 403，或用 404 隐藏资源 | `cd_refuses` |
| MUST 级不要求用 401 作答 | `Challenged` 的级别参数 |
| 客户端选择任何一种它支持的方案；用户拒绝提供凭据 | `Picks` 的 MUST 级；不发生 `Answered` |
| 未经 challenge 就发送凭据；在保护空间内重复使用 | `SentAuth` 的 `SA_given` 与 `SA_again` |
| 方案把保护空间扩展到其他 origin | `sp_beyond` |
| 代理消费凭据、转交凭据、共同认证，或换成自己的凭据 | `ProxyStep`、`HandedOn` |
| 服务器先发 100、直接给出最终响应，或在正文已到时不发 100 | `HeadAct` |
| 客户端发送期待但不等待 100 | `WaitOk` |
| Referer 省略、截短、写成相对引用，或写 `about:blank` | `RefererOk`、`Refers` |
| 空的 Allow；Allow 出现在 405 以外的响应中 | `AllowTrue` |
| Retry-After 的两种写法 | `RetryAfter`、`delay_written`、`date_written` |

每种情形都有允许的行为：`head_exists`、`answer_exists`、`proxy_step_exists`、`referer_silent`、`from_exists`。

### 2.3 可组合性：本轮义务与已有协议定义能否同时满足？

- 应用加上认证检查后仍是合法的应用（`guarded_ok`），`Exchange` 允许的回答仍然允许（`guard_open`）。需要拒绝时，存在同时满足 `Exchange` 与 `Challenged` 的回答（`auth_exists`、`guard_answers`）；检查通过时，应用原有的回答满足联合关系，只要它不是 401 且 WWW-Authenticate 合法（`auth_passes`）。
- 附上凭据的请求仍满足 `ClientReq`（`answer_sendable`），也是 HF-I-D 允许的恢复（`answer_recovers`）。
- 代理用掉凭据后的请求仍满足 `FwdReq`（`consumed_ok`）。
- 100 之后接最终响应，仍是 `Server.server_ok` 接受的响应序列（`continue_then`）。
- 一个带正文的 POST 同时带有 Expect、From、Referer、User-Agent、TE 与 Authorization，满足 `ClientReq` 与本轮的全部要求（`context_request`）。
- 两轮认证的例子从客户端请求开始，经过 401、回应，到第二轮不再是 401，每一轮都是已有的往返关系 `DirectVia`（`door_opens`）。

## 3. 认证（HF76–HF80）

**文字。** challenge 与 credentials 的文法相同：方案名之后是 token68，或参数列表。`Group` 说明一串列表成员怎样分成 challenge，`read_group` 计算它。token68 只在末尾有等号，而参数的等号后面必有值，所以两者不会混淆（`param_not68`）。

合法性看整个字段值，不看单独一行。`LineOf` 是一行自成 challenge 列表，`Challenges` 是各行合起来成为 challenge 列表；一个 challenge 的参数可以延续到下一行（`parameters_go_on`）。对接收方，合法性只取决于全部成员（`challenges_iff`），所以合并两行或在逗号处拆开都不改变合法性与含义（`challenges_combined`）。

RFC 的严格文法是 `Nested` 与 `StrictField`，本项目接收方的兼容文法是 `Challenges false`。前者包含于后者（`field_received`），反过来不成立（`strict_less`）。`SameChal` 不区分方案名与参数名的大小写，也不看参数的次序（`params_order`）。

**源服务器与代理共用一个关系。** `Challenged` 以「位置」为参数：源服务器用 401 与 WWW-Authenticate，代理用 407 与 Proxy-Authenticate。`guard` 对请求给出六种判断：不需要认证、没有凭据、凭据无效、凭据不完整、权限不足、接受。第二至第四种在 SHOULD 级要求 401 或 407，并带有适用的 challenge；权限不足时用 403 或 404。

**认证入口。** 两个命题要分开。`guarded` 把 401 与 403 加入应用可以给出的回答，`guard_answers` 说明存在合适的拒绝。要求每个回答都是拒绝，用的是 `AuthExchange`。

| 前提 | 位置 |
| --- | --- |
| 哪些资源受保护，凭据怎样判断 | `gd_judge`；不受保护时为 `Open` |
| 每个需要拒绝的请求都有适用的合法 challenge | `GuardOk` 的 `go_asks` |
| 判断稳定：不依赖服务器执行方法之前去掉的条件与范围字段，HEAD 与 GET 相同 | `GuardOk` 的 `go_stable` |
| 副作用总能发生；拒绝之后资源不变，只剩副作用 | `auth_exists` 的前提；`auth_refused` 的结论 |

`auth_refused` 本身只需要 `AuthExchange` 与 SHOULD 级，不需要后三个前提。

**客户端。** `Answered` 是对 401 或 407 的回应：从读出的 challenge 中选一个支持的方案，SHOULD 级选其中最强的；重发的请求只改变对应的凭据字段。`SentAuth` 列出凭据可以出现在一个请求中的三种理由。

**代理。** `ProxyStep` 列出代理的选择：索取凭据、拒绝，或转发。它先于转发作出判断，因此缺少凭据的请求不会到达下一跳（`proxy_stops`，SHOULD 级）。一串不要求认证、逐个转交凭据的代理之后，要求凭据的代理读到的是同样的凭据（`handed_on`）。

**认证之后。** Authentication-Info 与 Proxy-Authentication-Info 由请求所用的方案解释。每一行都要符合文法，方案的要求则针对同一区段内各行合起来的参数（`InfoOk`、`info_meant`）；需要两个参数同时出现的方案接受分在两行的写法，只允许其中一个的方案拒绝它（`info_over_lines`）。header 与 trailer 分别交给方案，是否联合解释由方案决定，互不相关的情形是 `each_alone`。只有方案明确允许时才能放在 trailer 中（`InfoOk`），与 HF-II-B 的字段定义一致（`info_trailer`）。

**组合。** `auth_direct` 与 `auth_relay` 从源服务器发出 challenge 开始，经客户端读取、选择方案与重发，到源服务器读回凭据。经代理时，要求这两个字段没有被各自的发送方列在 Connection 中。

## 4. 其余字段

**Expect（HF71）。** `Expectation` 是完整的文法，包括取值与参数；其中只有 `100-continue` 有定义。`HeadAct` 列出服务器或代理读完 header 之后可以做的事。只有认为下一台服务器仅支持 HTTP/1.0 时，代理才可以自己发送 100。等待多久、正文何时到达归 HF-III。

**From、Referer、User-Agent（HF72）。** From 只在用户配置后发送，机器人则应当发送。服务器不应依据 From 决定访问权限，写成判断不随该字段变化（`Blind`）。Referer 可以写成绝对或相对引用，也可以截短，但必须保留引用页面的 origin。中间方不应改动与目标同 scheme、同 host 的 Referer，端口不同也在内（`RefererKept`、`SameSchemeHost`、`other_port`）；相对引用总是属于这种情形。User-Agent 与 Server 共用一种文法；某个部分是否是广告、是否过细由发送方判断，规约只规定不得含有前者，不应含有后者（`Identifies`）。

**TE（HF73）。** `TCoding` 覆盖传输编码、参数与权重，不限制参数名。唯一读法的前提是编码的参数不名为 `q`（`NoQ`、`tcoding_read`）；登记表遵守 RFC 9112 §7.3 的 SHOULD NOT 时，这个前提成立（`registered_no_q`）。有哪些编码是外部契约。没有这个前提时，`x;q=1` 有两种读法，参考解析器取权重（`q_ambiguous`）。`te_wants` 说明已有模块中「愿意接收 trailer」的判断与字段含义一致；`te_takes` 说明客户端能接收哪些编码，权重为零表示不可接受（`te_refused`）。

**Allow（HF74）。** 见第 0 节第 8 条。代理原样转发，不需要认识其中的方法（`allow_untouched`）。

**Location、Retry-After、Server（HF75）。** Location 的含义取决于状态码：201 指所创建的资源，3xx 指重定向的目标（`location_meant`）。只有后者继承原来的片段（`location_fragment`）。它不是列表，值中的逗号属于引用本身。Retry-After 的两种写法各有唯一含义（`retry_read`）。HF-I-D 中「客户端已等待」的条件现在有了具体含义（`WaitKnown`、`retry_413`）。

## 5. 解释决定与偏差

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q42 | 接收方是否接受方案名后直接是逗号的写法，例如 `Basic, realm="x"` | 按评审裁决，作为接收方的兼容策略接受，参数归 `Basic`。严格的 RFC 文法要求方案名后有空格，不包含这种写法；两种文法分别定义。发送方不能这样写 |
| HF-Q43 | 传输编码自己的参数能否名为 `q` | 按评审裁决修订。RFC 9112 §7.3 要求登记编码时不应（SHOULD NOT）使用这个参数名，规范对象是登记者。文法不作限制；参考解析器把末尾的 `q` 读作权重，读法唯一以没有冲突为前提 |
| HF-Q44 | 参数名不得重复的规则是否适用于 credentials | §11.2 只说「每个 challenge」，所以发送规则只约束 challenge。参考写法对两者都不重复。评审接受 |
| HF-Q45 | 发送方能否把一个 challenge 的参数分到两行 | 能。RFC 9110 §5.2 把字段值定义为各行的组合，文法约束的是组合后的值。参考写法只写一行 |

§15.5.4 用 "ought to" 说明权限不足时的回答，这里按 SHOULD 处理。

**HF-D14，参考错误响应的 Retry-After。** `HFCheck.err_more` 是 HF-I-D 为检查失败构造的参考响应，其中的 Retry-After 写成 `x`，既不是日期也不是数字。`ErrorFields` 当时没有检查它的值。现在写成 `60`。规范关系没有改变，受影响的只是例子。回归在 `HFRegress.hf_d14`。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的编号。该文件是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 202 | 覆盖 | `unknown_refused` | — |
| 203 | 覆盖，沿用已有结论 | `ClientReq`、`expect_has_content` | — |
| 204 | 覆盖 | `WaitOk` | — |
| 205、206 | 部分：不必等待、不应无限期等待已写出；等待的过程未建模 | `WaitOk` | HF-III |
| 207 | 覆盖，沿用已有结论 | `Recovers` | — |
| 208 | 覆盖 | `Owed`、`head_old` | — |
| 209 | 覆盖 | `HeadAct` | 正文到达的过程归 HF-III |
| 210 | 部分：响应序列中 100 之后必有最终响应；连接提前关闭的情形未建模 | `continue_then` | HF-III |
| 211 | 未覆盖：提前回答后说明是否关闭连接 | — | HF-III |
| 212、213 | 覆盖：可以选择的行为；实际的先后归 HF-III | `HeadAct`、`head_not_waiting` | HF-III |
| 214、215 | 覆盖：可以选择的行为；开始转发的时刻归 HF-III | `HeadAct` | HF-III |
| 216、217 | 覆盖：邮箱文法是参数 | `FromOk` | RFC 5322 是外部依赖 |
| 218 | 覆盖：写成对判断的要求 | `Blind`、`blind_access` | — |
| 219–223 | 覆盖 | `RefererOk`、`Refers`、`referer_clean`、`context_secure` | — |
| 224 | 覆盖：前提是配置没有屏蔽该字段，Connection 没有点名 | `RefererKept`、`referer_forwarded` | — |
| 225 | 覆盖，沿用已有结论 | `te_for_one_hop` | HTTP/2 对 TE 的限制归 HF-V |
| 226 | 覆盖 | `UserAgentOk` | — |
| 227–229、234 | 覆盖：哪些部分是广告、是否过细由发送方判断 | `Identifies` | — |
| 230 | 覆盖 | `allow_405`、`AllowTrue` | — |
| 231 | 覆盖 | `allow_untouched` | — |
| 232 | 覆盖 | `location_fragment`、`location_redirects` | — |
| 233 | 覆盖 | `ServerSaid` | — |
| 235 | 覆盖 | `Challenges`、`twice_not_sent`、`SameChal` | — |
| 236、237 | 覆盖 | `AuthExchange`、`auth_refused`、`ProxyStep` | — |
| 238 | 覆盖：有效期由方案与用户决定 | `SentAuth`、`Within` | — |
| 239 | 覆盖 | `AuthParam` | — |
| 240、241 | 覆盖 | `Challenged`、`challenge_applies` | — |
| 242 | 覆盖，沿用已有结论 | `asked_relay` | — |
| 243 | 覆盖，沿用已有结论 | `proxy_leaves`、`auth_relay` | — |
| 244 | 覆盖 | `Challenged`、`proxy_stops` | — |
| 245 | 覆盖 | `ProxyStep` 的 `coop`、`HandedOn` | — |

HF-II-B 转来的条目：

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 18 | Referer 的其余规则已处理 | `RefererOk` | — |
| 31 | 认证、Expect、TE 与 Allow 已处理：合并多行不改变读取结果 | `context_combine` | 其他字段 HF-II |
| 36 | 认证与本轮其他响应字段已处理：丢弃过大的字段后，它们不变 | `context_kept` | 缓存 HF-IV |
| 45、47 | 本轮各字段的可选空白已处理 | `expect_read`、`te_read`、`challenges_read`、`software_read` | 其他字段 HF-II |

### 已知限制

- 代理自己的 407 只写成一步 `ProxyStep`，没有接入 `RelayVia`；客户端对 407 的回应由 `Answered` 覆盖，但经代理的两轮定理只针对 401。
- 需要多轮交换的方案由凭据不完整这一判断表示；定理只覆盖一次 challenge 与一次回应，多轮可以重复使用，没有另写成归纳定理。
- `stays_home` 针对没有把保护空间扩展到其他 origin 的方案；扩展由方案定义，是外部契约。
- `HeadAct`、`ResponseContext` 是独立的要求，没有并入 `Exchange`；`RequestContext` 包含 `ClientReq`，没有并入往返关系。统一的角色合规入口在 HF 最终验收前给出。
- `redirect_creds` 要求用户代理自己生成 Authorization；由用户手工设置的情形由 `ag_auto` 区分。

## 7. 仍保留的边界

| 问题 | 归属 |
| --- | --- |
| 内容协商与 Vary（§12） | HF-II |
| 100 与正文的先后、等待、流式转发、提前回答后关闭连接、chunked 与 trailer 的组合 | HF-III |
| 407 接入经代理的完整往返 | HF 最终组合前 |
| 认证与共享缓存（RFC 9111 §3.5） | HF-IV |
| HTTP/2 与 HTTP/3 对这些字段的限制 | HF-V 以后 |
| 统一的角色合规入口 | HF 最终验收前 |

## 8. PR #641 评审整改

| 编号 | 处理 |
| --- | --- |
| HF-F46 | `Challenges` 改为约束各行组合后的字段值；`challenges_iff`、`challenges_combined`；跨行参数的回归 `parameters_go_on`；严格文法 `StrictField` 与不等价的回归 `strict_less` |
| HF-F47 | `TCoding` 去掉对参数名的限制；注册义务 `RegistryOk`；唯一性的前提 `NoQ`；歧义的回归 `q_ambiguous`；`te_refused` |
| HF-F48 | `SameSchemeHost`、`same_origin_weaker` 与反例 `other_port`；`RefererKept` 使用请求的实际目标；`TargetSaid` 复用 `Sends` 与 `target_of`；`context_secure` |
| HF-F49 | `InfoLines`、`InSection`；`InfoOk` 对整个区段施加方案的要求，header 与 trailer 分开交给方案；`info_meant` 读取全部行；`info_combined`；回归 `info_over_lines` |
| HF-F50 | `AuthExchange`、`auth_refused`、`auth_forbidden`、`auth_passes`、`auth_exists`；前提集中在 `GuardOk`；`guard_not_enforced` 说明 `guarded` 不强制拒绝；第 0、2、3 节的结论已改 |

## 9. 独立性

导入闭包仍在 RFC 层内，不含安全概念、TD、实现模型或 Profile（`scripts/hf-imports.py`）。
