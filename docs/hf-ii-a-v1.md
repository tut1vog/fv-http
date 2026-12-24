# HTTP 协议形式化 HF-II-A（HF41–HF50）：资源、URI 与目标确定

HF 的最终目标与验收标准见 [`hf-goals.md`](hf-goals.md)。HF-II-A 覆盖 RFC 9110 §4 与 §7 的其余内容：一个 URI 标识什么，一个请求针对哪个资源，谁有权为它回答，请求经过哪些中间组件到达那里。

新增九个 Rocq 文件，共 285 条结论；`HFRegress` 增加两条。HF 全部文件<!-- hf-count: HFAddress HFAgent HFAuthority HFCheck HFClient HFConditional HFContext HFExchange HFMethod HFOrigin HFPartial HFPercent HFProcessing HFProxy HFReceive HFRegress HFRelay HFResource HFRole HFRouted HFStatus HFTarget HFTargetUri HFTrip HFTurn HFUri HFVia = 801 -->共 801 条，全部闭合、不含公理（`scripts/check-hf.sh`）。

| 文件 | 任务 | 内容 |
| --- | --- | --- |
| `theories/HFResource.v` | HF41–HF43 | scheme、authority 的结构，合法的 http 与 https URI，与旧定义的对应 |
| `theories/HFPercent.v` | HF44 | 百分号编码的规范化 |
| `theories/HFOrigin.v` | HF44、HF45 | 路径规范化、等价、origin |
| `theories/HFTargetUri.v` | HF46 | 由请求与连接还原目标 URI |
| `theories/HFAddress.v` | HF47 | IPv4、IPv6 地址的文字与字节 |
| `theories/HFVia.v` | HF49 | Via 的文法、读取与列表拆分 |
| `theories/HFAuthority.v` | HF47 | 权威性、证书检查、拒绝错投的请求 |
| `theories/HFRole.v` | HF48、HF49 | 代理、网关、隧道、拦截代理；下一跳、主机名补全及其影响、Via 的端口与隐藏 |
| `theories/HFRouted.v` | HF50 | 从客户端的 URI 到源服务器操作的资源；通道上的完整往返、拒绝与断开 |

## 0. 结论

1. **客户端所指的 URI 就是源服务器还原出的 URI。** 直接发送（`direct_target`）、经过任意多个不补全主机名的代理（`chain_target`）都成立，相差只在规范化允许的范围内。代理补全主机名时，只有主机部分变长（`named_target`、`added_rest`）。应用若按 URI 标识的内容查找资源，两条路线到达同一个资源（`direct_resource`、`relay_resource`）。
2. **等价有完整刻画。** `equivalent_iff` 说明两个等价的 http(s) URI 只能在哪些地方不同：scheme 与 host 的大小写、缺省端口的写法、空路径、百分号编码与点段。
3. **权威性的依据写成外部事实。** 名称解析、证书验证、替代服务都是抽象接口，不实现 DNS 或 TLS。控制地址或路径足以成为 http 的权威，对 https 则没有用处（`http_is_the_listener`、`https_needs_certificate`）。
4. **从 URI 到权威的回答是一条不断的链。** 客户端所指的 URI、它发出的请求、所用的通道、服务器还原出的目标与决定、写回的字节、客户端读到的响应，在同一个定理里相连（`answer_on_channel`）。
5. **源服务器拒绝错投的请求。** https 资源只在用该 origin 的证书保护的连接上回答，来自可信网关的除外（`served_secured`）；端口是目标的一部分，配置之外的 origin 用 421 拒绝（`other_origin_refused`）。
6. **修正两处旧偏差**（第 5 节）：代理改写 Host 时只认 http 与 https，并保留 userinfo（HF-D7）；Via 按普通列表拆分，只认单个空格（HF-D8）。

关系对 RFC 文字的忠实性不是定理，依据是第 6 节的追溯与评审。

## 1. 三类内容分开

| 类别 | 例子 | 位置 |
| --- | --- | --- |
| 协议规则 | 合法的 URI、等价、目标的还原、何时必须拒绝、转发时不得改动的部分 | `HttpUri`、`Equivalent`、`target_of`、`RouteOk`、`FwdNamed` |
| 应用或部署的选择 | 服务器为哪些 origin 配置、资源怎样命名、是否使用代理、代理是否补全主机名、是否允许透露内部主机 | `sv_serves`、`a_target`、`routing`、`naming`、`portal` |
| 外部事实 | 名称解析结果、证书是否有效、对端是不是可信网关、名称是不是完全限定、补全后的名称是不是同一资源、合并的 Via 成员是否属于同一组织 | 记录 `world`、`sv_trusted`、`nm_full`、`SameByName`、`px_org` |

## 2. URI、等价与 origin（HF41–HF45）

此前有四处定义涉及 URI：`Grammar` 的文法、`Spec` 从请求目标取 authority、`ClientReq` 取不含 userinfo 的 Host、`HFUri` 的结构化解析。`HFResource` 以 `HFUri.uref` 为准，证明其余三处在合法的 http(s) URI 上与它一致（`http_rest_uri`、`target_authority_uri`、`uri_authority_uri`、`origin_target_uri`）。

- **authority** 分成 userinfo、host、port。解析与写出互逆（`print_parse_auth`、`parse_print_auth`），且解析结果的各部分合法当且仅当整个 authority 符合文法（`authority_iff`）。
- **合法性** `HttpUri ui u`：host 不为空；`ui` 为假时还不得带 userinfo。`http_uri_ok` 是对应的判定函数。
- **规范化** 只解码未保留字符，其余转义统一为大写十六进制，host 转为小写；规范化是幂等的（`pnorm_idem`、`path_norm_idem`）。
- **标识** `ident_of u` 是 origin、路径与查询。`Equivalent` 是标识相同；规范写法 `canonical` 的标识不变，写出后能读回（`canonical_ident`、`canonical_text`）。
- **origin** 是 scheme、host、port 三元组，同源可判定（`same_origin_dec`），scheme 不同就不同源（`scheme_separates`）。

origin 有两层定义。§4.3.1 只要求 host 转为小写、端口去掉前导零，这是 `origin_lit`；`origin_of` 还先把 host 中转义的未保留字符解码。`origin_layers` 证明后者等于「先做这一步预处理，再按 §4.3.1 比较」，`origin_lit_same` 证明不做预处理的组件只会少认同源，不会多认。

四种关系彼此不同，后三种的差别各有反例（`relations_differ`、`one_address_two_origins`）：

| 关系 | 定义 | 与前一种的关系 |
| --- | --- | --- |
| 文本相同 | `u = v` | — |
| 规范化后等价 | `Equivalent` | 文本相同则等价（`same_text`），反过来不成立 |
| 同源 | `SameOrigin`、`SameOriginLit` | 等价则 `SameOrigin`，不一定 `SameOriginLit`；同源不一定等价 |
| 应用选择同一资源 | `Names` | 应用的选择，协议不能推出 |

## 3. 目标与权威（HF46、HF47）

`target_of cx q` 按 RFC 9112 §3.3 还原目标 URI。absolute-form 直接就是目标；CONNECT 用 authority-form；其余由 Host 与请求目标拼成。`cx` 记录服务器对连接的了解：配置或可信网关给定的 scheme、连接是否受保护、没有 authority 时的缺省值。没有结果时请求被拒绝。`effective_agrees` 证明它与 `Spec.effective_authority` 一致，适用范围见定理。

`target_kept` 是一跳的核心结论：按 `Sends` 写出的请求，对方还原出的就是客户端所指的 URI。直接发给源服务器时请求中没有 scheme，因此需要一个前提：连接告诉服务器的 scheme 与 URI 的相同。

`Authoritative` 的定义：

| scheme | 谁是权威 |
| --- | --- |
| http | 在 host 的地址与端口上监听的服务器，或该 origin 声明的替代服务 |
| https | 持有对该 host 有效的证书的服务器；HTTP/1.1 及更早还要求连接是为这个 host 建立的，之后的版本允许共用连接 |

客户端对证书的处理是 `CertStep`：用户代理必须请用户确认或终止；自动化客户端必须记录，SHOULD 终止，检查可以由配置关闭。自动化客户端的四件事分开写：能提供哪些设置（`au_provides`，必须能启用检查）、检查当前是否启用（`au_check`）、有没有审计日志（`au_log`）、检查失败后的义务。当前没有启用不等于不能启用（`setting_not_ability`）。

引用标识只有 IP-ID 与 DNS-ID 两种，类型上没有 CN-ID。IP-ID 是解码后的字节，IPv4 四个，IPv6 十六个（`ip_id_length`）；同一 IPv6 地址的不同写法给出同一 IP-ID（`ip_id_same`），但仍是不同的 origin。IPvFuture 没有定义解码，不能得到引用标识，只留扩展接口 `w_future`（`future_not_verified`）。

服务器一侧的 `RouteOk` 有四种决定：处理、以 421 拒绝、以其他错误拒绝、断开。参考算法 `route` 总在其中（`route_ok`）。

## 4. 中间组件与组合（HF48–HF50）

| 组件 | 由谁选择 | 对消息的义务 | 定义 |
| --- | --- | --- | --- |
| 代理 | 客户端 | §7.6 的共同义务，加上 §7.7：不改主机名、路径、查询；请求与响应都加 Via | `FwdReq`、`FwdResp` |
| 网关 | 源服务器一方 | §7.6 的共同义务；对内按用户代理的要求发请求；响应可以不加 Via | `GwReq`、`GwResp` |
| 隧道 | 经 CONNECT 建立 | 没有：它不是通信的一方，字节原样通过 | `Tunnel` |
| 拦截代理 | 无人选择 | 不是 HTTP 的角色，与路径上的攻击者无法区分 | `intercepted_https`、`intercepted_http` |

- 能作代理转发的，只要用户代理也可以发送，就能作网关转发（`gateway_as_proxy`）；反过来不成立，`gateway_unsigned` 给出没有 Via 的响应。
- `NextHop` 给出客户端的三种去向：缓存、配置的代理、源服务器。不论哪条路线，目标都不变（`any_route`）。
- 主机名补全是代理的可选行为 `FwdNamed`：只对不是完全限定的名称，Host 随之改变，路径与查询不变（`full_name_kept`、`completed_rest`、`completed_host`）。
- 补全后目标怎样变化由 `NamedHops` 刻画，见第 5 节的 HF-F33。
- Via 按 §7.6.3 的完整文法读取：任意长度的空格与制表符、可选的协议名、可选的注释。任何合法写法读出的内容都与规范写法相同（`via_reads`、`via_same_reading`）；`via_elems` 拆分列表时不在注释内的逗号处断开。
- Via 成员没有端口时可以按协议的缺省端口理解，也可以当作未知（`ViaPort`）。防火墙入口把内部主机换成假名，这是代理允许的编辑，并且足以满足 SHOULD（`hide_ok`）；合法的成员改写后仍然合法（`hide_legal`）。注释可能透露内部信息，改写时一并去掉。
- `ViaEdit` 现在区分两级：合并成员的 SHOULD 级条件是属于同一组织且已换成假名。

HF50 把这些接到 HF-I 的往返。`forward_sends` 是关键引理：代理转发出的请求，正是一个想访问同一目标的客户端会发给下一跳的请求，所以对代理个数归纳即可。

`TripOn` 把往返放到通道上：网络按标识给出各条通道及其两个方向的字节，一次往返只用其中一条。它由两部分组成：

- `AskedOn`：客户端为 URI `u` 生成请求（`Sends`），发送前遵守 `MaySend`；请求就是通道上行的字节，服务器从这些字节读出请求，再作路由决定 `RouteOk`。
- 回答：服务器按决定行事（`Answered`），把响应写成通道下行的字节，客户端从这些字节读出响应。

路由决定与后续行为的对应：

| 决定 | 后续行为 |
| --- | --- |
| `VServe u i` | 进入请求处理 `Exchange`；应用按标识查找资源时，操作的就是 `u` 的资源（`served_on_channel`） |
| `VReject st` | 最终响应的状态码就是 `st`，遵守错误响应的义务，资源不变，只可能有副作用（`Refused`） |
| `VDrop` | 没有完整往返。连接中止另写成 `DropOn`，客户端从中读不出任何响应（`dropped_unanswered`） |

由此得到：

- 两端各自读出对方在这条通道上写的全部内容，读取的输入就是通道记录的字节（`read_on_channel`）；
- 每个决定之后发生的就是它所说的（`decided_on_channel`）；
- 服务器还原出的目标就是客户端所指的 URI（`target_on_channel`）；
- 客户端检查证书、没有另外接受别的证书时，它使用的通道就是权威的（`used_is_authority`）。权威性是结论，不是前提；
- 以上合成 `answer_on_channel`：同一条通道上，请求针对 `u`，服务器按 `u` 处理或拒绝，客户端读到的最终响应与服务器所选的状态码、正文一致，并且是关于 `u` 的权威回答；
- 反过来，在权威的 https 通道上，了解自己证书并为该 origin 配置的服务器会接受请求（`authoritative_trip`）；以 400、403、421 拒绝时也有完整的往返（`refused_trip`）。

`answer_on_channel` 有一个前提：连接告诉服务器的 scheme 与 URI 的相同（`SchemeOf`）。服务器只按通道是否受保护判断 scheme 时，它可以推出（`scheme_by_channel`）。

这里只有协议层的字节与通道标识，没有 TLS 握手或记录层。前提可以满足：`toy_reached` 给出经过代理到达资源 `/` 的完整往返。

## 5. 解释决定与偏差

| 编号 | 问题 | 决定 |
| --- | --- | --- |
| HF-Q23 | host 中的百分号编码是否参与 origin 比较 | 模型选择先规范化再比较，§4.2.3 允许这样做。这不是唯一合法的做法：§4.3.1 本身只转小写、去前导零，由 `origin_lit` 单独表达，两者的关系见第 2 节 |
| HF-Q24 | `http://h:/` 的空端口 | 等于缺省端口（§4.2.3、RFC 3986 §6.2.3） |
| HF-Q25 | `OPTIONS *` 与 `OPTIONS /` | 不是同一目标，虽然两者的 URI 规范化后相同；`SameTarget` 因此比 `Equivalent` 多一个条件 |
| HF-Q26 | 「可信网关」怎样判断 | 外部事实 `sv_trusted`，在追溯表中登记为 `ASSUMPTION`；协议没有给出识别方法 |
| HF-Q27 | http 有没有 §7.4 所说的「scheme 特定要求」 | §4.3.2 没有对服务器提出这种要求，所以没有；端口与主机是否相符由 `sv_serves` 判断 |
| HF-Q28 | 哪些主机名可以补全 | 只有名称；IP 地址不是名称 |

**HF-D7。** RFC 9112 §3.2.2 要求代理忽略收到的 Host，用请求目标中的主机信息替换；§3.2 说明 Host 不含 userinfo。`Proxy.host_rewrite` 只处理 http 与 https，其他 scheme 保留了收到的 Host；带 userinfo 时又把它写进 Host。`HFProxy` 的 `fq_host` 原来沿用这一写法，现改用 `ClientReq.uri_authority`，参考代理改用 `host_set`。其他 scheme 的目标只能交给另一个代理（`fq_scheme`）。回归在 `HFRegress.hf_d7`。`Proxy.host_rewrite` 与 `Spec.target_authority` 用于已冻结的结果，没有改动；HF 的规范关系不再依赖前者。

旧定理的适用范围因此是：`Proxy` 中经过 `host_rewrite` 的结论，只对 http 与 https、且不带 userinfo 的 absolute-form 目标符合 RFC 9112 §3.2.2。其他 scheme 或带 userinfo 时，它们描述的是一个保留了旧 Host 或把 userinfo 写进 Host 的代理。定理本身仍然成立，只是不能当作 RFC 代理的行为引用。

**HF-D8。** HF-I-D 把 Via 当作普通列表拆分，并只以一个空格作为 received-protocol 的结尾。§7.6.3 用的是 RWS，注释里还可以有逗号，因此合法的成员会被拆成两个或读错协议。`HFProxy` 现在用 `HFVia` 的读取方法，回归在 `HFRegress.hf_d8`。参考代理只在收到的版本号各为一位数字时转发，Via 中的版本才写得出来。

### 评审整改 HF-F28–HF-F34

| 编号 | 处理 |
| --- | --- |
| HF-F28 | `HFAddress` 给出 IPv4、IPv6 文字到字节的关系与判定；`Verified`、`Authoritative` 改用字节形式的 IP-ID；证书验证仍是外部契约 |
| HF-F29 | `origin_lit` 直接按 §4.3.1；`origin_layers` 说明规范化是其上的预处理 |
| HF-F30 | `HFVia`；`ViaOk`、`ViaPort`、`PortalOk`、`hide_ok` 改用它，并登记 HF-D8 |
| HF-F31 | `TripOn` 及第 4 节的结论；复核后追加的 R1–R3 见下 |
| HF-F32 | `automated`、`AutoOk`、`set_check` |
| HF-F33 | 见下 |
| HF-F34 | 第 6 节的追溯表、HF-D7 的适用范围 |

**HF-F31-R1 至 R3。** 复核指出原来的 `TripOn` 有三处没有连上：

| 编号 | 问题 | 处理 |
| --- | --- | --- |
| R1 | 通道记录的响应与客户端读取的响应各有一个见证，字节不一定相同 | 客户端直接读 `ln_down`（`on_seen`）；`Writes` 仍是关系，不要求写法唯一 |
| R2 | 路由决定与实际结果没有联系，`VDrop` 也可以有完整响应 | `Answered`、`DropOn`、`decided_on_channel` |
| R3 | 往返没有要求请求是为所述 URI 发出的 | `Sends` 成为 `AskedOn` 的一部分，`answer_on_channel` 连接全部环节 |

**HF-F33，补全与目标保持。** `direct_target`、`chain_target`、`relay_target` 与 `relay_resource` 只讨论 `FwdReq`，即不补全主机名的转发。`chain_target` 的 `Leads` 只对这一个请求目标要求：除最后一个外，每个代理把它交给另一个代理。对会补全的代理：

1. 主机名对每个代理都是完全限定的，或者是 IP 地址时，`NamedHops` 就是 `Hops`，原有的目标保持定理适用（`named_reduces`）。
2. 发生补全时，源服务器还原出的 URI 只在主机末尾多出一个或几个域名；scheme、端口、路径、查询、方法与是否指整个服务器都不变（`named_target`、`added_rest`）。
3. 补全后的名称是不是原来的资源，取决于名称解析与应用的映射，写成条件 `SameByName`。有了它，应用操作的就是客户端所指的资源（`named_resource`）；没有它则不能推出（`name_may_differ`）。

## 6. 逐条追溯

条目号是 [`rfc-requirements.md`](rfc-requirements.md) 中 RFC 9110 的编号。该文件是 S0 基线，由脚本生成，本轮没有改动它的状态栏。

### §4

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 10 | 部分：数学定义对长度没有上限；§4.1 建议收发双方至少支持 8000 字节的 URI，这是对实现的要求，另行登记 | `HttpUri` | HF-II-B（HF56） |
| 11–14 | 覆盖 | `HttpUri`、`no_host_refused` | — |
| 15 | 覆盖：请求实际所在的通道必须受保护；「受保护」是外部事实 | `MaySend`、`never_in_clear`、`AskedOn`、`answer_on_channel` | — |
| 16 | 覆盖：规范化到哪一步是模型的选择（HF-Q23） | `Equivalent`、`equivalent_iff`、`origin_layers` | — |
| 17 | 有条件覆盖：同一资源是应用假设 `Names`，不由 URI 等价推出 | `Names`、`direct_resource` | 应用的选择 |
| 18 | 部分：请求目标与 Host 已覆盖；生成字段值中的 URI 未覆盖 | `Sends`、`host_port` | HF-II-B（Referer 等字段） |
| 19 | 覆盖 | `Usable`、`route` | — |
| 20、21 | 覆盖：解析与建立连接是外部事实 | `Authoritative`、`Sends` | — |
| 22、23 | 覆盖：验证过程本身（RFC 6125）是外部契约；检查所在的通道就是请求使用的通道 | `CertStep`、`send_needs_identity`、`used_is_authority` | — |
| 24、25 | 覆盖：IP-ID 是解码后的字节；IPvFuture 是扩展接口 | `ref_identity`、`ip_id_length`、`ip_id_same` | — |
| 26 | 覆盖 | `CertStep`、`user_must_confirm` | — |
| 27、28 | 覆盖：当前设置、提供设置的能力、日志与失败后的义务分开 | `automated`、`AutoOk`、`can_enable`、`cert_step_ok` | — |

### §7

| 条目 | 状态 | Rocq 定义 | 归属 |
| --- | --- | --- | --- |
| 77 | 覆盖 | `form_ok` | — |
| 78、79 | 覆盖 Host 的内容；Host 作为首个字段沿用已有结果 | `Sends`、`SenderRules.host_first_first` | — |
| 80、81 | 覆盖：拒绝的状态码就是实际响应的状态码；对端是可信网关是 `ASSUMPTION`（`sv_trusted`） | `RouteOk`、`served_secured`、`other_origin_refused`、`decided_on_channel` | — |
| 82 | 未覆盖：发送正文期间收到响应 | — | HF-III（时机） |
| 83、85–87、89–93、95、97、98、101、103 | HF-I-D 已覆盖；本轮证明其中的共同义务也适用于网关 | `Inter`、`FwdReq` | — |
| 84 | 有条件覆盖：Via 身份保持与其他防循环机制仍是外部假设（HF-Q20） | `LoopOk` | HF-II（其他防循环机制，作为外部契约） |
| 88 | 部分：转发时只写自己的选项 | `HopOk` | HF-II-B（字段定义） |
| 94 | 覆盖 | `GwReq`、`GwResp`、`gateway_unsigned` | — |
| 96 | 覆盖：对任何合法的写法 | `ViaMember`、`ViaPort`、`via_port_same` | — |
| 99、100 | 覆盖：对任何合法的写法；注释随之去掉 | `PortalOk`、`hide_ok`、`hide_legal` | — |
| 102 | 覆盖 | `ViaEdit`（`px_org`） | — |
| 104 | 覆盖；补全后是否同一资源是 `ASSUMPTION`（`SameByName`） | `Completed`、`named_target` | 名称解析与应用 |
| 105、106 | 覆盖：单个代理与整条代理链 | `full_name_kept`、`named_reduces`、`added_rest` | — |
| 107–109 | HF-I-D 已覆盖 | `FwdResp` | — |
| 110–112、114–117、119–121 | 单条消息的规则沿用已有模块 | `ClientReq`、`HFStatus` | HF-III（切换的时机） |
| 113 | 部分：没有表达协议的层次顺序 | — | HF-III |
| 118 | 未覆盖：新协议能否承载请求的语义 | — | HF-III |

### 已知限制

- 往返仍是一次一个请求、HTTP/1.1、Content-Length 定界。完整往返 `Relay` 只有一个代理；多个代理的结论针对请求方向的目标。
- `Sends` 不含 CONNECT；它的目标是主机与端口，不是资源。
- 权威性只覆盖 RFC 9110 给出的两种依据和替代服务的接口，Alt-Svc、ORIGIN frame 的语义没有展开。
- 网关向内使用其他协议的情形没有建模，只覆盖 HTTP 到 HTTP。
- `TripOn` 只描述直接往返；经过代理时，每一段连接各有一条通道，没有合并成一个关系。
- 旧的 `Proxy.host_rewrite` 及其定理只对 http(s) 且不带 userinfo 的目标符合 RFC（HF-D7）。
- `hide_ok` 针对 Via 的成员列表，没有并入参考代理 `relay_req`；后者原样保留收到的 Via。
- 名称解析、证书验证、FQDN 的判断是否正确，不在定理之内。

### HF-I 闭合时保留的边界

HF-I 已于 HF-I-D 复核后闭合。以下问题不在 HF-I 之内，继续登记在后续阶段。

| 问题 | 归属 | 本轮之后 |
| --- | --- | --- |
| `AppWire` 排除合法的空 Allow | HF-II-B | 未处理 |
| multipart 的其他合法写法（RFC 9110 条目 335） | HF-II-C | 未处理 |
| Via 身份保持与其他防循环机制（条目 84） | HF-II | 未处理：仍是 HF-Q20 的条件 |
| `Episode` 与实际网络往返序列的组合 | HF-III | — |
| 多请求、连接复用、流水线与中断 | HF-III | — |
| 426、Upgrade、CONNECT 隧道 | HF-III | 隧道只有字节原样通过这一条（`Tunnel`） |
| 流式响应、chunked、trailer | HF-III | trailer 字段的语义归 HF-II-B |
| 缓存代理与部分缓存响应 | HF-IV | — |

两条定理的适用范围：

- `HFAgent.episode_shown` 只保证最终错误带有正文时，该正文会显示；它没有证明此前暂缓显示的错误最终都会展示。
- `HFTrip.checked_relay_nonempty` 是存在性定理，要求代理能够转发该请求；它没有证明协议允许的所有响应都能经过代理送达。

## 7. 独立性

导入闭包仍在 RFC 层内，不含安全概念、TD、实现模型或 Profile（`scripts/hf-imports.py`）。
