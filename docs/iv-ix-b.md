# IV-IX-B：HAProxy 请求转发符合性（IV457–IV486）

IV-IX-A 证明了两跳各有一条 HF 连接运行，请求的内容与来源对应。本轮回答：HAProxy 对请求做的变换，满足 HF 对代理转发请求的哪些义务。HF 的定义没有改动，没有另立评价体系，也没有为得到符合性而缩小执行域。

**结论。** `HFProxy.FwdReq` 有 18 项义务。在冻结的执行域内：

- 10 项已证，对任何代理配置都成立，其中 2 项是空真；
- 3 项成立与否取决于配置或请求，已给出充要条件或明确条件；
- 4 项有已证明的模型差异：`fq_via`、`fq_max`、`fq_hop`、`fq_host_gone`；
- 1 项不在执行域内：`fq_host`。

**`Via` 的差异。** 请求没有在 `Via` 中带着该代理的名字时，任何 `px` 都不能使函数模型的输出满足 `FwdReq`（`HapRules.never_forwarded`）。反过来，对满足 [`HapRules.Simple`](#simple) 全部七项条件的请求与代理配置，在输出记录中补充该代理的 `Via` 成员后，`FwdReq` 的全部义务成立，包括 SHOULD 一级（`HapRules.only_via`）。后一条是对修改后的请求记录的结论，没有给出实际发送并读取该记录的运行。

这些是函数模型 D、W 在没有任何改写规则时的结论，参照物是 HF 对 RFC 的形式化。不是对真实 HAProxy 部署的结论，也不能推出请求走私。各说法的证据等级见 [IV484](#iv484)。

## 每轮三问

1. **消除了哪些尚未证明的假设？** IV-O386 中请求方向、逐字段的部分，由“没有证明”变为每项都有定理、反例或明确条件。`Content-Length` 的十进制文本原来只知道数值正确，现在由 HAProxy 拒绝前导零推出。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 没有新增。见 [IV480](#iv480)。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** 在模型与列出的前提之内：转发时方法、正文、`Host`、`Authorization` 不变（RFC 9110 §7.7、§11.6.2；RFC 9112 §3.2），目标是 HF 规定的下一跳目标，版本是 HTTP/1.1（RFC 9110 §2.5），不发送错误的 `Content-Length`（RFC 9110 §8.6）。同时证明了函数模型的输出与 HF 对 RFC 9110 §7.6.3（`Via`）、§7.6.2（`Max-Forwards`）以及 §7.6.1（删除 `Connection` 点名的字段）的形式化有差异；这不等于已证明 HAProxy 不符合 RFC。

## 对象与对应（IV457–IV459）

**冻结的版本（IV457）。** `theories/HFProxy.v` 的 `FwdReq`，取自合入 HF-III-H1（#690）之后的 main。本轮没有修改它。

**代理角色（IV458）。** `FwdReq` 的参数 `px` 是代理的配置：名字、下一跳是否代理、自己的 authority、`Max-Forwards` 上限、配置为屏蔽的字段、自己的连接选项与控制字段等。HAProxy 的函数模型没有这样的记录，所以定理对任意 `px` 陈述，差异也对任意 `px` 陈述。HAProxy 在这里是 HTTP 到 HTTP 的网关；§7.6.1、§7.6.2 约束所有中间节点，§7.6.3 单独规定网关在发往服务器的请求中必须发送 `Via`，因此以下差异不能用“它是网关而不是代理”排除。

**输入与输出（IV459）。** `HapOptions.Sent p c q a`：`q` 是客户端请求，`c` 是 HAProxy 读完它之后的记录，D 对 `c` 决定转发，`a` 是严格 RFC 语法从 W 写出的字节中读到的请求。`HapOptions.source_sent` 说后端连接上附着的每个消息都有这个关系，因此不是另外假设的。

## 18 项义务（IV460–IV475）

状态含义：PROVED 在冻结域内成立；CONDITIONAL 需要明确条件；MODEL-DIFFERENCE 函数模型与 HF 义务有已证明的差异；OUT-OF-DOMAIN 执行域没有覆盖。没有条目处于 OPEN。

| 编号 | HF 义务 | 状态 | 依据与说明 |
| --- | --- | --- | --- |
| IV460 | `fq_coding` | PROVED（空真） | `HapRules.rules_kept`。执行域内的请求没有 `Transfer-Encoding`；分块编码没有覆盖 |
| IV475 | `fq_loop` | CONDITIONAL | 只要目标不是代理自己就成立。D 不读 `Via`，也不知道自己的地址；`HapRulesWit.loop_goes` 给出目标是自己、`Via` 已有自己的名字而仍转发的例子 |
| IV462 | `fq_scheme` | PROVED | `HapRules.rules_kept`。目标是 origin-form 或 `*`，没有 scheme |
| IV461 | `fq_method` | PROVED | `HapRules.rules_kept` |
| IV462 | `fq_target` | PROVED | `HapRules.rules_kept`，等于 `next_target`，与下一跳是否代理无关 |
| IV461 | `fq_version` | PROVED | `HapRules.rules_kept` |
| IV463 | `fq_host` | OUT-OF-DOMAIN | 只对带 authority 的目标有要求；absolute-form 不在 D 的执行域内（IV-O385） |
| IV463 | `fq_host_kept` | PROVED | `HapRules.rules_kept` |
| IV463 | `fq_host_gone` | MODEL-DIFFERENCE | `Connection: host` 时 HF 要求 `Host` 消失，HAProxy 照常转发它（`HapRules.rule_host_named`、`HapRulesWit.host_named`）。**输入本身已经违规**：RFC 9110 §7.6.1 禁止发送方把面向所有接收者的字段列为连接选项。见 [IV478](#iv478) |
| IV471、IV472 | `fq_hop` | MODEL-DIFFERENCE | 见[逐跳字段](#hop) |
| IV469 | `fq_proxy_auth` | CONDITIONAL | 充要条件 `HapRules.rule_proxy_auth`：`Connection` 没有点名它，或没有这个字段，或值恰好是代理自己配置的 |
| IV465、IV466 | `fq_length` | PROVED | `HapRules.rule_length`，数值与十进制文本都成立。见[长度字段](#length) |
| IV468 | `fq_fields` | CONDITIONAL | 充要条件 `HapRules.rule_fields`：名字含下划线的端到端字段要么不出现，要么属于配置为屏蔽的字段 |
| IV469 | `fq_auth` | PROVED | `HapRules.rules_kept`，`Authorization` 不变。被 `Connection` 点名时归 `fq_hop` |
| IV473 | `fq_via` | MODEL-DIFFERENCE | `HapRules.rule_via` |
| IV474 | `fq_max` | MODEL-DIFFERENCE | 充要条件 `HapRules.rule_max`：TRACE、OPTIONS 不带有效的 `Max-Forwards` |
| IV464 | `fq_body` | PROVED | `HapRules.rules_kept` |
| IV467 | `fq_trailers` | PROVED（空真） | 执行域内的请求没有 trailer，输出也没有 |

**完整 `FwdReq` 的充要条件（IV470、IV482）。** `HapRules.forward_iff` 把 `FwdReq` 化为七项剩余条件：循环限制、`Host` 没有被 `Connection` 点名、`HopOk`、代理认证字段规则、下划线字段的处理条件、`ViaOk`、`Max-Forwards` 条件。其余义务已经由上面的定理消去。

<a id="simple"></a>
**`HapRules.Simple` 的完整条件。** 它同时限制请求与代理配置，比“没有点名字段的请求”窄：

1. `Connection` 的选项只有 `close`、`keep-alive`、`upgrade`；
2. 没有名为 `Close`、`Keep-Alive`、`Proxy-Connection`、`TE` 的字段；
3. 方法受 `Max-Forwards` 约束（TRACE、OPTIONS）时，没有有效的 `Max-Forwards`；
4. 出现的含下划线的字段都属于配置为屏蔽的字段；
5. 循环限制成立；
6. 代理名称符合 `received-by` 的语法；
7. 配置允许代理拥有自己的 `close` 选项。

<a id="hop"></a>
### 逐跳字段（IV471、IV472）

**连接选项恰好是哪些。** `HapOptions.options_out`：输出的连接选项等于客户端的选项去掉 `close`、`keep-alive`、`upgrade`，次序不变，最后可能加上 HAProxy 自己的 `close`。它建立在 `HapOptions.rw_elems` 上：HAProxy 对列表值的就地改写恰好保留通过检查的元素，与引号、空白无关。

**被点名的字段。** RFC 9110 §7.6.1 要求删除 `Connection` 点名的字段。模型中除 `Upgrade`、`TE` 与传输编码外，这些字段都带着原值转发（`HapRules.rule_named`）。HF 允许代理有同名的自己的字段，所以单个请求可能碰巧符合；差异用下面的方式排除这种巧合：

| 情形 | 结论 |
| --- | --- |
| 两个请求点名同一字段而值不同 | 没有一个配置能使两者都满足 `HopOk`（`HapRules.named_twice`、`HapRulesWit.hop_differs`） |
| `Connection: keep-alive` 与 `Keep-Alive` | 单个请求就不满足，任何配置、任何级别都是如此：选项被去掉，字段留下（`HapRules.rule_keep_alive`、`HapRulesWit.keep_alive_left`） |
| `Keep-Alive`、`Proxy-Connection` 没有被点名 | 只违反 SHOULD 一级（`HapRules.rule_known`） |
| `TE` 没有被点名 | 值被改写为 `trailers` 而没有宣告（`HapRulesWit.te_unnamed`）；`HapRules.te_out` 给出一般形式 |

**影响要分开看。** 自定义的选项与它点名的字段一起转发，所以下一跳仍能识别它是逐跳字段。`Keep-Alive` 的情形不同：宣告被去掉，下一跳无从得知。这是字段语义上的差异，消息边界不受影响。

<a id="length"></a>
### 长度字段（IV465、IV466）

数值相等与文本相等是两个命题。严格语法允许 `Content-Length: 05`，HF 要求文本恰好是 `dec` 的结果。核对的结果是差异不会出现：HAProxy 的读取函数拒绝前导零（`rej_cl_lead_zero`，即 `HTTP_HRD_REJ_CL_LEAD_ZERO`），所以它接受的值就是十进制文本（`HapLength.parse_dec`、`HapLength.length_text`）。`HapRulesWit.length_zeros` 是一个语法合法而被 HAProxy 拒绝的请求。

结论依赖 `HTTP_HRD_REJ_CL_LEAD_ZERO` 处于开启状态，这是读取模型的固定配置。关闭它时文本要求可能不成立，数值要求不受影响；那时是 HF 的表述比 RFC 严，见 [IV478](#iv478)。

### Via 与 Max-Forwards（IV473、IV474）

`HapRules.rule_via`：只要请求的 `Via` 中没有该代理的名字，输出就不满足 `ViaOk`，与 `Via` 的编辑、合并规则无关。`HapRules.rule_max`：`Max-Forwards` 原样转发。`HapRulesWit.trace_zero` 中值为 0 的 TRACE 仍被转发，`HapRulesWit.options_five` 中 5 没有减为 4。

对 HAProxy 3.5.0 源码的检索与此一致：`max-forwards` 与 `via` 作为字段名只出现在 HPACK 静态表中，没有处理它们的代码。这一条的证据等级是源码阅读。

## 义务的强度与差异的来源（IV476、IV477）

“强度”是 RFC 条文的规范强度；“来源”说明差异出现在哪里。差异本身在函数模型上由定理证明，“实现”一栏依赖 D、W 与 C 代码的对应（IV-O381、IV-O382），证据等级是源码阅读。

| 差异 | RFC 条文 | 强度 | 来源 |
| --- | --- | --- | --- |
| 没有 `Via` | RFC 9110 §7.6.3，网关的入站方向请求 | MUST | 实现（源码阅读）；配置中可以加一条规则补上，D 没有建模配置规则 |
| `Max-Forwards` 不检查、不更新 | RFC 9110 §7.6.2，只对 TRACE 与 OPTIONS | MUST | 实现（源码阅读） |
| `Connection` 点名的字段保留 | RFC 9110 §7.6.1 | MUST | 实现（源码阅读） |
| 未点名的 `Keep-Alive`、`Proxy-Connection` 保留 | RFC 9110 §7.6.1 | SHOULD | 实现（源码阅读） |
| 未点名的 `TE` 改写后转发 | RFC 9110 §7.6.1；§10.1.4 | SHOULD；发送 `TE` 时宣告它是 MUST | 客户端先没有宣告 |
| `Host` 被点名时保留 | RFC 9110 §7.6.1 | 见 IV478 | 输入本身违反发送方要求 |
| 含下划线的字段被删除 | RFC 9110 §5.1 允许按配置屏蔽 | 允许 | 配置 `delete-underscore-in-header-name`，默认开启 |

执行域造成的限制，不是实现差异：分块编码、trailer、absolute-form、协议升级。

<a id="iv478"></a>
## 交还 HF 判断的问题（IV478）

本线不修改 HF 的定义。以下三项登记为对 HF 的移交，用户已于 2026-12-25 裁决，后续调整由 HF 线完成；IV 的定理不用修改，也不等待这些调整。

1. **`fq_length` 的文本要求。** 中继如果原样保留 `05`，数值正确，RFC 9110 §8.6 的语法也允许，而 `fq_length` 不成立。**裁决：** HF 的十进制文本要求强于 RFC 的一般要求。建议 HF 区分“语法合法且数值等于正文长度”（一般符合性）与“文本等于规范十进制表示”（规范化发送器的更强性质），并重新审查 `FwdReq` 是否必须要求后者。
2. **`fq_host_gone`。** 客户端发送 `Connection: host` 已违反发送方要求。HF 规定此时输出没有 `Host`，于是输出不是合法的 HTTP/1.1 请求，注释说明它不会被发送。**裁决：** 保留当前的保守处理，要求 HF 把输入违规与转发处置分开，分别陈述：输入发送方违反了什么义务；中间节点要做什么清理；清理后是否仍允许转发；是否有独立、合法的目标信息来重新生成必要字段。清理后不能形成合法请求时，不能直接把保留字段判为合规。本线的 MODEL-DIFFERENCE 分类保留，并注明输入本身违规。
3. **代理与网关。** `FwdReq` 没有区分两者。对请求方向本轮没有发现因此产生的差别。响应方向有差别：RFC 9110 §7.6.3 要求代理在转发的请求与响应中都必须发送 `Via`（MUST）；HTTP 到 HTTP 的网关在转发的请求中必须发送（MUST），在转发的响应中可以发送（MAY）。**裁决：** HF 应正式区分三个概念：当前连接上是客户端还是服务器、中间组件是代理还是网关、当前消息是请求还是响应，不由一个 `proxy` 布尔值承担。请求方向继续复用共同的义务，进入响应方向之前必须先处理。

## 需要补充的实现证据（IV479）

1. 配置规则对字段的增删改没有建模。补上 `Via` 的规则在模型外；`HapRules.with_via` 只说明补上之后满足义务。
2. 循环限制需要部署信息：哪些 authority 指向 HAProxy 自己。
3. D、W 与 C 代码的对应仍是 IV-O381、IV-O382。
4. 分块编码与 absolute-form 的转发。

<a id="iv480"></a>
## 可信前提（IV480）

没有新增义务。用到的是 IV-O380 到 IV-O385，第二跳的部分另用 IV-O387 到 IV-O390 与 nginx 的 IV-VI-D 清单。变化如下：

| 编号 | 变化 |
| --- | --- |
| IV-O386 | 请求方向的逐字段部分已核对完毕，状态见上表。仍开放：流式转发、响应方向 |
| IV-O383a、IV-O383b | “前端与后端之间没有改写”承担更多责任：`Via` 与点名字段的差异都以没有配置规则为条件 |
| 读取函数的模型 | 现在还通过拒绝前导零支持 `fq_length`，通过删除下划线字段影响 `fq_fields` |

## 接到两跳的运行（IV481、IV483）

`HapToNgxRules.hop_sent`：第二跳的 HF 服务器取走的两个请求，与它们追溯到的客户端请求之间都有 `Sent`，因此本轮的定理全部适用。`HapToNgxRules.hop_rules` 汇总无条件成立的义务、`Via` 的差异与在记录中补上 `Via` 之后的结论。

见证。**补上 `Via` 的结论只涉及请求记录**：`HapToNgxRules.hops_with_via` 的形式是 `JRun (k, h)`、`FwdReq q (with_via a)` 与 `~ FwdReq q a` 三者同时成立，其中的运行取走的是 `a`。没有另一条发送并读取 `with_via a` 的连接运行，因此它不说明实际写出 `Via` 的 HAProxy 的运行符合 HF。

- `HapToNgxRules.hops_with_via`：一个 POST 与一个 GET 经过两跳，nginx 取走的两个请求 `a1`、`a2` 都不满足 `FwdReq`；在它们的记录中各补一个 `Via` 成员后，得到的抽象请求满足 `FwdReq` 的任何级别。
- `HapRulesWit.get_with_via`、`HapRulesWit.post_with_via`：单个请求的同样结论。
- `HapRulesWit.all_go`：全部例子都是读取模型的完整执行，满足所有前提。

<a id="iv484"></a>
## 符合性范围（IV484、IV485）

**各说法的证据等级。**

| 命题 | 状态 |
| --- | --- |
| 当前 D、W 函数模型没有主动添加 `Via` | 已证 |
| 不含该代理身份的输入，函数模型的输出不满足 `ViaOk` | 已证 |
| 对满足 `HapRules.Simple` 的请求与配置，在输出记录中补充 `Via` 后满足完整 `FwdReq` | 已证 |
| D、W 就是 HAProxy 3.5.0 的 C 代码 | 源码阅读（IV-O381、IV-O382） |
| 真实 HAProxy 的任意部署都没有 `Via` | 未证 |
| 有配置规则的 HAProxy 无法满足 HF | 未证 |
| HAProxy 不符合 RFC 9110 | 未证。模型差异要成为实现的不符合，还需要 D、W 与 C 代码的对应、具体部署的配置，以及 HF 的定义与 RFC 条文强度一致 |

**不支持的说法。** HAProxy 是符合 HF 的代理；真实部署缺少 `Via`；两跳合起来是一条 HF 代理运行。

**与边界安全的关系。** `HapToNgxHF.both_hops_run` 的安全结论不以本轮的任何条件为前提：输出始终恰好是一个请求，边界由 `HapForward.forward_octets` 保证。反过来，边界安全推不出**完整的** `FwdReq`：`HapToNgxRules.hops_with_via` 的例子满足 `HapToNgx.Hops`，第二跳有合法的 HF 运行，`HapToNgx.second_hop_safe` 适用，而两个请求都不满足 `FwdReq`，缺的是 `ViaOk`。本轮没有逐项证明各义务与边界安全的逻辑独立性，不能说边界安全推不出其中任何一项。

## IV486：关口

| 选项 | 内容 | 条件 |
| --- | --- | --- |
| 响应方向 | 后端响应的读取、写回，以及响应与请求的对应 | 没有任何模型，需要从头建立；应先由 HF 明确网关角色 |
| 补强实现合同 | 把 D、W 的字段处理部分（本轮差异所依赖的函数）接到 C 代码 | 范围有限，直接提高本轮差异结论的证据等级 |
| 阶段闭合 | 冻结 IV-VIII、IV-IX 的请求方向成果 | 随时可行 |

**建议：** 阶段闭合。请求方向的问题已经有完整答案，差异也已逐项定位；响应方向是新的研究课题，适合在闭合之后单独立项，并先等待 [IV478](#iv478) 第 3 个问题的答复。

**裁决：** 证明通过，批准请求方向阶段闭合。完成 [IV-F122 到 IV-F127](#f122) 与总报告后，暂停请求方向的主动扩展；响应方向、D 与 W 的完整 C 证明、多客户端连接池、nginx 任意数量请求、absolute-form 与分块编码、更多第三方实现均暂缓。总报告见 [`iv-ix-final.md`](iv-ix-final.md)。

<a id="f122"></a>
## 评审整改（IV-F122–IV-F127）

| 编号 | 整改 |
| --- | --- |
| IV-F122 | `HapRules.forward_iff` 的剩余条件由“六项”改为七项，源码注释同步 |
| IV-F123 | 删去“普通请求只差 `Via`”，改为引用 [`HapRules.Simple`](#simple) 并列出全部七项条件 |
| IV-F124 | 说明补充 `Via` 后的结论只涉及请求记录，没有发送并读取该记录的运行 |
| IV-F125 | 把“函数模型与 HF 有差异”与“实现不符合 RFC”分开，列出各说法的证据等级 |
| IV-F126 | 改为边界安全推不出完整的 `FwdReq`；没有逐项证明独立性 |
| IV-F127 | 三项 HF 移交事项与裁决登记在 [IV478](#iv478) |

没有修改任何定理的陈述与前提。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HapRules.rules_kept`、`HapRules.rule_length` | 对任何配置都成立的义务 |
| `HapRules.forward_iff` | `FwdReq` 剩余条件的充要形式 |
| `HapRules.only_via`、`HapRules.never_forwarded` | 满足 `HapRules.Simple` 时，在记录中补上 `Via` 就满足全部义务；`Via` 中没有该代理就不满足 |
| `HapRules.rule_max`、`HapRules.rule_fields`、`HapRules.rule_proxy_auth` | 三个充要条件 |
| `HapRules.rule_named`、`HapRules.named_twice`、`HapRules.rule_keep_alive`、`HapRules.rule_known` | 逐跳字段 |
| `HapOptions.options_out`、`HapOptions.rw_elems` | 输出的连接选项；列表改写恰好保留哪些元素 |
| `HapLength.parse_dec`、`HapLength.length_text` | HAProxy 接受的 `Content-Length` 是十进制文本 |
| `HapToNgxRules.hop_sent`、`HapToNgxRules.hop_rules`、`HapToNgxRules.hops_with_via` | 接到第二跳的 HF 运行 |

引用时必须注明：HAProxy 的函数模型，没有配置规则，HTTP/1.1，origin-form 或 `*` 目标，无正文或完整定长正文，请求方向。
