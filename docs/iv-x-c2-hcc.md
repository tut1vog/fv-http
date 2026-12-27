# IV-X-C2 之二：与 HCC v1 的对接（IV611–IV620、IV629–IV630）

> 把 HAProxy 3.5.0 与 nginx 1.31.10 的一次双向执行，按 HCC v1 冻结入口 `theories/HCCv1.v` 的形式观察，并由 HCC v1 自己的定义判定。**在写明的前提下，全部响应都是回传的、全部请求目标都能识别时，判定是 `Safe`。** 在能够构造且满足这些前提的观察上，如果其中有 HAProxy 自己生成的响应，响应观察就不完整，一致性成立时判定是 `Gap`，不是 `Safe`，也不是 `Viol`。

- **最终关口取结果 B（有条件的成功）**：`Safe` 依赖[下面列出的前提](#iv629)，每一条都写明实现含义。没有一条的内容是“HCC v1 成立”。
- **三个判定都给出了充要条件**，不只给出成功的一侧：`HccLife.hcc_consistent`、`HccLife.hcc_complete`、`HccLife.hcc_viol`。
- **不是** nginx 或 HAProxy 的 C 代码满足 HCC v1 的证明。响应方向的两个程序仍是由源码阅读得到的函数模型。

HCC v1 固定在提交 `0bd617f5718b2e6ee2dda0e9a19eb24073121613`。本轮没有修改它的定义，也没有复制任何一个定义。它的已知限制 R-V-17、R-V-18 原样继承，见[限制](#limits)。

新文件在 `implementations/lifecycle/`：`HccMap.v`（观察的映射）、`HccView.v`（请求视图）、`HccConn.v`（一条按序使用的连接上的响应视图）、`HccLife.v`（四份响应视图与判定）、`HccLifeWit.v`（见证）。

## 验收问题

1. **消除了哪些尚未证明的假设？** 没有消除到真实程序的前提。补上了评审指出的一处缺口（IV-F155）：客户端的后续读取现在受前一个响应的关闭决定约束（`HccLife.client_goes`）。
2. **哪些新定理可以直接引用？** 见[引用清单](#cite)。
3. **到真实程序还剩哪些可信前提？** 见 [IV629 表](#iv629)。新增两条：IV-O404（宣布关闭的响应是最后一个）与 IV-O405（目标身份的环境参数）。IV-O404 是当前观察满足 HCC v1 良构性的必要条件，尚未由其他实现前提推出。

**本轮究竟证明了哪一条具体 HTTP 协议义务？** RFC 9112 §9.3 与 §9.6：客户端在收到 `close` 之后不再从这条连接读取响应。`HccLife.client_goes` 证明，一个只在解析结果表示连接继续时才读下一个的客户端，读到前 `c` 个响应，当且仅当其中除最后一个之外都没有宣布关闭。这是读取规则与 HAProxy 输出函数模型之间的结论，不是任何真实客户端的性质。其余结论是把 IV-X-B、IV-X-C1、IV-X-C2 已证明的义务放进 HCC v1 的观察，不是新的协议义务。

## 主定理

```text
执行      HapToNgx.Hops（请求方向）∧ zrun y z（HAProxy 的响应与输出字节）∧ Holds ds ∧ nrun ngx … n ∧ Wire n y
观察      Sees（两份请求记录）∧ SeesNgx（响应记录）∧ 三份响应视图 Seen NgxView、Seen PutView、Seen CliView，
          HAProxy 的读取视图 rd_view 由执行直接算出
域        每个客户端请求满足 HccView.Dom（见 IV612）；客户端已收到输出的前缀 w，其中有它读取的 c 个响应
IV-O404   宣布关闭的响应是它所在连接上的最后一个

  ⟹ HCCv1.WF e
  ∧ (HCCv1.Consistent e ⟺ 两个未完成的读取各自落在它所属的消息里)
  ∧ (HCCv1.Complete e   ⟺ 每个写出的响应都是回传的 ∧ 客户端写出的每个后续请求的目标都能识别)

其中 e = HccLife.hcc_obs …
```

未完成读取的记录满足指定的位置解释时（`HccLife.Begun_client`、`HccLife.Begun_server`：记录为“无”，或者等于已到达的字节中属于下一个消息的部分），`Consistent` 总成立，所以只剩完整性：`HccLife.hcc_observed`。

<a id="iv611"></a>
## IV611：只使用冻结入口

`HccLife.v` 与 `HccLifeWit.v` 引用 `HCCv1.Observation`、`HCCv1.WF`、`HCCv1.StatWF`、`HCCv1.Complete`、`HCCv1.Consistent` 与四个判定。`scripts/check-iv-life.sh` 检查只有这两个文件加载 `HCCv1`。为了展开这些定义，证明中使用了它所引用的 `RField5`、`RResp5`、`RHop5` 等模块的引理与构造。

<a id="iv612"></a>
## IV612、IV613：请求方向

四份请求记录各自来自一个组件，没有一份由另一份推算：

| 记录 | 来源 |
| --- | --- |
| 客户端写出 | `HapReqC.client_all`：客户端写出的请求及其在自己输出中的区间 |
| HAProxy 读取 | `HapReads.hap_ir`：HAProxy 自己的解析记录 |
| HAProxy 写出 | `HapFwdObs.up_w`：IV-X-A 的请求输出接口。响应侧的 `hap_text` 没有用在这里 |
| nginx 读取 | `NgxReads.ngx_ir`：nginx 执行中的请求值与边界 |

`HccView.qv_of` 对每个记录按同一规则生成 HCC v1 的请求视图：方法、目标标识（scheme、host、port、path、query，由已有的 HF 目标模型计算）、全部字段、正文、trailer 与正文起点。

| 义务 | 定理 |
| --- | --- |
| 第一跳 `qok` | `HccView.held_view`、`HccView.lifts1` |
| 第二跳 `qok` | `HccView.ngx_view`、`HccView.lifts2` |
| 跨跳 `fwd1`，取其中的 `qfwd` | `HccView.fwd_view`、`HccView.cons_views` |
| `ExpectTie` | 由 `HccLife.hcc_consistent` 给出：转发保持 `qfwd`，并且模型中的 HAProxy 从不自行添加 `Expect` |
| `qfull` | `HccView.views1`、`HccView.views2` |

**执行域 `HccView.Dom` 是真正的限制。** HCC v1 比较**全部**字段，而 IV-X-B 的对应关系没有涉及 Connection、Upgrade、TE 与名称含下划线的字段，nginx 还会跳过名称中有其他字符的字段。含有这些字段时各份视图确实不同。所以要求：

- 每个字段名由字母、数字和“-”组成，且不是 Connection、Upgrade、TE；
- 目标能够识别（`SNTarget.IdentT`）。

这些条件只加在客户端的请求上。HAProxy 写出的请求满足所需条件是定理（`HccView.sent_names`、`HccView.sent_ident`）。

**目标形式。** 成功结论以 **origin-form** 为首轮范围，见证也使用 origin-form。定理的条件是 HCC v1 自己的 `IdentT`，因此同一证明也包含 absolute-form。`*` 在 HCC v1 中没有完整的标识，`HccView.star_out` 证明它在 `Dom` 之外；IV-X-A 至 IV-X-C2 中不使用 HCC v1 的结论仍然包含 `*`。通用定理的条件包含 absolute-form，不等于已经给出一条使用 absolute-form 的实现执行：本轮的见证只有 origin-form。

**目标标识的环境参数（IV-F163）。** `hcc_obs` 中四份请求视图使用同一个 `cx`（`HFTargetUri.inbound`）。它只有三项：配置或可信网关给定的 scheme、连接是否加密、请求没有给出 authority 时的默认值。authority 本身来自各方自己记录的目标或 Host 字段，不来自 `cx`。共用 `cx` 表示：**nginx 对第二条连接的 scheme 与默认 authority 的解释，和 HAProxy 对第一条连接的解释相同。** 两条连接都是明文 HTTP 且没有默认 authority 时满足，见证使用这种情况（`SNTarget.cxh`）。在 HAProxy 终止 TLS、以明文连接 nginx 的部署中，nginx 需要由配置得到原来的 scheme，否则两份标识不同。这是部署前提，登记为 **IV-O405**，没有由程序推出。

<a id="iv614"></a>
## IV614–IV616：四份响应视图

HCC v1 的响应视图有五项：状态码 `rs`、关联方法 `rmeth`、角色 `rrole`、边界 `rbnd`、是否宣布关闭 `rclose`。四处各自由本组件的记录得到：

| 视图 | 状态码、边界与关闭 | 关联方法 |
| --- | --- | --- |
| nginx 生成 `HccLife.NgxView` | nginx 选定的响应：状态码、正文、`Connection` | nginx 持有的第 `i` 个请求 |
| HAProxy 读取 `HccLife.rd_view` | HAProxy 自己解析得到的值 | 附着日志中该消息的方法 |
| HAProxy 写出 `HccLife.PutView` | 输出区间上的字节与写出的响应值 | HAProxy 自己读到的客户端请求 |
| 客户端读取 `HccLife.CliView` | `spec_resp` 对收到的字节的解析 | 客户端自己的第 `i` 个请求 |

`scripts/check-iv-life.sh` 沿全部依赖检查：nginx 的视图不使用 HAProxy 的记录，HAProxy 的两个视图不使用 nginx 的响应模型，客户端的视图不使用两个程序中任何一个的响应模型。

**没有填充的信息。**

- HAProxy 自己生成的响应，视图是 `HccConn.no_view`，五项全部未知。模型不查看它的内容，这里也不补。它的关联方法本来可以由请求记录得到，本轮没有使用，这只会使结论更弱。
- 连接的结束标志由 `HccConn.ends_after` 从最后一个响应的 `rclose` 构造，**不是** TCP 关闭或实现结束连接的独立事件。最后一个响应的宣布未知时，标志记为 `false`；`HccConn.end_free` 证明此时取 `true` 或 `false` 都满足 `EndWF`。它只说明这一项，没有证明 HCC v1 的全部判定都不受这个取值影响。独立的连接控制证据留给 IV-X-C3。
- 边界由 `HccConn.bnd_of` 按方法与状态码区分：没有消息正文的响应（HEAD 的响应、304）是 `NoBody`，即使带有 Content-Length；其他响应是长度分界。执行域内没有分块或以关闭分界的响应。

## IV617–IV619：良构、同连接、跨连接

| HCC v1 的部分 | 定理 |
| --- | --- |
| 每个视图落在本组件的一个响应上，关联方法等于对应请求的方法 | `HccLife.wf_up`、`HccLife.wf_cl` |
| `StatWF`：同一个响应实例不出现两个状态码 | `HccLife.stat_wf` |
| 同一连接上读方视图与写方一致 `rokc` | `HccLife.agree_up`（nginx 与 HAProxy）、`HccLife.agree_client`（HAProxy 与客户端） |
| 回传保持状态码、方法与角色 `rfwdc` | `HccLife.relay_views` |
| 已完成的读取有视图，回传有记录 | `HccLife.hcc_complete` |

**跨连接时不要求关闭决定相同。** `rfwdc` 只要求状态码、方法与角色。nginx 与 HAProxy 可以各自决定自己连接的关闭，模型中两者的取值没有联系。

**关闭决定与后续读取（IV-F155）。** `HccLife.cl_run` 是一个只在 `CanContinue` 时才读下一个响应的客户端，`CanContinue` 取自 `spec_resp` 的第三个返回值。

- `HccLife.client_goes`：它恰好读到前 `c` 个响应，当且仅当其中除最后一个之外都没有宣布关闭；
- `HccLife.client_stops`：在 IV-O404 下，观察中的客户端读取记录就是这个客户端的读取。

**IV-O404 是必要条件。** `HccLife.hcc_needs`：观察良构时 IV-O404 必然成立。它没有说明其他前提能否推出 IV-O404，现有模型能否消除它由 IV-X-C3 判断（IV-F158）。也就是说，如果写方在宣布关闭之后继续发送响应，HCC v1 的判定是 `Ill`。HAProxy 的响应模型没有连接关闭的步骤，所以 IV-O404 目前是前提而不是定理。

<a id="iv620"></a>
## IV620：判定

| 判定 | 条件（执行、域、IV-O404 与 `IpOK` 之外） | 定理 |
| --- | --- | --- |
| `Safe` | 两个未完成的读取落在所属消息里；全部响应都是回传的；后续请求的目标都能识别 | `HccLife.hcc_safe` |
| `Gap` | 读取条件相同，后两项至少有一项不成立 | `HccLife.hcc_gap` |
| `Viol` | 当且仅当某个未完成的读取不落在所属消息里 | `HccLife.hcc_viol` |
| `Ill` | 在 IV-O404 与 `IpOK` 下不出现 | `HccLife.hcc_wf` |

`Viol` 一行描述的是**记录**。满足指定位置解释的未完成读取记录总满足条件（`HccLife.begun_c`、`HccLife.begun_s`），所以对这样的记录不会得到 `Viol`。两个模型没有独立记录部分解析的动作，所以这不是“如实记录”的证明，IV-O391、IV-O392 保持开放（IV-F159）。

**见证**（全部前提同时成立的函数模型执行，没有任何字节发往真实程序）：

- `HccLifeWit.judged_safe`：两个相同的 origin-form POST，nginx 各生成一个响应，HAProxy 都回传，客户端都读完。判定是 `Safe`。两个正文各自可取两种内容，四种组合的视图与判定相同，**所以 HCC v1 的视图不能确定正文内容**。这不表示 `Safe` 不蕴含内容完整性（IV-F156）：四种执行都保持了自己的正文。
- `HccLifeWit.judged_gap`：nginx 接受两个请求，只回答第一个；第二个由 HAProxy 自己回答。判定是 `Gap`，并且既不是 `Safe` 也不是 `Viol`。缺少的观察恰好是第二个响应的视图。客户端只读取了第一个响应，第二个响应没有被客户端解析。这个见证只说明当前观察的能力不足，不说明 HAProxy 自己生成的响应有问题。

**`Gap` 的范围（IV-F160）。** `HccLife.hcc_gap` 以执行、视图、良构与两个位置条件为前提；`HccLife.views_exist` 还要求客户端读取的前 `c` 个响应都是回传的。因此没有证明任何含有本地响应的执行都判为 `Gap`：客户端读到本地响应时，本模型还不能构造它的视图。

<a id="iv629"></a>
## IV629：覆盖表

HCC v1 的每项义务都有定理。右栏只列出该项特别依赖的前提；执行 `HapToNgx.Hops` 的前提对全部各行适用。

| HCC v1 义务 | 证明 | 特别依赖的前提 |
| --- | --- | --- |
| 请求边界、编号与两跳 `qok` | `HccLife.hcc_consistent`、`HccView.cons_views` | IV-X-A、IV-X-B 的已有前提 |
| 跨跳 `fwd1`、`ExpectTie` | `HccLife.hcc_consistent` | 同上；HAProxy 没有配置添加 `Expect` |
| 目标标识与 `qfull` | `HccView.views1`、`HccView.views2` | `Dom`、IV-O405 |
| nginx 的响应视图 | `HccLife.NgxView`、`HccLife.wf_up` | IV-O400、IV-O401a、IV-O401b、IV-O401c、IV-O402 |
| HAProxy 读取的视图、第二跳 `rokc` | `HccLife.agree_up` | IV-O393、IV-O394、IV-O395、IV-O403 |
| 跨跳 `rfwdc` | `HccLife.relay_views` | IV-O393、IV-O395 |
| HAProxy 写出的视图 | `HccLife.put_view` | IV-O399a、IV-O399b（边界） |
| 客户端视图、第一跳 `rokc` | `HccLife.agree_client`、`HccLife.client_stops` | IV-O398、IV-O403 的客户端一侧 |
| `EndWF` | `HccLife.hcc_wf`、`HccLife.hcc_needs` | IV-O404 |
| `StatWF` | `HccLife.stat_wf` | 无 |
| `IpOK` 与未完成的读取 | `HccLife.begun_c`、`HccLife.begun_s` | IV-O391、IV-O392：记录为“无”，或等于已到达的字节 |
| `Complete` | `HccLife.hcc_complete` | 由条件决定，不是前提 |

**前提清单（结果 B 的 P1 到 Pn）。** “预设 HCC”一栏回答：这条前提是否直接说出了某个 HCC v1 结论。

| 前提 | 内容 | 性质 | 预设 HCC |
| --- | --- | --- | --- |
| P1 请求执行 `Hops` 及其合同 | 两跳请求方向的已有执行 | 已有定理、C 合同与源码阅读，逐项见 IV-VII 至 IV-X-B 的报告 | 否 |
| P2 IV-O390、IV-O393 至 IV-O395 | HAProxy 流、附着、响应通道与复用 | 源码阅读 | 否；不含归属正确性，归属由流的身份推出 |
| P3 IV-O399a、IV-O399b | HAProxy 的输出文本；正文经过通道不变 | 源码阅读 | 否 |
| P4 IV-O400、IV-O402 | 处理器的契约；正文结束后才回答 | 契约、执行域 | 否；去掉 IV-O400 的 `g_full` 后次序不成立 |
| P5 IV-O401a、IV-O401b、IV-O401c | nginx 的响应控制步骤、与请求执行的对应、响应文本 | 源码阅读 | 部分：IV-O401b 含请求与对象的对应，响应与对象的对应由步骤推出 |
| P6 IV-O403 | 两条连接上字节按序到达，允许只到达前缀 | 环境 | 否 |
| P7 IV-O398 | 客户端按 RFC 9112 读取，按次序对应请求，遵守关闭 | 环境 | 否；读取结果由字节推出 |
| P8 IV-O404 | 宣布关闭的响应是连接上的最后一个 | 两个程序的行为，没有证明 | **是，仅 `EndWF` 一项**：它等价于良构所需的条件，不涉及归属、边界或内容 |
| P9 IV-O391、IV-O392、IV-O396、IV-O405 与 `Dom` | 未完成读取的记录；定长、单个最终响应、两个请求；两跳共用目标标识的环境参数 | 执行域、部署前提与证据缺口 | 否 |

P5 与 P8 最值得继续缩小。P8 需要给 HAProxy 与 nginx 的响应模型加入连接关闭的步骤。

<a id="iv630"></a>
## IV630：最终关口

| 验收项 | 结果 |
| --- | --- |
| 只使用 `HCCv1.v` 入口 | 通过 |
| 每个义务有定理，或列为前提 | 通过，见上表 |
| 判定由 HCC v1 自己的定义给出 | 通过 |
| `Safe` 有非空见证 | 通过，`HccLifeWit.judged_safe` |
| 缺少观察时不得到 `Safe` | 通过，`HccLife.hcc_complete` 与 `HccLifeWit.judged_gap` |
| 没有填充缺失的信息 | 通过，见 IV614–IV616；`HccConn.end_free` |
| 没有修改 HF、HS、SD-II 的定义 | 通过 |

**结论：结果 B。** `ImplExec(t) ∧ Domain(t) ∧ P1…P9 ⟹ HCCv1.Safe(α t)`，其中 `Domain` 包含“全部响应都是回传的”。没有取结果 A，因为 P1 至 P9 中有源码阅读得到的函数模型与没有证明的程序行为。

可以说：**HAProxy 与 nginx 的这些函数模型，在 P1 至 P9 下满足 HCC v1。** 不能说：HAProxy 与 nginx 的 C 执行满足 HCC v1；也不能说不满足 `Safe` 的执行就违反 HCC v1，它可能是 `Gap`。

**评审裁决（2026-12-27）**：批准结果 B。整改 IV-F158 到 IV-F163 只改变表述，没有改动定理：必要性与独立性、未完成读取的表述、`Gap` 的范围、响应边界、结束标志的构造、目标标识的环境参数。IV-F164 的见证随 IV-X-C3 给出（IV657）。

**后续**：[IV-X-C3](iv-x-c3.md) 由 nginx 与 HAProxy 的控制状态推出 IV-O404，P8 换成 IV-O406 与 IV-O407。本文保留当时的陈述。

<a id="limits"></a>
## 限制

- 一条客户端连接、一条后端连接、两个请求；定长的单个最终响应；没有 1xx、204、分块或以关闭分界的响应。
- HAProxy 自己生成的响应没有视图，所以错误响应、重定向与 `Expect` 的应答得到 `Gap`。
- **R-V-17**：HCC v1 在缺少视图时不检查 `urs` 与 `ust` 的一致性。本轮的 `urs` 与 `crs` 状态记录为空，状态码只来自 HAProxy 的读取记录与响应视图；nginx 与 HAProxy 的读取总有视图。
- **R-V-18**：字段缺失时 `ExpectTie` 可能误判。本轮的请求视图没有缺失的部分，不受影响。
- HCC v1 不包含内容完整性。内容保持见 `NgxToClient.relayed_read`，以 IV-O399b 为条件。

<a id="cite"></a>
## 引用清单

| 定理 | 内容 |
| --- | --- |
| `HccLife.hcc_wf`、`HccLife.hcc_needs` | 良构；IV-O404 是良构的必要条件 |
| `HccLife.hcc_consistent`、`HccLife.hcc_complete` | 一致与完整的充要条件 |
| `HccLife.hcc_safe`、`HccLife.hcc_gap`、`HccLife.hcc_viol`、`HccLife.hcc_observed` | 判定 |
| `HccLife.views_exist` | 前 `c` 个响应都是回传的时，三份视图存在 |
| `HccLife.agree_up`、`HccLife.agree_client`、`HccLife.relay_views` | 同连接与跨连接的响应一致 |
| `HccLife.client_goes`、`HccLife.client_stops` | 遵守关闭决定的客户端 |
| `HccView.held_view`、`HccView.ngx_view`、`HccView.fwd_view`、`HccView.star_out` | 请求视图；`*` 在域外 |
| `HccConn.end_free` | 结束标志未知时取值不影响良构 |
| `HccLifeWit.judged_safe`、`HccLifeWit.judged_gap` | 两个判定的见证 |

引用时必须注明：HCC v1 的固定提交；函数模型；P1 至 P9；[限制](#limits)中的范围。
