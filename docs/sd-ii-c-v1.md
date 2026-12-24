# SD-II-C：R3 与 R7 作用于 HTTP 消息（SD221–SD230）

SD-II-B 在抽象模型上写出了 R3、R7。本轮把它们接到 fv-http 已有的 HTTP 请求与响应模型：固定一个 HTTP 语义策略，在 RFC 解析器读出的请求上证明 R3，在 HTTP/1.1 响应读取模型上证明响应边界与响应归属的关系，并用这些实例重新评价历史单元。R3、R7 仍是候选，不是冻结定义；SD 1.0 及其他冻结数据没有修改。

- 定义与证明：`theories/HIHttp.v`（请求方向）、`theories/HIRespHttp.v`（响应方向）。
- 登记：`evidence/sd-ii-c/reeval.json`；检查：`make check-sd-ii-c`。

**基线。** 本分支从 PR #623（SD-II-B，提交 `1a564416`）分出，#623 尚未合入。判断由实施 agent 一人作出，没有第二人复核。

## 0. 结论

1. **固定的 HTTP 语义策略**（SD221）：方法、authority、路径、查询、每个字段名的值、内容六个方面，规范化函数 `HIHttp.hnf` 对全部执行相同。路径按 RFC 3986 规范化：`%7E` 与 `~` 等同，`%3F` 与 `?` 不等同（`HIHttp.pct_q_differs`）。
2. **R3-T 与 R3-F 在解析出的请求上成立**（SD222–SD226）：前端写出合规请求、后端用任一 RFC 解析配置读取时，后端读到的每个请求在全部六个方面都与前端写出的一致（`HIHttp.twohop_r3sem`）。所以前端对目标或字段作出的任何决定，在后端读到该请求时仍成立（`HIHttp.twohop_front_safe`）。
3. **合法改写守住授权**（SD224）：删除逐跳字段（`HIHttp.drop_framed`）与按绝对形式的目标改写 Host（`HIHttp.host_framed`）只改变被授权的字段；不读 Host 的决定经过 Host 改写仍有效（`HIHttp.host_decision_kept`）。
4. **改写后重新检查是安全的**（SD227）：网关把 `/app/` 映射为 `/`，后端按自己的规则重新检查。这满足 $R3^+$ 的有效版，不满足严格版；后端依赖的每个请求都通过了途中某次检查（`HIHttp.recheck_safe`）。没有第二次检查时有效版也不成立（`HIHttp.recheck_needed`）。
5. **响应边界与响应归属**（SD228–SD229）：客户端按顺序读到的恰好是服务器写出的响应（响应方向的 R1），与服务器按什么次序回答无关；R7 成立当且仅当读到的响应按请求次序回答（`HIRespHttp.resp_r1_r7`）。次序颠倒时 R1 成立而 R7 不成立（`HIRespHttp.resp_swapped`）。与请求方向的配对定理合起来，转发的请求得到按序的回答（`HIRespHttp.joint_r7`）。
6. **重新评价**（SD230）：复核的 <!-- n:units -->14<!-- /n --> 个单元中，<!-- n:VIOLATED -->10<!-- /n --> 个由已固定的参数推出违反，其中 <!-- n:freed -->8<!-- /n --> 个原来是 `CONDITIONAL`，不再依赖抽象参数；<!-- n:CONDITIONAL -->2<!-- /n --> 个仍依赖外部的解释函数；<!-- n:HOLDS -->2<!-- /n --> 个正常对照在实例上成立。

## 1. 固定的 HTTP 语义策略（SD221）

视图是 `TwoHop.fview`：RFC 解析器 `Spec.spec` 读出的方法、请求目标、字段表与内容。

| 方面 | 规范形式 | 依据 |
| --- | --- | --- |
| `HMethod` | 原样 | RFC 9112 §3.1（区分大小写） |
| `HAuth` | 绝对形式时取目标中的 authority，否则取唯一的 Host 值；小写 | RFC 9112 §3.2.2、§3.3（NT-03）；RFC 9110 §4.2.3（NT-07） |
| `HPath` | 在第一个 `?` 处分开；未保留字符的百分号编码解码，其余编码的十六进制位大写 | RFC 3986 §6.2.2.1、§6.2.2.2；保留字符不解码（NT-08） |
| `HQuery` | 原样 | — |
| `HField nm` | 名字不区分大小写，各行的值按次序，去掉首尾空白、压缩空格 | RFC 9110 §5.2、§5.3（NF-01–NF-03），`SDSemPolicy.fnorm` |
| `HContent` | 原样（已去掉传输编码） | RFC 9110 §6.4（NB-01） |

有两个 Host 字段时没有 authority，与 NT-04 一致：这样的请求没有合法的解释。

**与 HF 的关系。** HF 目前的分支（HF-I-A 至 HF-I-C）给出请求处理、方法、状态码与客户端的语义，没有请求目标的分解与规范化。本轮只复用了已有的 `Spec`（`target_authority`、`http_scheme`、`field_values`）、`SpRun`、`TwoHop`、`RPair`、`RPairs`。路径与查询的分开、百分号编码的规范化是新写的，登记为对 HF 的依赖 D-HF-01：HF 给出请求目标的语义后，`hnf` 的这两项应换成 HF 的定义。

## 2. R3 在解析出的请求上（SD222–SD226）

执行 `HIHttp.hx`：组件 0 是前端写出的请求（`qwrite` 的视图），组件 1 是后端从同一连接读出的请求（`TwoHop.fbe_spec`，任一 RFC 解析配置）。

| 定理 | 内容 |
| --- | --- |
| `twohop_r3sem` | 前端的写出都满足 `qw_ok_ctl` 时，后端读到的每个请求都有来源，且在六个方面都与来源相同（恒等步骤） |
| `twohop_r3plus` | 前端的检查若满足 `R3int`，则 $R3^+$ 成立 |
| `twohop_front_safe` | 前端在自己写出的请求上检查任意条件（只要条件由所读方面决定），后端读到同一请求时条件仍成立 |

这是第一个在 fv-http 的 HTTP 消息与解析语义上证明的 R3 结论。它同时覆盖 R3-T（authority、路径、查询）与 R3-F（逐字段名的值），依据是已有的配对定理 `TwoHop.fbe_stream_prefix`。它的前提是前端按 `qw_ok_ctl` 写出：nginx、HAProxy、浏览器、Pingora、Envoy 的写出已有对应的定理（见 `TwoHop.v` 的注释）。

## 3. 合法改写与重新检查（SD224、SD227）

| 步骤 | 授权 | 依据 | 定理 |
| --- | --- | --- | --- |
| 删除名字在 $L$ 中的字段 | 这些字段名（$L$ 不含 Host） | RFC 9110 §7.6.1（NF-05） | `drop_framed` |
| 绝对形式时由目标生成 Host | Host 字段 | RFC 9112 §3.2.2（NT-03） | `host_framed`、`host_decision_kept` |
| 网关把 `/app/` 映射为 `/` | 路径 | 部署策略（RFC 9110 §7.7，NB-02） | `prefix_framed`、`recheck_safe` |

`recheck_safe` 的执行：前端只放行 `/app/` 下的请求，网关把 `/app/x` 改写为 `/x`，后端拒绝 `/admin`，并有权重新检查。前端的条件在 `/x` 上不再成立，所以严格版不成立；后端的检查替代了它，有效版成立。删去后端的检查后，有效版也不成立（`recheck_needed`）。

## 4. 响应方向（SD228–SD229）

模型是 `RPair`：服务器写出的每个响应满足 `rw_ok`（状态码 200 到 999，按关闭分帧的只能是最后一个），客户端用忠实的读取器读（`RPair.rfaithful`，每个 RFC 响应配置都是，`RPair.rfaithful_spec`）。`ans` 列出每个写出的响应实际回答哪个请求。

| 定理（`HIRespHttp`） | 内容 |
| --- | --- |
| `resp_r1_r7` | 客户端按顺序读到的恰好是写出的响应的前缀（R1，与 `ans` 无关）；R7 成立当且仅当读到的这些响应依次回答请求 0、1、… |
| `resp_in_order` | 按次序回答时 R7 成立 |
| `resp_swapped` | 两个响应次序颠倒：R1 成立，客户端一读到响应 R7 就不成立 |
| `joint_r7` | 后端读到转发的请求的前缀并逐个回答（`RPairs.rpair_gen`）时，R7 对转发的请求成立 |

这里的 R1 以视图陈述（读到的是写出的哪个响应），没有以字节位置陈述；后者与 `HSDomain.pi_boundary` 的请求方向对应，本轮没有写。

**连接状态（SDII-F10 的后续）。** 读取器在拒绝处、在结束连接的响应之后停止，R7 只约束读到的响应，所以关闭终止了其后请求的等待。1xx、101 与隧道不在 `rw_ok` 之内，也不在这个模型之内。

## 5. 重新评价（SD230）

<!-- sd-ii-c-units:begin -->

| 单元 | SD-II-B | SD-II-C | 条款 | 已固定 | 仍待给定 | 理由 |
| --- | --- | --- | --- | --- | --- | --- |
| PH-10 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-F、P-STEP | — | 后端的字段表多出前端没有的字段，HField 的规范形式不同；能增删字段的步骤只有 NF-04–06、NF-11 授权的几种，不含这一差异 |
| PH-13 | `CONDITIONAL` | `VIOLATED` | `R3int` | P-NF-T、P-STEP | — | 固定策略下，有两个 Host 字段的请求没有 authority（NT-04）。缓存按第一个 Host 定键，这一决定读的不是策略的任何方面，R3int 不成立；RFC 后端会拒绝这一请求 |
| PH-14 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-T、P-STEP | — | %3F 与 ? 规范化后不同（pct_q_differs），源站的路径与缓存的路径不同；代理不得修改路径（NT-01），没有授权的步骤 |
| PH-15 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-T、P-STEP | — | 去掉 @ 不是 RFC 3986 的规范化，pnorm 不等同两个路径；代理不得修改路径（NT-01） |
| PH-16 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-T、P-STEP | — | 缓存与后端的路径规范化后不同；没有授权的步骤 |
| PH-17 | `CONDITIONAL` | `CONDITIONAL` | `R3sem` | P-STEP | P-INTERP | 内容的解释由媒体类型决定，仍是外部参数（OQ-3） |
| PH-24 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-F、P-NF-B、P-STEP | — | 前端视图中的字段在后端视图中成为内容：HField 与 HContent 同时不同 |
| PH-29 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-T、P-STEP | — | 前端的目标是 :path，后端读到的目标是注入的路径，HPath 不同；把未校验的伪字段拼进请求行不能声明为合法步骤（NF-10） |
| PH-30 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-F、P-STEP | — | 前端的独立字段在后端成为另一字段的一部分，两个字段名的 HField 都不同 |
| PH-53 | `CONDITIONAL` | `CONDITIONAL` | `R3sem` | P-NF-T | P-INTERP | 路径的规范形式相同，差异在应用把末段解释为路径参数，仍是外部参数（OQ-3） |
| PH-42 | `VIOLATED` | `VIOLATED` | `Right` | — | — | 在 HTTP/1.1 响应模型上：响应一跳的 R1 成立，响应不按次序时 R7 不成立。仍是模型执行，不是实现复现 |
| PH-11 | `VIOLATED` | `VIOLATED` | `Gated` | — | — | 已有字节级执行：只校验第一条请求，第二条的 Host 到达后端 |
| PH-49 | `HOLDS` | `HOLDS` | — | — | — | 服务器按次序回答时，R1 与 R7 在 HTTP/1.1 响应模型上都成立 |
| PH-52 | `HOLDS` | `HOLDS` | — | — | — | 删除逐跳字段、按目标改写 Host 是守住授权的步骤；改写路径后重新检查满足有效版 |

<!-- sd-ii-c-units:end -->

- **已摆脱抽象参数的**：目标与字段类的七个单元（PH-10、14、15、16、24、29、30），以及 PH-13。PH-13 的判断从 `R3sem` 改为 `R3int`：固定策略下两个 Host 的请求没有 authority，缓存按第一个 Host 定键的决定读的不是策略的任何方面。
- **仍依赖外部参数的**：PH-17（媒体类型）与 PH-53（应用的路由），按 OQ-3 的裁决保留为外部的解释函数。
- **PH-42** 现在在 HTTP/1.1 的响应模型上成立，仍是模型执行，不是实现复现。
- 这些判断都仍以来源陈述的违反事实为前提，没有在任何实现上复现。

## 6. 局限与下一步

- `HAuth` 没有处理默认端口与 scheme（`a:80` 与 `a` 不等同）；`HQuery` 不做任何规范化。
- R3 的正面定理只覆盖两跳 HTTP/1.1，前端按 `qw_ok_ctl` 写出；HTTP/2 降级、三跳以上没有接入。
- 改写与重新检查的例子是固定的执行，不是对某个实现的证明。
- 响应方向的 R1 以视图陈述；1xx、101、隧道不在模型内；没有多路复用。
- 下一步：把 `hnf` 的目标部分换成 HF 的请求目标语义（D-HF-01）；把 R3 接到 HTTP/2 降级（`DowngradeAgree`）；写响应一跳的字节级 R1；讨论 $R1 \land R3^+ \land R6 \land R7$ 的合成。
