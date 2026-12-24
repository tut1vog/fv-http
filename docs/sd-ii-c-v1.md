# SD-II-C：R3 与 R7 作用于 HTTP 消息（SD221–SD230）

SD-II-B 在抽象模型上写出了 R3、R7。本轮把它们接到 fv-http 已有的 HTTP 请求与响应模型：固定一个 HTTP 语义策略，在 RFC 解析器读出的请求上证明 R3，在 HTTP/1.1 响应读取模型上证明响应边界与响应归属的关系，并用这些实例重新评价历史单元。R3、R7 仍是候选，不是冻结定义；SD 1.0 及其他冻结数据没有修改。

- 定义与证明：`theories/HIHttp.v`（请求方向）、`theories/HIRespHttp.v`（响应方向）。
- 登记：`evidence/sd-ii-c/reeval.json`；检查：`make check-sd-ii-c`。

**基线。** 本分支从 PR #623（SD-II-B，提交 `1a564416`）分出，#623 尚未合入。判断由实施 agent 一人作出，没有第二人复核。PR #625 的交叉评审（2026-12-24）提出 SDII-F11–F16，整改见第 9 节；本报告各节已按整改改写。

## 0. 结论

1. **固定的 HTTP 语义策略**（SD221）：方法、authority、路径、查询、每个字段名的值、内容六个方面，规范化函数 `HIHttp.hnf` 对全部执行相同。路径按 RFC 3986 规范化：`%7E` 与 `~` 等同，`%3F` 与 `?` 不等同（`HIHttp.pct_q_differs`）。
2. **给定语义观察下的决定保持**（SD222–SD226）：前端写出的请求都满足 `qw_ok_ctl`、后端用任一 RFC 解析配置读取、两跳之间是恒等步骤时，后端读到的每个请求在六个方面的规范形式都与前端写出的一致（`HIHttp.twohop_r3sem`）。所以一个只由这些方面决定、在前端写出的视图上成立的条件，在后端读到该请求时仍成立（`HIHttp.twohop_front_safe`）。这不说明真实前端在写出之前执行了这些检查：检查记录 `front_chk` 是由写出视图与条件构造的；也不说明访问控制已经得到保证。
3. **合法改写守住授权**（SD224）：删除逐跳字段（`HIHttp.drop_framed`）与按绝对形式的目标改写 Host（`HIHttp.host_framed`）只改变被授权的字段；不读 Host 的决定经过 Host 改写仍有效（`HIHttp.host_decision_kept`）。
4. **改写后重新检查是安全的**（SD227）：网关把 `/app/` 映射为 `/`，后端按自己的规则重新检查。这满足 $R3^+$ 的有效版，不满足严格版；后端依赖的每个请求都通过了途中某次检查（`HIHttp.recheck_safe`）。没有第二次检查时有效版也不成立（`HIHttp.recheck_needed`）。
5. **响应视图前缀与响应归属**（SD228–SD229，部分完成）：客户端读到的视图恰好是服务器写出的视图的前缀（`HIRespHttp.ResponseViewPrefix`），与服务器按什么次序回答无关；R7 成立当且仅当读到的响应按请求次序回答（`HIRespHttp.resp_r1_r7`）。这不是响应方向的 R1：视图相同推不出来源与字节位置相同（`HIRespHttp.view_not_bytes`）。`HIRespHttp.joint_r7` 是给定按序响应构造下的组合结论，响应归属 `seq 0 k` 是构造给定的，不是由事件推出的，不能解释为一般 HTTP/1.1 联合执行的 R7。
6. **重新评价**（SD230，按 SDII-F11、F12 复核）：复核的 <!-- n:units -->14<!-- /n --> 个单元中，<!-- n:VIOLATED -->6<!-- /n --> 个由已固定的参数推出违反，其中 <!-- n:freed -->4<!-- /n --> 个原来是 `CONDITIONAL`（PH-10、24、29、30：差异在同一字节的写方与读方之间，与部署声明无关）；<!-- n:CONDITIONAL -->6<!-- /n --> 个仍有条件：PH-13 至 PH-16 要看识别目标的决定是否必须使用规范目标语义（`P-CANON`），PH-14 至 PH-16 还要看组件是否改写了目标（`P-ADMIT`），PH-17、PH-53 依赖外部的解释函数；<!-- n:HOLDS -->2<!-- /n --> 个正常对照在实例上成立。
7. **策略的可接纳性与规范目标语义**（SDII-F11、F12，`HIAdmit`）：授权要有依据（RFC 要求、RFC 允许或部署声明），`HIAdmit.Admissible` 是评审所说的 $\mathrm{AdmissibleHTTPPolicy}$；声明一致不等于授权合法（`HIAdmit.framed_not_admissible`）。按第一个 Host 定键的决定在 PH-13 的请求上满足 $R3^+$（`HIAdmit.ph13_r3plus`），只有加上“识别目标的决定只读目标方面”（`HIAdmit.R3canon`）才被排除（`HIAdmit.ph13_canon`）。这是一项新的候选要求：安全决定使用正确的语义。

## 1. 固定的 HTTP 语义策略（SD221）

视图是 `TwoHop.fview`：RFC 解析器 `Spec.spec` 读出的方法、请求目标、字段表与内容。

| 方面 | 规范形式 | 依据 |
| --- | --- | --- |
| `HMethod` | 原样 | RFC 9112 §3.1（区分大小写） |
| `HAuth` | 绝对形式时取目标中的 authority，否则取唯一的 Host 值；小写。不处理默认端口 | RFC 9112 §3.2.2、§3.3（NT-03）；RFC 9110 §4.2.3（NT-07） |
| `HPath` | 在第一个 `?` 处分开；未保留字符的百分号编码解码，其余编码的十六进制位大写。不处理点路径段与空路径 | RFC 3986 §6.2.2.1、§6.2.2.2；保留字符不解码（NT-08） |
| `HQuery` | 原样 | — |
| scheme | 不是方面：`http` 与 `https` 的规范形式在每个方面都相同 | — |
| `HField nm` | 名字不区分大小写，各行的值按次序，去掉首尾空白、压缩空格 | RFC 9110 §5.2、§5.3（NF-01–NF-03），`SDSemPolicy.fnorm` |
| `HContent` | 原样（已去掉传输编码） | RFC 9110 §6.4（NB-01） |

有两个 Host 字段时没有 authority，与 NT-04 一致：这样的请求没有合法的解释。

**与 HF 的关系。** HF 目前的分支（HF-I-A 至 HF-I-C）给出请求处理、方法、状态码与客户端的语义，没有请求目标的分解与规范化。本轮只复用了已有的 `Spec`（`target_authority`、`http_scheme`、`field_values`）、`SpRun`、`TwoHop`、`RPair`、`RPairs`。路径与查询的分开、百分号编码的规范化是新写的临时实现，登记为对 HF 的依赖 D-HF-01。替换接口是 `HITarget.tsem`（authority、路径、查询三个函数）：`hnf` 就是 `HITarget.hnf_t sd_ii_c_ts`（`HITarget.hnf_is_t`），两跳定理对任意 `tsem` 成立（`HITarget.twohop_r3sem_t`、`twohop_r3plus_t`），HF 给出请求目标的语义后，换掉 `sd_ii_c_ts` 即可，不必重证。SD-II 不再独立建设 URI 的形式化。

**覆盖范围**（SDII-F15，`HITarget.coverage` 给出每项未覆盖的反例）：

| 项目 | 当前情况 |
| --- | --- |
| 百分号编码十六进制大小写 | 已处理 |
| 未保留字符解码 | 已处理 |
| 保留字符与其编码的区别 | 已处理（`HIHttp.pct_q_differs`） |
| 点路径段 | 未处理：`/a/../b` 与 `/b` 不同 |
| 默认端口 | 未处理：`a:80` 与 `a` 不同 |
| 空路径等价 | 未处理：`http://a` 与 `http://a/` 不同 |
| 查询的规范化 | 未处理：`?%41` 与 `?A` 不同 |
| scheme | 未处理：不是方面，`http` 与 `https` 不区分 |

所以 `pnorm` 是 RFC 3986 §6.2.2.1、§6.2.2.2 的百分号编码规范化，不是完整的路径规范化。

## 2. R3 在解析出的请求上（SD222–SD226）

执行 `HIHttp.hx`：组件 0 是前端写出的请求（`qwrite` 的视图），组件 1 是后端从同一连接读出的请求（`TwoHop.fbe_spec`，任一 RFC 解析配置）。

| 定理 | 内容 |
| --- | --- |
| `twohop_r3sem` | 前端的写出都满足 `qw_ok_ctl` 时，后端读到的每个请求都有来源，且在六个方面都与来源相同（恒等步骤） |
| `twohop_r3plus` | 前端的检查若满足 `R3int`，则 $R3^+$ 成立 |
| `twohop_front_safe` | 给定语义观察下的决定保持：一个在前端写出的视图上成立、只由所读方面决定（`Reads`）的条件，后端读到同一请求时仍成立 |

`twohop_front_safe` 的全部前提（SDII-F16）：前端的每个写出满足 `qw_ok_ctl`；检查针对写出视图；条件满足 `Reads`；后端确实读到对应的请求（下标在后端读出的范围内）；使用当前六个方面的规范化语义 `hnf`；两跳之间是恒等步骤。检查关系 `front_chk` 由写出视图与条件的成立构造，没有证明真实前端在写出之前执行了这些检查，所以它是给定语义观察下的决定保持定理，不说明实际的访问控制已经得到保证。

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
| `resp_r1_r7` | 客户端按顺序读到的视图恰好是写出的视图的前缀（`ResponseViewPrefix`，与 `ans` 无关）；R7 成立当且仅当读到的这些响应依次回答请求 0、1、… |
| `resp_view_prefix`、`view_not_bytes` | 前者单独陈述视图前缀；后者给出视图相同、字节不同的两个写出，所以视图前缀推不出 R1 |
| `resp_in_order` | 按次序回答时 R7 成立 |
| `resp_swapped` | 两个响应次序颠倒：R1 成立，客户端一读到响应 R7 就不成立 |
| `joint_r7` | 给定按序响应构造：后端读到转发的请求的前缀，第 $i$ 个回答是 `serve` 作用于第 $i$ 个请求（`RPairs.rpair_gen`）时，归属 `seq 0 k` 满足 R7 |

`ans` 是外部给定的列表，只约束与 `ws` 等长；`joint_r7` 的归属序列 `seq 0 k` 由构造给定。两者都没有从“请求提交 → 响应产生 → 响应发送 → 客户端归属”的事件推出实际归属（SDII-F14），所以它们不是一般 HTTP/1.1 联合执行的 R7 保证。SD228、SD229 都只算部分完成：字节级的响应 R1 是 SD234，由事件推出的归属是 SD237（SD-II-D）。

**连接状态（SDII-F10 的后续）。** 读取器在拒绝处、在结束连接的响应之后停止，R7 只约束读到的响应，所以关闭终止了其后请求的等待。1xx、101 与隧道不在 `rw_ok` 之内，也不在这个模型之内。

## 5. 重新评价（SD230）

<!-- sd-ii-c-units:begin -->

| 单元 | SD-II-B | SD-II-C | 条款 | 已固定 | 仍待给定 | 理由 |
| --- | --- | --- | --- | --- | --- | --- |
| PH-10 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-F、P-STEP | — | F-090：前端不把该行当作字段，不检查、不覆盖，原样转发；后端读同一字节时把它当作字段。差异在同一字节的写方视图与读方视图之间，这一跳是 Wire，任何可接纳的策略都不授予它任何方面（wire_differs），HField 不同即违反 R3sem，与部署声明无关 |
| PH-13 | `CONDITIONAL` | `CONDITIONAL` | `R3canon` | P-NF-T | P-CANON | SDII-F11：有两个 Host 字段时 HAuth 为空，但 HField host 仍保留两个值；按第一个 Host 定键的决定声明读 HField host 时，R3plus 成立（ph13_r3plus），所以 R3int 识别不了。只有要求识别目标的决定只读目标方面（R3canon）时，这一决定通不过 R3int（ph13_canon） |
| PH-14 | `CONDITIONAL` | `CONDITIONAL` | `R3canon` | P-NF-T | P-CANON、P-ADMIT | SDII-F12 复核：两方收到同一目标字节时，视图的目标相同，hnf 相同，R3sem 成立，差异在组件对目标的解释：缓存把 %3F 当作 ? 的键不是规范解释（ph14_key），要由 CanonInterp 识别（P-CANON）。SD-II-C 原判的 R3sem 违反只在代理改写了目标时成立：此时 Proxy 没有改写目标的依据（proxy_keeps_target），而带部署声明的 Gateway 可以有；来源没有说明是否改写及组件的角色（P-ADMIT） |
| PH-15 | `CONDITIONAL` | `CONDITIONAL` | `R3canon` | P-NF-T | P-CANON、P-ADMIT | SDII-F12 复核：两方收到同一目标字节时，视图的目标相同，hnf 相同，R3sem 成立，差异在组件对目标的解释：后端去掉 @ 的解析不是 RFC 3986 的规范化，后端的资源解析不是规范解释，要由 CanonInterp 识别（P-CANON）。SD-II-C 原判的 R3sem 违反只在代理改写了目标时成立：此时 Proxy 没有改写目标的依据（proxy_keeps_target），而带部署声明的 Gateway 可以有；来源没有说明是否改写及组件的角色（P-ADMIT） |
| PH-16 | `CONDITIONAL` | `CONDITIONAL` | `R3canon` | P-NF-T | P-CANON、P-ADMIT | SDII-F12 复核：两方收到同一目标字节时，视图的目标相同，hnf 相同，R3sem 成立，差异在组件对目标的解释：缓存键与后端的资源解析至少有一方不是规范解释，要由 CanonInterp 识别（P-CANON）。SD-II-C 原判的 R3sem 违反只在代理改写了目标时成立：此时 Proxy 没有改写目标的依据（proxy_keeps_target），而带部署声明的 Gateway 可以有；来源没有说明是否改写及组件的角色（P-ADMIT） |
| PH-17 | `CONDITIONAL` | `CONDITIONAL` | `R3sem` | P-STEP | P-INTERP | 内容的解释由媒体类型决定，仍是外部参数（OQ-3） |
| PH-24 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-F、P-NF-B、P-STEP | — | F-036：前端写出的报文中内部字段是字段（由前端插入），后端读同一字节时它们落入内容。差异在写方视图与读方视图之间，Wire 一跳没有任何授权（wire_differs），HField 与 HContent 不同即违反，与部署声明无关 |
| PH-29 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-T、P-STEP | — | F-043：前端由 :method 与 :path 写出请求行，它的写方视图中目标是 :path；后端读同一字节得到另一个目标。Wire 一跳，HPath 不同即违反（wire_differs），与部署声明无关 |
| PH-30 | `CONDITIONAL` | `VIOLATED` | `R3sem` | P-NF-F、P-STEP | — | F-045：前端写出的是一个独立字段，后端读同一字节时它成为前一字段的续行。Wire 一跳，两个字段名的 HField 都不同即违反（wire_differs），与部署声明无关 |
| PH-53 | `CONDITIONAL` | `CONDITIONAL` | `R3sem` | P-NF-T | P-INTERP | 路径的规范形式相同，差异在应用把末段解释为路径参数，仍是外部参数（OQ-3） |
| PH-42 | `VIOLATED` | `VIOLATED` | `Right` | — | — | 在 HTTP/1.1 响应模型上：客户端读到的视图是写出视图的前缀（ResponseViewPrefix，不是字节级 R1），响应不按次序时 R7 不成立（resp_swapped）。抽象层 CONFIRMED 不变，证据等级不提高；不是实现复现 |
| PH-11 | `VIOLATED` | `VIOLATED` | `Gated` | — | — | 已有字节级执行：只校验第一条请求，第二条的 Host 到达后端 |
| PH-49 | `HOLDS` | `HOLDS` | — | — | — | 服务器按次序回答时，ResponseViewPrefix 与 R7 在 HTTP/1.1 响应模型上都成立 |
| PH-52 | `HOLDS` | `HOLDS` | — | — | — | 删除逐跳字段（RFC 允许，NF-05）与按目标改写 Host（RFC 要求，NT-03）对 Proxy 可接纳；改写路径要有部署声明（Gateway），改写后重新检查满足有效版 |

<!-- sd-ii-c-units:end -->

- **已摆脱抽象参数的**：PH-10、24、29、30。差异都在同一字节的写方视图与读方视图之间：这一跳是 `Wire`，任何可接纳的策略都不授予它任何方面（`HIAdmit.wire_differs`），所以结论与部署声明无关。
- **改为条件性的**（SDII-F11、F12）：PH-13 至 PH-16。两方读到同一目标字节时，视图的目标相同，差异在组件对目标的解释，`R3sem` 与 `R3int` 都识别不了（PH-13 的形式化论证是 `HIAdmit.ph13_r3plus`），要看是否采用 `R3canon` 与 `CanonInterp`。PH-14 至 PH-16 原来的 `R3sem` 判定只在代理改写了目标时成立，而来源没有说明是否改写以及组件的角色（Proxy 没有依据改写目标，带部署声明的 Gateway 可以有）。
- **仍依赖外部参数的**：PH-17（媒体类型）与 PH-53（应用的路由），按 OQ-3 的裁决保留为外部的解释函数。
- **PH-42** 保持上一轮的抽象层 `CONFIRMED`，证据等级不提高：响应模型上成立的是视图前缀，不是字节级 R1。
- 这些判断都仍以来源陈述的违反事实为前提，没有在任何实现上复现。

## 6. 局限与下一步

- 目标语义的覆盖范围见第 1 节：点路径段、默认端口、空路径、查询的规范化与 scheme 都没有处理。
- R3 的正面定理只覆盖两跳 HTTP/1.1，前端按 `qw_ok_ctl` 写出，检查记录是构造的；HTTP/2 降级、三跳以上没有接入。
- 可接纳性的角色表（`HIAdmit.role_basis`）是对已登记 RFC 条文的人工读法，不完整，也没有形式化 RFC 的权限规则；部署声明是外部输入。
- `R3canon` 与 `CanonInterp` 是本轮提出的候选要求，没有批准；它们只约束识别目标的决定与资源解析。
- 改写与重新检查的例子是固定的执行，不是对某个实现的证明。
- 响应方向只有视图前缀，没有字节级 R1；R7 的归属由构造给定；1xx、101、隧道不在模型内；没有多路复用。
- 下一步是 SD-II-D（SD231–SD240，评审已批准）：HTTP/1.1 请求响应联合事件模型、字节级的响应 R1、由事件推出的归属，与第一版联合安全性质。

## 9. 交叉评审的整改（SDII-F11–F16）

| 编号 | 问题 | 整改 |
| --- | --- | --- |
| SDII-F11（P0） | PH-13 的 `R3int` 判定缺少依据：`HField s_host` 仍保留重复 Host 的值 | PH-13 恢复 `CONDITIONAL`。`HIAdmit.ph13_r3plus`：按第一个 Host 定键、声明读 `HField s_host` 的决定在 PH-13 的请求上满足 $R3^+$，所以现有 R3 识别不了。区分字段观察（`HField`）与规范目标（`HAuth`、`HPath`、`HQuery`），提出候选要求 `R3canon`（识别目标的决定只读目标方面）与 `CanonInterp`（组件对目标的解释恰好识别规范语义所识别的）；`HIAdmit.ph13_canon`：加上 `R3canon` 后这一决定通不过 `R3int` |
| SDII-F12（P0） | `P-STEP` 没有真正固定：声明一致不等于授权合法 | 撤回 `P-STEP` 已固定的主张。`HIAdmit.Admissible`（$\mathrm{AdmissibleHTTPPolicy}$）：每个授权都要有依据，区分 RFC 要求、RFC 允许、部署声明与没有依据；`framed_not_admissible`：删除 Authorization 是 `Framed` 却没有依据。逐项复核八个升级单元：PH-10、24、29、30 维持 `VIOLATED`（Wire 一跳，`wire_differs`），PH-13 至 PH-16 改为 `CONDITIONAL`（第 5 节） |
| SDII-F13（P0） | `resp_r1_r7` 证明的是视图前缀，不是响应 R1 | 定义 `ResponseViewPrefix` 与 `resp_view_prefix`，保留全部定理；`view_not_bytes`：视图相同推不出字节相同。SD228 标为部分完成，字节级响应 R1 是 SD234 |
| SDII-F14（P0） | `joint_r7` 的归属是构造给定的 | 写明 `joint_r7` 是给定按序响应构造下的组合结论，`ans` 是外部给定的；SD229 标为部分完成；由事件推出归属是 SD237；PH-42 维持抽象层 `CONFIRMED` |
| SDII-F15（P1） | 请求目标语义不完整 | 第 1 节标出覆盖范围，`HITarget.coverage` 给出每项未覆盖的反例；替换接口 `HITarget.tsem`，两跳定理对任意目标语义成立；不在 SD-II 中另建 URI 形式化 |
| SDII-F16（P1） | 正面定理的陈述过宽 | 第 0、2 节改为给定语义观察下的决定保持，列出全部前提，写明检查记录是构造的，不说明实际的访问控制已经得到保证 |

**可接纳性的角色表**（`HIAdmit.role_basis`，人工读法，不完整）：

| 角色 | 有依据的方面 | 依据 |
| --- | --- | --- |
| `Wire`（同一字节的写方与读方） | 无 | — |
| `Proxy` | 逐跳字段（Connection、Proxy-Connection、Keep-Alive、TE、Transfer-Encoding、Upgrade） | RFC 允许，NF-05 |
| | Host | RFC 要求，NT-03（绝对形式时由目标生成） |
| `Gateway dep` | 以上，加上部署声明 `dep` 列出的方面 | 部署声明，NB-02 |

| 步骤 | 角色 | 可接纳 | 定理 |
| --- | --- | --- | --- |
| 删除逐跳字段 | Proxy | 是，RFC 依据 | `drop_admissible` |
| 删除 Authorization | Proxy | 否：`Framed` 但没有依据 | `framed_not_admissible` |
| 由目标改写 Host | Proxy | 是，RFC 依据 | `host_admissible` |
| `/app/` 改写为 `/` | Proxy | 否 | `prefix_needs_deployment` |
| | 声明改写路径的 Gateway | 是，但不是 RFC 依据 | 同上 |

$R3^+$ 加上可接纳性之后，途中没有角色有依据改变的方面在两端相同（`HIAdmit.admissible_keeps`）；经过 Proxy，方法、目标与内容不变（`proxy_keeps_target`），两个组件都使用规范解释时指向同一资源（`canon_same_resource`）。
