# DELTA-I：独立的实现差分语义库

本阶段回答一个问题：对版本、构建、角色和配置都固定的软件，能不能复用 HTTP 标准语义，再加上写明的实现差分，得到一个忠实、独立、可以组合的形式执行模型

$$M_I=(S_I,\ S_I^0,\ A_I,\ \to_I,\ \pi_I)。$$

$H_{I,v,r,c}=\mathrm{Refine}(H,R_I)\oplus D_I\oplus E_I$ 在本阶段只是建模原则。`Refine` 与 $\oplus$ 没有定义成统一的算子，三个角色做完之前也不打算定义。

代码在 `implementations/models/`，检查脚本是 `scripts/check-delta-i.sh`。IV 正在使用的模块一个都没有移动、删除或修改。结论都在函数模型上，不是关于 C 程序的结论；没有运行过任何真实软件，也没有向真实程序发送过数据。

**裁决：B。** HAProxy 代理与 nginx 源站独立成立，并且与 IV 的组合建立了可达状态的双向受限对应，主要通信观察一致；nginx 代理是一个能独立运行的部分模型，余下的部分在[第七节](#delta-open)逐条列出。

<a id="delta01"></a>
## 一、范围（DELTA01）

| 项目 | nginx 源站 | nginx 代理 | HAProxy 代理 |
| --- | --- | --- | --- |
| 版本 | 1.31.10，标签 `release-1.31.10`，提交 `6c42faed5ed3b296074dfe59dea3d9312118702f` | 同左 | 3.5.0，提交 `cf7df90c5e5f6e0629cfe1626be938c5739a8385` |
| 协议 | HTTP/1.1，明文 | 两侧都是 HTTP/1.1，明文 | 两侧都是 HTTP/1.1，明文 |
| 构建 | 默认模块；不含第三方模块 | 同左，含默认编译的 proxy、upstream keepalive 模块 | 默认特性；不含 Lua 与过滤器 |
| 配置 | Minimal Deployment | Minimal Deployment | Minimal Deployment |

**Minimal Deployment** 指只写这个角色必需的配置，其余选项取软件默认值。它不同于 Factory Default（软件自带的示例配置），也不同于 Modified（改过协议选项的配置）。三个角色的有效配置是：

```nginx
# 源站
events {}
http { server { listen 8080; location / { return 200 "…"; } } }

# 代理
events {}
http {
  upstream u { server 127.0.0.1:8081; }
  server { listen 8080; location / { proxy_pass http://u; } }
}
```

```haproxy
defaults
  mode http
  timeout connect 5s
  timeout client 30s
  timeout server 30s
frontend f
  bind :8000
  default_backend b
backend b
  server s1 127.0.0.1:8080
```

三个超时不是协议选项，不写时 HAProxy 会给出警告；模型不读它们的数值，只允许连接在任何时刻结束。

“默认行为”与“为缩小范围加的条件”分开写：

| | 默认行为（来自软件） | 执行条件（来自本阶段） |
| --- | --- | --- |
| nginx 两个角色 | 下划线字段名视为无效；`keepalive` 打开；响应后滞留关闭；`Expect` 由读正文的函数处理 | 一条客户端连接；请求正文以 `Content-Length` 定界；不建模超时的时刻 |
| nginx 代理 | `proxy_http_version 1.1`；请求正文读完再连接上游；`upstream{}` 自带连接缓存；`early_hints` 未设置；`proxy_next_upstream error timeout` | 一个上游服务器；不含缓存、子请求、`X-Accel-Redirect`、升级 |
| HAProxy | 保持连接；`http-reuse safe` | 一条客户端连接、一条上游连接；请求在 `head_dom` 内；响应读完整才转发；不重试、不改派 |

右边一列是研究边界，不是软件的性质，也不是目标范围。部署目标见[统一基线](research-goals.md#baselines)。

模型说的是 $\mathrm{Exec}_{model}(I)$。它与 $\mathrm{Exec}_{implementation}(I)$ 的关系是[第六节](#delta-duty)的义务，本阶段没有证明，任何一条定理的陈述里也没有把两者写成同一个东西。

<a id="delta02"></a>
## 二、已有资产（DELTA02）

对每个资产问五个问题：它是标准行为、具体实现还是组合环境；没有当前的对端能不能运行；依据是源码证明、人工审查还是假设；依不依赖安全判定；能直接用，还是要抽取、拆分或重写。

| 资产 | 性质 | 离开对端 | 依据 | 安全判定 | 处置 |
| --- | --- | --- | --- | --- | --- |
| `theories/` 的语法与读写（`Grammar`、`Spec`、`Response`、`H1Ser`、`RSer`） | 标准 | 能 | 从 RFC 写出 | 无 | 直接用 |
| HF、HF-X | 标准角色 | 能 | 从 RFC 写出，带未表达的部分 | 无 | 本阶段只用作差分的参照，不加载 |
| `implementations/nginx/model/Spec*.v` | nginx 的函数 | 能 | VST 对 C 函数的证明（范围见 [`implementations/nginx/README.md`](../implementations/nginx/README.md)） | 无 | 直接用 |
| `IVNgxCaller`、`IVNgxCallerRun`、`IVNgxSem*`、`IVNgxReqState` | nginx 的调用者 | 能 | 函数合同加人工审查 | 无 | 直接用 |
| `NgxFate`、`NgxEarly`、`NgxLateRun`、`NgxInterim`、`NgxJoint`（IVLife） | nginx 一条连接的执行 | 语义上能，加载上不能：闭包里有 HAProxy 的读取器 | 人工审查 | 所在的库有 | 步骤抽取并重写为 `NgxSide`；用 `NgxCorr` 证明对应 |
| `NgxRespText`（IVLife） | nginx 的响应文本 | 不能：`nresp_ok` 用 HAProxy 的 `keep_hap` 与 `ullong_max` 限定响应 | 人工审查 | 无 | 重写为 `NgxOrigin.resp_ok`，去掉对端的条件 |
| `implementations/haproxy/model/Hap*.v` | HAProxy 的解析与解复用 | 能 | 解析函数有证明，其余人工审查（[`iv-hap-v1.md`](iv-hap-v1.md)） | 无 | 直接用 |
| `HapNext`、`HapHtx`、`HapEmit`、`HapBack` | HAProxy 的请求改写与上游连接 | 能；为几条引理加载 `theories/` 中五个关于 nginx 的文件 | 人工审查 | 无 | 直接用，加载如实登记（见第五节） |
| `HapPtr`、`HapInterim`、`HapFeed`、`HapRespOut`、`HapRelay`（IVLife） | HAProxy 的流与指针 | 语义上能，加载上不能 | 人工审查 | 所在的库有 | 重写为 `HapProxy`；用 `HapCorr` 证明对应 |
| `RplyStream`（IVLife） | 响应随到随转发 | 建在上一行之上 | 人工审查 | 无 | 未纳入，登记为 U |
| `HccFeed`、`HccEarly`、`HccTwoSeen` | 组合环境 | 不能，它就是组合 | 人工审查 | 前两个的执行没有，后面的定理有 | 条件移到 `Compose.jo_step`；执行用作 `JointCorr` 的对照 |
| `HccXSafe`、`HccTwoSafe`、`HccTwoFinal` | 安全定理 | 不能 | 定理 | 是 | 不用 |
| `SpecProxyRequest`、`SpecStatusLine`、`SpecHeader`、`SpecChunked` | nginx 作代理时的写与读 | 能 | VST 证明 | 无 | 直接用于 `NgxProxy` |
| upstream、proxy、keepalive 模块的控制流程 | — | — | 原来没有 | — | 新写，人工审查 |
| `implementations/delta/`（IVDelta） | 与 HF-X 的对应 | 不能 | 定理 | 部分 | 不动，不加载 |

**DELTA-F1。** 原来不存在能独立加载的角色执行：IVLife 中每个描述一整条连接的模块，闭包里都有另一个实现。

**DELTA-F2。** nginx 的响应域里藏着一个组合假设：`NgxRespText.nresp_ok` 要求每个字段都是 HAProxy 会原样转发的，长度也以 HAProxy 的 64 位上限为界。这是对端的条件，不是 nginx 的性质。

<a id="delta03"></a>
## 三、差分清单（DELTA03）

五类：**R** 标准允许的选择；**D** 有明确规范依据的偏离；**E** 实现自己的内部状态与事实；**G** HF、HF-X 表达不了或没有覆盖；**U** 没有调查或没有建模。

$e\notin\mathrm{Exec}(HF)$ 推不出 $e\notin\mathrm{Allowed}(RFC)$，所以 G 与 D 是两个问题，一条行为可以既是 R 又是 G。**没有建模的行为不能当作符合标准，也不能当作不符合。**

“依据”一列写规范或源码的位置；“在模型中”写它由哪个定义表达。

### nginx 作源站

| 编号 | 类 | 行为 | 依据 | 在模型中 |
| --- | --- | --- | --- | --- |
| NO1 | R | 正文没有到齐就给出最终响应 | RFC 9110 §10.1.1；RFC 9112 §9.5 | `NgxOrigin.OAnswer`，不要求 `o_left = false` |
| NO2 | R | 响应之后读完并丢弃正文，再复用连接 | RFC 9112 §9.3 | `NgxSide.NBody`、`NgxSide.NKeepLate` |
| NO3 | R，G | 声明关闭之后仍从连接读（原 D6） | RFC 9112 §9.6 描述了分阶段关闭，只禁止再*处理*请求 | `NgxSide.NLost`；读到的不进入任何请求 |
| NO4 | R，G | 请求读完之后、最终响应之前单独发出 1xx（原 D8） | RFC 9110 §15.2；§10.1.1 只说*可以*省略 100 | `NgxSide.NHundred` |
| NO5 | D | `Connection` 里先有 `close` 后有 `keep-alive` 时继续读下一个请求 | RFC 9112 §9.3：有 `close` 就不保持 | 由调用者模型的字段处理得到；在 IV-X 的域内不可达 |
| NO6 | E | 连接的去向由引用计数、`discard_body`、`reading_body` 等字段决定 | 源码 `ngx_http_request.c`、`ngx_http_request_body.c` | `NgxSide.ctl` |
| NO7 | U | 分块、以关闭定界的响应（204、304 与拒绝请求的响应后来由 [`delta-iii-a.md`](delta-iii-a.md) 加入）；HTTP/2 与 HTTP/3（分块的请求正文后来由 [`delta-iii-c.md`](delta-iii-c.md) 加入） | — | 不在模型中 |

### nginx 作代理

客户端一侧同上（NO3、NO5、NO6）。

| 编号 | 类 | 行为 | 依据 | 在模型中 |
| --- | --- | --- | --- | --- |
| NP1 | R | 请求正文读完才开始上游事务 | 标准不规定转发的时刻 | `NgxProxy.PStart` |
| NP2 | R | 重新写请求行、`Host`、`Content-Length`；`Host` 是 `$proxy_host` | RFC 9112 §3.2；RFC 9110 §7.6 | `SpecProxyRequest.request` |
| NP3 | D | 转发的请求不加 `Via` | RFC 9110 §7.6.3：代理与网关对请求都是 MUST | 写请求的函数里没有它 |
| NP4 | D | `TRACE`、`OPTIONS` 的 `Max-Forwards` 原样转发 | RFC 9110 §7.6.2 | 同上 |
| NP5 | D | 被 `Connection` 点名的其他字段照样转发 | RFC 9110 §7.6.1 | `SpecProxyRequest.default_hidden` 是固定的名单 |
| NP6 | D | 除 101、103 以外的 1xx 当作最终响应；103 默认不转发 | RFC 9110 §15.2：客户端必须能解析 1xx，代理必须转发 | `NgxProxy.PHead` 没有为它们单设情形；`NgxProxy.PHint` |
| NP7 | D | 上游给 204 带了 `Content-Length` 时，不取正文，但把这个字段写给客户端 | RFC 9110 §8.6 | `NgxProxyFacts.length_in_204` |
| NP8 | R | 上游响应同时有 `Content-Length` 与 `Transfer-Encoding`，或长度重复时，回 502 | RFC 9112 §6.3 说这种消息应当作错误处理 | `NgxProxy.decide_one` |
| NP9 | R，有条件的 D | 缓存连接上的失败会重试；`POST`、`LOCK`、`PATCH` 只在请求还没有写出时重试 | RFC 9110 §9.2.2 禁止代理重试非幂等请求；其他方法（包括 nginx 不认识的）都会重试，其中非幂等的是偏离 | `NgxProxy.PRetry`、`NgxProxy.once` |
| NP10 | E | 上游连接的缓存、取用与关闭；每条连接上第几个请求属于哪个客户端请求 | 源码 `ngx_http_upstream_keepalive_module.c` | `NgxProxy.uconn`，`NgxProxyFacts.px_inv` |
| NP11 | E | 空闲连接上有数据到达时，事件处理函数关闭它；取用时不再检查 | 同上 | 模型取得更宽：`NgxProxy.PReuse` 之后到达的字节都算新响应的开头 |
| NP12 | R，G | 响应头到了就写给客户端，正文随到随转发 | 标准不规定；HF-X 一次生成整条响应 | `NgxProxy.PData`、`NgxSide.upto` |
| NP13 | R | 用自己的 `Server`、`Date` 替换上游的 | RFC 9110 §7.7 对代理是 SHOULD NOT；网关对客户端适用源站的要求（§3.7） | `NgxProxy.own_names`，写哪些、写在哪里留作开放 |
| NP14 | U | 没有状态行的回答（nginx 当作 HTTP/0.9）；101 与隧道；缓存；多个上游服务器 | — | 不在模型中 |

### HAProxy 作代理

| 编号 | 类 | 行为 | 依据 | 在模型中 |
| --- | --- | --- | --- | --- |
| HP1 | D | 转发的请求不加 `Via` | RFC 9110 §7.6.3 | `HapEmit` 的输出里没有它 |
| HP2 | R | 转发的响应不加 `Via` | 同一节：网关对响应是 MAY。原 D1 把两个方向一起算作偏离，这里分开 | `HapProxy.put_fields` |
| HP3 | D | `Max-Forwards` 原样转发（原 D2） | RFC 9110 §7.6.2，只对 `TRACE`、`OPTIONS` | `HapEmit` |
| HP4 | D | 保留被 `Connection` 点名的字段（原 D3） | RFC 9110 §7.6.1 | 域内可达：`HapProxy.head_dom` 没有排除 `Connection`，IV-X 的 `HccView.Dom` 排除了它 |
| HP5 | D | 保留被点名的 `Host`（原 D4） | 同上；输入本身已违规 | 同上 |
| HP6 | R 与 D 都不能定，G | 对方声明关闭之后继续写请求（原 D7） | 两条要求分开适用：RFC 9112 §9.6 规定收到 `close` 的客户端 MUST 停止发送请求；§9.5 规定正在发送正文的客户端看到表明不愿接收正文并要关闭的响应时 SHOULD 立即停止。见下面的重审 | `HapProxy.HBack` 的写与读互不约束 |
| HP7 | R，G | 读到 100 就转发，不等最终响应（原 D8 的 HAProxy 一半） | RFC 9110 §15.2 | `HapProxy.HRelay` |
| HP8 | R | 删去 `Upgrade` 与名字含下划线的字段，`TE` 只留 `trailers` | RFC 9110 §7.8、§5.1 | `HapHtx.D` |
| HP9 | E | 流对象、两条连接指向流的指针、模式位；每个响应取自第几次读入 | 源码 `mux_h1.c`、`stream.c`、`backend.c` | `HapProxy.prog`、`HapProxy.log` |
| HP10 | U | 响应随到随转发；分块与以关闭定界的响应；100 以外的 1xx；多条上游连接；重试与改派；`HapProxy.so_far` 为空的请求 | — | 最后一项得到一个没有消息的流，“不在域内”与“被拒绝”没有区分 |
| HP11 | D | 请求在流建立之前被拒绝时，错误响应总带正文，`HEAD` 也一样，然后关闭连接。经过流的错误响应按方法省略正文，不在此列（IV-F43） | RFC 9110 §9.3.2；写法来自阅读 3.5.0 源码 `h1_send_error`，未在真实软件上确认 | DELTA 的 `HapProxy` 没有拒绝步骤；IV 的 `DeltaMixHap.FRefuse` 允许它，见证是 `DeltaOwnWit.head_refused`，见 [`iv-xiv-d2c2.md`](iv-xiv-d2c2.md#f43) |

### 对 D6–D8 的重审

IV-XII-A 把三条记为 D，理由是 HF-X 的执行里没有对应事件，并注明这不等于违反标准。逐条核对规范之后：

- **D6 改为 R 加 G。** RFC 9112 §9.6 自己描述了声明关闭之后继续读取的做法。HF-X 没有这个事件，缺口在 HF-X。
- **D7 登记为 G，规范上的归类开放（DELTA-O3）。** 现有证据不足以统一判为 R 或 D。有两条要求，须分别处理：RFC 9112 §9.6 规定，收到 `close` 的客户端 MUST 停止在这条连接上发送请求，并在读完那个响应后关闭；§9.5 规定，正在发送正文的客户端 SHOULD 监视连接，看到表明服务器不愿接收正文并且正在关闭的响应时，SHOULD 立即停止发送正文并关闭自己一侧。归类取决于四件事：

  | 要区分的 | 为什么影响归类 | 模型中 |
  | --- | --- | --- |
  | 是否已经观察到关闭声明 | 两条要求都以客户端收到或看到响应为前提；没有观察到之前，这两条都不适用 | 没有记录 HAProxy 何时读到声明 |
  | 是否正在发送已有的请求 | §9.6 的“停止发送请求”是否包括已经开始的这一个，原文没有明说；§9.5 说的是正在发送正文的情形 | 有：写的是已开始的那一个请求的余下部分 |
  | 是否开始发送新的请求 | 观察到声明之后再开始新请求，违反 §9.6 的 MUST | 本条不涉及；HAProxy 在声明之后是否会开始新请求，本阶段没有给出定理 |
  | 是否满足 §9.5 的条件 | 响应须表明不愿接收正文，并且正在关闭；只有 `close` 不一定满足 | 没有区分 |
- **D8 改为 R 加 G。** 标准允许在最终响应之前发出 1xx；HF-X 只能把它与最终响应一起生成。

三条都指向 HF-X 的同一处限制（IV-O426），没有一条单独证明了实现偏离标准。

<a id="delta-models"></a>
## 四、三个模型（DELTA04–DELTA07）

| 角色 | 模块 | 状态与初态 | 步骤 | 端口 |
| --- | --- | --- | --- | --- |
| nginx 源站 | `DMNginx`：`NgxSide`、`NgxOrigin` | `NgxSide.st`，`NgxSide.s0` | `NgxOrigin.origin_step` | 下游 |
| HAProxy 代理 | `DMHaproxy`：`HapProxy` | `HapProxy.st`，`HapProxy.start` | `HapProxy.hstep` | 下游、上游 |
| nginx 代理 | `DMNgxProxy`：`NgxProxy` | `NgxProxy.pst`，`NgxProxy.p0` | `NgxProxy.pstep` | 下游、上游 |

三个模型的内部状态与规则不同，没有为它们设计统一的参数空间。共用的只有响应文本（`MsgText`）、通信事实（`Facts`）和端口（`Compose`）。nginx 的两个角色共用 `NgxSide`，因为那是同一段程序。

**模型里没有对端。** 读取步骤接受任意字节；“读到的是对方写过的”是组合的条件，写在端口的 `covers` 里：

```coq
Record port (S : Type) := Port { covers : S -> bytes -> Prop; gives : S -> bytes }.
Record origin := Origin { or_st : Type; or_init : or_st -> Prop; or_step : or_st -> or_st -> Prop; or_down : port or_st }.
Record proxy := Proxy { px_st : Type; px_init : px_st -> Prop; px_step : px_st -> px_st -> Prop; px_down : port px_st; px_up : port px_st }.
```

### nginx 代理的生命周期

| 环节 | 语义 | 依据 |
| --- | --- | --- |
| 接收下游请求、读取与处理 | `NgxProxy.PSide`，即 `NgxSide` 的全部步骤 | 函数有 VST 证明，流程人工审查 |
| 建立上游事务 | `NgxProxy.PStart`、`NgxProxy.PConnect`、`NgxProxy.PReuse` | 人工审查 |
| 组装上游请求 | `NgxProxy.up_text`，用 `SpecProxyRequest.request` | 写请求的函数有 VST 证明 |
| 写出 | `NgxProxy.PWrite`，任意分段 | 人工审查 |
| 接收上游响应 | `NgxProxy.PRecv`、`NgxProxy.read_head`、`NgxProxy.decide_head` | 状态行、字段行与分块解析有 VST 证明，字段处理人工审查 |
| 处理与转发响应 | `NgxProxy.PHint`、`NgxProxy.PHead`、`NgxProxy.PData`、`NgxProxy.eat`、`NgxProxy.dress` | 人工审查 |
| 事务结算 | `NgxProxy.PEof`、`NgxProxy.PCut`、`NgxProxy.PFail`、`NgxProxy.PRetry`、`NgxProxy.PNone` | 人工审查 |
| 连接复用或关闭 | `NgxProxy.PKeep`、`NgxProxy.PClose`、`NgxProxy.PIdle`、`NgxProxy.PAbort`、`NgxProxy.PDrop` | 人工审查 |

每个环节都有实际的步骤，没有用占位动作代替。开放的部分见第七节。

### 通信事实

`Facts.fact` 是模型对外说的话：消息从哪里开始、到哪里结束、是不是中间响应、哪个响应回答哪个请求、哪条消息由哪条消息生成、正文的字节被取用还是丢弃、连接继续还是关闭。位置是这一侧连接上的字节数，连接的名字是角色自己的。事实只说这个角色做了什么；对端是否同意、执行是否安全都不是事实。

| 定理 | 结论 |
| --- | --- |
| `NgxOrigin.origin_grows`、`HapFacts.hap_grows`、`NgxProxyFacts.px_grows` | 沿每一步，事实只增加 |
| `NgxOrigin.origin_text`、`NgxProxyFacts.px_text` | 写给客户端的字节是各响应文本依次相接的前面一部分 |
| `HapFacts.hap_paired`、`NgxProxyFacts.px_paired` | 转发给请求 $q$ 的响应，在上游回答的正是由 $q$ 生成的请求 |
| `NgxProxyFacts.px_wire`、`NgxProxyFacts.px_request` | 每条上游连接上写出的是依次相接的完整请求，最后一个可以只写了一部分；每个请求都由一个读完整的客户端请求生成 |

<a id="delta08"></a>
## 五、独立与非空（DELTA08）

`scripts/check-delta-i.sh` 对每个角色检查两层：

1. **加载。** 用 `Print Libraries` 列出 Rocq 实际加载的全部文件。nginx 的两个角色不加载任何 HAProxy 的库；HAProxy 不加载 nginx 的模型库与桥接库；三者都不加载 IV 的组合库（IVHF、IVLife、IVDelta），也不加载定义安全判定的文件。
2. **使用。** 用 `Print All Dependencies` 列出模型与主要定理用到的全部常量，其中没有另一个实现的常量。

HAProxy 有一处例外：`HapHtx`、`HapFwd` 为几条引理加载 `theories/` 中五个关于 nginx 解析器的文件（`NgxChunked`、`NgxHeaders`、`NgxReq`、`NgxReqLine`、`NgxResp`）。见证 `HapNormal` 选用了与参考解析器比较过的读头阶段（`IVHapCand`），那份证明的旁边还有九个这样的文件，所以见证加载十四个。第二层检查说明模型、定理与见证都没有用到它们的定义。所以“HAProxy 模型加载时没有 nginx 的模型与桥接”成立，“没有任何名字里有 nginx 的文件”不成立（DELTA-O1）。

正常通信的见证：

| 定理 | 执行 |
| --- | --- |
| `NgxNormal.origin_normal` | nginx 源站读完一个带正文的 `POST`，写出完整的 200，保持连接 |
| `HapNormal.hap_normal` | HAProxy 转发一个 `GET`，转回响应，上游连接空闲可用，客户端连接进入下一个请求 |
| `NgxProxyNormal.proxy_normal` | nginx 代理转发一个 `POST` 与它的响应，两条连接都保持 |
| `RoleRun.normal_run` | HAProxy 接 nginx 源站：带正文的 `POST` 经过两跳，100 与最终响应转回，nginx 保持连接 |

<a id="delta09"></a>
## 六、与 IV 的对应（DELTA09）

IV 的组合执行是 `HccEarly.egrun`。`JointCorr.JR` 是两边状态的对应，由 `HapCorr.HR`（HAProxy）、`NgxCorr.NR`（nginx）和相同的在途字节组成。

| 方向 | 定理 | 结论 |
| --- | --- | --- |
| IV 到独立模型 | `JointCorr.iv_there` | IV 的组合的每个可达状态，在 $M_{HAProxy}\parallel M_{nginx}$ 中都有对应的可达状态；唯一的例外是 IV 的源站已经给出过长度达到 $2^{63}$ 的响应（`NgxCorr.Long`，DELTA-O40），nginx 没有这样的执行 |
| 独立模型到 IV | `JointCorr.iv_back` | 限于 IV 的响应域（`JointCorr.iv_origin`）和 IV 的初态（`JointCorr.iv_hap`）时，组合的每个可达状态在 IV 中都有对应的可达状态 |
| 观察 | `JointCorr.same_view` | 对应的状态在四个方向上字节相同，读写事件、响应、请求与正文的记录也相同 |

已经建立的是**可达状态的双向受限对应，以及主要通信观察的一致**。`iv_there` 与 `iv_back` 的陈述量化的是满足 `egrun`、`jo_run` 的状态，不是执行轨迹：它们没有说两边的执行经过同样的事件、次序相同，也没有说每个历史前缀都对应。证明是对执行归纳、逐步构造的（HAProxy 用 `HapCorr.hap_there` 与 `HapCorr.hap_back`，nginx 用 `NgxCorr.ngx_there` 与 `NgxCorr.ngx_back`，其中 IV 的一步可以对应零步），但由此得到的历史对应没有写成定理，本报告不宣称它。状态里记下的读写事件与消息次序相同，这由 `same_view` 给出；不同方向的事件之间的先后不在其中。SD 2.0 要用到事件时刻，所以需要另外的历史定理（DELTA-O12）。

还要注意，在状态对应下，IV 的可达状态只是独立组合的可达状态的一部分。关于 IV 组合的安全定理因此**不能**直接推广到整个独立组合，只能用在 `iv_back` 的条件之内。

三个问题的回答：

1. **抽取有没有丢掉原来允许的行为？** 在可达状态对应的意义下，nginx 能有的行为一个都没有丢。`iv_there` 只排除长度达到 $2^{63}$ 的响应：IV 以 HAProxy 的上限 $2^{64}-1$ 为界，而 nginx 用 `off_t` 保存长度（DELTA-O13-D）。见证 `HccEarlyWit.early_runs` 由它转移过来就是 `RoleRun.normal_run`。
2. **重新组合多出了什么？** 恰好两处。一是源站可以给出 IV 的 nginx 不会给出的响应，例如字段名含下划线或带 `Upgrade` 的（`JointCorr.more_responses`）；二是 HAProxy 的第一次读取可以只拿到客户端已发送内容的一部分。去掉这两处，`iv_back` 成立，所以就可达状态而言没有第三处。HAProxy 一侧的步骤在两个方向上逐步对应（`HapCorr.hap_there`、`HapCorr.hap_back`）。
3. **原来的哪些条件其实是环境假设？**

| IV 中的条件 | 现在的位置 |
| --- | --- |
| HAProxy 读到的是客户端写过的；读到的响应是 nginx 写过的 | `Compose.JoProxy` 的 `covers` |
| nginx 读到的是网络带来的，包括滞留关闭时丢弃的字节 | `Compose.JoOrigin` 的 `covers` |
| 网络带来的是 HAProxy 写过的前面一部分 | `Compose.JoNet` |
| 客户端按策略发送 | `Compose.JoClient` |
| nginx 的响应字段都是 HAProxy 原样转发的 | 不再是条件 |
| 初态时 HAProxy 已读到全部已发送的字节 | 不再是条件 |

这不是给原来的组合状态换个名字：组合只通过端口接触角色，`Compose.joint_order` 对任意代理与任意源站成立。`RoleRun.haproxy_nginx` 与 `RoleRun.nginx_nginx` 是它的两个实例，第二个组合在 IV 里没有。

<a id="delta-duty"></a>
### 与 C 代码的对应义务

| 部分 | 状态 |
| --- | --- |
| nginx 的请求行、字段行、`Host`、分块、状态行解析，写上游请求的函数 | 已证明（VST），对固定的源码 |
| 创建请求对象、处理请求头、进入处理阶段、保持连接时的交接 | 合同；`NgxSide.code` 把它们写成参数，定理用到哪条就写明哪条 |
| nginx 读正文、结束请求、滞留关闭、upstream 与 proxy 模块的控制流程 | 可信的人工审查 |
| HAProxy 的正文分块、`Content-Length` 与请求头解析函数 | 已证明（VST 与 Clight 小步语义），范围与假设见 [`implementations/haproxy/README.md`](../implementations/haproxy/README.md) |
| HAProxy 的解复用、流、指针、上游连接、响应写出 | 可信的人工审查 |

证明 C 程序的执行落在模型里属于 IV。本库给出对应义务所需的状态、步骤与合同，不宣称它们已经履行。

<a id="delta-open"></a>
## 七、没有覆盖的部分

| 编号 | 内容 |
| --- | --- |
| DELTA-O1 | HAProxy 的桥接文件加载五个关于 nginx 解析器的理论文件。要去掉，须把几条引理移到中立的文件，会动到 IV 正在使用的模块 |
| DELTA-O2 | `HapProxy.so_far` 为空时不区分“不在域内”与“被 HAProxy 拒绝” |
| DELTA-O3 | HP6（原 D7）在规范上的归类：需要模型记录 HAProxy 何时读到关闭声明、那个响应是否表明不愿接收正文，以及之后写的是旧请求的余下部分还是新请求 |
| DELTA-O4 | HAProxy 的响应随到随转发、分块与以关闭定界的响应、多条上游连接、重试。后两项已由 [DELTA-D3-A](delta-d3-a.md) 建模 |
| DELTA-O5 | 204、304 已由 [`delta-iii-a.md`](delta-iii-a.md#delta49) 覆盖。余下：nginx 源站的分块与以关闭定界的响应；`Content-Length` 的 `off_t` 范围已写进源站角色（DELTA-O13-D） |
| DELTA-O6 | nginx 代理：没有状态行的回答、101 与隧道、多个上游服务器、缓存与子请求（分块的请求正文已由 [`delta-iii-c.md`](delta-iii-c.md) 加入） |
| DELTA-O7 | nginx 代理：空闲连接的事件处理没有时间次序，模型比程序宽（NP11）。接 nginx 源站时不影响结论：空闲连接上不会有多余的字节（[`delta-ii-b.md`](delta-ii-b.md#delta26)）。多客户端联合执行中，到达、察觉与关闭原因已由 [`delta-d2-c2-a.md`](delta-d2-c2-a.md)、[`delta-o95.md`](delta-o95.md) 区分，余下的更宽之处见 [`delta-d2-final.md`](delta-d2-final.md#wider) |
| DELTA-O8 | nginx 代理写给客户端的字段集合与次序留作开放（`NgxProxy.relayed`），只固定了定界字段与 `Connection` |
| DELTA-O9 | 端口只有一条上游连接：`NgxProxy.up_covers` 规定其余连接上没有字节到达。这是组合的条件 |
| DELTA-O10 | 已由 [`delta-ii-a.md`](delta-ii-a.md) 关闭：本阶段只有一般定理 `RoleRun.nginx_nginx`，完整的通信见证是后来的 `PairRun.exchange` |
| DELTA-O11 | 滞留关闭时丢弃的字节只在内部记录里（`NgxSide.Lost`），没有作为通信事实给出。字节的分类已由 `NgxOctets.side_class` 证明（[DELTA-III-A](delta-iii-a.md#f10)），通信事实一层留给 DELTA-II-C |
| DELTA-O12 | 与 IV 的对应只到可达状态；保留事件、先后次序与历史前缀的轨迹对应没有写成定理 |
| DELTA-O40 | **响应长度的整数范围（DELTA-F29）。** IV 的 nginx 允许响应长度到 $2^{64}-1$，那是 HAProxy 的上限；独立的 nginx 源站按 `off_t` 只到 $2^{63}-1$。所以 `JointCorr.iv_there` 带有 `NgxCorr.Long` 这个例外，IV 到独立模型的完整对应没有成立。完成条件二选一：在 IV 的 nginx 角色中写进 `off_t` 的范围，恢复不带例外的 `iv_there`；或者明确保留两个模型不同的适用范围。尚未开始 |

<a id="delta10"></a>
## 八、验收（DELTA10）

| 标准 | 结论 |
| --- | --- |
| 独立性 | nginx 的两个角色通过加载与使用两层检查。HAProxy 见下表，加载一层还没有完全做到（DELTA-O1） |
| 忠实性的依据 | 每条规则都标明是证明、合同还是人工审查；与 IV 的模型有可达状态的双向受限对应。模型到 C 的对应没有证明 |
| 可组合性 | 两个代理都能接同一个源站，角色不需要修改；组合的条件见下面第二张表，不涉及消息的内容、边界或双方的理解 |

| HAProxy 的独立性 | 结论 |
| --- | --- |
| 不依赖 nginx 的角色模型 | 成立 |
| 不使用检查所识别的 nginx 专属常量 | 成立 |
| 不加载任何与 nginx 有关的理论文件 | **尚未成立**：模型加载五个，见证加载十四个 |

| 组合的条件 | 位置 |
| --- | --- |
| 字节的前缀与传输次序：一方读到的是另一方所写的前面一部分 | `Compose.JoProxy`、`Compose.JoNet`、`Compose.JoOrigin` |
| 客户端按给定的策略发送 | `Compose.JoClient` |
| 上游连接的数量与可观察范围：端口只看一条上游连接，nginx 代理的其余上游连接上没有字节到达 | `NgxProxy.up_covers`（DELTA-O9） |
| 各角色从自己的初态开始，代理的第一次读取不超过客户端已发送的内容 | `Compose.JoInit` |

按任务书的分级是 **B**：nginx 代理有真实的步骤与见证，但第七节的 O6–O8、O10 还开放，不能当作完整模型。

**一、是否真正拥有三个可以独立使用的具体模型？** HAProxy 代理与 nginx 源站是，限于第一节的域。nginx 代理可以独立加载、独立运行，但只是部分模型。

**二、相对于 Profile 与 IV 的组合，多了什么能力？** Profile 说的是一个解析函数读出什么，没有状态，也没有写出的一侧；IV 的组合有状态，但只有 HAProxy 接 nginx 这一种搭配，角色取不出来。现在一个角色可以单独陈述定理、单独换掉，同一个源站可以接不同的代理。实际得到的例子是 nginx 代理接 nginx 源站：没有改动任何一个角色，也没有写新的组合规则。

**三、哪些行为还缺少源码依据或形式表达？** 缺源码证明的是第六节义务表中“人工审查”的各行；缺表达的是第三节的 U 与第七节。HF-X 表达不了的是 NO3、NO4、NP12、HP6、HP7，原有的登记是 IV-O426 与 IV-XII-D。

**四、用独立模型证明 nginx 接 nginx 的 SD 2.0 安全，还缺什么？**

1. nginx 代理接 nginx 源站的通信见证（DELTA-O10），否则定理可能是空的。
2. 从通信事实到 SD 2.0 观察的映射。`Facts` 有边界、来源、配对与连接去向，还缺每个字节生成的时刻和读取进度。
3. nginx 代理写出的请求被 nginx 源站读成同一个请求。写的一侧有 `NgxProxyFacts.px_request`，读的一侧有请求解析的证明，两者还没有接上。IV 里 HAProxy 到 nginx 的同类定理不能直接用。
4. nginx 源站写出的响应被 nginx 代理的 `NgxProxy.read_head` 读成同一个响应。
5. 取用缓存连接时，前一个响应已经读完、其后没有多余字节。源站模型支持这一点，但要在组合里证明，并处理 NP11。
6. 源站的响应域要排除或处理 NP6、NP7 涉及的状态码。

第 1、3、4 项后来在 [`delta-ii-a.md`](delta-ii-a.md) 中给出，限于那里写明的执行域。

**建议的下一阶段是 DELTA-II，即补全 nginx 代理**，先做 DELTA-O10 与第 3、4 项。它们既是完整性的缺口，也是 SD 证明的前提。是否启动由用户决定。
